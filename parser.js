// PokerNow hand-history (JSON, handVersion 2) parser + all-in EV.
// Works in the browser (window.PNParser) and in Node (module.exports).
(function (root) {
  'use strict';
  const RANKS = { '2': 2, '3': 3, '4': 4, '5': 5, '6': 6, '7': 7, '8': 8, '9': 9, 'T': 10, 'J': 11, 'Q': 12, 'K': 13, 'A': 14 };
  const SUITS = { c: 0, d: 1, h: 2, s: 3 };
  const toInt = (c) => (c && c.length === 2 && RANKS[c[0]] && SUITS[c[1]] !== undefined) ? RANKS[c[0]] * 4 + SUITS[c[1]] : -1;

  function straightTop(m) {
    if (m & (1 << 14)) m |= 2; // wheel
    for (let t = 14; t >= 5; t--) { const need = 31 << (t - 4); if ((m & need) === need) return t; }
    return 0;
  }
  function topBits(m, n) { const out = []; for (let r = 14; r >= 2 && out.length < n; r--) if (m & (1 << r)) out.push(r); return out; }
  const pack = (cat, ks) => { let v = cat; for (let i = 0; i < 5; i++) v = v * 16 + (ks[i] || 0); return v; };

  // Best 5-of-7 hand score (higher wins).
  function evalCards(cs) {
    const rc = new Array(15).fill(0), sm = [0, 0, 0, 0], sc = [0, 0, 0, 0];
    let mask = 0;
    for (const c of cs) { const r = c >> 2, s = c & 3; rc[r]++; sc[s]++; sm[s] |= 1 << r; mask |= 1 << r; }
    let flushMask = 0;
    for (let s = 0; s < 4; s++) if (sc[s] >= 5) flushMask = sm[s];
    if (flushMask) { const sf = straightTop(flushMask); if (sf) return pack(8, [sf]); }
    const quads = [], trips = [], pairs = [];
    for (let r = 14; r >= 2; r--) { if (rc[r] === 4) quads.push(r); else if (rc[r] === 3) trips.push(r); else if (rc[r] === 2) pairs.push(r); }
    if (quads.length) return pack(7, [quads[0], topBits(mask & ~(1 << quads[0]), 1)[0]]);
    if (trips.length && (trips.length > 1 || pairs.length)) {
      const p = Math.max(trips[1] || 0, pairs[0] || 0);
      return pack(6, [trips[0], p]);
    }
    if (flushMask) return pack(5, topBits(flushMask, 5));
    const st = straightTop(mask); if (st) return pack(4, [st]);
    if (trips.length) return pack(3, [trips[0], ...topBits(mask & ~(1 << trips[0]), 2)]);
    if (pairs.length >= 2) return pack(2, [pairs[0], pairs[1], topBits(mask & ~(1 << pairs[0]) & ~(1 << pairs[1]), 1)[0]]);
    if (pairs.length) return pack(1, [pairs[0], ...topBits(mask & ~(1 << pairs[0]), 3)]);
    return pack(0, topBits(mask, 5));
  }

  function rng(seedStr) {
    let h = 2166136261; for (let i = 0; i < seedStr.length; i++) { h ^= seedStr.charCodeAt(i); h = Math.imul(h, 16777619); }
    let a = h >>> 0;
    return () => { a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
  }

  // Expected winnings per seat given hole cards, partial board, and pot layers.
  function equityWinnings(holes, board, pots, seedStr, samples) {
    const used = new Set(board); for (const s in holes) holes[s].forEach((c) => used.add(c));
    const deck = []; for (let c = 8; c < 60; c++) if (!used.has(c)) deck.push(c);
    const need = 5 - board.length;
    const exp = {}; for (const s in holes) exp[s] = 0;
    let count = 0;
    const runout = (extra) => {
      const full = board.concat(extra);
      const score = {}; for (const s in holes) score[s] = evalCards(holes[s].concat(full));
      for (const pot of pots) {
        let best = -1, win = [];
        for (const s of pot.eligible) { if (score[s] > best) { best = score[s]; win = [s]; } else if (score[s] === best) win.push(s); }
        for (const s of win) exp[s] += pot.amount / win.length;
      }
      count++;
    };
    if (need === 0) runout([]);
    else if (need === 1) { for (const a of deck) runout([a]); }
    else if (need === 2) { for (let i = 0; i < deck.length; i++) for (let j = i + 1; j < deck.length; j++) runout([deck[i], deck[j]]); }
    else {
      const r = rng(seedStr), d = deck.slice();
      for (let k = 0; k < samples; k++) {
        for (let i = 0; i < need; i++) { const j = i + Math.floor(r() * (d.length - i)); const t = d[i]; d[i] = d[j]; d[j] = t; }
        runout(d.slice(0, need));
      }
    }
    for (const s in exp) exp[s] /= count;
    return exp;
  }

  const BET_TYPES = new Set([2, 3, 4, 7, 8]);
  const ACTION_TYPES = new Set([0, 2, 3, 4, 5, 7, 8, 11]);

  function parseHand(h, opts) {
    const samples = (opts && opts.samples) || 20000;
    const ev = h.events.map((e) => e.payload);
    const seat2id = {}; h.players.forEach((p) => { seat2id[p.seat] = p.id; });
    const contrib = {}, win = {};
    let street = {};
    const flush = () => { for (const s in street) contrib[s] = (contrib[s] || 0) + street[s]; street = {}; };
    const folded = new Set();
    let lastAction = -1;
    ev.forEach((p, i) => {
      const t = p.type;
      if (ACTION_TYPES.has(t)) lastAction = i;
      if (t === 9) flush();
      else if (BET_TYPES.has(t)) street[p.seat] = Math.max(street[p.seat] || 0, p.value);
      else if (t === 5) contrib[p.seat] = (contrib[p.seat] || 0) + p.value; // dead small blind
      else if (t === 16) street[p.seat] = (street[p.seat] || 0) - p.value; // uncalled bet returned
      else if (t === 10) win[p.seat] = (win[p.seat] || 0) + p.value;
      if (t === 11) folded.add(p.seat);
    });
    flush();
    const net = {};
    const seats = new Set([...Object.keys(contrib), ...Object.keys(win)].map(Number));
    seats.forEach((s) => { net[s] = (win[s] || 0) - (contrib[s] || 0); });
    let total = 0; for (const s in net) total += net[s];
    if (total !== 0) throw new Error('Chip mismatch in hand ' + h.number);

    // All-in EV: board cards were dealt after the last action with 2+ players still in.
    let evNet = null, evStreet = null;
    const boardBefore = [];
    let dealtAfter = false;
    ev.forEach((p, i) => { if (p.type === 9) { if (i < lastAction) boardBefore.push(...p.cards); else dealtAfter = true; } });
    const live = h.players.map((p) => p.seat).filter((s) => !folded.has(s) && contrib[s] > 0);
    if (dealtAfter && live.length >= 2 && boardBefore.length < 5) {
      const shown = {};
      h.players.forEach((p) => { if (p.hand && p.hand.every((c) => c)) shown[p.seat] = p.hand; });
      ev.forEach((p) => { if (p.type === 12 && p.cards && p.cards.every((c) => c)) shown[p.seat] = p.cards; });
      if (live.every((s) => shown[s])) {
        const holes = {}; live.forEach((s) => { holes[s] = shown[s].map(toInt); });
        const board = boardBefore.map(toInt);
        if (board.every((c) => c >= 0) && Object.values(holes).every((hc) => hc.every((c) => c >= 0))) {
          const levels = [...new Set(live.map((s) => contrib[s]))].sort((a, b) => a - b);
          const pots = []; let prev = 0;
          for (const L of levels) {
            let amount = 0; for (const s in contrib) amount += Math.min(contrib[s], L) - Math.min(contrib[s], prev);
            pots.push({ amount, eligible: live.filter((s) => contrib[s] >= L).map(String) });
            prev = L;
          }
          // money above the top live level (shouldn't happen once uncalled bets are returned) stays with its owner
          const exp = equityWinnings(holes, board, pots, h.id, samples);
          evNet = {};
          for (const s of seats) evNet[s] = (exp[s] || 0) - (contrib[s] || 0);
          evStreet = ['preflop', 'preflop', 'preflop', 'flop', 'turn'][boardBefore.length] || 'turn';
        }
      }
    }
    const r = [];
    h.players.forEach((p) => {
      const n = net[p.seat] || 0;
      const row = [p.id, n];
      if (evNet && Math.abs(evNet[p.seat] - n) > 1e-9) row.push(Math.round(evNet[p.seat] * 100) / 100);
      r.push(row);
    });
    return { id: h.id, n: Number(h.number), t: h.startedAt, bb: h.bigBlind, sb: h.smallBlind, ai: evStreet ? 1 : 0, r, names: h.players.map((p) => [p.id, p.name]) };
  }

  // Parse a whole PokerNow export into a compact game record.
  function parseGame(json, opts) {
    if (!json || !Array.isArray(json.hands)) throw new Error('PokerNow 핸드 기록(JSON) 형식이 아니에요.');
    const hands = [], names = {}, skipped = [];
    for (const h of json.hands) {
      if (h.gameType !== 'th') { skipped.push(h.number); continue; }
      const ph = parseHand(h, opts);
      ph.names.forEach(([id, nm]) => { names[id] = names[id] || {}; names[id][nm] = (names[id][nm] || 0) + 1; });
      delete ph.names;
      hands.push(ph);
    }
    hands.sort((a, b) => a.t - b.t);
    return {
      gameId: json.gameId,
      startedAt: hands.length ? hands[0].t : null,
      endedAt: hands.length ? hands[hands.length - 1].t : null,
      blinds: [...new Set(hands.map((h) => h.sb + '/' + h.bb))],
      hands, names, skipped,
    };
  }

  const api = { parseGame, parseHand, evalCards, toInt };
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.PNParser = api;
})(typeof window !== 'undefined' ? window : this);
