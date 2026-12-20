// Live link between one person's own devices, over a private Supabase channel ("sabora:<user id>").
// Nothing is stored here: what must last is in the database (see store in app.js).
function makeRoom(sb, uid, board) {
  const me = Math.random().toString(36).slice(2, 12).padEnd(10, '0');
  const peers = new Map([[me, {presence: {}, at: 0}]]), hears = {}, watch = [], conn = [];
  const ANY = new Set(['open', 'hi', 'vid', 'lessons', 'clip']);      // these matter whichever lesson is open
  let mine = {}, up = false, pT = 0, frame = 0;
  const view = (id, v) => ({peer: id, sameTab: id === me, presence: v.presence});
  const tell = () => {
    if (frame) return; frame = 1;
    const go = () => { frame = 0; const all = [...peers].map(([k, v]) => view(k, v)); watch.forEach(f => f(all)); };
    document.hidden ? go() : requestAnimationFrame(go);
  };
  const ch = sb.channel('sabora:' + uid, {config: {private: true, broadcast: {self: false, ack: false}}});
  const send = (event, payload) => { if (up) ch.send({type: 'broadcast', event, payload}).catch(() => {}); };
  const sayMine = () => send('p', {f: me, d: mine});
  ch.on('broadcast', {event: 'p'}, ({payload: m}) => {
    if (!m || typeof m.f !== 'string' || m.f === me) return;
    const fresh = !peers.has(m.f);
    if (fresh && peers.size > 12) return;
    peers.set(m.f, {presence: Object.freeze({...m.d}), at: Date.now()});
    if (fresh) sayMine();
    tell();
  });
  ch.on('broadcast', {event: 'bye'}, ({payload: m}) => { if (peers.delete(m?.f)) tell(); });
  ch.on('broadcast', {event: 'm'}, ({payload: m}) => {
    if (!m || m.f === me || (!ANY.has(m.t) && m.b !== board())) return;
    if (m.t === 'hi') sayMine();
    (hears[m.t] || []).forEach(f => f({peer: m.f, data: m.d}));
  });
  const setUp = v => { if (v === up) return; up = v; if (v) { sayMine(); send('m', {f: me, t: 'hi'}); } conn.forEach(f => f(up)); };
  (async () => { await sb.realtime.setAuth(); ch.subscribe(s => setUp(s === 'SUBSCRIBED')); })();
  const beat = setInterval(() => {
    sayMine(); let gone = false;
    for (const [k, v] of peers) if (k !== me && Date.now() - v.at > (v.presence.fl ? 150000 : 30000)) { peers.delete(k); gone = true; }
    if (gone) tell();
  }, 9000);
  const bye = () => send('bye', {f: me});
  addEventListener('pagehide', bye);
  addEventListener('pageshow', () => up && sayMine());
  return {
    emit: (t, d) => send('m', {f: me, b: board(), t, d}),
    on: (t, f) => (hears[t] ||= []).push(f),
    presence(p) {
      for (const k in p) if (p[k] === null) delete mine[k]; else mine[k] = p[k];
      mine = {...mine}; peers.set(me, {presence: mine, at: Date.now()});
      if (!pT) pT = setTimeout(() => { pT = 0; sayMine(); }, 10);
    },
    onPeers: f => { watch.push(f); tell(); },
    onConn: f => { conn.push(f); f(up); },
    peers: () => [...peers].filter(([k]) => k !== me).map(([k, v]) => view(k, v)),
    up: () => up,
    close() { bye(); clearInterval(beat); removeEventListener('pagehide', bye); sb.removeChannel(ch); }
  };
}
