/* GBALink - 2-player link cable over WebRTC, no server: host and guest swap one short code each (copy/paste).
 *
 * Input lockstep: each tab emulates both consoles (api.sio, multi-player mode) in perfect lockstep and the tabs only swap
 * controller input (applied DELAY frames later on both sides). 2 players, same ROM required, game resets on link-up.
 */
(function (global) {
  'use strict';
  const DELAY_MIN = 2, DELAY_MAX = 10, FRAME_MS = 1000 / 59.7275;   // input delay (frames between pressing a button and both consoles seeing it) is measured per connection from the ping
  const ICE = [{ urls: 'stun:stun.l.google.com:19302' }, { urls: 'stun:stun.cloudflare.com:3478' },
    // TURN relay fallback: needed when the two devices are on different networks / behind strict NATs (STUN alone fails there)
    { urls: ['turn:openrelay.metered.ca:80', 'turn:openrelay.metered.ca:443', 'turn:openrelay.metered.ca:443?transport=tcp'], username: 'openrelayproject', credential: 'openrelayproject' }];
  const PREFIX = 'GBA1-';
  // Metered TURN relay for different networks. Hardcoded on purpose: not user-configurable, edit here only.
  const RELAY_APP = 'gba-link', RELAY_KEY = '0a3baf5aebd1e571523f6acc4f9fcd4c32e5';
  const RELAY_TTL = 60 * 60 * 1000;   // reuse fetched credentials for 1h (also across reloads) so the Metered API is hit as rarely as possible
  let RELAY = [], relayP = null;
  // Lazy: nothing is fetched until someone actually hosts/joins, and at most once per page load (or per TTL). Failure just falls back to the default relay.
  function loadRelay() {
    if (RELAY.length) return Promise.resolve();
    if (relayP) return relayP;
    try { const c = JSON.parse(localStorage.getItem('gba2js:relaycache') || 'null'); if (c && Array.isArray(c.l) && c.l.length && Date.now() - c.t < RELAY_TTL) { RELAY = c.l; return Promise.resolve(); } } catch (e) {}
    relayP = fetch('https://' + RELAY_APP + '.metered.live/api/v1/turn/credentials?apiKey=' + encodeURIComponent(RELAY_KEY))
      .then(r => r.ok ? r.json() : Promise.reject())
      .then(list => { if (Array.isArray(list) && list.length) { RELAY = list; try { localStorage.setItem('gba2js:relaycache', JSON.stringify({ t: Date.now(), l: list })); } catch (e) {} } })
      .catch(() => {})
      .then(() => { relayP = null; });
    return relayP;
  }

  const b64u = u8 => { let s = ''; for (let i = 0; i < u8.length; i += 0x8000) s += String.fromCharCode.apply(null, u8.subarray(i, i + 0x8000)); return btoa(s).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, ''); };
  const unb64u = t => Uint8Array.from(atob(t.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0));
  async function pipe(bytes, S) { return new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(new S('deflate-raw'))).arrayBuffer()); }

  async function pack(desc) {
    let bytes = new TextEncoder().encode(JSON.stringify({ t: desc.type, s: desc.sdp })), z = '0';
    if (global.CompressionStream) { bytes = await pipe(bytes, CompressionStream); z = '1'; }
    return PREFIX + z + b64u(bytes);
  }
  async function unpack(code) {
    code = (code || '').replace(/\s+/g, '');
    if (code.indexOf(PREFIX) !== 0) throw new Error('That is not a valid code.');
    let bytes = unb64u(code.slice(PREFIX.length + 1));
    if (code[PREFIX.length] === '1') bytes = await pipe(bytes, DecompressionStream);
    const o = JSON.parse(new TextDecoder().decode(bytes));
    return { type: o.t, sdp: o.s };
  }
  function gathered(pc) {
    return new Promise(res => {
      if (pc.iceGatheringState === 'complete') return res();
      const done = () => { pc.removeEventListener('icegatheringstatechange', chk); res(); };
      const chk = () => { if (pc.iceGatheringState === 'complete') done(); };
      pc.addEventListener('icegatheringstatechange', chk);
      setTimeout(done, 6000);                                    // STUN unreachable: go with what we have
    });
  }

  function create(cb) {
    const L = { role: -1, active: false, f: 0, state: 'idle', stats: { rtt: 0, stalls: 0, route: '?', delay: 0 } };
    let liveT = 0;
    let DELAY = 4, pc = null, ch = null, own = {}, peer = {}, helloMine = null, gotHello = false, stalled = false, stallT = 0;
    const say = (s, st) => { if (st) L.state = st; cb.onStatus && cb.onStatus(s, L.state); };

    function setup() {
      L.close(true);
      pc = new RTCPeerConnection({ iceServers: RELAY.length ? ICE.slice(0, 2).concat(RELAY) : ICE });
      pc.onconnectionstatechange = () => { if (pc && (pc.connectionState === 'failed' || pc.connectionState === 'disconnected' || pc.connectionState === 'closed')) drop('Connection lost.'); };
    }
    function wire(c) {
      ch = c;
      const open = () => { say('Connected - checking that you both have the same game…', 'checking'); ch.send(JSON.stringify({ k: 'hello', h: cb.hello() })); };
      ch.onopen = open; if (ch.readyState === 'open') open();     // a received channel may already be open
      ch.onclose = () => drop('The other player left.');
      ch.onmessage = e => {
        let m; try { m = JSON.parse(e.data); } catch (x) { return; }
        if (m.k === 'hello') {
          const mine = cb.hello();
          if (m.h.code !== mine.code || m.h.size !== mine.size) { say('You are not running the same game (' + m.h.title + ' vs ' + mine.title + '). Load the same ROM on both sides.', 'error'); L.close(); return; }
          gotHello = true;
          if (L.role === 0) measure().then(d => { if (!ch) return; ch.send(JSON.stringify({ k: 'go', d: d })); begin(d); });
        } else if (m.k === 'go' && L.role === 1) begin(m.d);
        else if (m.k === 'ping') { try { ch.send(JSON.stringify({ k: 'pong', t: m.t })); } catch (x) {} }
        else if (m.k === 'pong') { if (onPong) onPong(); else if (m.t) { const r = performance.now() - m.t; L.stats.rtt = L.stats.rtt ? L.stats.rtt * 0.7 + r * 0.3 : r; } }
        else if (m.k === 'f') { peer[m.f] = m; }
        else if (m.k === 'x') { checkSync(m.f, m.h); }
      };
    }
    // host measures the round trip (8 pings, first one ignored as warm-up) and picks the input delay for BOTH sides: it must cover the
    // one-way trip of the slower samples, otherwise every frame stalls waiting for the other player's input (= the lag)
    let onPong = null;
    function measure() {
      return new Promise(res => {
        const r = []; let t0 = 0, tm = 0;
        const fin = () => { onPong = null; clearTimeout(tm); r.shift(); r.sort((a, b) => a - b);
          const worst = r.length ? r[Math.max(0, r.length - 2)] : 200; L.rtt = r.length ? r[r.length >> 1] : worst;
          res(Math.max(DELAY_MIN, Math.min(DELAY_MAX, Math.ceil(worst / 2 / FRAME_MS) + 1))); };
        const next = () => { if (r.length >= 8) return fin(); t0 = performance.now(); try { ch.send(JSON.stringify({ k: 'ping', t: t0 })); } catch (e) { return fin(); }
          tm = setTimeout(() => { r.push(1000); next(); }, 1000); };
        onPong = () => { clearTimeout(tm); r.push(performance.now() - t0); next(); };
        next();
      });
    }
    function begin(d) {
      DELAY = Math.max(DELAY_MIN, Math.min(DELAY_MAX, d | 0 || 4)); L.delay = DELAY;
      L.stats = { rtt: L.rtt || 0, stalls: 0, route: '?', delay: DELAY }; clearInterval(liveT);
      let tick = 0;                                           // live ping every 2 s, connection route every 4 s (tiny messages; no API usage)
      liveT = setInterval(() => { if (!ch || !L.active) return;
        try { ch.send(JSON.stringify({ k: 'ping', t: performance.now() })); } catch (e) {}
        if (pc && pc.getStats && tick++ % 2 === 0) pc.getStats().then(rep => { const c = {}; let pair = null;
          rep.forEach(v => { c[v.id] = v; if (v.type === 'candidate-pair' && (v.selected || v.nominated) && v.state === 'succeeded') pair = v; });
          if (pair && c[pair.localCandidateId] && c[pair.remoteCandidateId]) L.stats.route = (c[pair.localCandidateId].candidateType === 'relay' || c[pair.remoteCandidateId].candidateType === 'relay') ? 'relay' : 'direct';
        }).catch(() => {});
      }, 2000);
      desynced = false; L.desync = ''; for (const k in myh) delete myh[k]; for (const k in theirh) delete theirh[k]; L.f = 0; sent = -1; for (const k in loc) delete loc[k]; peer = {}; for (let i = 0; i < DELAY; i++) { loc[i] = 0; peer[i] = { key: 0 }; } L.active = true;
      say('Link up - you are Player ' + (L.role + 1) + '. The game was reset on both sides. Input delay ' + DELAY + ' frames' + (L.rtt ? ' (ping ~' + Math.round(L.rtt) + ' ms)' : '') + '.', 'linked');
      cb.onStart(L.role);   // index.html builds the second (remote) core here and calls L.setRemote
    }
    function drop(msg) {
      if (L.state === 'idle') return;
      const was = L.active; L.active = false; L.state = 'idle'; clearInterval(liveT);
      try { cb.onStop(); } catch (e) {}
      try { ch && ch.close(); pc && pc.close(); } catch (e) {} ch = pc = null;
      say(msg || (was ? 'Disconnected.' : ''), 'idle');
    }

    // host: returns the code to give to the guest, then call accept(replyCode)
    L.host = async function () {
      await loadRelay(); setup(); L.role = 0; say('Creating code…', 'hosting');
      wire(pc.createDataChannel('gba', { ordered: true }));
      await pc.setLocalDescription(await pc.createOffer()); await gathered(pc);
      say('Send this code to your friend, then paste their reply below.', 'hosting');
      return pack(pc.localDescription);
    };
    L.accept = async function (code) {
      if (!pc || L.role !== 0) throw new Error('Press Host first.');
      if (pc.signalingState === 'stable') return;                // reply already applied (Connect pressed twice): nothing to do
      await pc.setRemoteDescription(await unpack(code)); say('Connecting…', 'connecting');
    };
    // guest: returns the reply code to send back to the host
    L.join = async function (code) {
      const offer = await unpack(code); await loadRelay();
      setup(); L.role = 1; say('Creating reply…', 'joining');
      pc.ondatachannel = e => wire(e.channel);
      await pc.setRemoteDescription(offer);
      await pc.setLocalDescription(await pc.createAnswer()); await gathered(pc);
      say('Send this reply code back to the host. Connection starts automatically.', 'joining');
      return pack(pc.localDescription);
    };
    L.close = function (quiet) { if (quiet) { clearInterval(liveT); try { ch && ch.close(); pc && pc.close(); } catch (e) {} ch = pc = null; L.active = false; L.state = 'idle'; return; } drop('Disconnected.'); };

    // INPUT LOCKSTEP. Every tab runs BOTH consoles (host = ID 0, guest = ID 1) in perfect lockstep, exactly like a real cable
    // (the two cores alternate every Q cycles, master transfers complete instantly with the guest core's SIOMLT_SEND), and
    // the tabs only exchange the controller state of their own player, applied DELAY frames later on both sides.
    // This keeps Nintendo's packet link libraries happy, which need word-exact timing between the two consoles.
    // L.f = frame index; beforeFrame() === false means "wait for the other player's input".
    // desync detector: every SYNC_EVERY frames each tab hashes both consoles and compares with the other tab
    const SYNC_EVERY = 20, myh = {}, theirh = {}; let desynced = false;
    const hashCore = a => { let h = 2166136261 | 0; const e = a.ewram, w = a.iwram; for (let i = 0; i < e.length; i++) h = Math.imul(h ^ e[i], 16777619); for (let i = 0; i < w.length; i++) h = Math.imul(h ^ w[i], 16777619); return h >>> 0; };
    function checkSync(f, th) {
      const mh = myh[f]; if (!mh) { theirh[f] = th; return; }
      delete myh[f]; if (desynced || (mh[0] === th[0] && mh[1] === th[1])) return;
      desynced = true; const w = (mh[0] !== th[0] ? 'host console' : '') + (mh[0] !== th[0] && mh[1] !== th[1] ? ' + ' : '') + (mh[1] !== th[1] ? 'guest console' : '');
      L.desync = 'DESYNC at frame ' + f + ': ' + w + ' differs between the two tabs';
      console.warn('[LINK] ' + L.desync); say(L.desync);
    }
    const loc = {}, Q = 200;
    let sent = -1, remote = null, curKeys = () => 0;
    L.setRemote = (r, keysFn) => { remote = r; curKeys = keysFn; };
    const stall = () => { const t = Date.now();
      if (!stalled) { stalled = true; stallT = t; shown = false; L.stats.stalls++; }
      else if (t - stallT > 3000) { shown = true; say('Still waiting for the other player (frame ' + L.f + '). Make sure their game tab is visible and not paused - browsers freeze hidden tabs.'); }
      else if (t - stallT > 500 && !shown) { shown = true; say('Waiting for the other player\u2026'); }
      return false; };
    let shown = false;
    const unstall = () => { if (stalled) { stalled = false; if (shown) { shown = false; say('Link up - you are Player ' + (L.role + 1) + '.'); } } };
    L.beforeFrame = function (api) {
      while (sent < L.f) {                                   // publish my controller state for frame sent+1+INPUT_DELAY
        sent++; const f = sent + DELAY, k = curKeys() | 0; loc[f] = k;
        try { ch.send(JSON.stringify({ k: 'f', f: f, key: k })); } catch (e) {}
      }
      if (!peer[L.f]) return stall();
      unstall(); return true;
    };
    L.runFrame = function (api, cycles) {
      const f = L.f, mine = loc[f] | 0, theirs = peer[f].key | 0;
      delete loc[f]; delete peer[f];
      const H = L.role === 0 ? api : remote, G = L.role === 0 ? remote : api;
      H.setKeys(L.role === 0 ? mine : theirs); G.setKeys(L.role === 0 ? theirs : mine);
      let cur = [];
      H.sio.onTransfer = s => { const r = G.sio.send & 0xFFFF; cur.push({ s: s, r: r }); return r; };
      for (let c = 0; c < cycles; c += Q) {
        H.runCycles(Q); G.runCycles(Q);
        if (cur.length) { for (const e of cur) G.sio.complete([e.s, e.r]); cur = []; }
      }
      L.f++;
      if (L.f % SYNC_EVERY === 0) {
        const mh = [hashCore(H), hashCore(G)], th = theirh[L.f];
        if (th) { delete theirh[L.f]; myh[L.f] = mh; checkSync(L.f, th); } else myh[L.f] = mh;
        try { ch.send(JSON.stringify({ k: 'x', f: L.f, h: mh })); } catch (e) {}
      }
    };
    L.afterFrame = function () {};
    return L;
  }
  global.GBALink = { create };
})(typeof window !== 'undefined' ? window : globalThis);
