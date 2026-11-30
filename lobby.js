/* GBALobby - "games near me": serverless discovery over a public MQTT-over-WebSocket broker (signaling only; game data
 * still flows peer-to-peer via WebRTC). Players sharing a public IP (same Wi-Fi/home) + same game see each other's hosted
 * games and can click Join. Offer/answer codes are exchanged automatically through the broker. */
(function (global) {
  'use strict';
  const BROKERS = ['wss://broker.emqx.io:8084/mqtt', 'wss://broker.hivemq.com:8884/mqtt', 'wss://test.mosquitto.org:8081'];
  const enc = new TextEncoder(), dec = new TextDecoder();
  const u16 = n => [n >> 8, n & 255];
  const str = s => { const b = enc.encode(s); return [...u16(b.length), ...b]; };
  function rl(n) { const o = []; do { let d = n % 128; n = Math.floor(n / 128); if (n) d |= 128; o.push(d); } while (n); return o; }
  const pkt = (hdr, body) => new Uint8Array([hdr, ...rl(body.length), ...body]);

  function MQTT(url, onMsg) {                                   // minimal MQTT 3.1.1 client: connect/subscribe/publish QoS0
    const m = { ready: false }; let ws, ping, buf = new Uint8Array(0), pid = 1;
    m.open = () => new Promise((res, rej) => {
      ws = new WebSocket(url, 'mqtt'); ws.binaryType = 'arraybuffer';
      const to = setTimeout(() => { try { ws.close(); } catch (e) {} rej(new Error('timeout')); }, 6000);
      ws.onerror = () => { clearTimeout(to); rej(new Error('ws error')); };
      ws.onclose = () => { m.ready = false; clearInterval(ping); m.onclose && m.onclose(); };
      ws.onopen = () => ws.send(pkt(0x10, [...str('MQTT'), 4, 2, ...u16(60), ...str('gba' + Math.random().toString(36).slice(2, 10))]));
      ws.onmessage = e => {
        const c = new Uint8Array(e.data), n = new Uint8Array(buf.length + c.length); n.set(buf); n.set(c, buf.length); buf = n;
        for (;;) {
          if (buf.length < 2) return;
          let len = 0, mul = 1, i = 1, b; do { if (i >= buf.length) return; b = buf[i++]; len += (b & 127) * mul; mul *= 128; } while (b & 128);
          if (buf.length < i + len) return;
          const t = buf[0] >> 4, body = buf.subarray(i, i + len); buf = buf.slice(i + len);
          if (t === 2) { clearTimeout(to); m.ready = true; ping = setInterval(() => { try { ws.send(new Uint8Array([0xC0, 0])); } catch (e) {} }, 30000); res(); }
          else if (t === 3) { const tl = (body[0] << 8) | body[1]; onMsg(dec.decode(body.subarray(2, 2 + tl)), dec.decode(body.subarray(2 + tl))); }
        }
      };
    });
    m.sub = t => ws.send(pkt(0x82, [...u16(pid++), ...str(t), 0]));
    m.pub = (t, s) => { const p = enc.encode(s); ws.send(pkt(0x30, [...str(t), ...p])); };
    m.close = () => { clearInterval(ping); try { ws.close(); } catch (e) {} };
    return m;
  }

  async function sha(s) { const h = new Uint8Array(await crypto.subtle.digest('SHA-256', enc.encode(s))); return [...h.slice(0, 6)].map(x => x.toString(16).padStart(2, '0')).join(''); }
  async function publicIp() {
    for (const u of ['https://api64.ipify.org?format=json', 'https://api.ipify.org?format=json'])
      try { const r = await fetch(u); return (await r.json()).ip; } catch (e) {}
    throw new Error('Could not detect your network (offline or blocked).');
  }

  // cfg: { link, gameKey(), onList(list), onStatus(msg) }
  global.GBALobby = function (cfg) {
    const L = {}, me = Math.random().toString(36).slice(2, 10), games = {};
    let mq = null, base = '', hosting = false, advT = 0, offer = '', sweep = 0;
    const emit = () => { const t = Date.now(); for (const k in games) if (t - games[k].t > 9000) delete games[k]; cfg.onList(Object.values(games)); };
    async function onMsg(topic, body) {
      let m; try { m = JSON.parse(body); } catch (e) { return; }
      if (topic === base + '/ads') {
        if (m.id === me) return;
        if (m.gone) delete games[m.id]; else games[m.id] = { id: m.id, name: m.name, offer: m.offer, t: Date.now() };
        emit();
      } else if (topic === base + '/to/' + me && hosting && m.answer) {
        try { await cfg.link.accept(m.answer); hosting = false; clearInterval(advT); mq.pub(base + '/ads', JSON.stringify({ id: me, gone: 1 })); } catch (e) { cfg.onStatus(e.message); }
      }
    }
    L.start = async function () {
      L.stop(); cfg.onStatus('Looking for games near you…');
      const ip = await publicIp(); base = 'gba-link/v1/' + await sha(ip + '|' + cfg.gameKey());
      let err;
      for (const u of BROKERS) { try { mq = MQTT(u, onMsg); await mq.open(); err = null; break; } catch (e) { err = e; mq = null; } }
      if (!mq) throw new Error('Could not reach a lobby broker (' + (err && err.message) + '). Use the manual code method below.');
      mq.onclose = () => { if (mq) cfg.onStatus('Lobby connection lost.'); };
      mq.sub(base + '/ads'); mq.sub(base + '/to/' + me);
      sweep = setInterval(emit, 3000); cfg.onStatus('Searching near you (same Wi-Fi/network, same game)…');
    };
    L.host = async function (name) {
      if (!mq) await L.start();
      offer = await cfg.link.host(); hosting = true;
      const ad = () => mq && mq.ready && mq.pub(base + '/ads', JSON.stringify({ id: me, name: name || 'Player', offer }));
      ad(); advT = setInterval(ad, 3000); cfg.onStatus('Hosting - waiting for a nearby player to join…');
    };
    L.join = async function (id) {
      const g = games[id]; if (!g) throw new Error('That game is gone.');
      const answer = await cfg.link.join(g.offer);
      mq.pub(base + '/to/' + id, JSON.stringify({ answer })); cfg.onStatus('Connecting…');
    };
    L.stop = function () { clearInterval(advT); clearInterval(sweep); if (mq) { try { if (hosting) mq.pub(base + '/ads', JSON.stringify({ id: me, gone: 1 })); } catch (e) {} mq.onclose = null; mq.close(); } mq = null; hosting = false; for (const k in games) delete games[k]; cfg.onList([]); };
    return L;
  };
})(window);
