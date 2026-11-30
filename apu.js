/* apu.js - Game Boy Advance sound for gba2js (4 PSG channels + 2 DirectSound FIFOs, Web Audio, no deps).
 *   const apu = GBAAPU.create(window.GBRecomp);   // hooks into the core's sound registers and FIFO timer pops
 *   apu.flush();                                   // call once per emulated frame
 *   GBAAPU.setVolume(0..1); GBAAPU.setMuted(bool); GBAAPU.resume(); // resume() from a user gesture
 * Register writes and FIFO samples are applied at their exact CPU cycle; samples are rendered in between. */
(function (g) {
  'use strict';
  const CLK = 16777216;
  const DUTY = [0.125, 0.25, 0.5, 0.75];
  let ctx = null, master = null, vol = 0.6, muted = false, nextT = 0;

  function resume() {
    if (!ctx) {
      const AC = g.AudioContext || g.webkitAudioContext;
      if (!AC) return null;
      ctx = new AC({ latencyHint: 'interactive' });
      master = ctx.createGain(); master.connect(ctx.destination); setGain();
    }
    if (ctx.state === 'suspended') ctx.resume();
    return ctx;
  }
  function setGain() { if (master) master.gain.value = muted ? 0 : vol * vol; }
  function setVolume(v) { vol = Math.max(0, Math.min(1, v)); setGain(); }
  function setMuted(b) { muted = !!b; setGain(); }

  function create(api, opts) {
    opts = opts || {};
    const io = api.io, hooks = api.hooks;
    const BUF = 8192, bl = new Float32Array(BUF), br = new Float32Array(BUF);
    let bn = 0, sr = 48000, cps = CLK / sr, last = 0, fsAcc = 0, fs = 0;
    const ds = [0, 0];
    const sq = () => ({ on: false, len: 0, lenEn: false, vol: 0, envT: 0, envP: 0, envUp: false, freq: 0, ph: 0, duty: 0, shadow: 0, swT: 0, swOn: false });
    let c1, c2, c3, c4;
    function init() {
      c1 = sq(); c2 = sq();
      c3 = { on: false, len: 0, lenEn: false, freq: 0, ph: 0 };
      c4 = { on: false, len: 0, lenEn: false, vol: 0, envT: 0, envP: 0, envUp: false, lfsr: 0x7FFF, acc: 0 };
    }
    init();
    const power = () => !!(io[0x42] & 0x80);

    function setEnv(c, e) { c.vol = e >> 4; c.envP = e & 7; c.envUp = !!(e & 8); c.envT = c.envP || 8; }
    function sweepCalc() {
      const s = io[0x30], n = s & 7, d = c1.shadow >> n, nf = (s & 8) ? c1.shadow - d : c1.shadow + d;
      if (nf > 2047) c1.on = false;
      return nf;
    }
    function trigSq(c, env, first) {
      c.on = !!(env & 0xF8); if (!c.len) c.len = 64; c.ph = 0; setEnv(c, env);
      if (first) {
        const s = io[0x30], p = (s >> 4) & 7, n = s & 7;
        c.shadow = c.freq; c.swT = p || 8; c.swOn = !!(p || n);
        if (n && sweepCalc() > 2047) c.on = false;
      }
    }
    function envClock(c) {
      if (!c.on || !c.envP) return;
      if (--c.envT <= 0) { c.envT = c.envP || 8; if (c.envUp) { if (c.vol < 15) c.vol++; } else if (c.vol > 0) c.vol--; }
    }
    function seqStep() {
      fs = (fs + 1) & 7;
      if (!(fs & 1)) {
        for (const c of [c1, c2, c3, c4]) if (c.lenEn && c.len > 0 && --c.len === 0) c.on = false;
      }
      if (fs === 7) { envClock(c1); envClock(c2); envClock(c4); }
      if (fs === 2 || fs === 6) {
        if (c1.swOn && c1.on && --c1.swT <= 0) {
          c1.swT = ((io[0x30] >> 4) & 7) || 8;
          if (((io[0x30] >> 4) & 7)) {
            const nf = sweepCalc();
            if (nf <= 2047 && (io[0x30] & 7)) { c1.shadow = nf; c1.freq = nf; sweepCalc(); }
          }
        }
      }
    }
    function sqOut(c, sample) {
      if (!c.on) return 0;
      const f = 131072 / (2048 - c.freq);
      c.ph += f / sr; c.ph -= Math.floor(c.ph);
      return c.ph < DUTY[c.duty] ? c.vol : 0;
    }
    function waveOut() {
      if (!c3.on || !(io[0x38] & 0x80)) return 0;
      c3.ph += (2097152 / (2048 - c3.freq)) / sr; c3.ph -= Math.floor(c3.ph);
      const two = (io[0x38] & 0x20) !== 0;
      const n = Math.floor(c3.ph * (two ? 64 : 32));
      const bank = two ? 0 : ((io[0x38] >> 6) & 1);
      const idx = n & 31, byte = (io[0x48 + (idx >> 2)] >> (((idx >> 1) & 1) * 8)) & 0xFF;     // single wave bank, high nibble first
      let s = (idx & 1) ? byte & 15 : byte >> 4;
      const v = (io[0x39] >> 13) & 3;
      if (io[0x39] & 0x8000) s = (s * 3) >> 2; else s = v === 0 ? 0 : v === 1 ? s : v === 2 ? s >> 1 : s >> 2;
      return s;
    }
    function noiseOut() {
      if (!c4.on) return 0;
      const r = io[0x3E] & 7, sh = (io[0x3E] >> 4) & 15, f = 524288 / (r || 0.5) / Math.pow(2, sh + 1);
      c4.acc += f / sr;
      while (c4.acc >= 1) {
        c4.acc -= 1;
        const x = (c4.lfsr ^ (c4.lfsr >> 1)) & 1;
        c4.lfsr = (c4.lfsr >> 1) | (x << 14);
        if (io[0x3E] & 8) c4.lfsr = (c4.lfsr & ~0x40) | (x << 6);
      }
      return (c4.lfsr & 1) ? 0 : c4.vol;
    }
    function render(n) {
      const l = io[0x40], h = io[0x41], on = power();
      const volR = ((l & 7) + 1) / 8, volL = (((l >> 4) & 7) + 1) / 8;
      const psgScale = [0.25, 0.5, 1, 1][h & 3];
      for (let i = 0; i < n; i++) {
        fsAcc += cps; while (fsAcc >= 32768) { fsAcc -= 32768; seqStep(); }
        let pl = 0, pr = 0, dl = 0, dr = 0;
        if (on) {
          const o = [sqOut(c1), sqOut(c2), waveOut(), noiseOut()];
          for (let k = 0; k < 4; k++) {
            const s = o[k] / 7.5 - 1, act = k === 2 ? (io[0x38] & 0x80) : 1;
            if (!act || (k < 2 ? !(k ? c2.on : c1.on) : k === 2 ? !c3.on : !c4.on)) continue;
            if (l & (0x100 << k)) pr += s;
            if (l & (0x1000 << k)) pl += s;
          }
          pl *= volL * psgScale / 4; pr *= volR * psgScale / 4;
          const a = ds[0] / 128 * ((h & 4) ? 1 : 0.5), b = ds[1] / 128 * ((h & 8) ? 1 : 0.5);
          if (h & 0x100) dr += a; if (h & 0x200) dl += a; if (h & 0x1000) dr += b; if (h & 0x2000) dl += b;
        }
        if (bn < BUF) { bl[bn] = Math.max(-1, Math.min(1, pl * 0.6 + dl * 0.5)); br[bn] = Math.max(-1, Math.min(1, pr * 0.6 + dr * 0.5)); bn++; }
      }
    }
    function catchUp(t) {
      const n = Math.floor((t - last) / cps);
      if (n > 0) { render(n); last += n * cps; }
    }

    const prevReset = hooks.onReset;
    hooks.onReset = function () { if (prevReset) prevReset(); init(); last = 0; fsAcc = 0; fs = 0; bn = 0; ds[0] = ds[1] = 0; };
    hooks.onFifo = function (c, v, t) { catchUp(t); ds[c] = v; };
    hooks.apuStatus = function () { return (c1.on ? 1 : 0) | (c2.on ? 2 : 0) | (c3.on ? 4 : 0) | (c4.on ? 8 : 0); };
    hooks.onApu = function (o, v) {
      catchUp(api.cycles());
      switch (o) {
        case 0x62: c1.duty = (v >> 6) & 3; c1.len = 64 - (v & 63); break;
        case 0x64: c1.freq = v & 2047; c1.lenEn = !!(v & 0x4000); if (v & 0x8000) trigSq(c1, io[0x31] >> 8, true); break;
        case 0x68: c2.duty = (v >> 6) & 3; c2.len = 64 - (v & 63); break;
        case 0x6C: c2.freq = v & 2047; c2.lenEn = !!(v & 0x4000); if (v & 0x8000) trigSq(c2, io[0x34] >> 8, false); break;
        case 0x70: if (!(v & 0x80)) c3.on = false; break;
        case 0x72: c3.len = 256 - (v & 255); break;
        case 0x74: c3.freq = v & 2047; c3.lenEn = !!(v & 0x4000); if (v & 0x8000) { c3.on = !!(io[0x38] & 0x80); if (!c3.len) c3.len = 256; c3.ph = 0; } break;
        case 0x78: c4.len = 64 - (v & 63); break;
        case 0x7C: c4.lenEn = !!(v & 0x4000); if (v & 0x8000) { c4.on = !!((io[0x3C] >> 8) & 0xF8); if (!c4.len) c4.len = 64; c4.lfsr = 0x7FFF; c4.acc = 0; setEnv(c4, io[0x3C] >> 8); } break;
        case 0x84: if (!(v & 0x80)) init(); break;
      }
    };

    function flush() {
      catchUp(api.cycles());
      if (!ctx || bn === 0) { bn = 0; return; }
      sr = ctx.sampleRate; cps = CLK / sr;
      const b = ctx.createBuffer(2, bn, sr);
      b.getChannelData(0).set(bl.subarray(0, bn)); b.getChannelData(1).set(br.subarray(0, bn));
      const s = ctx.createBufferSource(); s.buffer = b; s.connect(master);
      const now = ctx.currentTime;
      if (nextT < now + 0.02 || nextT > now + 0.25) nextT = now + 0.06;
      s.start(nextT); nextT += bn / sr; bn = 0;
    }
    function suspend() { if (ctx) ctx.suspend(); }
    function debug() { return ''; }
    return { flush, suspend, debug, legacy: false };
  }

  const GBAAPU = { create, resume, setVolume, setMuted };
  if (typeof module !== 'undefined' && module.exports) module.exports = GBAAPU; else g.GBAAPU = GBAAPU;
})(typeof window !== 'undefined' ? window : globalThis);
