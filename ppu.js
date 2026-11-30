/**
 * ppu.js - Game Boy Advance PPU renderer + joypad binding for the runtime emitted by gba2js.js
 *
 *   const ppu = GBAPPU.create(canvas, window.GBRecomp, { profile });  // installs hooks.onScanline / onVBlank / onIoWrite
 *   GBAPPU.bindKeys(window.GBRecomp, window);                          // arrows, Z/X, A/S, Enter, Shift/Backspace
 *   api.runCycles(280896); ppu.present();                              // once per frame (~59.73 Hz)
 *
 * Reads straight from the emulated memory: api.io (registers), api.pal, api.vram/vram16, api.oam.
 * Implements video modes 0-5 (text + affine backgrounds, bitmap modes, page flipping), 128 sprites (regular, affine,
 * double-size, 4/8bpp, 1D/2D mapping), windows (WIN0/WIN1/OBJ window), alpha blending, brighten/darken and BG mosaic.
 * Lines are drawn at the start of HBlank so mid-frame register changes (HBlank IRQ/DMA scroll effects) show up.
 *
 * Widescreen: a profile { width, left, layers: { bg: [b,b,b,b], obj: b }, active(api) } (see widescreen.js) makes the frame
 * `width` px wide. While active(api) is true, layers flagged wide are drawn over the whole frame with the stock 240px picture
 * placed `left` px from the frame's left edge (the scroll registers simply keep going, sprites use their full 9-bit X range);
 * every other layer is the stock 240px picture centred in the frame. Without an active profile everything is centred.
 */
(function (global) {
  'use strict';

  const W0 = 240, H = 160;
  const SPR = [[[8, 8], [16, 16], [32, 32], [64, 64]], [[16, 8], [32, 8], [32, 16], [64, 32]], [[8, 16], [8, 32], [16, 32], [32, 64]]];
  // 15-bit BGR -> ABGR (little-endian RGBA word)
  const LUT = new Uint32Array(32768);
  for (let c = 0; c < 32768; c++) {
    const r = (c & 31), g = (c >> 5) & 31, b = (c >> 10) & 31;
    LUT[c] = (0xFF000000 | ((b << 3 | b >> 2) << 16) | ((g << 3 | g >> 2) << 8) | (r << 3 | r >> 2)) >>> 0;
  }

  function create(canvas, api, options) {
    options = options || {};
    const io = api.io, pal = api.pal, vr8 = api.vram, vr = api.vram16, oam = api.oam, hooks = api.hooks;
    const ctx = canvas.getContext('2d');
    let W = W0, profile = null, wideNow = false, left = 0, ox = 0;
    let img, px32, back, front, dirty = true;
    let bgc, objc, objp, objf, owin;
    const ref = [{ x: 0, y: 0 }, { x: 0, y: 0 }];                    // internal affine reference points (BG2, BG3)
    const lineBg = [0, 0, 0, 0];

    function allocate(w) {
      W = w; ox = (W - W0) >> 1;
      canvas.width = W; canvas.height = H;
      img = ctx.createImageData(W, H);
      px32 = new Uint32Array(img.data.buffer);
      back = new Uint32Array(W * H); front = new Uint32Array(W * H);
      bgc = [0, 1, 2, 3].map(() => new Int32Array(W));
      objc = new Int32Array(W); objp = new Uint8Array(W); objf = new Uint8Array(W); owin = new Uint8Array(W);
      dirty = true;
    }
    function setProfile(p) { profile = (p && p.width > W0) ? p : null; allocate(profile ? profile.width : W0); left = profile ? profile.left : 0; }

    const s28 = v => (v << 4) >> 4;
    function latchRefs() {
      ref[0].x = s28(io[0x14] | (io[0x15] << 16)); ref[0].y = s28(io[0x16] | (io[0x17] << 16));
      ref[1].x = s28(io[0x1C] | (io[0x1D] << 16)); ref[1].y = s28(io[0x1E] | (io[0x1F] << 16));
    }
    const s16 = v => (v << 16) >> 16;

    /* ------------------------------ backgrounds ------------------------------ */
    function textBg(i, y, dx, wide) {
      const out = bgc[i], cnt = io[4 + i], ch = ((cnt >> 2) & 3) * 0x4000, sb = ((cnt >> 8) & 31) * 0x800, sz = cnt >> 14;
      const c256 = cnt & 0x80, bw = (sz & 1) ? 512 : 256, bh = (sz & 2) ? 512 : 256;
      let hofs = io[8 + 2 * i] & 0x1FF, vofs = io[9 + 2 * i] & 0x1FF;
      let sy = y;
      if (cnt & 0x40) { const m = ((io[0x26] & 15) + 1); sy = y - (y % m); }
      sy = (sy + vofs) & (bh - 1);
      const mosH = (cnt & 0x40) ? (io[0x26] & 15) + 1 : 1;
      const ty = sy >> 3, py = sy & 7;
      for (let x = 0; x < W; x++) {
        let lx = x - dx;
        if (!wide && (lx < 0 || lx >= W0)) { out[x] = -1; continue; }
        if (mosH > 1) lx -= ((lx % mosH) + mosH) % mosH;
        const sx = (lx + hofs) & (bw - 1), tx = sx >> 3;
        const blk = (tx >> 5) + ((ty >> 5) * (bw >> 8));
        const e = vr[(sb + blk * 0x800 + ((ty & 31) * 32 + (tx & 31)) * 2) >> 1];
        let px = sx & 7, qy = py;
        if (e & 0x400) px = 7 - px;
        if (e & 0x800) qy = 7 - qy;
        const tile = e & 0x3FF;
        let c;
        if (c256) {
          const a = ch + tile * 64 + qy * 8 + px;
          const idx = a < 0x18000 ? vr8[a] : 0;
          c = idx ? pal[idx] : -1;
        } else {
          const a = ch + tile * 32 + qy * 4 + (px >> 1);
          const b = a < 0x18000 ? vr8[a] : 0, n = (px & 1) ? b >> 4 : b & 15;
          c = n ? pal[(e >> 12) * 16 + n] : -1;
        }
        out[x] = c;
      }
    }

    // affine background (k = 0 for BG2, 1 for BG3) or bitmap mode layer on BG2
    function affineBg(i, y, dx, wide, bitmap) {
      const out = bgc[i], k = i - 2, p = 0x10 + 8 * k;
      const pa = s16(io[p]), pc = s16(io[p + 2]);
      const rx = ref[k].x, ry = ref[k].y;
      let cnt = io[4 + i], ch = ((cnt >> 2) & 3) * 0x4000, sb = ((cnt >> 8) & 31) * 0x800, wrap = cnt & 0x2000, size = 128 << (cnt >> 14);
      const mode = io[0] & 7, frame = (io[0] & 0x10) ? 0xA000 : 0;
      for (let x = 0; x < W; x++) {
        const lx = x - dx;
        if (!wide && (lx < 0 || lx >= W0)) { out[x] = -1; continue; }
        let px = (rx + pa * lx) >> 8, py = (ry + pc * lx) >> 8;
        let c = -1;
        if (bitmap) {
          const mw = mode === 5 ? 160 : 240, mh = mode === 5 ? 128 : 160;
          if (px >= 0 && py >= 0 && px < mw && py < mh) {
            if (mode === 3) c = vr[py * 240 + px] & 0x7FFF;
            else if (mode === 4) { const idx = vr8[frame + py * 240 + px]; c = idx ? pal[idx] : -1; }
            else c = vr[((frame >> 1) + py * 160 + px)] & 0x7FFF;
          }
        } else {
          if (wrap) { px &= size - 1; py &= size - 1; }
          else if (px < 0 || py < 0 || px >= size || py >= size) { out[x] = -1; continue; }
          const t = vr8[sb + (py >> 3) * (size >> 3) + (px >> 3)];
          const a = ch + t * 64 + (py & 7) * 8 + (px & 7);
          const idx = a < 0x18000 ? vr8[a] : 0;
          c = idx ? pal[idx] : -1;
        }
        out[x] = c;
      }
    }

    /* ---------------------------------- sprites ---------------------------------- */
    function sprites(y, dx, mode, objWinOn) {
      objc.fill(-1); owin.fill(0);
      const d1 = io[0] & 0x40;
      for (let n = 0; n < 128; n++) {
        const a0 = oam[n * 4], a1 = oam[n * 4 + 1], a2 = oam[n * 4 + 2];
        const rot = a0 & 0x100;
        if (!rot && (a0 & 0x200)) continue;
        const om = (a0 >> 10) & 3;
        if (om === 3) continue;
        const sz = SPR[a0 >> 14][a1 >> 14];
        if (!sz) continue;
        const w = sz[0], h = sz[1], dbl = rot && (a0 & 0x200);
        const bw = dbl ? w * 2 : w, bh = dbl ? h * 2 : h;
        const yy = (y - (a0 & 255)) & 255;
        if (yy >= bh) continue;
        let sx0 = a1 & 0x1FF; if (sx0 >= 256) sx0 -= 512;
        const c256 = a0 & 0x2000, tile = a2 & 0x3FF, prio = (a2 >> 10) & 3, pb = a2 >> 12;
        if (mode >= 3 && tile < 512) continue;
        let pa = 0x100, pbb = 0, pcc = 0, pd = 0x100;
        if (rot) { const g = ((a1 >> 9) & 31) * 16; pa = s16(oam[g + 3]); pbb = s16(oam[g + 7]); pcc = s16(oam[g + 11]); pd = s16(oam[g + 15]); }
        const hf = !rot && (a1 & 0x1000), vf = !rot && (a1 & 0x2000);
        const rowStride = d1 ? (w >> 3) * (c256 ? 2 : 1) : 32;
        for (let px = 0; px < bw; px++) {
          const X = sx0 + px + dx;
          if (X < 0 || X >= W) continue;
          let tx, ty;
          if (rot) {
            const ddx = px - (bw >> 1), ddy = yy - (bh >> 1);
            tx = ((pa * ddx + pbb * ddy) >> 8) + (w >> 1); ty = ((pcc * ddx + pd * ddy) >> 8) + (h >> 1);
            if (tx < 0 || ty < 0 || tx >= w || ty >= h) continue;
          } else { tx = hf ? w - 1 - px : px; ty = vf ? h - 1 - yy : yy; }
          const tn = (tile + (ty >> 3) * rowStride + (tx >> 3) * (c256 ? 2 : 1)) & 0x3FF;
          let c;
          if (c256) { const idx = vr8[0x10000 + tn * 32 + (ty & 7) * 8 + (tx & 7)]; c = idx ? pal[256 + idx] : -1; }
          else {
            const b = vr8[0x10000 + tn * 32 + (ty & 7) * 4 + ((tx & 7) >> 1)], nb = (tx & 1) ? b >> 4 : b & 15;
            c = nb ? pal[256 + pb * 16 + nb] : -1;
          }
          if (c < 0) continue;
          if (om === 2) { owin[X] = 1; continue; }
          if (objc[X] < 0 || prio < objp[X]) { objc[X] = c; objp[X] = prio; objf[X] = om === 1 ? 1 : 0; }
        }
      }
    }

    /* ------------------------------ scanline composition ------------------------------ */
    function renderLine(y) {
      const dc = io[0], mode = dc & 7, row = y * W;
      if (dc & 0x80) { back.fill(0xFFFFFFFF, row, row + W); return; }
      wideNow = !!(profile && profile.active(api));
      const lay = wideNow ? profile.layers : null;
      const dxOf = wf => (wideNow && wf) ? left : ox;
      const wideBg = i => !!(lay && lay.bg && lay.bg[i]);
      const enabled = [0, 0, 0, 0];
      for (let i = 0; i < 4; i++) {
        if (!(dc & (0x100 << i))) continue;
        let kind = 0;
        if (mode === 0) kind = 1; else if (mode === 1) kind = i < 2 ? 1 : i === 2 ? 2 : 0; else if (mode === 2) kind = i >= 2 ? 2 : 0;
        else if (mode >= 3 && mode <= 5) kind = i === 2 ? 3 : 0;
        if (!kind) continue;
        enabled[i] = 1;
        const wf = wideBg(i), dx = dxOf(wf);
        if (kind === 1) textBg(i, y, dx, wf); else affineBg(i, y, dx, wf, kind === 3);
      }
      const objOn = !!(dc & 0x1000);
      const objWide = !!(lay && lay.obj), odx = dxOf(objWide);
      if (objOn || (dc & 0x8000)) sprites(y, odx, mode, true); else { objc.fill(-1); owin.fill(0); }
      // affine reference point advance
      if (mode === 1 || mode === 2 || mode >= 3) {
        ref[0].x += s16(io[0x11]); ref[0].y += s16(io[0x13]); ref[1].x += s16(io[0x19]); ref[1].y += s16(io[0x1B]);
      }
      const pri = [io[4] & 3, io[5] & 3, io[6] & 3, io[7] & 3];
      const win0 = dc & 0x2000, win1 = dc & 0x4000, winObj = dc & 0x8000, anyWin = win0 || win1 || winObj;
      const winin = io[0x24], winout = io[0x25];
      const stock = wideNow ? left : ox;
      const wr = (h, v) => {
        let x1 = h >> 8, x2 = h & 255, y1 = v >> 8, y2 = v & 255;
        if (x2 > 240 || x1 > x2) x2 = 240;
        if (y2 > 160 || y1 > y2) y2 = 160;
        return [x1, x2, y1, y2, y >= y1 && y < y2];
      };
      const w0 = win0 ? wr(io[0x20], io[0x22]) : null, w1 = win1 ? wr(io[0x21], io[0x23]) : null;
      const bld = io[0x28], bmode = (bld >> 6) & 3, t1 = bld & 63, t2 = (bld >> 8) & 63;
      const eva = Math.min(16, io[0x29] & 31), evb = Math.min(16, (io[0x29] >> 8) & 31), evy = Math.min(16, io[0x2A] & 31);
      const bd = pal[0] & 0x7FFF;
      for (let x = 0; x < W; x++) {
        let flags = 0x3F;
        if (anyWin) {
          const lx = Math.max(0, Math.min(W0 - 1, x - stock));
          if (w0 && w0[4] && lx >= w0[0] && lx < w0[1]) flags = winin & 0x3F;
          else if (w1 && w1[4] && lx >= w1[0] && lx < w1[1]) flags = (winin >> 8) & 0x3F;
          else if (winObj && owin[x]) flags = (winout >> 8) & 0x3F;
          else flags = winout & 0x3F;
        }
        let top = bd, tl = 5, sec = bd, sl = 5, found = 0;
        for (let p = 0; p < 4 && found < 2; p++) {
          if (objOn && (flags & 16) && objc[x] >= 0 && objp[x] === p) {
            if (found === 0) { top = objc[x]; tl = 4; found = 1; } else { sec = objc[x]; sl = 4; found = 2; break; }
          }
          for (let i = 0; i < 4; i++) {
            if (!enabled[i] || pri[i] !== p || !(flags & (1 << i))) continue;
            const c = bgc[i][x];
            if (c < 0) continue;
            if (found === 0) { top = c; tl = i; found = 1; } else { sec = c; sl = i; found = 2; break; }
          }
        }
        let out = top & 0x7FFF;
        if (flags & 32) {
          const semi = tl === 4 && objf[x];
          if (semi && (t2 & (1 << sl))) out = alpha(top, sec, eva, evb);
          else if (bmode === 1 && (t1 & (1 << tl)) && (t2 & (1 << sl))) out = alpha(top, sec, eva, evb);
          else if (bmode === 2 && (t1 & (1 << tl))) out = fade(top, evy, true);
          else if (bmode === 3 && (t1 & (1 << tl))) out = fade(top, evy, false);
        }
        back[row + x] = LUT[out];
      }
    }
    function alpha(a, b, ea, eb) {
      const r = Math.min(31, ((a & 31) * ea + (b & 31) * eb) >> 4), g = Math.min(31, (((a >> 5) & 31) * ea + ((b >> 5) & 31) * eb) >> 4),
        bl = Math.min(31, (((a >> 10) & 31) * ea + ((b >> 10) & 31) * eb) >> 4);
      return r | (g << 5) | (bl << 10);
    }
    function fade(a, e, up) {
      const f = c => up ? c + (((31 - c) * e) >> 4) : c - ((c * e) >> 4);
      return f(a & 31) | (f((a >> 5) & 31) << 5) | (f((a >> 10) & 31) << 10);
    }

    function present() {
      if (!dirty) return;
      px32.set(front);
      ctx.putImageData(img, 0, 0);
      dirty = false;
    }
    function clear() { front.fill(0xFFFFFFFF); back.fill(0xFFFFFFFF); dirty = true; }

    hooks.onScanline = renderLine;
    hooks.onVBlank = function () { const t = front; front = back; back = t; dirty = true; latchRefs(); };
    hooks.onIoWrite = function (o) { if ((o >= 0x28 && o < 0x30) || (o >= 0x38 && o < 0x40)) latchRefs(); };
    hooks.onReset = function () { latchRefs(); };

    allocate(W0);
    if (options.profile) setProfile(options.profile);
    latchRefs();
    return { renderLine, present, setProfile, clear, get width() { return W; }, get frame() { return front; }, get height() { return H; } };
  }

  // KEYINPUT bit order: A B Select Start Right Left Up Down R L
  const KEYMAP = {
    KeyX: 0x001, KeyZ: 0x002, ShiftLeft: 0x004, ShiftRight: 0x004, Backspace: 0x004, Enter: 0x008,
    ArrowRight: 0x010, ArrowLeft: 0x020, ArrowUp: 0x040, ArrowDown: 0x080, KeyS: 0x100, KeyA: 0x200,
  };

  function bindKeys(api, target) {
    let mask = 0;
    function update(e, down) {
      const bit = KEYMAP[e.code];
      if (!bit) return;
      if (e.target && /^(TEXTAREA|INPUT)$/.test(e.target.tagName)) return;   // let people type in text boxes
      e.preventDefault();
      if (e.repeat) return;
      const was = mask;
      mask = down ? (mask | bit) : (mask & ~bit);
      if (mask !== was) api.setKeys(mask);
    }
    target.addEventListener('keydown', e => update(e, true));
    target.addEventListener('keyup', e => update(e, false));
    target.addEventListener('blur', () => { mask = 0; api.setKeys(0); });
    return { press(bit) { mask |= bit; api.setKeys(mask); }, release(bit) { mask &= ~bit; api.setKeys(mask); } };
  }

  const GBAPPU = { create, bindKeys, KEYMAP, WIDTH: W0, HEIGHT: H };
  if (typeof module !== 'undefined' && module.exports) module.exports = GBAPPU;
  else global.GBAPPU = GBAPPU;
})(typeof window !== 'undefined' ? window : globalThis);
