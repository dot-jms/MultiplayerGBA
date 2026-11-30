#!/usr/bin/env node
/**
 * gba2js.js - Game Boy Advance (ARM7TDMI) ROM -> JavaScript static recompiler
 *
 *   node gba2js.js game.gba [-o game.js] [--info] [--no-aot] [--aot-limit N] [--no-annot]
 *
 * 1. Parses the cartridge header (0x000-0x0BF) and detects the save type (SRAM / Flash / EEPROM).
 * 2. Recursive-descent discovery of basic blocks starting at the ROM entry point. ARM and Thumb are
 *    tracked separately (a block is keyed by address + instruction set). Every basic block becomes one
 *    JS function `function () { ...; return nextPC; }` that works on the register file `R`, the flag
 *    variables N/Z/C/V and the memory bus functions of the emitted runtime.
 * 3. Emits a self-contained JS file: ROM (base64), the code generator itself (so code the static pass could
 *    not reach - BX/MOV PC targets, jump tables, code copied to IWRAM/EWRAM - is compiled on first use),
 *    the runtime (bus, I/O registers, timers, DMA, interrupts, save memory, high-level BIOS) and the
 *    ahead-of-time compiled blocks.
 *
 * The BIOS is not needed: SWI calls and the IRQ entry/exit sequence are emulated in JS.
 */
'use strict';
const isNode = typeof process !== 'undefined' && !!(process.versions && process.versions.node) && typeof require === 'function';
const fs = isNode ? require('fs') : null;
const path = isNode ? require('path') : null;

/* ============================ 1. Cartridge header ============================ */

function findStr(rom, s) {
  const c0 = s.charCodeAt(0), n = s.length;
  outer: for (let i = 0xC0; i + n <= rom.length; i += 1) {
    if (rom[i] !== c0) continue;
    for (let k = 1; k < n; k++) if (rom[i + k] !== s.charCodeAt(k)) continue outer;
    return true;
  }
  return false;
}

// Official libagbsyscall save-library markers embedded in the ROM
function detectSave(rom) {
  if (findStr(rom, 'FLASH1M_V')) return 'flash128';
  if (findStr(rom, 'FLASH512_V') || findStr(rom, 'FLASH_V')) return 'flash64';
  if (findStr(rom, 'EEPROM_V')) return 'eeprom';
  if (findStr(rom, 'SRAM_V') || findStr(rom, 'SRAM_F_V')) return 'sram';
  return 'none';
}

const SAVE_INFO = {
  sram: ['SRAM', 32], flash64: ['FLASH 64K', 64], flash128: ['FLASH 128K', 128], eeprom: ['EEPROM', 8], none: ['no save (SRAM fallback)', 32],
};

function parseHeader(rom) {
  if (rom.length < 0xC0) throw new Error('File is too small to contain a GBA header');
  const str = (a, n) => { let s = ''; for (let i = a; i < a + n; i++) if (rom[i] >= 0x20 && rom[i] < 0x7F) s += String.fromCharCode(rom[i]); return s; };
  let chk = 0; for (let i = 0xA0; i < 0xBD; i++) chk = (chk - rom[i]) & 0xFF; chk = (chk - 0x19) & 0xFF;
  const saveType = detectSave(rom);
  const si = SAVE_INFO[saveType];
  return {
    title: str(0xA0, 12).trim(), gameCode: str(0xAC, 4), maker: str(0xB0, 2), version: rom[0xBC],
    fixedOk: rom[0xB2] === 0x96, checksumOk: chk === rom[0xBD],
    saveType, cartTypeName: 'GBA · ' + si[0], romSizeKB: Math.ceil(rom.length / 1024), ramSizeKB: si[1],
  };
}

/* ======================= 2. ARM7TDMI -> JavaScript code generator ======================= */
/*
 * makeGen() is written as a factory so that its source text (Function.prototype.toString) can be embedded into the
 * emitted runtime: the very same translator is used ahead of time by the driver below and at run time as a JIT.
 *
 * genBlock(env, start, thumb) -> { src, succ, end }
 *   env.read16(a) / env.read32(a)   instruction fetch (side-effect free)
 *   env.rom32(a) / env.rom8(a)      constant ROM data or undefined (lets PC-relative literal loads become constants)
 *   env.cost                        [ARM fetch cost, Thumb fetch cost] in cycles for the region the code lives in
 *   env.annot                       add address comments
 *   src   JS function body: cycles are added up front, the block ends with `return <next pc>`
 *   succ  statically known successors [[addr, thumb], ...] (used by the driver for block discovery)
 *
 * Names the generated code relies on (provided by the runtime): R (Int32Array r0-r15, r15 unused), flags N Z C V (0/1),
 * cy, SC, T, rd8/rd16/rd32/wr8/wr16/wr32, ldr/ldrh/ldrsh/ldrsb, LSLr/LSRr/ASRr/RORr, umull/smull, getCPSR/msr/retS,
 * getUser/setUser, swi, undef.
 */
function makeGen() {
  'use strict';
  const CONDS = ['Z', '!Z', 'C', '!C', 'N', '!N', 'V', '!V', '(C&&!Z)', '(!C||Z)', '(N===V)', '(N!==V)', '(!Z&&N===V)', '(Z||N!==V)', '', 'false'];
  const MAXI = 48;
  const hex = n => '0x' + (n >>> 0).toString(16).toUpperCase().padStart(8, '0');
  const sx = (v, bits) => (v << (32 - bits)) >> (32 - bits);
  const popc = v => { let c = 0; while (v) { c += v & 1; v >>>= 1; } return c; };
  const reg = (i, pcv) => (i === 15 ? String(pcv | 0) : 'R[' + i + ']');
  const num = v => String(v | 0);

  // Shifter by immediate. Pushes `const v` (and `const sc`, the shifter carry, when needC) into b.
  function shiftImm(b, type, amt, x, needC) {
    switch (type) {
      case 0:
        if (amt === 0) { b.push(`const v = ${x};`); if (needC) b.push('const sc = C;'); }
        else { b.push(`const v = ${x} << ${amt};`); if (needC) b.push(`const sc = (${x} >>> ${32 - amt}) & 1;`); }
        break;
      case 1:
        if (amt === 0) { b.push('const v = 0;'); if (needC) b.push(`const sc = ${x} >>> 31;`); }
        else { b.push(`const v = ${x} >>> ${amt};`); if (needC) b.push(`const sc = (${x} >>> ${amt - 1}) & 1;`); }
        break;
      case 2:
        if (amt === 0) { b.push(`const v = ${x} >> 31;`); if (needC) b.push(`const sc = ${x} >>> 31;`); }
        else { b.push(`const v = ${x} >> ${amt};`); if (needC) b.push(`const sc = (${x} >> ${amt - 1}) & 1;`); }
        break;
      default:
        if (amt === 0) { b.push(`const v = (${x} >>> 1) | (C << 31);`); if (needC) b.push(`const sc = ${x} & 1;`); }
        else { b.push(`const v = (${x} >>> ${amt}) | (${x} << ${32 - amt});`); if (needC) b.push(`const sc = (${x} >>> ${amt - 1}) & 1;`); }
    }
  }

  // ALU statements for data-processing opcode `op`; expects `a` and `v` (and `sc` when hasSc) in scope; defines `r`.
  function alu(op, S, hasSc) {
    const s = [], nz = 'N = r >>> 31; Z = +(r === 0);';
    const lg = e => { s.push(`const r = ${e};`); if (S) { s.push(nz); if (hasSc) s.push('C = sc;'); } };
    switch (op) {
      case 0: case 8: lg('a & v'); break;
      case 1: case 9: lg('a ^ v'); break;
      case 12: lg('a | v'); break;
      case 13: lg('v'); break;
      case 14: lg('a & ~v'); break;
      case 15: lg('~v'); break;
      case 2: case 10:
        s.push('const r = (a - v) | 0;');
        if (S) s.push(nz, 'C = +((a >>> 0) >= (v >>> 0)); V = ((a ^ v) & (a ^ r)) >>> 31;');
        break;
      case 3:
        s.push('const r = (v - a) | 0;');
        if (S) s.push(nz, 'C = +((v >>> 0) >= (a >>> 0)); V = ((v ^ a) & (v ^ r)) >>> 31;');
        break;
      case 4: case 11:
        s.push('const r = (a + v) | 0;');
        if (S) s.push(nz, 'C = +(((a >>> 0) + (v >>> 0)) > 4294967295); V = (~(a ^ v) & (a ^ r)) >>> 31;');
        break;
      case 5:
        s.push('const r = (a + v + C) | 0;');
        if (S) s.push(nz, 'const cc = +(((a >>> 0) + (v >>> 0) + C) > 4294967295); V = (~(a ^ v) & (a ^ r)) >>> 31; C = cc;');
        break;
      case 6:
        s.push('const r = (a - v - 1 + C) | 0;');
        if (S) s.push(nz, 'const cc = +((a >>> 0) >= ((v >>> 0) + 1 - C)); V = ((a ^ v) & (a ^ r)) >>> 31; C = cc;');
        break;
      case 7:
        s.push('const r = (v - a - 1 + C) | 0;');
        if (S) s.push(nz, 'const cc = +((v >>> 0) >= ((a >>> 0) + 1 - C)); V = ((v ^ a) & (v ^ r)) >>> 31; C = cc;');
        break;
    }
    return s;
  }

  /* ----------------------------------- ARM ----------------------------------- */

  // Loads/stores share this: emit the access for `addr` (expression string defined as const addr in scope).
  function loadExpr(kind, addr) {
    switch (kind) {
      case 'w': return `ldr(${addr})`;
      case 'b': return `rd8(${addr})`;
      case 'h': return `ldrh(${addr})`;
      case 'sb': return `((rd8(${addr}) << 24) >> 24)`;
      case 'sh': return `ldrsh(${addr})`;
    }
  }
  function storeStmt(kind, addr, val) {
    switch (kind) {
      case 'w': return `wr32(${addr}, ${val});`;
      case 'b': return `wr8(${addr}, ${val});`;
      default: return `wr16(${addr}, ${val});`;
    }
  }
  // value of a ROM constant loaded as `kind` from (aligned/unaligned) address, or undefined
  function foldLoad(env, kind, a) {
    if (kind === 'w') {
      const v = env.rom32(a & ~3); if (v === undefined) return undefined;
      if (env.lit) env.lit(v >>> 0);
      const s = (a & 3) * 8; return s ? ((v >>> s) | (v << (32 - s))) | 0 : v | 0;
    }
    if (kind === 'b') { const v = env.rom8(a); return v; }
    if (kind === 'h') {
      const lo = env.rom8(a & ~1), hi = env.rom8((a & ~1) + 1); if (lo === undefined || hi === undefined) return undefined;
      const h = lo | (hi << 8); return (a & 1) ? (((h >>> 8) | (h << 24)) | 0) : h;
    }
    return undefined;
  }

  function armInsn(env, pc, b, succ) {
    const w = env.read32(pc) >>> 0;
    const cond = w >>> 28;
    const r = { size: 4, end: false, cost: 0 };
    const body = [];                       // statements executed when the condition holds
    let wrote = false;                     // body ends in a `return` (writes PC)
    let tgt = null;
    const cnd = CONDS[cond];
    if (cond === 15) { r.cost = 1; return r; }

    const dpOpcodeIsTest = op => op >= 8 && op <= 11;
    const type = (w >>> 25) & 7;
    const finish = () => {
      if (body.length === 0) return r;
      if (cnd === '') { for (const s of body) b.push(s); r.end = wrote; }
      else { b.push(`if (${cnd}) {`); for (const s of body) b.push(s); b.push('}'); }
      return r;
    };

    // ---- decode ----
    if ((w & 0x0FFFFFF0) === 0x012FFF10) {                                   // BX Rm
      const rm = w & 15;
      body.push(`{ const t = ${reg(rm, pc + 8)}; T = t & 1; return T ? (t & ~1) : (t & ~3); }`);
      wrote = true; r.cost = 3;
    } else if ((w & 0x0FC000F0) === 0x00000090) {                            // MUL / MLA
      const A = (w >>> 21) & 1, S = (w >>> 20) & 1, rd = (w >>> 16) & 15, rn = (w >>> 12) & 15, rs = (w >>> 8) & 15, rm = w & 15;
      body.push('{');
      body.push(`const r = (Math.imul(R[${rm}], R[${rs}])${A ? ` + R[${rn}]` : ''}) | 0;`);
      body.push(`R[${rd}] = r;`);
      if (S) body.push('N = r >>> 31; Z = +(r === 0);');
      body.push('}');
      r.cost = 3 + A;
    } else if ((w & 0x0F8000F0) === 0x00800090) {                            // UMULL/UMLAL/SMULL/SMLAL
      const U = (w >>> 22) & 1, A = (w >>> 21) & 1, S = (w >>> 20) & 1, hi = (w >>> 16) & 15, lo = (w >>> 12) & 15, rs = (w >>> 8) & 15, rm = w & 15;
      body.push('{');
      body.push(`${U ? 'smull' : 'umull'}(R[${rm}], R[${rs}]);`);                // -> ML (low), MH (high) runtime vars
      if (A) body.push(`{ const l = ((ML >>> 0) + (R[${lo}] >>> 0)); ML = l | 0; MH = (MH + R[${hi}] + (l > 4294967295 ? 1 : 0)) | 0; }`);
      body.push(`R[${lo}] = ML; R[${hi}] = MH;`);
      if (S) body.push('N = MH >>> 31; Z = +((ML | MH) === 0);');
      body.push('}');
      r.cost = 4 + A;
    } else if ((w & 0x0FB00FF0) === 0x01000090) {                            // SWP / SWPB
      const B = (w >>> 22) & 1, rn = (w >>> 16) & 15, rd = (w >>> 12) & 15, rm = w & 15;
      body.push('{');
      body.push(`const ad = R[${rn}], sv = R[${rm}];`);
      if (B) body.push(`const t = rd8(ad); wr8(ad, sv & 255); R[${rd}] = t;`);
      else body.push(`const t = ldr(ad); wr32(ad, sv); R[${rd}] = t;`);
      body.push('}');
      r.cost = 4;
    } else if (type === 0 && (w & 0x90) === 0x90 && (w & 0x60) !== 0) {      // halfword / signed transfers
      const P = (w >>> 24) & 1, U = (w >>> 23) & 1, I = (w >>> 22) & 1, W = (w >>> 21) & 1, L = (w >>> 20) & 1;
      const rn = (w >>> 16) & 15, rd = (w >>> 12) & 15, sh = (w >>> 5) & 3;
      const off = I ? (((w >>> 4) & 0xF0) | (w & 15)) : null;
      const kind = L ? (sh === 1 ? 'h' : sh === 2 ? 'sb' : 'sh') : 'h';
      body.push('{');
      body.push(`const base = ${reg(rn, pc + 8)};`);
      body.push(`const o = ${I ? off : `R[${w & 15}]`};`);
      body.push(`const nb = (base ${U ? '+' : '-'} o) | 0;`);
      body.push(`const addr = ${P ? 'nb' : 'base'};`);
      if (L) {
        body.push(`const t = ${loadExpr(kind, 'addr')};`);
        if ((W || !P) && rn !== rd) body.push(`R[${rn}] = nb;`);
        if (rd === 15) { body.push('return t & ~3;'); wrote = true; } else body.push(`R[${rd}] = t;`);
      } else {
        body.push(storeStmt('h', 'addr', rd === 15 ? String(pc + 12) : `R[${rd}]`));
        if (W || !P) body.push(`R[${rn}] = nb;`);
      }
      body.push('}');
      r.cost = L ? 3 : 2;
    } else if (type === 0 || type === 1) {                                   // data processing / PSR transfer
      const op = (w >>> 21) & 15, S = (w >>> 20) & 1, rn = (w >>> 16) & 15, rd = (w >>> 12) & 15;
      if (dpOpcodeIsTest(op) && !S) {                                        // MRS / MSR
        if ((w & 0x0FBF0FFF) === 0x010F0000) {                               // MRS
          const P = (w >>> 22) & 1;
          body.push(`R[${rd}] = ${P ? 'getSPSR()' : 'getCPSR()'};`);
        } else if (type === 1 ? (w & 0x0FB0F000) === 0x0320F000 : (w & 0x0FB0FFF0) === 0x0120F000) {   // MSR
          const P = (w >>> 22) & 1, fm = (w >>> 16) & 15;
          let val;
          if (type === 1) { const rot = ((w >>> 8) & 15) * 2, imm = w & 255; val = num(rot ? ((imm >>> rot) | (imm << (32 - rot))) : imm); }
          else val = `R[${w & 15}]`;
          body.push(`msr(${P}, ${fm}, ${val});`);
        } else body.push(`return undef(${pc}, ${w | 0});`), wrote = true;
        r.cost = 2;
      } else {
        const regShift = type === 0 && (w & 0x10);
        const pcv = pc + (regShift ? 12 : 8);
        const logical = [0, 1, 8, 9, 12, 13, 14, 15].includes(op);
        const needC = !!S && logical;
        body.push('{');
        // operand 2
        if (type === 1) {
          const rot = ((w >>> 8) & 15) * 2, imm = w & 255, val = rot ? ((imm >>> rot) | (imm << (32 - rot))) | 0 : imm;
          body.push(`const v = ${num(val)};`);
          if (needC) body.push(rot ? `const sc = ${val >>> 31};` : 'const sc = C;');
        } else if (regShift) {
          const rm = w & 15, rs = (w >>> 8) & 15, st = (w >>> 5) & 3;
          body.push(`const v = ${['LSLr', 'LSRr', 'ASRr', 'RORr'][st]}(${reg(rm, pcv)}, R[${rs}] & 255);`);
          if (needC) body.push('const sc = SC;');
        } else {
          shiftImm(body, (w >>> 5) & 3, (w >>> 7) & 31, reg(w & 15, pcv), needC);
        }
        // operand 1 (not used by MOV/MVN)
        if (op !== 13 && op !== 15) body.push(`const a = ${reg(rn, pcv)};`);
        else body.push('const a = 0;');
        const A = alu(op, !!S && !(rd === 15 && !dpOpcodeIsTest(op)), needC && !(rd === 15 && !dpOpcodeIsTest(op)));
        for (const s of A) body.push(s);
        if (dpOpcodeIsTest(op) && S && rd === 15) body.push('retS(0);');   // TSTP/TEQP/CMPP/CMNP: CPSR = SPSR
        if (!dpOpcodeIsTest(op)) {
          if (rd === 15) {
            body.push(S ? 'return retS(r);' : 'return r & ~3;'); wrote = true; r.cost += 2;
          } else body.push(`R[${rd}] = r;`);
        }
        body.push('}');
        r.cost += 1 + (regShift ? 1 : 0);
      }
    } else if (type === 2 || (type === 3 && !(w & 0x10))) {                  // LDR / STR / LDRB / STRB
      const I = type === 3, P = (w >>> 24) & 1, U = (w >>> 23) & 1, B = (w >>> 22) & 1, W = (w >>> 21) & 1, L = (w >>> 20) & 1;
      const rn = (w >>> 16) & 15, rd = (w >>> 12) & 15;
      const kind = B ? 'b' : 'w';
      let folded = false;
      if (!I && L && rn === 15 && P && !W) {                                 // literal pool load: constant if it is ROM
        const a = (pc + 8 + (U ? 1 : -1) * (w & 0xFFF)) | 0;
        const c = foldLoad(env, kind, a >>> 0);
        if (c !== undefined) {
          folded = true;
          if (rd === 15) { body.push(`return ${num(c)} & ~3;`); wrote = true; } else body.push(`R[${rd}] = ${num(c)};`);
        }
      }
      if (!folded) {
        body.push('{');
        body.push(`const base = ${reg(rn, pc + 8)};`);
        if (!I) body.push(`const o = ${w & 0xFFF};`);
        else {
          const sb = [];
          shiftImm(sb, (w >>> 5) & 3, (w >>> 7) & 31, reg(w & 15, pc + 8), false);
          for (const s of sb) body.push(s);
          body.push('const o = v;');
        }
        body.push(`const nb = (base ${U ? '+' : '-'} o) | 0;`);
        body.push(`const addr = ${P ? 'nb' : 'base'};`);
        if (L) {
          body.push(`const t = ${loadExpr(kind, 'addr')};`);
          if ((W || !P) && rn !== rd) body.push(`R[${rn}] = nb;`);
          if (rd === 15) { body.push('return t & ~3;'); wrote = true; } else body.push(`R[${rd}] = t;`);
        } else {
          body.push(`const sv = ${rd === 15 ? pc + 12 : `R[${rd}]`};`);
          body.push(storeStmt(kind, 'addr', B ? 'sv & 255' : 'sv'));
          if (W || !P) body.push(`R[${rn}] = nb;`);
        }
        body.push('}');
      }
      r.cost = L ? 3 + (rd === 15 ? 2 : 0) : 2;
    } else if (type === 4) {                                                 // LDM / STM
      armBlockTransfer(body, w, pc);
      const list = w & 0xFFFF, L = (w >>> 20) & 1;
      wrote = L && ((list & 0x8000) || list === 0);
      r.cost = 2 + Math.max(1, popc(list)) + (wrote ? 2 : 0);
    } else if (type === 5) {                                                 // B / BL
      const t = (pc + 8 + (sx(w & 0xFFFFFF, 24) << 2)) | 0;
      if ((w >>> 24) & 1) body.push(`R[14] = ${num(pc + 4)};`);
      body.push(`return ${num(t)};`);
      wrote = true; tgt = t >>> 0; r.cost = 3;
      succ.push([tgt, 0]);
      if ((w >>> 24) & 1) succ.push([(pc + 4) >>> 0, 0]);
    } else if (type === 7 && (w & 0x01000000)) {                             // SWI
      body.push(`return swi(${(w >>> 16) & 255}, ${num(pc + 4)}, ${num(pc)});`);
      wrote = true; r.cost = 3;
    } else {                                                                 // coprocessor / undefined
      body.push(`return undef(${pc}, ${w | 0});`); wrote = true;
    }
    r.cost += 0;
    return finish();
  }

  function armBlockTransfer(body, w, pc) {
    const P = (w >>> 24) & 1, U = (w >>> 23) & 1, S = (w >>> 22) & 1, W = (w >>> 21) & 1, L = (w >>> 20) & 1, rn = (w >>> 16) & 15;
    let list = w & 0xFFFF, n = popc(list);
    if (list === 0) { list = 0x8000; n = 16; }                              // empty rlist: transfers r15, base moves by 0x40
    const regs = []; for (let i = 0; i < 16; i++) if (list & (1 << i)) regs.push(i);
    const lowest = regs[0];
    const userBank = S && !(L && (list & 0x8000));
    body.push('{');
    body.push(`const base = ${reg(rn, pc + 8)};`);
    const start = U ? (P ? 'base + 4' : 'base') : (P ? `base - ${4 * n}` : `base - ${4 * n - 4}`);
    const wb = U ? `base + ${4 * n}` : `base - ${4 * n}`;
    body.push(`const s0 = (${start}) & ~3;`);
    body.push(`const wb = (${wb}) | 0;`);
    if (L) {
      if (W) body.push(`R[${rn}] = wb;`);
      let k = 0;
      for (const i of regs) {
        const addr = k ? `(s0 + ${4 * k}) | 0` : 's0';
        if (i === 15) body.push(`const pcv = rd32(${addr});`);
        else if (userBank) body.push(`setUser(${i}, rd32(${addr}));`);
        else body.push(`R[${i}] = rd32(${addr});`);
        k++;
      }
      if (list & 0x8000) body.push(S ? 'return retS(pcv);' : 'return pcv & ~3;');
    } else {
      let k = 0;
      for (const i of regs) {
        const addr = k ? `(s0 + ${4 * k}) | 0` : 's0';
        let v;
        if (i === 15) v = String(pc + 12);
        else if (userBank) v = `getUser(${i})`;
        else if (i === rn && W && i !== lowest) v = 'wb';
        else v = `R[${i}]`;
        body.push(`wr32(${addr}, ${v});`);
        k++;
      }
      if (W) body.push(`R[${rn}] = wb;`);
    }
    body.push('}');
  }

  /* ---------------------------------- Thumb ---------------------------------- */

  function thumbInsn(env, pc, b, succ) {
    const hw = env.read16(pc) & 0xFFFF;
    const r = { size: 2, end: false, cost: 1 };
    const P4 = pc + 4;
    const top = hw >>> 11;
    const lowReg = (x) => 'R[' + x + ']';
    const logicalFlags = 'N = v >>> 31; Z = +(v === 0);';

    if (top < 3) {                                                          // format 1: shift by immediate
      const rs = (hw >>> 3) & 7, rd = hw & 7, amt = (hw >>> 6) & 31;
      b.push('{'); shiftImm(b, top, amt, lowReg(rs), true);
      b.push(`R[${rd}] = v; ${logicalFlags} C = sc;`, '}');
    } else if (top === 3) {                                                 // format 2: add/sub
      const I = (hw >>> 10) & 1, sub = (hw >>> 9) & 1, rn = (hw >>> 6) & 7, rs = (hw >>> 3) & 7, rd = hw & 7;
      b.push('{', `const a = R[${rs}]; const v = ${I ? rn : `R[${rn}]`};`);
      for (const s of alu(sub ? 2 : 4, true, false)) b.push(s);
      b.push(`R[${rd}] = r;`, '}');
    } else if (top < 8) {                                                   // format 3: MOV/CMP/ADD/SUB #imm8
      const op = top & 3, rd = (hw >>> 8) & 7, imm = hw & 255;
      b.push('{', `const a = R[${rd}]; const v = ${imm};`);
      const map = [13, 10, 4, 2];
      for (const s of alu(map[op], true, false)) b.push(s);
      if (op !== 1) b.push(`R[${rd}] = r;`);
      b.push('}');
    } else if (top === 8) {
      if (hw & 0x400) {                                                     // format 5: hi register ops / BX
        const op = (hw >>> 8) & 3, rs = (hw >>> 3) & 15, rd = ((hw >>> 4) & 8) | (hw & 7);
        if (op === 3) {
          b.push(`{ const t = ${reg(rs, P4)}; T = t & 1; return T ? (t & ~1) : (t & ~3); }`);
          r.end = true; r.cost = 3;
        } else if (op === 1) {
          b.push('{', `const a = ${reg(rd, P4)}; const v = ${reg(rs, P4)};`);
          for (const s of alu(10, true, false)) b.push(s);
          b.push('}');
        } else {
          const ex = op === 0 ? `(${reg(rd, P4)} + ${reg(rs, P4)}) | 0` : reg(rs, P4);
          if (rd === 15) { b.push(`return (${ex}) & ~1;`); r.end = true; r.cost = 3; }
          else b.push(`R[${rd}] = ${ex};`);
        }
      } else {                                                              // format 4: ALU operations
        const op = (hw >>> 6) & 15, rs = (hw >>> 3) & 7, rd = hw & 7;
        b.push('{');
        const sh = ['LSLr', 'LSRr', 'ASRr', 'RORr'];
        if (op === 2 || op === 3 || op === 4 || op === 7) {
          const fn = op === 2 ? sh[0] : op === 3 ? sh[1] : op === 4 ? sh[2] : sh[3];
          b.push(`const v = ${fn}(R[${rd}], R[${rs}] & 255); C = SC; ${logicalFlags} R[${rd}] = v;`);
          r.cost = 2;
        } else if (op === 13) {
          b.push(`const v = Math.imul(R[${rd}], R[${rs}]); R[${rd}] = v; ${logicalFlags}`); r.cost = 3;
        } else {
          if (op === 9) { b.push(`const a = 0; const v = R[${rs}];`); alu(2, true, false).forEach(s => b.push(s)); }   // NEG = 0 - Rs
          else { b.push(`const a = R[${rd}]; const v = R[${rs}];`); alu(op, true, false).forEach(s => b.push(s)); }
          if (op !== 8 && op !== 10 && op !== 11) b.push(`R[${rd}] = r;`);
        }
        b.push('}');
      }
    } else if (top === 9) {                                                 // format 6: LDR Rd,[PC,#imm]
      const rd = (hw >>> 8) & 7, a = ((P4 & ~3) + (hw & 255) * 4) >>> 0;
      const c = foldLoad(env, 'w', a);
      if (c !== undefined) b.push(`R[${rd}] = ${num(c)};`);
      else b.push(`R[${rd}] = rd32(${num(a)});`);
      r.cost = 3;
    } else if (top === 10 || top === 11) {                                  // formats 7/8: register offset
      const o = (hw >>> 9) & 7, rm = (hw >>> 6) & 7, rb = (hw >>> 3) & 7, rd = hw & 7;
      b.push('{', `const addr = (R[${rb}] + R[${rm}]) | 0;`);
      switch (o) {
        case 0: b.push(storeStmt('w', 'addr', `R[${rd}]`)); break;
        case 1: b.push(storeStmt('h', 'addr', `R[${rd}]`)); break;
        case 2: b.push(storeStmt('b', 'addr', `R[${rd}] & 255`)); break;
        case 3: b.push(`R[${rd}] = ${loadExpr('sb', 'addr')};`); break;
        case 4: b.push(`R[${rd}] = ${loadExpr('w', 'addr')};`); break;
        case 5: b.push(`R[${rd}] = ${loadExpr('h', 'addr')};`); break;
        case 6: b.push(`R[${rd}] = ${loadExpr('b', 'addr')};`); break;
        case 7: b.push(`R[${rd}] = ${loadExpr('sh', 'addr')};`); break;
      }
      b.push('}'); r.cost = o >= 3 && o !== 0 ? 3 : (o < 3 ? 2 : 3);
    } else if (top >= 12 && top < 16) {                                     // format 9: imm offset
      const bt = (hw >>> 12) & 1, L = (hw >>> 11) & 1, off = (hw >>> 6) & 31, rb = (hw >>> 3) & 7, rd = hw & 7;
      const o = bt ? off : off * 4, kind = bt ? 'b' : 'w';
      b.push('{', `const addr = (R[${rb}] + ${o}) | 0;`);
      if (L) b.push(`R[${rd}] = ${loadExpr(kind, 'addr')};`);
      else b.push(storeStmt(kind, 'addr', bt ? `R[${rd}] & 255` : `R[${rd}]`));
      b.push('}'); r.cost = L ? 3 : 2;
    } else if (top === 16 || top === 17) {                                  // format 10: halfword imm
      const L = (hw >>> 11) & 1, off = ((hw >>> 6) & 31) * 2, rb = (hw >>> 3) & 7, rd = hw & 7;
      b.push('{', `const addr = (R[${rb}] + ${off}) | 0;`);
      if (L) b.push(`R[${rd}] = ldrh(addr);`); else b.push(storeStmt('h', 'addr', `R[${rd}]`));
      b.push('}'); r.cost = L ? 3 : 2;
    } else if (top === 18 || top === 19) {                                  // format 11: SP-relative
      const L = (hw >>> 11) & 1, rd = (hw >>> 8) & 7, off = (hw & 255) * 4;
      b.push('{', `const addr = (R[13] + ${off}) | 0;`);
      if (L) b.push(`R[${rd}] = ldr(addr);`); else b.push(`wr32(addr, R[${rd}]);`);
      b.push('}'); r.cost = L ? 3 : 2;
    } else if (top === 20 || top === 21) {                                  // format 12: ADD Rd,PC/SP,#imm
      const sp = (hw >>> 11) & 1, rd = (hw >>> 8) & 7, imm = (hw & 255) * 4;
      b.push(sp ? `R[${rd}] = (R[13] + ${imm}) | 0;` : `R[${rd}] = ${num((P4 & ~2) + imm)};`);
    } else if (top === 22 || top === 23) {
      if ((hw & 0xFF00) === 0xB000) {                                       // format 13: ADD SP,#+-imm
        const imm = (hw & 0x7F) * 4;
        b.push(`R[13] = (R[13] ${hw & 0x80 ? '-' : '+'} ${imm}) | 0;`);
      } else if ((hw & 0xF600) === 0xB400) {                                // format 14: PUSH / POP
        const L = (hw >>> 11) & 1, rl = hw & 255, pcb = (hw >>> 8) & 1;
        const regs = []; for (let i = 0; i < 8; i++) if (rl & (1 << i)) regs.push(i);
        const n = regs.length + pcb;
        if (!L) {
          b.push('{', `const sp = (R[13] - ${4 * n}) | 0;`);
          regs.forEach((i, k) => b.push(`wr32(${k ? `(sp + ${4 * k}) | 0` : 'sp'}, R[${i}]);`));
          if (pcb) b.push(`wr32((sp + ${4 * regs.length}) | 0, R[14]);`);
          b.push('R[13] = sp;', '}');
        } else {
          b.push('{', 'const sp = R[13];');
          regs.forEach((i, k) => b.push(`R[${i}] = rd32(${k ? `(sp + ${4 * k}) | 0` : 'sp'});`));
          if (pcb) { b.push(`const t = rd32((sp + ${4 * regs.length}) | 0);`, `R[13] = (sp + ${4 * n}) | 0;`, 'return t & ~1;'); r.end = true; }
          else b.push(`R[13] = (sp + ${4 * n}) | 0;`);
          b.push('}');
        }
        r.cost = 1 + n + (L && pcb ? 2 : 0);
      } else { b.push(`return undef(${pc}, ${hw});`); r.end = true; }
    } else if (top === 24 || top === 25) {                                  // format 15: LDMIA / STMIA
      const L = (hw >>> 11) & 1, rb = (hw >>> 8) & 7;
      let rl = hw & 255;
      const regs = []; for (let i = 0; i < 8; i++) if (rl & (1 << i)) regs.push(i);
      b.push('{', `const base = R[${rb}];`);
      if (rl === 0) {                                                       // empty list: transfers r15, base += 0x40
        if (L) { b.push(`const t = rd32(base); R[${rb}] = (base + 64) | 0; return t & ~1;`); r.end = true; }
        else b.push(`wr32(base, ${P4 + 2}); R[${rb}] = (base + 64) | 0;`);
      } else {
        const n = regs.length;
        if (L) {
          if (!(rl & (1 << rb))) b.push(`R[${rb}] = (base + ${4 * n}) | 0;`);
          regs.forEach((i, k) => b.push(`R[${i}] = rd32(${k ? `(base + ${4 * k}) | 0` : 'base & ~3'});`));
        } else {
          regs.forEach((i, k) => {
            const v = (i === rb && k > 0) ? `(base + ${4 * n}) | 0` : `R[${i}]`;
            b.push(`wr32(${k ? `(base + ${4 * k}) | 0` : 'base & ~3'}, ${v});`);
          });
          b.push(`R[${rb}] = (base + ${4 * n}) | 0;`);
        }
      }
      b.push('}'); r.cost = 2 + Math.max(1, regs.length);
    } else if (top === 26 || top === 27) {                                  // formats 16/17: conditional branch / SWI
      const c = (hw >>> 8) & 15;
      if (c === 15) { b.push(`return swi(${hw & 255}, ${num(pc + 2)}, ${num(pc)});`); r.end = true; r.cost = 3; }
      else if (c === 14) { b.push(`return undef(${pc}, ${hw});`); r.end = true; }
      else {
        const t = (P4 + (sx(hw & 255, 8) << 1)) | 0;
        b.push(`if (${CONDS[c]}) return ${num(t)};`); r.cost = 2; succ.push([t >>> 0, 1]);
      }
    } else if (top === 28) {                                                // format 18: B
      const t = (P4 + (sx(hw & 0x7FF, 11) << 1)) | 0;
      b.push(`return ${num(t)};`); r.end = true; r.cost = 3; succ.push([t >>> 0, 1]);
    } else if (top === 30) {                                                // format 19: BL first half (prefix)
      const hi = sx(hw & 0x7FF, 11) << 12;
      const nx = env.read16(pc + 2) & 0xFFFF;
      if ((nx >>> 11) === 31) {                                             // fused BL
        const t = (P4 + hi + ((nx & 0x7FF) << 1)) | 0;
        b.push(`R[14] = ${num((pc + 4) | 1)}; return ${num(t)};`);
        r.size = 4; r.end = true; r.cost = 4; succ.push([t >>> 0, 1], [(pc + 4) >>> 0, 1]);
      } else b.push(`R[14] = ${num(P4 + hi)};`);
    } else if (top === 31) {                                                // BL second half executed on its own
      b.push(`{ const t = (R[14] + ${(hw & 0x7FF) << 1}) | 0; R[14] = ${num((pc + 2) | 1)}; return t & ~1; }`);
      r.end = true; r.cost = 3;
    } else { b.push(`return undef(${pc}, ${hw});`); r.end = true; }
    return r;
  }

  /* ---------------------------------- driver ---------------------------------- */

  function genBlock(env, start, thumb) {
    const b = [], succ = [];
    let pc = start >>> 0, cost = 0, n = 0, ended = false;
    const fc = thumb ? env.cost[1] : env.cost[0];
    while (n < MAXI) {
      if (env.annot) b.push('/*' + hex(pc).slice(2) + '*/');
      const ins = thumb ? thumbInsn(env, pc, b, succ) : armInsn(env, pc, b, succ);
      cost += fc * (ins.size >> (thumb ? 1 : 2)) + ins.cost - 1;
      pc = (pc + ins.size) >>> 0; n++;
      if (ins.end) { ended = true; break; }
    }
    if (!ended) { b.push(`return ${num(pc)};`); succ.push([pc, thumb ? 1 : 0]); }
    return { src: `cy += ${cost};\n` + b.join('\n') + '\n', succ, end: pc };
  }

  return { genBlock, hex };
}

/* ================== 3. Emitted runtime (bus, I/O, timers, DMA, IRQ, HLE BIOS, saves, JIT) ================== */
/*
 * GBARuntime is also a real function so it can be linted and unit tested; the driver embeds its source text with the
 * compiled blocks spliced in at the marker comment below. Everything the generated blocks use is a closure variable.
 */
function GBARuntime(ROMIN, GEN, META) {
  'use strict';

  /* ---------------------------------- memory ---------------------------------- */
  const romLen = ROMIN.length;
  const romBuf = new ArrayBuffer((romLen + 3) & ~3);
  const ROM8 = new Uint8Array(romBuf); ROM8.set(ROMIN);
  const ROM16 = new Uint16Array(romBuf), ROM32 = new Int32Array(romBuf);
  const romW = romBuf.byteLength >> 2, romH = romBuf.byteLength >> 1;

  const ewBuf = new ArrayBuffer(0x40000), EW8 = new Uint8Array(ewBuf), EW16 = new Uint16Array(ewBuf), EW32 = new Int32Array(ewBuf);
  const iwBuf = new ArrayBuffer(0x8000), IW8 = new Uint8Array(iwBuf), IW16 = new Uint16Array(iwBuf), IW32 = new Int32Array(iwBuf);
  const palBuf = new ArrayBuffer(0x400), PAL8 = new Uint8Array(palBuf), PAL16 = new Uint16Array(palBuf), PAL32 = new Int32Array(palBuf);
  const vrBuf = new ArrayBuffer(0x18000), VR8 = new Uint8Array(vrBuf), VR16 = new Uint16Array(vrBuf), VR32 = new Int32Array(vrBuf);
  const oamBuf = new ArrayBuffer(0x400), OAM8 = new Uint8Array(oamBuf), OAM16 = new Uint16Array(oamBuf), OAM32 = new Int32Array(oamBuf);
  const IO = new Uint16Array(0x200);                                   // I/O registers, index = offset >> 1
  const CMEW = new Uint8Array(0x20000), CMIW = new Uint8Array(0x4000); // halfwords covered by compiled RAM code

  const saveType = META.saveType;
  const SAVE = new Uint8Array(saveType === 'flash128' ? 0x20000 : saveType === 'flash64' ? 0x10000 : saveType === 'eeprom' ? 0x2000 : 0x8000).fill(0xFF);
  let saveDirty = false;

  /* ------------------------------ CPU state ------------------------------ */
  const R = new Int32Array(16);
  let N = 0, Z = 0, C = 0, V = 0, I = 0, F = 0, T = 0, mode = 0x1F, SC = 0, ML = 0, MH = 0;
  const SPSR = new Int32Array(6), bankR13 = new Int32Array(6), bankR14 = new Int32Array(6);
  const fiqR = new Int32Array(5), usrR = new Int32Array(5);
  let pc = 0x08000000, cy = 0, nextEvt = 0, halted = false;
  let waiting = false, waitMask = 0;
  let keys = 0;
  const hooks = {
    onReset() {}, onScanline() {}, onVBlank() {}, onApu() {}, onFifo() {}, onIoWrite() {}, apuStatus() { return 0; },
  };
  const rt = { frames: 0, useJit: true, jitBlocks: 0, aotBlocks: 0 };

  const mi = m => (m === 0x10 || m === 0x1F) ? 0 : m === 0x11 ? 1 : m === 0x12 ? 2 : m === 0x13 ? 3 : m === 0x17 ? 4 : m === 0x1B ? 5 : -1;
  function getCPSR() { return ((N << 31) | (Z << 30) | (C << 29) | (V << 28) | (I << 7) | (F << 6) | (T << 5) | mode) | 0; }
  function getSPSR() { const i = mi(mode); return i > 0 ? SPSR[i] : getCPSR(); }
  function switchMode(nm) {
    if (nm === mode) return;
    const oi = mi(mode), ni = mi(nm);
    if (ni < 0) return;
    if (oi !== ni) {
      bankR13[oi] = R[13]; bankR14[oi] = R[14];
      if (oi === 1) { for (let i = 0; i < 5; i++) { fiqR[i] = R[8 + i]; R[8 + i] = usrR[i]; } }
      if (ni === 1) { for (let i = 0; i < 5; i++) { usrR[i] = R[8 + i]; R[8 + i] = fiqR[i]; } }
      R[13] = bankR13[ni]; R[14] = bankR14[ni];
    }
    mode = nm;
  }
  function setCPSR(v) {
    N = v >>> 31; Z = (v >>> 30) & 1; C = (v >>> 29) & 1; V = (v >>> 28) & 1;
    I = (v >>> 7) & 1; F = (v >>> 6) & 1; T = (v >>> 5) & 1;
    switchMode(v & 0x1F);
    if (!I) kick();
  }
  function msr(p, fm, val) {
    let mask = 0;
    if (fm & 8) mask |= 0xF0000000;
    if (p || mode !== 0x10) { if (fm & 1) mask |= p ? 0xFF : 0xDF; if (fm & 2) mask |= 0xFF00; if (fm & 4) mask |= 0xFF0000; }
    if (p) { const i = mi(mode); if (i > 0) SPSR[i] = (SPSR[i] & ~mask) | (val & mask); }
    else setCPSR((getCPSR() & ~mask) | (val & mask));
  }
  function retS(res) {                                                    // data-processing / LDM with S and PC as destination
    const i = mi(mode);
    if (i > 0) setCPSR(SPSR[i]);
    return T ? (res & ~1) : (res & ~3);
  }
  function getUser(i) {
    if (mode === 0x10 || mode === 0x1F) return R[i];
    if (i >= 8 && i <= 12) return mode === 0x11 ? usrR[i - 8] : R[i];
    if (i === 13) return bankR13[0];
    if (i === 14) return bankR14[0];
    return R[i];
  }
  function setUser(i, v) {
    if (mode === 0x10 || mode === 0x1F) { R[i] = v; return; }
    if (i >= 8 && i <= 12) { if (mode === 0x11) usrR[i - 8] = v; else R[i] = v; return; }
    if (i === 13) { bankR13[0] = v; return; }
    if (i === 14) { bankR14[0] = v; return; }
    R[i] = v;
  }
  function undef(at, w) { throw new Error('Undefined instruction 0x' + (w >>> 0).toString(16) + ' at 0x' + (at >>> 0).toString(16)); }

  function LSLr(v, s) { if (s === 0) { SC = C; return v; } if (s < 32) { SC = (v >>> (32 - s)) & 1; return v << s; } if (s === 32) { SC = v & 1; return 0; } SC = 0; return 0; }
  function LSRr(v, s) { if (s === 0) { SC = C; return v; } if (s < 32) { SC = (v >>> (s - 1)) & 1; return v >>> s; } if (s === 32) { SC = v >>> 31; return 0; } SC = 0; return 0; }
  function ASRr(v, s) { if (s === 0) { SC = C; return v; } if (s < 32) { SC = (v >> (s - 1)) & 1; return v >> s; } SC = v >>> 31; return v >> 31; }
  function RORr(v, s) { if (s === 0) { SC = C; return v; } s &= 31; if (s === 0) { SC = v >>> 31; return v; } SC = (v >>> (s - 1)) & 1; return (v >>> s) | (v << (32 - s)); }
  function umull(a, b) {
    a >>>= 0; b >>>= 0;
    const al = a & 0xFFFF, ah = a >>> 16, bl = b & 0xFFFF, bh = b >>> 16;
    const lo = al * bl, mid = ah * bl + al * bh, hi = ah * bh;
    const t = lo + (mid % 65536) * 65536;
    ML = t | 0; MH = (hi + Math.floor(mid / 65536) + Math.floor(t / 4294967296)) | 0;
  }
  function smull(a, b) { umull(a, b); MH = (MH - ((a >> 31) & b) - ((b >> 31) & a)) | 0; }

  /* ------------------------------ bus: reads ------------------------------ */
  const romRd8 = a => { const o = a & 0x1FFFFFF; return o < romLen ? ROM8[o] : (((a >>> 1) & 0xFFFF) >> ((a & 1) * 8)) & 0xFF; };
  const romRd16 = a => { const o = (a & 0x1FFFFFE) >> 1; return o < romH ? ROM16[o] : (a >>> 1) & 0xFFFF; };
  const romRd32 = a => { const o = (a & 0x1FFFFFC) >> 2; return o < romW ? ROM32[o] : ((((a >>> 1) & 0xFFFF) | ((((a >>> 1) + 1) & 0xFFFF) << 16))) | 0; };
  const vOff = a => { const o = a & 0x1FFFF; return o >= 0x18000 ? o - 0x8000 : o; };
  const isEeprom = a => saveType === 'eeprom' && (romLen <= 0x1000000 || (a & 0x01FFFF00) === 0x01FFFF00);

  function rd8(a) {
    switch (a >>> 24) {
      case 2: return EW8[a & 0x3FFFF];
      case 3: return IW8[a & 0x7FFF];
      case 4: { const o = a & 0xFFFFFF; return o < 0x400 ? (ioRead16(o & ~1) >> ((o & 1) * 8)) & 0xFF : 0; }
      case 5: return PAL8[a & 0x3FF];
      case 6: return VR8[vOff(a)];
      case 7: return OAM8[a & 0x3FF];
      case 8: case 9: case 10: case 11: case 12: return romRd8(a);
      case 13: return isEeprom(a) ? eepromRead() : romRd8(a);
      case 14: case 15: return saveRead(a);
      default: return 0;
    }
  }
  function rd16(a) {
    a &= ~1;
    switch (a >>> 24) {
      case 2: return EW16[(a & 0x3FFFE) >> 1];
      case 3: return IW16[(a & 0x7FFE) >> 1];
      case 4: { const o = a & 0xFFFFFF; return o < 0x400 ? ioRead16(o) : 0; }
      case 5: return PAL16[(a & 0x3FE) >> 1];
      case 6: return VR16[vOff(a) >> 1];
      case 7: return OAM16[(a & 0x3FE) >> 1];
      case 8: case 9: case 10: case 11: case 12: return romRd16(a);
      case 13: return isEeprom(a) ? eepromRead() : romRd16(a);
      case 14: case 15: return saveRead(a) * 0x101;
      default: return 0;
    }
  }
  function rd32(a) {
    a &= ~3;
    switch (a >>> 24) {
      case 2: return EW32[(a & 0x3FFFC) >> 2];
      case 3: return IW32[(a & 0x7FFC) >> 2];
      case 4: { const o = a & 0xFFFFFF; return o < 0x400 ? (ioRead16(o) | (ioRead16(o + 2) << 16)) | 0 : 0; }
      case 5: return PAL32[(a & 0x3FC) >> 2];
      case 6: return VR32[vOff(a) >> 2];
      case 7: return OAM32[(a & 0x3FC) >> 2];
      case 8: case 9: case 10: case 11: case 12: case 13: return romRd32(a);
      case 14: case 15: return saveRead(a) * 0x1010101;
      default: return 0;
    }
  }
  function ldr(a) { const v = rd32(a); const s = (a & 3) << 3; return s ? ((v >>> s) | (v << (32 - s))) | 0 : v; }
  function ldrh(a) { const v = rd16(a); return (a & 1) ? ((v >>> 8) | (v << 24)) | 0 : v; }
  function ldrsh(a) { return (a & 1) ? (rd8(a) << 24) >> 24 : (rd16(a) << 16) >> 16; }

  /* ------------------------------ bus: writes ------------------------------ */
  function invalidateRam() {
    for (const [m, k] of ramKeys) m.delete(k);
    ramKeys.length = 0; CMEW.fill(0); CMIW.fill(0);
  }
  function wr8(a, v) {
    switch (a >>> 24) {
      case 2: { const i = a & 0x3FFFF; if (CMEW[i >> 1]) invalidateRam(); EW8[i] = v; return; }
      case 3: { const i = a & 0x7FFF; if (CMIW[i >> 1]) invalidateRam(); IW8[i] = v; return; }
      case 4: { const o = a & 0xFFFFFF; if (o < 0x400) ioWrite8(o, v & 255); return; }
      case 5: PAL16[(a & 0x3FE) >> 1] = (v & 255) * 0x101; return;
      case 6: { const o = vOff(a); if (o < ((IO[0] & 7) >= 3 ? 0x14000 : 0x10000)) VR16[o >> 1] = (v & 255) * 0x101; return; }
      case 14: case 15: saveWrite(a, v & 255); return;
      default: return;
    }
  }
  function wr16(a, v) {
    const a0 = a; a &= ~1; v &= 0xFFFF;
    switch (a >>> 24) {
      case 2: { const i = (a & 0x3FFFE) >> 1; if (CMEW[i]) invalidateRam(); EW16[i] = v; return; }
      case 3: { const i = (a & 0x7FFE) >> 1; if (CMIW[i]) invalidateRam(); IW16[i] = v; return; }
      case 4: { const o = a & 0xFFFFFF; if (o < 0x400) ioWrite16(o, v); return; }
      case 5: PAL16[(a & 0x3FE) >> 1] = v; return;
      case 6: VR16[vOff(a) >> 1] = v; return;
      case 7: OAM16[(a & 0x3FE) >> 1] = v; return;
      case 13: if (isEeprom(a)) eepromWrite(v & 1); return;
      case 14: case 15: saveWrite(a0, (v >> ((a0 & 1) * 8)) & 255); return;
      default: return;
    }
  }
  function wr32(a, v) {
    const a0 = a; a &= ~3;
    switch (a >>> 24) {
      case 2: { const i = (a & 0x3FFFC) >> 1; if (CMEW[i] | CMEW[i + 1]) invalidateRam(); EW32[i >> 1] = v; return; }
      case 3: { const i = (a & 0x7FFC) >> 1; if (CMIW[i] | CMIW[i + 1]) invalidateRam(); IW32[i >> 1] = v; return; }
      case 4: { const o = a & 0xFFFFFF; if (o < 0x400) { ioWrite16(o, v & 0xFFFF); ioWrite16(o + 2, v >>> 16); } return; }
      case 5: PAL32[(a & 0x3FC) >> 2] = v; return;
      case 6: VR32[vOff(a) >> 2] = v; return;
      case 7: OAM32[(a & 0x3FC) >> 2] = v; return;
      case 14: case 15: saveWrite(a0, (v >> ((a0 & 3) * 8)) & 255); return;
      default: return;
    }
  }

  /* --------------------------- save memory (SRAM / Flash / EEPROM) --------------------------- */
  let flashState = 0, flashId = false, flashErase = false, flashProg = false, flashBankSel = false, flashBank = 0;
  const flashIds = saveType === 'flash128' ? [0x62, 0x13] : [0x32, 0x1B];
  function saveRead(a) {
    if (saveType === 'flash64' || saveType === 'flash128') {
      const o = a & 0xFFFF;
      if (flashId && o < 2) return flashIds[o];
      return SAVE[(flashBank << 16) | o];
    }
    if (saveType === 'eeprom') return 0xFF;
    return SAVE[a & 0x7FFF];
  }
  function saveWrite(a, v) {
    if (saveType === 'flash64' || saveType === 'flash128') {
      const o = a & 0xFFFF;
      if (flashProg) { SAVE[(flashBank << 16) | o] = v; flashProg = false; saveDirty = true; return; }
      if (flashBankSel && o === 0 && saveType === 'flash128') { flashBank = v & 1; flashBankSel = false; return; }
      if (flashState === 0) { if (o === 0x5555 && v === 0xAA) flashState = 1; else if (v === 0xF0) flashId = false; return; }
      if (flashState === 1) { flashState = (o === 0x2AAA && v === 0x55) ? 2 : 0; return; }
      flashState = 0;
      if (o === 0x5555) {
        switch (v) {
          case 0x90: flashId = true; break;
          case 0xF0: flashId = false; break;
          case 0x80: flashErase = true; return;
          case 0x10: if (flashErase) { SAVE.fill(0xFF, flashBank << 16, (flashBank << 16) + 0x10000); saveDirty = true; } break;
          case 0xA0: flashProg = true; break;
          case 0xB0: flashBankSel = true; break;
        }
      } else if (v === 0x30 && flashErase) {
        const s = (flashBank << 16) | (o & 0xF000); SAVE.fill(0xFF, s, s + 0x1000); saveDirty = true;
      }
      flashErase = false;
      return;
    }
    if (saveType === 'eeprom') return;
    SAVE[a & 0x7FFF] = v; saveDirty = true;
  }
  let eepBits = [], eepAddr = 0, eepPos = 0;
  function eepromWrite(bit) { eepBits.push(bit & 1); }
  function eepromRead() {
    const p = eepPos++;
    if (p < 4) return 0;
    const bi = p - 4;
    if (bi >= 64) return 1;
    return (SAVE[(eepAddr * 8 + (bi >> 3)) & 0x1FFF] >> (7 - (bi & 7))) & 1;
  }
  function eepromEnd(n, wrote) {
    if (!wrote) { eepPos = 0; return; }
    const bits = eepBits; eepBits = [];
    const num = (s, c) => { let v = 0; for (let i = 0; i < c; i++) v = (v * 2) + (bits[s + i] | 0); return v; };
    if (n === 9 || n === 17) { eepAddr = num(2, n - 3); eepPos = 0; }
    else if (n === 73 || n === 81) {
      const ab = n - 67, ad = num(2, ab);
      for (let k = 0; k < 8; k++) SAVE[(ad * 8 + k) & 0x1FFF] = num(2 + ab + k * 8, 8);
      saveDirty = true;
    }
  }

  /* ------------------------------ I/O registers ------------------------------ */
  let vcount = 0, hbl = false, lineStart = 0;
  const LINE = 1232, HB = 960;
  const kick = () => { nextEvt = 0; };

  function ioRead16(o) {
    switch (o) {
      case 0x04: return (IO[2] & 0xFF38) | ((vcount >= 160 && vcount < 227) ? 1 : 0) | (hbl ? 2 : 0) | (vcount === (IO[2] >> 8) ? 4 : 0);
      case 0x06: return vcount;
      case 0x100: case 0x104: case 0x108: case 0x10C: return tmRead((o - 0x100) >> 2);
      case 0x130: return (~keys) & 0x3FF;
      case 0x128: return sioRead();
      case 0x84: return (IO[0x42] & 0x80) | hooks.apuStatus();
      case 0xA0: case 0xA2: case 0xA4: case 0xA6: return 0;
    }
    if (o >= 0xB0 && o < 0xE0) return ((o - 0xB0) % 12) === 10 ? IO[o >> 1] : 0;
    if (o >= 0x10 && o < 0x20) return 0;
    if (o >= 0x120 && o <= 0x126) slog('read SIOMULTI' + ((o - 0x120) >> 1), IO[o >> 1]);
    return IO[o >> 1];
  }

  function ioWrite8(o, v) {
    switch (o) {
      case 0x301: halted = true; kick(); return;
      case 0x300: IO[0x180] = (IO[0x180] & 0xFF00) | v; return;
      case 0x202: IO[0x101] &= ~v; kick(); return;
      case 0x203: IO[0x101] &= ~(v << 8); kick(); return;
    }
    if ((o >= 0xA0 && o < 0xA8)) { fifoPush(o < 0xA4 ? 0 : 1, v); return; }
    const cur = IO[o >> 1];
    ioWrite16(o & ~1, (o & 1) ? ((cur & 0xFF) | (v << 8)) : ((cur & 0xFF00) | v));
  }

  function ioWrite16(o, v) {
    switch (o) {
      case 0x04: IO[2] = v & 0xFF38; hooks.onIoWrite(o, v); return;
      case 0x06: return;
      case 0x84: IO[0x42] = v & 0x80; hooks.onApu(o, v); return;
      case 0x82:
        IO[0x41] = v & 0x770F;
        if (v & 0x800) fifoReset(0);
        if (v & 0x8000) fifoReset(1);
        hooks.onApu(o, v); return;
      case 0xA0: case 0xA2: fifoPush(0, v & 255); fifoPush(0, v >> 8); return;
      case 0xA4: case 0xA6: fifoPush(1, v & 255); fifoPush(1, v >> 8); return;
      case 0x130: return;
      case 0x128: sioWriteCnt(v); return;
      case 0x200: IO[0x100] = v & 0x3FFF; kick(); return;
      case 0x202: IO[0x101] &= ~v; kick(); return;
      case 0x208: IO[0x104] = v & 1; kick(); return;
      case 0x300: if (v & 0xFF00) { halted = true; kick(); } IO[0x180] = v & 0xFF; return;
      case 0x100: case 0x104: case 0x108: case 0x10C: IO[o >> 1] = v; tmReload[(o - 0x100) >> 2] = v; return;
      case 0x102: case 0x106: case 0x10A: case 0x10E: IO[o >> 1] = v; tmControl((o - 0x102) >> 2, v); return;
    }
    if (o >= 0xB0 && o < 0xE0) {
      IO[o >> 1] = v;
      const rel = o - 0xB0, ch = (rel / 12) | 0;
      if (rel % 12 === 10) dmaControl(ch, v);
      return;
    }
    if (o === 0x134 || o === 0x12A) slog('write ' + (o === 0x134 ? 'RCNT' : 'SIOMLT_SEND'), v, 1);
    if (o === 0x12A && sio.onSend) sio.onSend(v & 0xFFFF);
    IO[o >> 1] = v;
    if (o >= 0x60 && o < 0xA0) hooks.onApu(o, v);
    else hooks.onIoWrite(o, v);
  }


  /* ------------------------------ SIO (multiplayer link) ------------------------------ */
  // Multi-player mode only. A transfer started by the master (ID 0) stays busy until the host page calls sio.complete()
  // with every unit's SIOMLT_SEND value (the WebRTC layer schedules that deterministically on both sides).
  const sio = { on: false, id: 0, busy: false, started: false, latched: 0, dueAt: -1, onTransfer: null,
    link(on, id) { sio.on = !!on; sio.id = id | 0; sio.busy = false; sio.started = false; IO[0x94] &= ~0x80; },
    takeStart() { if (!sio.started) return -1; sio.started = false; return sio.latched; },
    get send() { return IO[0x95]; },
    complete(vals) {
      for (let i = 0; i < 4; i++) IO[0x90 + i] = i < vals.length ? vals[i] & 0xFFFF : 0xFFFF;
      slog('complete m/s', (vals[0] & 0xFFFF) | (vals[1] << 16), 1);
      sio.busy = false; IO[0x94] &= ~0x80;
      if (IO[0x94] & 0x4000) { IO[0x101] |= 0x80; kick(); }
    } };
  const slog = (k, v, all) => { if (typeof SIODEBUG !== 'undefined' && SIODEBUG && (all || slog.last[k] !== v) && slog.n++ < 2500) { slog.last[k] = v; if (typeof console !== 'undefined') console.log('[SIO] cy=' + cy + ' ' + k + ' = 0x' + (v >>> 0).toString(16)); } }; slog.last = {}; slog.n = 0;
  const sioMulti = () => (IO[0x94] & 0x3000) === 0x2000;
  function sioRead() {
    let v = IO[0x94] & 0x7083;
    if (sio.busy) v |= 0x80;
    if (sio.on && sioMulti()) v |= (sio.id ? 4 : 0) | 8 | (sio.id << 4);
    slog('read SIOCNT (on=' + (+sio.on) + ' id=' + sio.id + ')', v);
    return v;
  }
  function sioWriteCnt(v) {
    slog('write SIOCNT', v, 1);
    IO[0x94] = (v & 0x7003) | (sio.busy ? 0x80 : 0);
    if ((v & 0x80) && !sio.busy && sio.on && sio.id === 0 && sioMulti()) {
      sio.busy = true; sio.started = true; sio.latched = IO[0x95]; if (sio.onTransfer) { sio.dueAt = cy + (globalThis.SIOBITS || 72) * [1748, 437, 291, 146][v & 3]; kick(); }   // ~4 slots x 18 bits at the selected baud rate
      IO[0x94] |= 0x80; IO[0x90] = IO[0x91] = IO[0x92] = IO[0x93] = 0xFFFF;
    }
  }

  /* --------------------------------- timers --------------------------------- */
  const PRE = [1, 64, 256, 1024];
  const tmCnt = new Int32Array(4), tmReload = new Int32Array(4), tmCtl = new Int32Array(4);
  const tmEn = [false, false, false, false], tmCas = [false, false, false, false];
  const tmPre = new Int32Array(4).fill(1), tmBase = new Float64Array(4), tmNext = new Float64Array(4).fill(Infinity);

  function tmNow(i) { return (tmEn[i] && !tmCas[i]) ? tmCnt[i] + Math.floor((cy - tmBase[i]) / tmPre[i]) : tmCnt[i]; }
  function tmRead(i) { syncTimers(); return tmNow(i) & 0xFFFF; }
  const LINK_T3_BONUS = 2600;
  function tmControl(i, v) {
    syncTimers();
    if (tmEn[i] && !tmCas[i]) tmCnt[i] = tmNow(i);
    const wasEn = tmEn[i];
    tmCtl[i] = v; tmEn[i] = !!(v & 0x80); tmCas[i] = !!(v & 4) && i > 0; tmPre[i] = PRE[v & 3];
    if (tmEn[i] && !wasEn) tmCnt[i] = tmReload[i] + (sio.on && i === 3 ? LINK_T3_BONUS : 0); /* link compat: games restart Timer3 inside its IRQ; our IRQ path is slower than the packet lib expects, so the next transfer comes too late (see HANDOFF s5) */
    tmBase[i] = cy;
    tmNext[i] = (tmEn[i] && !tmCas[i]) ? cy + (0x10000 - tmCnt[i]) * tmPre[i] : Infinity;
    kick();
  }
  function tmOverflow(i, t) {
    if (tmCtl[i] & 0x40) IO[0x101] |= 8 << i;
    if (i < 2) {
      const sh = IO[0x41];
      if (((sh >> 10) & 1) === i) popFifo(0, t);
      if (((sh >> 14) & 1) === i) popFifo(1, t);
    }
    const j = i + 1;
    if (j < 4 && tmEn[j] && tmCas[j]) {
      if (++tmCnt[j] > 0xFFFF) { tmCnt[j] = tmReload[j]; tmOverflow(j, t); }
    }
  }
  function syncTimers() {
    for (;;) {
      let bi = -1, bt = cy;
      for (let i = 0; i < 4; i++) if (tmNext[i] <= bt) { bt = tmNext[i]; bi = i; }
      if (bi < 0) return;
      tmCnt[bi] = tmReload[bi]; tmBase[bi] = bt; tmNext[bi] = bt + (0x10000 - tmReload[bi]) * tmPre[bi];
      tmOverflow(bi, bt);
    }
  }

  /* ----------------------------- DirectSound FIFOs ----------------------------- */
  const fifo = [new Int8Array(32), new Int8Array(32)], fRd = [0, 0], fWr = [0, 0], fCnt = [0, 0], fLast = [0, 0];
  function fifoReset(c) { fRd[c] = fWr[c] = fCnt[c] = 0; fLast[c] = 0; hooks.onFifo(c, 0, cy); }
  function fifoPush(c, b) { if (fCnt[c] < 32) { fifo[c][fWr[c]] = b; fWr[c] = (fWr[c] + 1) & 31; fCnt[c]++; } }
  function popFifo(c, t) {
    if (fCnt[c] > 0) { fLast[c] = fifo[c][fRd[c]]; fRd[c] = (fRd[c] + 1) & 31; fCnt[c]--; }
    hooks.onFifo(c, fLast[c], t);
    if (fCnt[c] <= 16) {
      const want = c ? 0x040000A4 : 0x040000A0;
      for (let i = 1; i <= 2; i++) if ((dmaCtl[i] & 0x8000) && ((dmaCtl[i] >> 12) & 3) === 3 && dmaDst[i] === want) dmaRun(i, true);
    }
  }

  /* ----------------------------------- DMA ----------------------------------- */
  const dmaCtl = new Int32Array(4), dmaSrc = new Int32Array(4), dmaDst = new Int32Array(4), dmaCnt = new Int32Array(4);
  function dmaControl(i, v) {
    const was = dmaCtl[i] & 0x8000;
    dmaCtl[i] = v;
    if (!(v & 0x8000)) return;
    if (!was) {
      const ib = 0x58 + 6 * i;
      dmaSrc[i] = (IO[ib] | (IO[ib + 1] << 16)) & (i === 0 ? 0x07FFFFFF : 0x0FFFFFFF);
      dmaDst[i] = (IO[ib + 2] | (IO[ib + 3] << 16)) & (i === 3 ? 0x0FFFFFFF : 0x07FFFFFF);
      dmaCnt[i] = (IO[ib + 4] & (i === 3 ? 0xFFFF : 0x3FFF)) || (i === 3 ? 0x10000 : 0x4000);
      if (((v >> 12) & 3) === 0) dmaRun(i, false);
    }
  }
  function dmaTrigger(timing) {
    for (let i = 0; i < 4; i++) if ((dmaCtl[i] & 0x8000) && ((dmaCtl[i] >> 12) & 3) === timing) dmaRun(i, false);
  }
  let dmaDepth = 0;
  function dmaRun(i, isFifo) {
    const ctl = dmaCtl[i];
    let src = dmaSrc[i], dst = dmaDst[i];
    const n = isFifo ? 4 : dmaCnt[i], word = isFifo || (ctl & 0x400), sz = word ? 4 : 2;
    const sinc = (ctl >> 7) & 3, dinc = isFifo ? 2 : (ctl >> 5) & 3;
    const ss = sinc === 1 ? -sz : sinc === 2 ? 0 : sz;
    const ds = dinc === 1 ? -sz : dinc === 2 ? 0 : sz;
    const ee = saveType === 'eeprom' && ((src >>> 24) === 13 || (dst >>> 24) === 13);
    const eeWrite = ee && (dst >>> 24) === 13;
    if (word) { src &= ~3; dst &= ~3; } else { src &= ~1; dst &= ~1; }
    for (let k = 0; k < n; k++) {
      if (word) wr32(dst, rd32(src)); else wr16(dst, rd16(src));
      src = (src + ss) | 0; dst = (dst + ds) | 0;
    }
    cy += 2 + n * (word ? 3 : 2);
    dmaSrc[i] = src; dmaDst[i] = dst;
    if (ee) eepromEnd(n, eeWrite);
    if (ctl & 0x4000) { IO[0x101] |= 0x100 << i; kick(); }
    if ((ctl & 0x200) && ((ctl >> 12) & 3) !== 0) {
      const ib = 0x58 + 6 * i;
      dmaCnt[i] = (IO[ib + 4] & (i === 3 ? 0xFFFF : 0x3FFF)) || (i === 3 ? 0x10000 : 0x4000);
      if (dinc === 3) dmaDst[i] = (IO[ib + 2] | (IO[ib + 3] << 16)) & (i === 3 ? 0x0FFFFFFF : 0x07FFFFFF);
    } else { dmaCtl[i] &= ~0x8000; IO[0x58 + 6 * i + 5] &= 0x7FFF; }
  }

  /* ------------------------------- interrupts / events ------------------------------- */
  const IRQ_RET = 0x138;
  function takeIrq() {
    const old = getCPSR();
    switchMode(0x12);
    SPSR[2] = old; I = 1; T = 0;
    R[14] = (pc + 4) | 0;
    const sp = (R[13] - 24) | 0; R[13] = sp;
    wr32(sp, R[0]); wr32(sp + 4, R[1]); wr32(sp + 8, R[2]); wr32(sp + 12, R[3]); wr32(sp + 16, R[12]); wr32(sp + 20, R[14]);
    R[0] = 0x04000000; R[14] = IRQ_RET;
    pc = rd32(0x03FFFFFC) & ~3;
    cy += 40;
  }
  function irqReturn() {
    cy += 20;
    const sp = R[13];
    R[0] = rd32(sp); R[1] = rd32(sp + 4); R[2] = rd32(sp + 8); R[3] = rd32(sp + 12); R[12] = rd32(sp + 16); R[14] = rd32(sp + 20);
    R[13] = (sp + 24) | 0;
    const ret = (R[14] - 4) | 0;
    const i = mi(mode); if (i > 0) setCPSR(SPSR[i]);
    return T ? ret & ~1 : ret & ~3;
  }

  function service() {
    syncTimers();
    if (sio.dueAt >= 0 && cy >= sio.dueAt) { sio.dueAt = -1; const s = sio.latched; sio.complete([s, sio.onTransfer(s) & 0xFFFF]); }   // master transfer finishes right after the start write, like a real cable
    for (;;) {
      if (cy < lineStart + (hbl ? LINE : HB)) break;
      if (!hbl) {
        hbl = true;
        if (vcount < 160) { hooks.onScanline(vcount); dmaTrigger(2); }
        if (IO[2] & 0x10) IO[0x101] |= 2;
      } else {
        hbl = false; lineStart += LINE;
        if (++vcount === 228) vcount = 0;
        if (vcount === (IO[2] >> 8) && (IO[2] & 0x20)) IO[0x101] |= 4;
        if (vcount === 160) {
          if (IO[2] & 8) IO[0x101] |= 1;
          dmaTrigger(1);
          rt.frames++; hooks.onVBlank();
        }
      }
    }
    const pend = IO[0x100] & IO[0x101] & 0x3FFF;
    if (halted && pend) halted = false;
    if (!I && (IO[0x104] & 1) && pend && !halted) takeIrq();
    let e = lineStart + (hbl ? LINE : HB);
    for (let i = 0; i < 4; i++) if (tmNext[i] < e) e = tmNext[i];
    if (sio.dueAt >= 0 && sio.dueAt < e) e = sio.dueAt;
    nextEvt = e;
  }

  function setKeys(m) {
    keys = m & 0x3FF;
    const kc = IO[0x99];
    if (kc & 0x4000) {
      const sel = kc & 0x3FF;
      if (((kc & 0x8000) ? (keys & sel) === sel : (keys & sel) !== 0)) { IO[0x101] |= 0x1000; kick(); }
    }
  }

  /* ----------------------------- high-level BIOS (SWI) ----------------------------- */
  function bios(n, next, at) {
    if (n === 0x25) { slog("SWI25 r0", R[0], 1); slog("SWI25 r1", R[1], 1); } else { const sk = "SWI " + n.toString(16); if (!slog.last["~" + sk]) { slog.last["~" + sk] = 1; slog(sk, R[0], 1); } }
    switch (n) {
      case 0: case 0x26: return softReset();
      case 1: ramReset(R[0]); return next;
      case 2: case 3: case 0x27: halted = true; kick(); return next;
      case 4: return intrWait(R[0], R[1], next, at);
      case 5: R[0] = 1; R[1] = 1; return intrWait(1, 1, next, at);
      case 6: div(R[0], R[1]); return next;
      case 7: div(R[1], R[0]); return next;
      case 8: R[0] = Math.floor(Math.sqrt(R[0] >>> 0)) | 0; return next;
      case 9: R[0] = arcTan(R[0]); return next;
      case 10: R[0] = arcTan2(R[0], R[1]); return next;
      case 11: cpuSet(R[0], R[1], R[2]); return next;
      case 12: cpuFastSet(R[0], R[1], R[2]); return next;
      case 13: R[0] = 0xBAAE187F; return next;
      case 14: bgAffineSet(R[0], R[1], R[2]); return next;
      case 15: objAffineSet(R[0], R[1], R[2], R[3]); return next;
      case 16: bitUnPack(R[0], R[1], R[2]); return next;
      case 17: lz77(R[0], R[1], false); return next;
      case 18: lz77(R[0], R[1], true); return next;
      case 19: huff(R[0], R[1]); return next;
      case 20: rle(R[0], R[1], false); return next;
      case 21: rle(R[0], R[1], true); return next;
      case 22: diffUnfilter(R[0], R[1], false, false); return next;
      case 23: diffUnfilter(R[0], R[1], true, false); return next;
      case 24: diffUnfilter(R[0], R[1], true, true); return next;
      case 0x1F: R[0] = midiKey2Freq(R[0], R[1], R[2]); return next;
      case 0x25: R[0] = 0; return next;
      default: return next;                    // sound driver calls, sound bias, jump list: not needed without the BIOS
    }
  }
  function swi(n, next, at) { cy += 20; return bios(n, next, at); }

  function softReset() {
    const flag = IW8[0x7FFA];
    for (let i = 0x7E00; i < 0x8000; i++) IW8[i] = 0;
    R.fill(0); mode = 0x1F; I = 0; F = 0; T = 0;
    bankR13[0] = 0x03007F00; bankR13[2] = 0x03007FA0; bankR13[3] = 0x03007FE0; R[13] = 0x03007F00;
    return flag ? 0x02000000 : 0x08000000;
  }
  function ramReset(f) {
    if (f & 1) EW8.fill(0);
    if (f & 2) IW8.fill(0, 0, 0x7E00);
    if (f & 4) PAL8.fill(0);
    if (f & 8) VR8.fill(0);
    if (f & 16) OAM8.fill(0);
    if (f & 0x80) { IO[0] = 0x80; }
    invalidateRam();
  }
  function intrWait(discard, mask, next, at) {
    if (!waiting) {
      if (discard) IW16[0x3FFC] &= ~mask;
      waitMask = mask;
    }
    const fl = IW16[0x3FFC];
    if (fl & waitMask) { IW16[0x3FFC] = fl & ~waitMask; waiting = false; return next; }
    IO[0x104] = 1; halted = true; waiting = true; kick();
    return at;
  }
  function div(num, den) {
    if (den === 0) { R[0] = num < 0 ? -1 : 1; R[1] = num; R[3] = 1; return; }
    const q = (num / den) | 0;
    R[0] = q; R[1] = (num % den) | 0; R[3] = Math.abs(q) | 0;
  }
  function arcTan(a) {
    const i = (-(a * a)) >> 14;
    let c = ((0xA9 * i) >> 14) + 0x390;
    c = ((i * c) >> 14) + 0x91C; c = ((i * c) >> 14) + 0xFB6; c = ((i * c) >> 14) + 0x16AA;
    c = ((i * c) >> 14) + 0x2081; c = ((i * c) >> 14) + 0x3651; c = ((i * c) >> 14) + 0xA2F9;
    return (a * c) >> 16;
  }
  function arcTan2(x, y) {
    if (!y) return x >= 0 ? 0 : 0x8000;
    if (!x) return y >= 0 ? 0x4000 : 0xC000;
    let r;
    const q1 = () => arcTan(((y << 14) / x) | 0), q2 = () => arcTan(((x << 14) / y) | 0);
    if (y >= 0) {
      if (x >= 0) { if (x >= y) { r = q1(); return r & 0xFFFF; } }
      else if (-x >= y) { r = q1() + 0x8000; return r & 0xFFFF; }
      r = 0x4000 - q2();
    } else {
      if (x <= 0) { if (-x > -y) { r = q1() + 0x8000; return r & 0xFFFF; } }
      else if (x >= -y) { r = q1() + 0x10000; return r & 0xFFFF; }
      r = 0xC000 - q2();
    }
    return r & 0xFFFF;
  }
  function cpuSet(src, dst, ctl) {
    const n = ctl & 0x1FFFFF, fill = (ctl >>> 24) & 1, w = (ctl >>> 26) & 1;
    if (w) {
      src &= ~3; dst &= ~3; const f = rd32(src);
      for (let i = 0; i < n; i++) { wr32(dst, fill ? f : rd32(src)); dst += 4; if (!fill) src += 4; }
    } else {
      src &= ~1; dst &= ~1; const f = rd16(src);
      for (let i = 0; i < n; i++) { wr16(dst, fill ? f : rd16(src)); dst += 2; if (!fill) src += 2; }
    }
    cy += n * 2;
  }
  function cpuFastSet(src, dst, ctl) {
    const n = ((ctl & 0x1FFFFF) + 7) & ~7, fill = (ctl >>> 24) & 1;
    src &= ~3; dst &= ~3; const f = rd32(src);
    for (let i = 0; i < n; i++) { wr32(dst, fill ? f : rd32(src)); dst += 4; if (!fill) src += 4; }
    cy += n;
  }
  function putBytes(dst, out, vram) {
    if (vram) for (let i = 0; i < out.length; i += 2) wr16(dst + i, out[i] | ((out[i + 1] | 0) << 8));
    else for (let i = 0; i < out.length; i++) wr8(dst + i, out[i]);
  }
  function lz77(src, dst, vram) {
    const size = rd32(src) >>> 8; src += 4;
    const out = new Uint8Array(size + 2);
    let o = 0;
    while (o < size) {
      const fl = rd8(src++);
      for (let i = 7; i >= 0 && o < size; i--) {
        if (fl & (1 << i)) {
          const b1 = rd8(src++), b2 = rd8(src++), len = (b1 >> 4) + 3, d = (((b1 & 15) << 8) | b2) + 1;
          for (let k = 0; k < len && o < size; k++) { out[o] = out[o - d]; o++; }
        } else out[o++] = rd8(src++);
      }
    }
    putBytes(dst, out.subarray(0, vram ? (size + 1) & ~1 : size), vram); cy += size * 4;
  }
  function rle(src, dst, vram) {
    const size = rd32(src) >>> 8; src += 4;
    const out = new Uint8Array(size + 2);
    let o = 0;
    while (o < size) {
      const f = rd8(src++);
      if (f & 0x80) { const len = (f & 0x7F) + 3, v = rd8(src++); for (let k = 0; k < len && o < size; k++) out[o++] = v; }
      else { const len = (f & 0x7F) + 1; for (let k = 0; k < len && o < size; k++) out[o++] = rd8(src++); }
    }
    putBytes(dst, out.subarray(0, vram ? (size + 1) & ~1 : size), vram); cy += size * 3;
  }
  function huff(src, dst) {
    const hdr = rd32(src), bits = hdr & 15, size = hdr >>> 8;
    const tb = src + 4, root = tb + 1;
    let p = tb + (rd8(tb) + 1) * 2;
    const out = new Uint8Array(size + 4);
    let o = 0, node = root, half = 0, acc = 0;
    while (o < size) {
      const word = rd32(p); p += 4;
      for (let b = 31; b >= 0 && o < size; b--) {
        const bit = (word >>> b) & 1, nv = rd8(node);
        const child = (node & ~1) + ((nv & 0x3F) + 1) * 2 + bit;
        if (nv & (bit ? 0x40 : 0x80)) {
          const d = rd8(child);
          if (bits === 8) out[o++] = d; else { acc |= (d & 15) << (half ? 4 : 0); if (half) { out[o++] = acc; acc = 0; } half ^= 1; }
          node = root;
        } else node = child;
      }
    }
    for (let i = 0; i < size; i += 4) wr32(dst + i, out[i] | (out[i + 1] << 8) | (out[i + 2] << 16) | (out[i + 3] << 24));
    cy += size * 4;
  }
  function diffUnfilter(src, dst, vram, wide) {
    const size = rd32(src) >>> 8; src += 4;
    if (wide) { let p = 0; for (let i = 0; i < size; i += 2) { p = (p + rd16(src + i)) & 0xFFFF; wr16(dst + i, p); } return; }
    const out = new Uint8Array(size + 1);
    let p = 0;
    for (let i = 0; i < size; i++) { p = (p + rd8(src + i)) & 255; out[i] = p; }
    putBytes(dst, out.subarray(0, size + (vram ? (size & 1) : 0)), vram);
  }
  function bitUnPack(src, dst, info) {
    const len = rd16(info), sw = rd8(info + 2), dw = rd8(info + 3), off = rd32(info + 4);
    const add = off & 0x7FFFFFFF, zero = off >>> 31;
    let acc = 0, ab = 0;
    for (let i = 0; i < len; i++) {
      const b = rd8(src + i);
      for (let k = 0; k < 8; k += sw) {
        let v = (b >> k) & ((1 << sw) - 1);
        if (v || zero) v += add;
        acc |= v << ab; ab += dw;
        if (ab >= 32) { wr32(dst, acc); dst += 4; acc = 0; ab = 0; }
      }
    }
  }
  function bgAffineSet(src, dst, n) {
    for (let i = 0; i < n; i++, src += 20, dst += 16) {
      const ox = rd32(src), oy = rd32(src + 4), cx = (rd16(src + 8) << 16) >> 16, cyy = (rd16(src + 10) << 16) >> 16;
      const sx = (rd16(src + 12) << 16) >> 16, sy = (rd16(src + 14) << 16) >> 16, th = (rd16(src + 16) >> 8) * Math.PI / 128;
      const c = Math.round(Math.cos(th) * 16384), s = Math.round(Math.sin(th) * 16384);
      const pa = (sx * c) >> 14, pb = (-(sx * s)) >> 14, pc_ = (sy * s) >> 14, pd = (sy * c) >> 14;
      wr16(dst, pa); wr16(dst + 2, pb); wr16(dst + 4, pc_); wr16(dst + 6, pd);
      wr32(dst + 8, (ox - (pa * cx + pb * cyy)) | 0); wr32(dst + 12, (oy - (pc_ * cx + pd * cyy)) | 0);
    }
  }
  function objAffineSet(src, dst, n, stride) {
    for (let i = 0; i < n; i++, src += 8, dst += stride * 4) {
      const sx = (rd16(src) << 16) >> 16, sy = (rd16(src + 2) << 16) >> 16, th = (rd16(src + 4) >> 8) * Math.PI / 128;
      const c = Math.round(Math.cos(th) * 16384), s = Math.round(Math.sin(th) * 16384);
      wr16(dst, (sx * c) >> 14); wr16(dst + stride, (-(sx * s)) >> 14); wr16(dst + stride * 2, (sy * s) >> 14); wr16(dst + stride * 3, (sy * c) >> 14);
    }
  }
  function midiKey2Freq(wave, key, fine) {
    const freq = rd32(wave + 4) >>> 0;
    return (freq / Math.pow(2, (180 - key - fine / 256) / 12)) >>> 0;
  }

  /* ------------------------------ block lookup / JIT ------------------------------ */
  const AB = new Map(), TB = new Map(), ramKeys = [];
  const romConst32 = a => { const t = a >>> 24; if (t < 8 || t > 13) return undefined; const o = a & 0x1FFFFFC; return o + 4 <= romLen ? romRd32(a) : undefined; };
  const romConst8 = a => { const t = a >>> 24; if (t < 8 || t > 13) return undefined; const o = a & 0x1FFFFFF; return o < romLen ? ROM8[o] : undefined; };
  const envRom = { read16: romRd16, read32: romRd32, rom32: romConst32, rom8: romConst8, cost: [3, 2], annot: false };
  const envEW = { read16: rd16, read32: rd32, rom32: romConst32, rom8: romConst8, cost: [6, 3], annot: false };
  const envIW = { read16: rd16, read32: rd32, rom32: romConst32, rom8: romConst8, cost: [1, 1], annot: false };

  function compile(a, thumb) {
    const top = a >>> 24, map = thumb ? TB : AB;
    if (a < 0x4000) {
      if (a === IRQ_RET) { const f = function () { return irqReturn(); }; map.set(a, f); return f; }
      throw new Error('Execution inside the BIOS at 0x' + a.toString(16) + ' (not emulated)');
    }
    let env, ram = 0;
    if (top >= 8 && top <= 13) env = envRom;
    else if (top === 2) { env = envEW; ram = 1; }
    else if (top === 3) { env = envIW; ram = 2; }
    else throw new Error('Execution from non-code memory at 0x' + (a >>> 0).toString(16));
    const g = GEN.genBlock(env, a, thumb);
    const fn = eval('(function(){' + g.src + '})');
    map.set(a, fn); rt.jitBlocks++;
    if (ram) {
      for (let x = a; x < g.end + 2; x += 2) { if (ram === 1) CMEW[(x & 0x3FFFE) >> 1] = 1; else CMIW[(x & 0x7FFE) >> 1] = 1; }
      ramKeys.push([map, a]);
    }
    return fn;
  }

  /* --------------------------------- run loop --------------------------------- */
  function runCycles(n) {
    const end = cy + n;
    while (cy < end) {
      if (halted) {
        if (cy < nextEvt) cy = nextEvt < end ? nextEvt : end;
        if (cy >= nextEvt) service();
        continue;
      }
      let fn = (T ? TB : AB).get(pc);
      if (fn === undefined) fn = compile(pc, T);
      pc = fn();
      if (cy >= nextEvt) service();
    }
  }

  function reset() {
    EW8.fill(0); IW8.fill(0); PAL8.fill(0); VR8.fill(0); OAM8.fill(0); IO.fill(0);
    invalidateRam();
    R.fill(0); SPSR.fill(0); bankR13.fill(0); bankR14.fill(0); fiqR.fill(0); usrR.fill(0);
    N = Z = C = V = 0; I = 0; F = 0; T = 0; mode = 0x1F;
    bankR13[0] = 0x03007F00; bankR13[2] = 0x03007FA0; bankR13[3] = 0x03007FE0; R[13] = 0x03007F00;
    pc = 0x08000000; cy = 0; halted = false; waiting = false; waitMask = 0; keys = 0;
    vcount = 0; hbl = false; lineStart = 0; nextEvt = 0;
    IO[0] = 0x80; IO[0x44] = 0x200;                                  // DISPCNT (forced blank), SOUNDBIAS
    IO[0x10] = IO[0x13] = IO[0x18] = IO[0x1B] = 0x100;               // BG2/BG3 PA and PD = 1.0
    for (let i = 0; i < 4; i++) { tmCnt[i] = 0; tmReload[i] = 0; tmCtl[i] = 0; tmEn[i] = false; tmCas[i] = false; tmPre[i] = 1; tmNext[i] = Infinity; dmaCtl[i] = 0; }
    fifoReset(0); fifoReset(1);
    flashState = 0; flashId = false; flashErase = false; flashProg = false; flashBankSel = false; flashBank = 0; eepBits = []; eepPos = 0;
    rt.frames = 0; sio.busy = false; sio.started = false; sio.dueAt = -1;
    hooks.onReset();
  }

  /*@@BLOCKS@@*/

  const api = {
    header: META, hooks, rt,
    io: IO, pal: PAL16, vram: VR8, vram16: VR16, oam: OAM16, ewram: EW8, iwram: IW8,
    regs: { R, get PC() { return pc; }, get CPSR() { return getCPSR(); } },
    runCycles, reset, setKeys, sio,
    cycles: () => cy,
    get mem() { return IW8; },
    save: SAVE, get saveDirty() { return saveDirty; }, set saveDirty(v) { saveDirty = !!v; },
    loadSave(bytes) { SAVE.fill(0xFF); SAVE.set(bytes.subarray(0, SAVE.length)); },
    state: () => ({ vcount, hbl, halted, T, mode, IME: IO[0x104], IE: IO[0x100], IF: IO[0x101], frames: rt.frames }),
  };
  return api;
}

/* =============================== 4. Transpiler driver =============================== */

const b64encode = u8 => {
  if (isNode) return Buffer.from(u8.buffer, u8.byteOffset, u8.length).toString('base64');
  let s = ''; for (let i = 0; i < u8.length; i += 0x8000) s += String.fromCharCode.apply(null, u8.subarray(i, i + 0x8000));
  return btoa(s);
};

/**
 * generate(rom, name, opts) -> { code, header, stats }
 *   opts.aot        compile statically reachable blocks ahead of time (default true); false = everything is JIT-compiled
 *   opts.aotLimit   maximum number of ahead-of-time blocks (default 60000)
 *   opts.annot      add address comments to the blocks (default false)
 */
function generate(rom, name, opts) {
  opts = opts || {};
  rom = rom instanceof Uint8Array ? rom : new Uint8Array(rom);
  const header = parseHeader(rom);
  const gen = makeGen();
  const len = rom.length;
  const rd16 = a => { const o = a & 0x1FFFFFE; return o + 2 <= len ? rom[o] | (rom[o + 1] << 8) : 0; };
  const rd32 = a => { const o = a & 0x1FFFFFC; return o + 4 <= len ? (rom[o] | (rom[o + 1] << 8) | (rom[o + 2] << 16) | (rom[o + 3] << 24)) : 0; };
  const inRom = a => { const t = a >>> 24; return t >= 8 && t <= 13 && (a & 0x1FFFFFF) < len; };
  const work = [], seen = new Set(), blocks = [];
  const limit = opts.aotLimit || 60000;
  const push = (a, thumb) => {
    a = a >>> 0;
    if (!inRom(a)) return;
    const k = a * 2 + thumb;
    if (seen.has(k) || seen.size >= limit) return;
    seen.add(k); work.push([a, thumb]);
  };
  const env = {
    read16: rd16, read32: rd32, cost: [3, 2], annot: opts.annot !== false && !!opts.annot,
    rom32: a => { const t = a >>> 24; if (t < 8 || t > 13) return undefined; const o = a & 0x1FFFFFC; return o + 4 <= len ? rd32(a) : undefined; },
    rom8: a => { const t = a >>> 24; if (t < 8 || t > 13) return undefined; const o = a & 0x1FFFFFF; return o < len ? rom[o] : undefined; },
    lit: v => { if ((v >>> 24) === 8 && (v & 1)) push(v - 1, 1); },     // literal that looks like a Thumb function pointer
  };
  if (opts.aot !== false) {
    push(0x08000000, 0);
    while (work.length) {
      const [a, thumb] = work.pop();
      let g;
      try { g = gen.genBlock(env, a, thumb); } catch (e) { continue; }
      blocks.push([a, thumb, g.src]);
      for (const [t, th] of g.succ) push(t, th);
    }
    blocks.sort((x, y) => x[0] - y[0] || x[1] - y[1]);
  }
  const blockCode = blocks.map(([a, th, src]) => `${th ? 'TB' : 'AB'}.set(${a}, function () {\n${src}});`).join('\n') +
    `\nrt.aotBlocks = ${blocks.length};\n`;
  const runtime = GBARuntime.toString().replace('/*@@BLOCKS@@*/', () => blockCode);
  const meta = JSON.stringify(header);
  const code =
    `// ${name || 'game.js'} - generated by gba2js.js from "${header.title}" (${header.gameCode}), ${blocks.length} blocks compiled ahead of time\n` +
    `(function () {\n'use strict';\n` +
    `const ROM_B64 = '${b64encode(rom)}';\n` +
    `const rom = typeof Buffer !== 'undefined' ? new Uint8Array(Buffer.from(ROM_B64, 'base64')) : Uint8Array.from(atob(ROM_B64), c => c.charCodeAt(0));\n` +
    `const GEN = (${makeGen.toString()})();\n` +
    `const api = (${runtime})(rom, GEN, ${meta});\n` +
    `if (typeof module !== 'undefined' && module.exports) module.exports = api;\n` +
    `else if (typeof window !== 'undefined') window.GBRecomp = api;\n` +
    `else if (typeof globalThis !== 'undefined') globalThis.GBRecomp = api;\n` +
    `})();\n`;
  return { code, header, stats: { aotBlocks: blocks.length, romBytes: len, codeBytes: code.length } };
}

if (typeof module !== 'undefined' && module.exports) module.exports = { generate, parseHeader, makeGen, GBARuntime };
else if (typeof globalThis !== 'undefined') globalThis.GBA2JS = { generate, parseHeader, makeGen, GBARuntime };

/* ===================================== CLI ===================================== */

if (isNode && require.main === module) {
  const args = process.argv.slice(2);
  const o = { aot: true, aotLimit: 60000, annot: true, info: false };
  let input = null, output = null;
  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    if (a === '-o') output = args[++i];
    else if (a === '--info') o.info = true;
    else if (a === '--no-aot') o.aot = false;
    else if (a === '--no-annot') o.annot = false;
    else if (a === '--aot-limit') o.aotLimit = parseInt(args[++i], 10);
    else if (a === '-h' || a === '--help') { input = null; break; }
    else input = a;
  }
  if (!input) {
    console.error('usage: node gba2js.js game.gba [-o game.js] [--info] [--no-aot] [--aot-limit N] [--no-annot]');
    process.exit(input === null && args.length ? 0 : 1);
  }
  const rom = new Uint8Array(fs.readFileSync(input));
  if (o.info) {
    const h = parseHeader(rom);
    console.log(`title: ${h.title}\ncode: ${h.gameCode}  maker: ${h.maker}  version: ${h.version}\nROM: ${h.romSizeKB} KB   save: ${h.cartTypeName}\nheader: fixed byte ${h.fixedOk ? 'ok' : 'BAD'}, checksum ${h.checksumOk ? 'ok' : 'BAD'}`);
    process.exit(0);
  }
  const out = output || path.basename(input).replace(/\.[^.]*$/, '') + '.js';
  const t0 = Date.now();
  const r = generate(rom, path.basename(out), o);
  fs.writeFileSync(out, r.code);
  console.log(`${input} -> ${out}: ${r.stats.aotBlocks} blocks, ${(r.stats.codeBytes / 1024).toFixed(0)} KB, ${Date.now() - t0} ms`);
  console.log('run it with:  node -e "const g=require(\'./' + out + '\'); g.reset(); g.runCycles(280896*60)"   (or load it / the .gba in index.html)');
}
