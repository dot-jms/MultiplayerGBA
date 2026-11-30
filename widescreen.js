/**
 * widescreen.js - widescreen mods for the gba2js Game Boy Advance player.
 *
 * A "profile" describes how one game is widened. The player asks GBAWide.find(rom) for a profile; if one matches it runs
 * profile.patch(rom) (optional ROM patch so the game keeps spawning/culling objects consistently in the wider view) before
 * recompiling, and hands the profile to GBAPPU.create(..., { profile }) / ppu.setProfile(profile).
 *
 * Profile fields
 *   id, name      identification
 *   width         canvas width in pixels (height stays 160); the stock picture is 240
 *   left          pixels the playfield extends to the left of the stock 240px picture (right = width - 240 - left)
 *   layers        { bg: [b0,b1,b2,b3], obj: b }  which layers are drawn across the whole wide frame; the others (HUD,
 *                 text boxes ...) stay 240px wide and are centred. Layers use the game's own scroll values, so
 *                 background tile maps have to contain valid tiles beyond the stock edges (most scrolling games do).
 *   status(rom)   'orig' | 'wide' | null  - is this ROM the stock one, one that already carries the patch, or neither
 *   patch(rom)    returns a patched copy of a stock ROM (optional)
 *   active(api)   true while the screen is a scrolling playfield; otherwise the stock picture is centred. api gives access to
 *                 api.io (registers), api.iwram/api.ewram (RAM, byte arrays), api.vram, api.pal, api.oam
 *
 * Adding a game: copy GAME_TEMPLATE, fill in how to recognise the ROM (game code at 0xAC, a byte signature ...), which layers
 * are the world and which are the HUD, and an active() test (typically a RAM flag for "in a level"). Games that cull sprites
 * or stream tile columns just outside the stock view need a patch() that moves those thresholds outwards - find them with a
 * debugger/trace of the generated code (gba2js.js --annot output has the original addresses in comments).
 */
(function (global) {
  'use strict';

  const gameCode = rom => String.fromCharCode(rom[0xAC], rom[0xAD], rom[0xAE], rom[0xAF]);

  // Template for a real profile (not registered).
  const GAME_TEMPLATE = {
    id: 'example-game', name: 'Example Game',
    width: 304, left: 32,                                   // 32 px extra on the left, 32 on the right
    layers: { bg: [false, true, true, false], obj: true },  // BG0 = HUD (centred); BG1/BG2 scroll + sprites are wide
    status(rom) { return gameCode(rom) === 'XXXX' ? 'orig' : null; },
    patch(rom) { return new Uint8Array(rom); },             // e.g. out.set([...], 0xADDR) at the culling thresholds
    active(api) { return (api.iwram[0x1234] === 1); },      // e.g. "level is running" flag in IWRAM
  };

  // User-selectable experiment for any game (no ROM patch): every layer and sprite is drawn wide.
  function forced(width) {
    const w = width || 304;
    return {
      id: 'forced-' + w, name: 'Forced widescreen (' + w + 'px, experimental)', width: w, left: (w - 240) >> 1,
      layers: { bg: [true, true, true, true], obj: true },
      status() { return 'wide'; }, patch(rom) { return rom; }, active() { return true; },
    };
  }

  const profiles = [];
  const GBAWide = {
    profiles, forced, GAME_TEMPLATE,
    register(p) { profiles.push(p); },
    find(rom) { for (const p of profiles) { try { if (p.status(rom)) return p; } catch (e) {} } return null; },
    patch(rom, p) { return p.patch ? p.patch(rom) : rom; },
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = GBAWide; else global.GBAWide = GBAWide;
})(typeof window !== 'undefined' ? window : globalThis);
