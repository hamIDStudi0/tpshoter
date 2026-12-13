// node server.js  -> http://localhost:3000 (HP: pakai IP LAN yang dicetak).
// Game infinite ala wormate.io: mati -> PLAY AGAIN (spawn acak) / HOME, skor & leaderboard reset saat mati.
const http = require('http'), fs = require('fs'), os = require('os'), { WebSocketServer } = require('ws');
const srv = http.createServer((q, r) => { r.setHeader('Content-Type', 'text/html'); r.end(fs.readFileSync(__dirname + '/index.html')) });
const wss = new WebSocketServer({ server: srv, perMessageDeflate: false, maxPayload: 1024 });
// (30 tick = 1 detik)
const M = 300, NW = 22, R = 3, CD = 25, SCD = 75, TCD = 60, TPCD = 90, SWL = 16, LR = 7, SP = 1.5, BS = 3;
const AB = 150, ACD = 360, TRV = 60, PROT = 30;          // assassin: ability 5 detik, cooldown 12 detik; trap terlihat semua orang 2 detik pertama
const SHT = .04, SHCD = 24;                              // shield: putar berat (rad/tick), jeda memunculkan shield lagi setelah dilepas
const LZMAX = 150, LZT = .2;                             // lazor: maks hold 5 detik, kecepatan putar awal (makin lama hold makin berat)
const RMAX = 120, BMAXN = 3, IVT = 60, AUR = 8, DSP = 6, DMAX = 170, WDCD = 60; // IVT: kebal 2 detik setelah kena (3 nyawa); AUR: radius aura hero wall; DSP/DMAX: kecepatan & jarak dash wall; WDCD: cooldown dash                             // repeater: durasi ramp machine gun; bouncer: maks peluru aktif
const OB = 4, DHR = 11;                                                  // OB: batas dinding terluar; DHR: radius aura senjata saat wall dash (lebih besar dari badan)
                                                            // hero wall: lebih dekat dari ini ke dinding terluar arena = mati instan
const SNS = BS * 3, BMAXV = BS * 12;                                      // sniper: peluru 3x kecepatan peluru normal
const NR = 41, SPAN = .6, STEP = SPAN * 2 / (NR - 1), WS = 3.2, WCD = 40, ZM = 180; // audio: gelombang suara (cepat), cooldown 1.3 detik; ZM: hold sniper sampai zoom penuh 5x = 6 detik
const WN = { bouncer: 'Bouncer shot', mage: 'Mage homing shot', sniper: 'Sniper shot', repeater: 'Repeater shot' };
const MB = { bouncer: 1e9, mage: 0, sniper: 0, shield: 3, repeater: 3, assassin: 0, trapper: 3, lazor: 0, teleporter: 0, audio: 0, wall: 0 };
let walls = [], B = [], T = [], WV = [], ex = [], BM = [], nid = 1, bid = 0; const P = new Map();
const act = () => [...P.values()].filter(p => p.on && !p.dead);
const rnd = (a, b) => a + Math.random() * (b - a), r1 = v => Math.round(v * 10) / 10;
const nrm = a => Math.atan2(Math.sin(a), Math.cos(a)), cl = (v, m) => Math.max(-m, Math.min(m, v));
const hit = (x, y, r) => walls.some(w => w[0] - r < x && x < w[0] + w[2] + r && w[1] - r < y && y < w[1] + w[3] + r);
const blk = (x, y) => x < 0 || y < 0 || x > M || y > M || hit(x, y, 0);
const send = (o, w) => { const s = JSON.stringify(o); (w ? [w] : [...P.values()].map(p => p.ws)).forEach(c => c.readyState == 1 && c.send(s)) };
const lineBlk = (a, b) => { for (let k = 1; k < 8; k++) if (hit(a.x + (b.x - a.x) * k / 8, a.y + (b.y - a.y) * k / 8, 0)) return true; return false };
const shz = (q, x, y) => { const dx = x - q.x, dy = y - q.y, d = Math.hypot(dx, dy) || 1; return d > 5 && d < 11 && (dx * q.ax + dy * q.ay) / d > .5 };
// pedang terhalang shield: kembalikan [panjang sampai shield, pemilik shield] (null kalau bebas)
const swblk = (p, an) => { const sh = act().filter(q => q != p && q.sh); if (!sh.length) return [SWL, null]; const c = Math.cos(an), s = Math.sin(an); for (let l = 2; l <= SWL; l++) { const q = sh.find(q => shz(q, p.x + c * l, p.y + s * l)); if (q) return [l, q] } return [SWL, null] };
const swlen = (p, an) => swblk(p, an)[0];
// tabrakan antar pemain + shield sebagai penghalang padat (boleh bergerak menjauh kalau sudah terlanjur menempel)
const pblk = (p, x, y) => act().some(q => { if (q == p) return false; const d = Math.hypot(q.x - x, q.y - y); if (d < 2 * R && d < Math.hypot(q.x - p.x, q.y - p.y)) return true; return q.sh && shz(q, x, y) && !shz(q, p.x, p.y) });
const mkWave = (x, y, an, o, w, rf) => ({ x, y, an, o, w, rf: rf || 0, r: 0, age: 0, sk: 0, al: Array(NR).fill(1) });
// apakah titik (x,y) kena sisi depan gelombang (hanya sinar yang masih hidup)
function waveHit(w, x, y, pad, nb) {
  const dx = x - w.x, dy = y - w.y, d = Math.hypot(dx, dy); if (Math.abs(d - w.r) > pad + 2) return false;
  let o = Math.atan2(dy, dx) - w.an; o = Math.atan2(Math.sin(o), Math.cos(o)); if (Math.abs(o) > SPAN + .03) return false;
  const k = Math.max(0, Math.min(NR - 1, Math.round((o + SPAN) / STEP))); for (let d = -(nb || 0); d <= (nb || 0); d++) if (w.al[k + d]) return true; return false;
}
// ===== homing pintar (mage) =====
// lihat langsung -> kejar (dengan prediksi gerak target); terhalang tembok / shield / trap -> cari jalan memutar lewat grid BFS
// (shield musuh dianggap zona terlarang, jadi peluru menyerang dari sisi/belakang); lihat ke depan supaya tidak menabrak tembok
const CS = 5, GN = M / CS; let GR = [];
function buildGrid() { GR = []; for (let gy = 0; gy < GN; gy++) for (let gx = 0; gx < GN; gx++) GR[gy * GN + gx] = hit(gx * CS + CS / 2, gy * CS + CS / 2, CS / 2 + 1.5) ? 1 : 0 }
const SHZ = (q, x, y) => { const dx = x - q.x, dy = y - q.y, d = Math.hypot(dx, dy) || 1; return d > 3 && d < 13 && (dx * q.ax + dy * q.ay) / d > .35 };
function homeStep(b) {
  const en = act().filter(q => q.id != b.o && !q.dead); if (!en.length) return;
  const shs = en.filter(q => q.sh), sp = Math.hypot(b.vx, b.vy) || 1;
  const bad = (x, y) => shs.some(q => SHZ(q, x, y)) || T.some(t => Math.hypot(t.x - x, t.y - y) < 6);
  const clr = (x1, y1, x2, y2, av) => { const d = Math.hypot(x2 - x1, y2 - y1), n = Math.ceil(d / 2); for (let k = 1; k <= n; k++) { const t = k / n, x = x1 + (x2 - x1) * t, y = y1 + (y2 - y1) * t; if (hit(x, y, 2.5) || (av && bad(x, y))) return false } return true };
  const cid = (x, y) => Math.max(0, Math.min(GN - 1, y / CS | 0)) * GN + Math.max(0, Math.min(GN - 1, x / CS | 0));
  const go = av => {
    const dyn = new Set();
    if (av) {
      for (const q of shs) for (let gy = Math.max(0, (q.y - 14) / CS | 0); gy <= Math.min(GN - 1, (q.y + 14) / CS | 0); gy++) for (let gx = Math.max(0, (q.x - 14) / CS | 0); gx <= Math.min(GN - 1, (q.x + 14) / CS | 0); gx++) if (SHZ(q, gx * CS + CS / 2, gy * CS + CS / 2)) dyn.add(gy * GN + gx);
      for (const t of T) for (let gy = Math.max(0, (t.y - 8) / CS | 0); gy <= Math.min(GN - 1, (t.y + 8) / CS | 0); gy++) for (let gx = Math.max(0, (t.x - 8) / CS | 0); gx <= Math.min(GN - 1, (t.x + 8) / CS | 0); gx++) if (Math.hypot(gx * CS + CS / 2 - t.x, gy * CS + CS / 2 - t.y) < 7) dyn.add(gy * GN + gx);
    }
    const isb = c => GR[c] || dyn.has(c);
    const goal = new Set(en.map(q => cid(q.x, q.y))), s0 = cid(b.x, b.y), par = new Map([[s0, -1]]), qu = [s0]; let found = -1;
    for (let h = 0; h < qu.length; h++) {
      const c = qu[h]; if (goal.has(c)) { found = c; break }
      const cx = c % GN, cy = c / GN | 0;
      for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) {
        if (!dx && !dy) continue; const nx = cx + dx, ny = cy + dy; if (nx < 0 || ny < 0 || nx >= GN || ny >= GN) continue;
        const n = ny * GN + nx; if (par.has(n) || (isb(n) && !goal.has(n))) continue;
        if (dx && dy && (isb(cy * GN + nx) || isb(ny * GN + cx))) continue; // jangan potong sudut tembok
        par.set(n, c); qu.push(n);
      }
    }
    if (found < 0) return null;
    const path = []; for (let c = found; c != -1; c = par.get(c)) path.push(c); path.reverse();
    const cc = c => [(c % GN) * CS + CS / 2, (c / GN | 0) * CS + CS / 2];
    for (let k = path.length - 1; k >= 1; k--) { const p2 = cc(path[k]); if (clr(b.x, b.y, p2[0], p2[1], av)) return p2 }
    return cc(path[Math.min(1, path.length - 1)]);
  };
  let tx, ty, turn = .09, best = null, bd = 1e9;
  for (const q of en) { if (!clr(b.x, b.y, q.x, q.y, true)) continue; const d = Math.hypot(q.x - b.x, q.y - b.y); if (d < bd) { bd = d; best = q } }
  if (best) {
    const t = Math.min(20, bd / sp) * .8; let lx = Math.max(3, Math.min(M - 3, best.x + (best.mvx || 0) * t)), ly = Math.max(3, Math.min(M - 3, best.y + (best.mvy || 0) * t));
    if (!clr(b.x, b.y, lx, ly, true)) { lx = best.x; ly = best.y } tx = lx; ty = ly;
  } else { const wp = go(true) || go(false); if (!wp) return; tx = wp[0]; ty = wp[1]; turn = .16 }
  const ca = Math.atan2(b.vy, b.vx); let na = ca + cl(nrm(Math.atan2(ty - b.y, tx - b.x) - ca), turn);
  const ahead = a => hit(b.x + Math.cos(a) * 4, b.y + Math.sin(a) * 4, 1.2) || hit(b.x + Math.cos(a) * 8, b.y + Math.sin(a) * 8, 1.2);
  if (ahead(na)) for (const o of [.2, -.2, .4, -.4, .7, -.7]) { const a2 = na + o; if (!ahead(a2)) { na = ca + cl(nrm(a2 - ca), turn * 2); break } }
  b.vx = Math.cos(na) * sp; b.vy = Math.sin(na) * sp;
}
function genMap() { walls = []; for (let n = 0; n < NW; n++) { const w = Math.round(rnd(10, 36)), h = Math.round(rnd(10, 36)); walls.push([Math.round(rnd(0, M - w)), Math.round(rnd(0, M - h)), w, h]) } }
const inBand = (x, y) => x > 1 && y > 1 && x < M - 1 && y < M - 1 && hit(x, y, -1.5) && !hit(x, y, -9); // pita ~9 unit dari permukaan wall (aura bisa ditembak)
// hero wall: di dalam wall bergeser di pita permukaan; saat dash terbang lurus, melukai yang disentuh, mendarat di wall berikutnya
function bandStep(p, mx, my, sp) { // geser di pita tembok; kalau terhalang, meluncur ke samping supaya tidak 'macet' di sudut
  const x = p.x + mx * sp, y = p.y + my * sp; let mv = 0;
  if (inBand(x, p.y)) { p.x = x; mv = 1 } if (inBand(p.x, y)) { p.y = y; mv = 1 }
  if (!mv && (mx || my)) { const a0 = Math.atan2(my, mx), L = Math.hypot(mx, my) * sp; for (const o of [.5, -.5, 1, -1, 1.4, -1.4]) { const nx = p.x + Math.cos(a0 + o) * L * .85, ny = p.y + Math.sin(a0 + o) * L * .85; if (inBand(nx, ny)) { p.x = nx; p.y = ny; break } } }
}
const outerDeath = p => { p.lv = 1; p.iv = 0; kill(p, p, 'Outer wall') }; // menyentuh dinding terluar: nyawa habis seketika
function wallMove(p, i) {
  if (p.wst == 1) {
    let mx = i.mx, my = i.my, sp = SP;
    if (p.rc > 0) { p.rc--; mx += p.rcx * 1.7; my += p.rcy * 1.7; sp = SP * 1.4 } // aura terusik: hanyut cepat menjauh dari penyerang
    bandStep(p, mx, my, sp);
    if (p.x < OB || p.y < OB || p.x > M - OB || p.y > M - OB) outerDeath(p);
    return
  }
  if (p.wst != 2) return;
  for (let s = 0; s < 2 && p.wst == 2; s++) {
    p.x += p.dvx * DSP / 2; p.y += p.dvy * DSP / 2; p.fd += DSP / 2;
    for (const q of act()) {
      if (q == p || q.dead) continue;
      if (q.sh && p.frf < 3 && shz(q, p.x, p.y) && p.dvx * q.ax + p.dvy * q.ay < 0) { const t = p.dvx * q.ax + p.dvy * q.ay; p.dvx -= 2 * t * q.ax; p.dvy -= 2 * t * q.ay; p.frf++; continue } // dipantulkan shield
      if (Math.hypot(q.x - p.x, q.y - p.y) < DHR + (q.wst == 1 ? AUR : R)) kill(p, q, 'Wall dash'); // aura senjata lebih besar dari badan
    }
    for (const t of T) if (Math.hypot(t.x - p.x, t.y - p.y) < DHR) t.go = 1;
    if (!hit(p.x, p.y, 0)) p.fo = 1;
    if (p.fo && hit(p.x, p.y, -1)) { p.wst = 1; p.cd = WDCD; return } // masuk wall lain -> jadi aura lagi
    if (p.x < 2 || p.y < 2 || p.x > M - 2 || p.y > M - 2) { outerDeath(p); return } // menabrak dinding terluar arena -> mati instan
    if (p.fd > DMAX) { p.x = p.ox0; p.y = p.oy0; p.wst = 1; p.cd = WDCD; return } // tidak ada wall di arah itu -> kembali
  }
}
function placeWall(p) {
  p.cd = p.ch = p.sw = p.ab = p.inv = p.sh = p.lh = p.lz = p.rh = 0; p.tbb = null; p.prot = 0; p.in.f = 0; p.wst = 1;
  for (let n = 0; n < 500; n++) { const w = walls[Math.random() * walls.length | 0], x = rnd(w[0] + 2, w[0] + w[2] - 2), y = rnd(w[1] + 2, w[1] + w[3] - 2); if (hit(x, y, -1.5) && !hit(x, y, -9) && x > 10 && y > 10 && x < M - 10 && y < M - 10) { p.x = x; p.y = y; return } }
  const w = walls.find(w => w[0] > 12 && w[1] > 12 && w[0] + w[2] < M - 12 && w[1] + w[3] < M - 12) || walls[0]; p.x = w[0] + 3; p.y = w[1] + 3;
}
function place(p) {
  p.lv = 3; p.iv = 0; p.wst = 0; p.rc = 0;
  if (p.hero == 'wall') { placeWall(p); return }
  const others = act().filter(q => q != p);
  for (let n = 0; ; n++) {
    const x = rnd(10, M - 10), y = rnd(10, M - 10);
    if (!hit(x, y, R + 3) && (n > 40 || others.every(q => Math.hypot(q.x - x, q.y - y) > 80))) { p.x = x; p.y = y; p.cd = p.ch = p.sw = p.ab = p.inv = p.sh = p.lh = p.lz = p.rh = 0; p.tbb = null; p.prot = 0; p.in.f = 0; return }
  }
}
// peluru bouncer (memantul selamanya) ikut hilang kalau pemiliknya mati / pergi
const dropB = id => { for (const b of B) if (b.src == id && b.mb > 100) b.dead = 1 };
function kill(o, q, w) {
  if (!q.on || q.dead || q.iv > 0 || (q.prot > 0 && w == 'Trap bomb')) return;
  if (q.lv > 1) {
    q.lv--; q.iv = IVT; ex.push([q.x, q.y]);
    const ang = o && o != q ? Math.round(Math.atan2(o.y - q.y, o.x - q.x) * 100) / 100 : null;
    if (q.hero == 'wall' && q.wst == 1 && o && o != q) { const dx = q.x - o.x, dy = q.y - o.y, d = Math.hypot(dx, dy) || 1; q.rcx = dx / d; q.rcy = dy / d; q.rc = 26 } // aura terusik -> terdorong menjauh dari penyerang
    send({ t: 'h', lv: q.lv, k: o ? (o == q ? 'yourself' : o.nm) : 'unknown', w: w || '?', a: ang }, q.ws); return
  } // 3 nyawa: kena damage -> kebal sebentar (berkedip)
  q.dead = 1; q.sc = 0; q.tbb = null; ex.push([q.x, q.y]); dropB(q.id);
  if (o && o != q && o.on && !o.dead) o.sc++;
  send({ t: 'd', k: o ? (o == q ? 'yourself' : o.nm) : 'unknown', w: w || '?' }, q.ws);
}
const spd = b => { if (Math.hypot(b.vx, b.vy) < BMAXV) { b.vx *= 1.2; b.vy *= 1.2 } };
const segD = (px, py, x1, y1, x2, y2) => { const dx = x2 - x1, dy = y2 - y1, t = Math.max(0, Math.min(1, ((px - x1) * dx + (py - y1) * dy) / (dx * dx + dy * dy || 1))); return Math.hypot(px - x1 - t * dx, py - y1 - t * dy) };
// pindahkan badan ke (x,y); mundur sedikit dari tembok supaya tidak nyangkut
function land(p, x, y, dx, dy) {
  const m = Math.hypot(dx, dy) || 1; dx /= m; dy /= m;
  for (let k = 0; k < 80; k++) { const tx = x - dx * k * .5, ty = y - dy * k * .5; if (tx > R && ty > R && tx < M - R && ty < M - R && !hit(tx, ty, R + .5) && !act().some(q => q != p && Math.hypot(q.x - tx, q.y - ty) < 2 * R)) { p.x = tx; p.y = ty; return } }
}
function endTp(b, ow) { ow.tbb = null; ow.cd = TPCD; ow.prot = PROT; land(ow, b.x, b.y, b.vx, b.vy) }
function beam(p, life) {
  life = life || 6; const A = act();
  let x = p.x, y = p.y, dx = p.ax, dy = p.ay, o = p.id, rf = 0, sx = x, sy = y;
  for (let k = 0; k < 420; k++) {
    x += dx; y += dy; if (blk(x, y)) break;
    let stop = 0;
    for (const q of A) {
      if (q.dead) continue;
      const ex_ = x - q.x, ey = y - q.y, d = Math.hypot(ex_, ey) || 1;
      if (q.sh && rf < 4 && d > 5 && d < 11 && (ex_ * q.ax + ey * q.ay) / d > .5 && dx * q.ax + dy * q.ay < 0) { const t = dx * q.ax + dy * q.ay; dx -= 2 * t * q.ax; dy -= 2 * t * q.ay; o = q.id; rf++; BM.push([sx, sy, x, y, life]); sx = x; sy = y; break }
      if (q.id != o && d < (q.wst == 1 ? AUR : LR)) { kill(P.get(o), q, rf ? 'Laser (reflected)' : 'Laser'); stop = 1; break }
    }
    if (stop) break;
    for (const t of T) if (Math.hypot(x - t.x, y - t.y) < 2.5) t.go = 1;
  }
  BM.push([sx, sy, x, y, life]);
}
genMap(); buildGrid();
wss.on('connection', ws => {
  if (P.size >= 60) { ws.close(1013); return } // batas pemain bersamaan (server kecil)
  const id = nid++, p = { id, on: 0, dead: 0, nm: 'P' + id, x: 0, y: 0, an: 0, ax: 1, ay: 0, hero: 'bouncer', sc: 0, cd: 0, ch: 0, sw: 0, ab: 0, pan: 0, sh: 0, inv: 0, tbb: null, prot: 0, swl: SWL, lv: 3, iv: 0, wst: 0, rc: 0, rcx: 0, rcy: 0, dvx: 0, dvy: 0, fd: 0, fo: 0, frf: 0, ox0: 0, oy0: 0, lh: 0, lz: 0, rh: 0, mvx: 0, mvy: 0, in: { mx: 0, my: 0, ax: 1, ay: 0, f: 0, s: 0 }, ws };
  P.set(id, p); try { ws._socket.setNoDelay(true) } catch (e) { } ws.send(JSON.stringify({ t: 'hi', id })); send({ t: 'm', w: walls }, ws);
  ws.on('message', d => { try {
    const m = JSON.parse(d);
    if (m.t == 'j' && m.h in MB) {
      if (!p.on || p.dead) { p.hero = m.h; p.nm = String(m.n || '').replace(/[^\w ]/g, '').slice(0, 12) || 'P' + id; p.on = 1; p.dead = 0; p.sc = 0; place(p) }
      send({ t: 'm', w: walls }, ws)
    }
    if (m.t == 'home') { p.on = 0; p.dead = 0; p.sc = 0; p.tbb = null; dropB(id) }
    if (m.t == 'i') { const i = p.in; i.mx = +m.mx || 0; i.my = +m.my || 0; i.ax = +m.ax || 0; i.ay = +m.ay || 0; i.s = m.s ? 1 : 0; if (m.f) i.f = 1 }
  } catch (e) { } });
  ws.on('close', () => { dropB(id); P.delete(id) });
});
// satu langkah peluru; n = jumlah sub-langkah per tick (peluru cepat dicek 3x per tick agar tidak menembus pemain/shield/trap)
function stepB(b, n) {
  if (b.dead) return 0;
  let ow = null;
  if (b.tp) {
    ow = P.get(b.own); if (!ow || !ow.on || ow.dead) { if (ow) ow.tbb = null; return 0 }
    if (b.lock > 0) b.lock--; // setelah dipantulkan shield, kendali dikunci sebentar
    else { const ca = Math.atan2(b.vy, b.vx), tg = Math.atan2(ow.in.ay, ow.in.ax), na = ca + cl(nrm(tg - ca), .15), s = Math.hypot(b.vx, b.vy); b.vx = Math.cos(na) * s; b.vy = Math.sin(na) * s }
    if (blk(b.x + b.vx, b.y + b.vy)) { endTp(b, ow); return 0 } // nabrak tembok -> teleport ke sini
  }
  if (b.h) homeStep(b);
  const vx = b.vx / n, vy = b.vy / n;
  if (b.tp) { b.x += vx; b.y += vy }
  else if (b.pr) { b.x += vx; b.y += vy; if (b.x < 0 || b.y < 0 || b.x > M || b.y > M) b.n = 99 }
  else { if (blk(b.x + vx, b.y)) { b.vx = -b.vx; b.n++; spd(b) } else b.x += vx; if (blk(b.x, b.y + vy)) { b.vy = -b.vy; b.n++; spd(b) } else b.y += vy }
  b.age++;
  for (const q of act()) if (q.sh) { const dx = b.x - q.x, dy = b.y - q.y, d = Math.hypot(dx, dy) || 1;
    if (d > 5 && d < 11 && (dx * q.ax + dy * q.ay) / d > .5 && b.vx * q.ax + b.vy * q.ay < 0) { const t = b.vx * q.ax + b.vy * q.ay; b.vx -= 2 * t * q.ax; b.vy -= 2 * t * q.ay; b.o = q.id; b.age = 0; if (b.tp) b.lock = 15; if (!/reflected/.test(b.w)) b.w += ' (reflected)' } }
  let dn = 0;
  for (const q of act()) {
    if (q.dead) continue;
    if (Math.hypot(b.x - q.x, b.y - q.y) < (q.wst == 1 ? AUR : R) + b.r && !(b.o == q.id && b.age < 8)) { kill(P.get(b.o), q, b.w); if (b.tp) { dn = 1; break } }
  }
  if (dn) { endTp(b, ow); return 0 } // bunuh orang -> teleport ke sana
  let tgt = 0;
  for (const t of T) if (Math.hypot(b.x - t.x, b.y - t.y) < 3 + b.r) { t.go = 1; if (b.tp) tgt = 1 }
  if (tgt) { endTp(b, ow); return 0 } // trap meledak dulu, teleporter pindah ke sana & kebal ledakan sesaat
  return 1;
}
setInterval(() => {
  ex = []; BM = BM.filter(b => --b[4] > 0);
  for (const p of act()) {
    if (p.dead) continue;
    const i = p.in, m = Math.hypot(i.mx, i.my); if (m > 1) { i.mx /= m; i.my /= m }
    if (p.tbb) { i.mx = 0; i.my = 0; i.f = 0 } // lagi jadi peluru: badan diam, tidak bisa menembak
    if (p.hero == 'assassin') { if (p.ab > 0 && --p.ab == 0) p.cd = ACD; p.inv = p.ab > 0 ? 1 : 0 } else p.inv = p.tbb ? 1 : 0; const sp = SP * (p.inv ? 4.5 : 1);
    const ox = p.x, oy = p.y;
    if (p.hero == 'wall') wallMove(p, i); else { const x = Math.min(M - R, Math.max(R, p.x + i.mx * sp)), y = Math.min(M - R, Math.max(R, p.y + i.my * sp));
    if (!hit(x, p.y, R) && !pblk(p, x, p.y)) p.x = x; if (!hit(p.x, y, R) && !pblk(p, p.x, y)) p.y = y; }
    p.mvx = p.x - ox; p.mvy = p.y - oy; // kecepatan, dipakai mage untuk memprediksi gerak target
    const ta = Math.atan2(i.ay, i.ax);
    p.pan = p.an;
    if (p.hero == 'sniper') { if (i.s) p.ch = Math.min(90, p.ch + 1); p.an = ta } // bidikan langsung, tanpa goyang/lag
    else if (p.hero == 'shield') { // shield berat diputar: harus dilepas, lalu ada jeda sebelum bisa dimunculkan lagi
      const was = p.sh;
      if (i.s && (was || p.cd <= 0)) { if (!was) p.an = ta; else p.an += cl(nrm(ta - p.an), SHT); p.sh = 1 }
      else { if (was) p.cd = SHCD; p.sh = 0; p.an = ta }
    }
    else if (p.hero == 'lazor') { // hold = beam terus menerus; makin lama hold makin berat diputar; dilepas -> cooldown
      if (i.s && p.cd <= 0) { if (!p.lz) { p.an = ta; p.lh = 0 } else p.an += cl(nrm(ta - p.an), LZT / (1 + p.lh / 12)); p.lz = 1; p.lh++ }
      else { if (p.lz) p.cd = 40 + Math.round(p.lh * .8); p.lz = 0; p.lh = 0; p.an = ta }
    }
    else p.an = ta;
    p.ax = Math.cos(p.an); p.ay = Math.sin(p.an);
    if (p.hero == 'lazor' && p.lz) { beam(p, 4); if (p.lh >= LZMAX) { p.cd = 40 + Math.round(p.lh * .8); p.lz = 0; p.lh = 0 } }
    if (p.hero == 'assassin') {
      let da = p.an - p.pan; da = Math.atan2(Math.sin(da), Math.cos(da));
      const ang = [0, .33, .66, 1].map(f => { const an = p.pan + da * f, b = swblk(p, an); return [Math.cos(an), Math.sin(an), b[0], b[1]] }); p.swl = ang[3][2];
      // pedang = cahaya: yang menyentuh shield dipantulkan (aturan sama dengan laser), sisa panjang pedang jadi bilah pantul yang bisa membunuh siapa saja (termasuk assassin sendiri)
      const rf = [];
      for (const a of ang) if (a[3]) { const q = a[3], t = a[0] * q.ax + a[1] * q.ay; if (t < 0) { const px = p.x + a[0] * a[2], py = p.y + a[1] * a[2], dx = a[0] - 2 * t * q.ax, dy = a[1] - 2 * t * q.ay; let rem = SWL - a[2]; for (let l = 1; l <= rem; l++) if (hit(px + dx * l, py + dy * l, 0)) { rem = l - 1; break } if (rem > 0) rf.push({ px, py, dx, dy, rem, sh: q }) } }
      for (const r of rf) {
        for (const q of act()) if (!q.dead && q != r.sh && segD(q.x, q.y, r.px, r.py, r.px + r.dx * r.rem, r.py + r.dy * r.rem) < (q.wst == 1 ? AUR : R + 1) && (q.wst == 1 || !lineBlk({ x: r.px, y: r.py }, q))) kill(p, q, 'Sword (reflected)');
        for (const t of T) if (segD(t.x, t.y, r.px, r.py, r.px + r.dx * r.rem, r.py + r.dy * r.rem) < 3) t.go = 1;
      }
      if (rf.length) { const r = rf[rf.length - 1]; BM.push([r.px, r.py, r.px + r.dx * r.rem, r.py + r.dy * r.rem, 2, 2]) } // 6th = warna (2 = merah pedang)
      const swh = (px, py, r) => ang.some(a => segD(px, py, p.x, p.y, p.x + a[0] * a[2], p.y + a[1] * a[2]) < r);
      for (const q of act()) if (q != p && !q.dead && swh(q.x, q.y, q.wst == 1 ? AUR : R + 1) && (q.wst == 1 || !lineBlk(p, q))) kill(p, q, 'Sword');
      for (const t of T) if (swh(t.x, t.y, 3)) t.go = 1; // pedang memicu trap
      for (const b of B) if (!b.dead && b.o != p.id && swh(b.x, b.y, b.r + 1)) { b.dead = 1; if (b.tp) { const ow = P.get(b.own); if (ow) { ow.tbb = null; ow.cd = TPCD } } } // pedang menghilangkan peluru
    }
    if (p.cd > 0) p.cd--; if (p.sw > 0) p.sw--; if (p.prot > 0) p.prot--; if (p.iv > 0) p.iv--;
    if (p.hero == 'repeater') p.rh = i.s ? Math.min(RMAX, p.rh + 1) : 0;
    if ((p.hero == 'repeater' ? i.s : i.f) && p.cd <= 0 && p.hero != 'shield' && p.hero != 'lazor') {
      const mk = (an, o) => B.push(Object.assign({ x: p.x + Math.cos(an) * (R + 2), y: p.y + Math.sin(an) * (R + 2), vx: Math.cos(an) * BS, vy: Math.sin(an) * BS, id: ++bid, src: p.id, o: p.id, n: 0, age: 0, h: 0, pr: 0, r: 1, mb: MB[p.hero], w: WN[p.hero] }, o));
      if (p.hero == 'assassin') { if (p.ab <= 0) p.ab = AB }
      else if (p.hero == 'trapper') { p.cd = TCD; let tx = p.x + p.ax * 10, ty = p.y + p.ay * 10; if (blk(tx, ty) || hit(tx, ty, 1)) { tx = p.x; ty = p.y } T.push({ x: tx, y: ty, o: p.id, arm: 20, go: 0, d: 0, age: 0 }) }
      else if (p.hero == 'audio') { p.cd = WCD; WV.push(mkWave(p.x + p.ax * (R + 2), p.y + p.ay * (R + 2), p.an, p.id, 'Sound wave')) }
      else if (p.hero == 'teleporter') { mk(p.an, { tp: 1, own: p.id, lock: 0, w: 'Teleport shot' }); p.tbb = B[B.length - 1] }
      else if (p.hero == 'sniper') { p.cd = SCD; const k = 1.5 + 2 * p.ch / 90; mk(p.an, { vx: p.ax * SNS, vy: p.ay * SNS, pr: 1, r: k }) }
      else if (p.hero == 'wall') { if (p.wst == 1) { p.wst = 2; p.dvx = p.ax; p.dvy = p.ay; p.fd = 0; p.fo = 0; p.frf = 0; p.ox0 = p.x; p.oy0 = p.y } } // tembak = dash terbang ke wall lain
      else if (p.hero == 'repeater') { p.cd = Math.max(5, Math.round(12 - p.rh / 17)); [-.2, 0, .2].forEach(d => mk(p.an + d + (Math.random() - .5) * .04)) } // machine gun, 3 peluru per tembakan: makin lama hold makin cepat (maks 6 tembakan/detik)
      else if (p.hero == 'bouncer') { if (B.filter(b => b.src == p.id && !b.dead).length < BMAXN) { p.cd = CD; mk(p.an) } }
      else { p.cd = CD; mk(p.an, { h: p.hero == 'mage' }) }
    }
    if (p.hero == 'teleporter') p.ch = (i.s && !p.tbb) ? Math.min(90, p.ch + 1) : 0;
    p.zm = (p.hero == 'sniper' && i.s) ? Math.min(ZM, (p.zm || 0) + 1) : 0;
    i.f = 0; if (!i.s) p.ch = 0;
  }
  const nb = [];
  for (const b of B) { const n = Math.min(16, Math.max(1, Math.ceil(Math.hypot(b.vx, b.vy) / 3 - .01))); let alive = 1; for (let s = 0; s < n && alive; s++) alive = stepB(b, n); if (alive && !b.dead && b.n <= b.mb) nb.push(b) }
  B = nb;
  const nw = [];
  for (const w of WV) {
    w.r += WS; w.age++; let rfl = null;
    for (let k = 0; k < NR; k++) {
      if (!w.al[k]) continue;
      const a = w.an - SPAN + k * STEP, x = w.x + Math.cos(a) * w.r, y = w.y + Math.sin(a) * w.r;
      if (blk(x, y)) { w.al[k] = 0; continue } // bagian yang kena tembok terpotong, sisanya lanjut
      if (!rfl) for (const q of act()) if (q.sh && q.id != w.o && !(w.sk == q.id && w.age < 7) && shz(q, x, y) && Math.cos(a) * q.ax + Math.sin(a) * q.ay < 0) { rfl = [q, x, y]; break }
    }
    if (rfl && w.rf < 4) { // dipantulkan shield: gelombang baru dari titik kontak, arah sesuai aturan shield
      const [q, x, y] = rfl; let dx = Math.cos(w.an), dy = Math.sin(w.an); const t = dx * q.ax + dy * q.ay;
      if (t < 0) { dx -= 2 * t * q.ax; dy -= 2 * t * q.ay } else { dx = q.ax; dy = q.ay }
      const n2 = mkWave(x, y, Math.atan2(dy, dx), q.id, /reflected/.test(w.w) ? w.w : w.w + ' (reflected)', w.rf + 1); n2.sk = q.id; nw.push(n2); continue;
    }
    if (w.r > 430 || w.al.every(v => !v)) continue; // gelombang hilang kalau semua bagiannya sudah habis
    for (const q of act()) if (q.id != w.o && !q.dead && waveHit(w, q.x, q.y, q.wst == 1 ? AUR : R, q.wst == 1 ? 3 : 0)) kill(P.get(w.o), q, w.w);
    for (const t of T) if (waveHit(w, t.x, t.y, 2)) t.go = 1;
    for (const b of B) if (!b.dead && b.o != w.o && waveHit(w, b.x, b.y, b.r + 3)) { b.dead = 1; if (b.tp) { const ow = P.get(b.own); if (ow) { ow.tbb = null; ow.cd = TPCD } } } // peluru dihalau, peluru teleport hancur tanpa teleport
    nw.push(w);
  }
  WV = nw; B = B.filter(b => !b.dead);
  for (const t of T) { t.age++; if (t.arm > 0) t.arm--; for (const p of act()) { const dx = t.x - p.x, dy = t.y - p.y, d = Math.hypot(dx, dy) || 1; if ((d < 5 && (t.arm <= 0 || p.id != t.o)) || (p.sh && d > 5 && d < 11 && (dx * p.ax + dy * p.ay) / d > .5)) t.go = 1 } }
  for (let c = 1; c;) { c = 0; for (const t of T) if (t.go && !t.d) { t.d = 1; ex.push([t.x, t.y]); for (const u of T) if (!u.go && Math.hypot(u.x - t.x, u.y - t.y) < 24) { u.go = 1; c = 1 } for (const p of act()) if (Math.hypot(p.x - t.x, p.y - t.y) < 24 && !(p.sh && (Math.hypot(t.x - p.x, t.y - p.y) < 6 || ((t.x - p.x) * p.ax + (t.y - p.y) * p.ay) / (Math.hypot(t.x - p.x, t.y - p.y) || 1) > .3))) kill(P.get(t.o), p, 'Trap bomb') } }
  T = T.filter(t => !t.d);
  const live = act();
  const lb = live.filter(p => p.sc > 0).sort((a, b) => b.sc - a.sc).slice(0, 8).map(p => [p.nm, p.sc]);
  const ps = live.map(p => [p.id, r1(p.x), r1(p.y), p.hero, r1(p.ax * 100) / 100, r1(p.ay * 100) / 100, p.sh, p.sc, p.cd, p.nm, p.inv, p.ch, p.ab, r1(p.swl || SWL), p.zm || 0, p.lv, p.iv, p.wst]);
  const msg = { t: 's', b: B.map(b => [r1(b.x), r1(b.y), b.o, b.r, b.tp ? 1 : 0, b.id]), e: ex, lb, bm: BM, wv: WV.map(w => [r1(w.x), r1(w.y), Math.round(w.an * 100) / 100, r1(w.r), w.al.join('')]) };
  // trap: 2 detik pertama terlihat semua orang, sesudahnya invisible untuk semua kecuali trapper pemiliknya
  for (const p of P.values()) if (!(p.ws.bufferedAmount > 65536)) send({ ...msg, tr: T.filter(t => t.age < TRV || t.o == p.id).map(t => [t.x, t.y]), p: ps.filter(a => !a[10] || a[0] == p.id), tp: p.tbb ? [r1(p.tbb.x), r1(p.tbb.y)] : 0 }, p.ws);
}, 33);
const PORT = process.env.PORT || 3000;
srv.listen(PORT, () => { console.log('Lokal: http://localhost:' + PORT); for (const l of Object.values(os.networkInterfaces())) for (const a of l) if (a.family == 'IPv4' && !a.internal) console.log('HP (satu WiFi): http://' + a.address + ':' + PORT) });