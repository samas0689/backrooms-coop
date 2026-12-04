// src/room.js
import { DurableObject } from "cloudflare:workers";

// public/js/mapgen.js
var CS = 3.6;
var WALL_T = 0.28;
var DOOR_W = 1.9;
var PLAYER_R = 0.36;
var FUSE_RANGE = 2.3;
var EXIT_RANGE = 1.9;
var ITEM_RANGE = 1.25;
var THEMES = {
  backrooms: { key: "backrooms", name: "백룸", wallH: 3.1, roomDiv: 26, roomMin: 2, roomMax: 4, doorProb: 0.55, loops: 0.07, pillars: "room3", spawnArea: 6, lightRoom: 0.75, lightHall: 0.42, flicker: 0.12, pools: 0 },
  parking: { key: "parking", name: "지하 주차장", wallH: 2.7, roomDiv: 15, roomMin: 3, roomMax: 6, doorProb: 0.1, loops: 0.12, pillars: "lattice", spawnArea: 9, lightRoom: 0.8, lightHall: 0.55, flicker: 0.3, pools: 0 },
  pool: { key: "pool", name: "폐수영장", wallH: 4.6, roomDiv: 20, roomMin: 2, roomMax: 5, doorProb: 0.5, loops: 0.08, pillars: "none", spawnArea: 6, lightRoom: 0.7, lightHall: 0.5, flicker: 0.18, pools: 2 },
  hospital: { key: "hospital", name: "폐병원", wallH: 2.9, roomDiv: 11, roomMin: 2, roomMax: 3, doorProb: 0.92, loops: 0.05, pillars: "none", spawnArea: 4, lightRoom: 0.85, lightHall: 0.7, flicker: 0.22, pools: 0 }
};
var THEME_KEYS = Object.keys(THEMES);
var TASK_TYPE_LIST = ["wires", "code", "download", "card", "fuel", "align", "switches", "numbers", "scan", "simon", "dials", "wipe"];
var TASK_RANGE = 1.9;
var MEETING_RANGE = 3.2;
var TABLE_HALF = 1.3;
var ITEM_COUNTS = { medkit: 6, pistol: 3, ammo: 6, drink: 6 };
function mulberry32(a) {
  let s = a >>> 0;
  return function() {
    s = s + 1831565813 >>> 0;
    let t = s;
    t = Math.imul(t ^ t >>> 15, t | 1);
    t ^= t + Math.imul(t ^ t >>> 7, t | 61);
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
}
function generate(seed, opts = {}) {
  const themeKey = THEMES[opts.theme] ? opts.theme : "backrooms";
  const T = THEMES[themeKey];
  const W = opts.W || 24;
  const H = opts.H || 24;
  const nFuses = opts.fuses || 3;
  const rnd = mulberry32(seed);
  const N = W * H;
  const idx = (x, y) => y * W + x;
  const wallE = new Uint8Array(N).fill(1);
  const wallS = new Uint8Array(N).fill(1);
  const roomId = new Int16Array(N).fill(-1);
  const rooms = [];
  if (W >= 14 && H >= 14) {
    const lw = 5, lh = 5, lx = W - lw >> 1, ly = H - lh >> 1;
    rooms.push({ id: 0, x: lx, y: ly, w: lw, h: lh, lobby: true });
    for (let j = ly; j < ly + lh; j++)
      for (let i = lx; i < lx + lw; i++) {
        roomId[idx(i, j)] = 0;
        if (i < lx + lw - 1) wallE[idx(i, j)] = 0;
        if (j < ly + lh - 1) wallS[idx(i, j)] = 0;
      }
  }
  const wantRooms = Math.round(N / T.roomDiv);
  const span = T.roomMax - T.roomMin + 1;
  for (let tries = 0; tries < 500 && rooms.length < wantRooms; tries++) {
    const w = T.roomMin + Math.floor(rnd() * span);
    const h = T.roomMin + Math.floor(rnd() * span);
    const x = Math.floor(rnd() * (W - w + 1));
    const y = Math.floor(rnd() * (H - h + 1));
    let ok = true;
    for (let j = y; j < y + h && ok; j++)
      for (let i = x; i < x + w; i++) if (roomId[idx(i, j)] !== -1) {
        ok = false;
        break;
      }
    if (!ok) continue;
    const id = rooms.length;
    rooms.push({ id, x, y, w, h });
    for (let j = y; j < y + h; j++)
      for (let i = x; i < x + w; i++) {
        roomId[idx(i, j)] = id;
        if (i < x + w - 1) wallE[idx(i, j)] = 0;
        if (j < y + h - 1) wallS[idx(i, j)] = 0;
      }
  }
  const parent = new Int32Array(N);
  for (let i = 0; i < N; i++) parent[i] = i;
  const find = (a) => {
    while (parent[a] !== a) {
      parent[a] = parent[parent[a]];
      a = parent[a];
    }
    return a;
  };
  const union = (a, b) => {
    a = find(a);
    b = find(b);
    if (a !== b) parent[a] = b;
  };
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      if (x < W - 1 && wallE[idx(x, y)] === 0) union(idx(x, y), idx(x + 1, y));
      if (y < H - 1 && wallS[idx(x, y)] === 0) union(idx(x, y), idx(x, y + 1));
    }
  const cand = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      if (x < W - 1 && wallE[idx(x, y)] === 1) cand.push([x, y, 0]);
      if (y < H - 1 && wallS[idx(x, y)] === 1) cand.push([x, y, 1]);
    }
  for (let i = cand.length - 1; i > 0; i--) {
    const j = Math.floor(rnd() * (i + 1));
    [cand[i], cand[j]] = [cand[j], cand[i]];
  }
  const openWall = (x, y, dir) => {
    const st = rnd() < T.doorProb ? 2 : 0;
    if (dir === 0) wallE[idx(x, y)] = st;
    else wallS[idx(x, y)] = st;
  };
  const leftover = [];
  for (const c of cand) {
    const [x, y, dir] = c;
    const a = idx(x, y);
    const b = dir === 0 ? idx(x + 1, y) : idx(x, y + 1);
    if (find(a) !== find(b)) {
      openWall(x, y, dir);
      union(a, b);
    } else leftover.push(c);
  }
  for (const [x, y, dir] of leftover) if (rnd() < T.loops) openWall(x, y, dir);
  if (rooms.length && rooms[0].lobby) {
    const r = rooms[0];
    const mid = 2;
    const door = () => rnd() < 0.5 ? 2 : 0;
    if (wallS[idx(r.x + mid, r.y - 1)] === 1) wallS[idx(r.x + mid, r.y - 1)] = door();
    if (wallS[idx(r.x + mid, r.y + r.h - 1)] === 1) wallS[idx(r.x + mid, r.y + r.h - 1)] = door();
    if (wallE[idx(r.x - 1, r.y + mid)] === 1) wallE[idx(r.x - 1, r.y + mid)] = door();
    if (wallE[idx(r.x + r.w - 1, r.y + mid)] === 1) wallE[idx(r.x + r.w - 1, r.y + mid)] = door();
  }
  const open = (x, y, dx2, dy) => {
    const nx = x + dx2, ny = y + dy;
    if (nx < 0 || ny < 0 || nx >= W || ny >= H) return false;
    if (dx2 === 1) return wallE[idx(x, y)] !== 1;
    if (dx2 === -1) return wallE[idx(nx, ny)] !== 1;
    if (dy === 1) return wallS[idx(x, y)] !== 1;
    return wallS[idx(nx, ny)] !== 1;
  };
  const wallAt = (x, y, side2) => {
    if (side2 === "N") return y === 0 ? 1 : wallS[idx(x, y - 1)];
    if (side2 === "S") return y === H - 1 ? 1 : wallS[idx(x, y)];
    if (side2 === "W") return x === 0 ? 1 : wallE[idx(x - 1, y)];
    return x === W - 1 ? 1 : wallE[idx(x, y)];
  };
  let spawnRoom = rooms[0] && rooms[0].lobby ? rooms[0] : null, best = 1e9;
  if (!spawnRoom)
    for (const r of rooms) {
      if (r.w * r.h < T.spawnArea) continue;
      const d = Math.hypot(r.x + r.w / 2 - W / 2, r.y + r.h / 2 - H / 2);
      if (d < best) {
        best = d;
        spawnRoom = r;
      }
    }
  if (!spawnRoom) spawnRoom = rooms.slice().sort((a, b) => b.w * b.h - a.w * a.h)[0] || { id: -1, x: W >> 1, y: H >> 1, w: 1, h: 1 };
  const spawnCell = {
    cx: spawnRoom.x + (spawnRoom.w - 1 >> 1),
    cy: spawnRoom.y + (spawnRoom.h - 1 >> 1)
  };
  const sx = (spawnCell.cx + 0.5) * CS, sz = (spawnCell.cy + 0.5) * CS;
  const spawns = [];
  for (let i = 0; i < 8; i++) {
    const a = i / 8 * Math.PI * 2;
    const rad = spawnRoom.lobby ? 3.6 : 1.1;
    spawns.push({ x: sx + Math.cos(a) * rad, z: sz + Math.sin(a) * rad });
  }
  const pools = [];
  const poolRoom = /* @__PURE__ */ new Set();
  if (T.pools) {
    const elig = rooms.filter((r) => r.id !== spawnRoom.id && r.w >= 3 && r.h >= 3).sort((a, b) => b.w * b.h - a.w * a.h);
    for (const r of elig.slice(0, T.pools)) {
      poolRoom.add(r.id);
      pools.push({ room: r.id, x0: r.x * CS + 1.6, z0: r.y * CS + 1.6, x1: (r.x + r.w) * CS - 1.6, z1: (r.y + r.h) * CS - 1.6 });
    }
  }
  const reservedCell = (x, y) => {
    const id = roomId[idx(x, y)];
    return id !== -1 && poolRoom.has(id);
  };
  const inSpawnRoom = (x, y) => spawnRoom.id !== -1 && roomId[idx(x, y)] === spawnRoom.id;
  const pillars = [];
  if (T.pillars !== "none") {
    const minW = T.pillars === "lattice" ? 2 : 3;
    const pp = T.pillars === "lattice" ? 0.9 : 0.75;
    for (const r of rooms) {
      if (r.id === spawnRoom.id || poolRoom.has(r.id) || r.w < minW || r.h < minW) continue;
      for (let i = 1; i < r.w; i++)
        for (let j = 1; j < r.h; j++)
          if (rnd() < pp) pillars.push({ x: (r.x + i) * CS, z: (r.y + j) * CS });
    }
  }
  const dist = new Int32Array(N).fill(-1);
  const q = [idx(spawnCell.cx, spawnCell.cy)];
  dist[q[0]] = 0;
  for (let h = 0; h < q.length; h++) {
    const c = q[h], x = c % W, y = c / W | 0;
    for (const [dx2, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      if (!open(x, y, dx2, dy)) continue;
      const n = idx(x + dx2, y + dy);
      if (dist[n] === -1) {
        dist[n] = dist[c] + 1;
        q.push(n);
      }
    }
  }
  let maxD = 0;
  for (let i = 0; i < N; i++) if (dist[i] > maxD) maxD = dist[i];
  let exitCell = null, exitD = -1;
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      if (!(x === 0 || y === 0 || x === W - 1 || y === H - 1)) continue;
      if (reservedCell(x, y)) continue;
      const d = dist[idx(x, y)];
      if (d > exitD || d === exitD && rnd() < 0.5) {
        exitD = d;
        exitCell = { cx: x, cy: y };
      }
    }
  let side = "N", dx = 0, dz = -1;
  if (exitCell.cy === 0) {
    side = "N";
    dx = 0;
    dz = -1;
  } else if (exitCell.cy === H - 1) {
    side = "S";
    dx = 0;
    dz = 1;
  } else if (exitCell.cx === 0) {
    side = "W";
    dx = -1;
    dz = 0;
  } else {
    side = "E";
    dx = 1;
    dz = 0;
  }
  const ecx = (exitCell.cx + 0.5) * CS, ecz = (exitCell.cy + 0.5) * CS;
  const exit = {
    cx: exitCell.cx,
    cy: exitCell.cy,
    side,
    x: ecx + dx * (CS / 2 - 1.1),
    z: ecz + dz * (CS / 2 - 1.1),
    // 탈출 판정 중심
    doorX: ecx + dx * (CS / 2),
    doorZ: ecz + dz * (CS / 2),
    // 문이 달리는 벽 위치
    nx: -dx,
    nz: -dz
    // 방 안쪽을 향한 방향
  };
  const hasFace = (x, y) => ["N", "E", "S", "W"].some((s) => wallAt(x, y, s) === 1);
  const okCell = (x, y) => !inSpawnRoom(x, y) && !reservedCell(x, y) && !(x === exitCell.cx && y === exitCell.cy) && hasFace(x, y);
  let pool = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const d = dist[idx(x, y)];
      if (d < maxD * 0.3 || d > maxD * 0.95) continue;
      if (okCell(x, y)) pool.push({ cx: x, cy: y });
    }
  if (pool.length < nFuses * 3) {
    pool = [];
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (okCell(x, y)) pool.push({ cx: x, cy: y });
  }
  const chosen = [];
  const minSep = Math.max(6, Math.floor(Math.min(W, H) / 4));
  for (let k = 0; k < nFuses && pool.length; k++) {
    let bestC = null, bestS = -1;
    for (let t = 0; t < 40; t++) {
      const c = pool[Math.floor(rnd() * pool.length)];
      if (chosen.some((o) => o.cx === c.cx && o.cy === c.cy)) continue;
      let s = Math.hypot(c.cx - spawnCell.cx, c.cy - spawnCell.cy);
      s = Math.min(s, Math.hypot(c.cx - exitCell.cx, c.cy - exitCell.cy));
      for (const o of chosen) s = Math.min(s, Math.hypot(c.cx - o.cx, c.cy - o.cy));
      if (s > bestS) {
        bestS = s;
        bestC = c;
      }
    }
    if (bestC) chosen.push(bestC);
  }
  const fuses = chosen.map((c, i) => {
    const cx = (c.cx + 0.5) * CS, cz = (c.cy + 0.5) * CS;
    const dirs = { N: [0, -1], S: [0, 1], W: [-1, 0], E: [1, 0] };
    let face = null;
    for (const s of ["N", "E", "S", "W"]) if (wallAt(c.cx, c.cy, s) === 1) {
      face = s;
      break;
    }
    let x = cx, z = cz, nx = 0, nz = 1;
    if (face) {
      const [ddx, ddz] = dirs[face];
      x = cx + ddx * (CS / 2 - 0.5);
      z = cz + ddz * (CS / 2 - 0.5);
      nx = -ddx;
      nz = -ddz;
    }
    return { id: i, cx: c.cx, cy: c.cy, x, z, nx, nz };
  });
  const taskSpots = [];
  {
    const used = chosen.map((c) => ({ cx: c.cx, cy: c.cy }));
    const cells = [];
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (okCell(x, y) && dist[idx(x, y)] >= 2) cells.push({ cx: x, cy: y });
    const want = Math.max(12, Math.round(W * H / 36));
    for (let k = 0; k < want && cells.length; k++) {
      let bestC = null, bestS = -1;
      for (let t = 0; t < 60; t++) {
        const c = cells[Math.floor(rnd() * cells.length)];
        let sc = 99;
        for (const o of used) sc = Math.min(sc, Math.hypot(c.cx - o.cx, c.cy - o.cy));
        for (const o of taskSpots) sc = Math.min(sc, Math.hypot(c.cx - o.cx, c.cy - o.cy));
        if (sc > bestS) {
          bestS = sc;
          bestC = c;
        }
      }
      if (!bestC || bestS < 2.2) break;
      taskSpots.push(bestC);
    }
  }
  const tOrder = TASK_TYPE_LIST.slice();
  for (let i = tOrder.length - 1; i > 0; i--) {
    const j = Math.floor(rnd() * (i + 1));
    [tOrder[i], tOrder[j]] = [tOrder[j], tOrder[i]];
  }
  const tasks = taskSpots.map((c, i) => {
    const cx = (c.cx + 0.5) * CS, cz = (c.cy + 0.5) * CS;
    const dirs = { N: [0, -1], S: [0, 1], W: [-1, 0], E: [1, 0] };
    let face = "N";
    for (const sd of ["N", "E", "S", "W"]) if (wallAt(c.cx, c.cy, sd) === 1) {
      face = sd;
      break;
    }
    const [ddx, ddz] = dirs[face];
    return { id: i, type: tOrder[i % tOrder.length], cx: c.cx, cy: c.cy, x: cx + ddx * (CS / 2 - 0.5), z: cz + ddz * (CS / 2 - 0.5), nx: -ddx, nz: -ddz };
  });
  const meeting = { x: sx, z: sz, range: MEETING_RANGE, half: TABLE_HALF, seats: [] };
  for (let i = 0; i < 8; i++) {
    const a = i / 8 * Math.PI * 2 + Math.PI / 8;
    const x = sx + Math.cos(a) * 2.4, z = sz + Math.sin(a) * 2.4;
    meeting.seats.push({ x, z, r: Math.atan2(sx - x, sz - z) + Math.PI });
  }
  const lights = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const inRoom = roomId[idx(x, y)] !== -1;
      const p = inRoom ? T.lightRoom : T.lightHall;
      if (rnd() < p) lights.push({ x: (x + 0.5) * CS, z: (y + 0.5) * CS, flicker: rnd() < T.flicker, phase: rnd() * 100 });
    }
  const layout = {
    seed,
    theme: themeKey,
    themeName: T.name,
    wallH: T.wallH,
    W,
    H,
    CS,
    wallE,
    wallS,
    roomId,
    rooms,
    spawnRoom: spawnRoom.id,
    spawnCell,
    spawns,
    pillars,
    dist,
    maxD,
    exit,
    fuses,
    tasks,
    meeting,
    lights,
    pools,
    poolRooms: [...poolRoom],
    props: [],
    solids: [],
    items: [],
    width: W * CS,
    depth: H * CS
  };
  layout.boxes = buildBoxes(layout);
  for (const p of pools) layout.solids.push({ x0: p.x0, z0: p.z0, x1: p.x1, z1: p.z1, h: 0.4, pool: true });
  if (spawnRoom.lobby) {
    layout.solids.push({ x0: sx - TABLE_HALF, z0: sz - TABLE_HALF, x1: sx + TABLE_HALF, z1: sz + TABLE_HALF, h: 0.8, table: true });
    layout.props.push({ type: "table", x: sx, z: sz, ry: 0, solid: true });
    meeting.seats.forEach((st) => layout.props.push({ type: "chair", x: st.x + (sx - st.x) * 0.12, z: st.z + (sz - st.z) * 0.12, ry: st.r, solid: false }));
  }
  const keepOut = [{ x: sx, z: sz, r: 3 }, { x: exit.x, z: exit.z, r: 2.4 }];
  for (const t of tasks) keepOut.push({ x: t.x + t.nx * 1, z: t.z + t.nz * 1, r: 1.9 });
  for (const f of fuses) keepOut.push({ x: f.x + f.nx * 1, z: f.z + f.nz * 1, r: 2 });
  const rectHits = (b, m) => {
    for (const o of layout.boxes) if (b.x0 - m < o.x1 && b.x1 + m > o.x0 && b.z0 - m < o.z1 && b.z1 + m > o.z0) return true;
    for (const o of layout.solids) if (b.x0 - m < o.x1 && b.x1 + m > o.x0 && b.z0 - m < o.z1 && b.z1 + m > o.z0) return true;
    for (const k of keepOut) {
      const nx2 = Math.max(b.x0, Math.min(k.x, b.x1)), nz2 = Math.max(b.z0, Math.min(k.z, b.z1));
      if ((k.x - nx2) ** 2 + (k.z - nz2) ** 2 < k.r * k.r) return true;
    }
    return false;
  };
  const SIDES = [
    { s: "N", depth: (r) => r.h, lat: (r) => r.w, cell: (r, k) => [r.x + k, r.y] },
    { s: "S", depth: (r) => r.h, lat: (r) => r.w, cell: (r, k) => [r.x + k, r.y + r.h - 1] },
    { s: "W", depth: (r) => r.w, lat: (r) => r.h, cell: (r, k) => [r.x, r.y + k] },
    { s: "E", depth: (r) => r.w, lat: (r) => r.h, cell: (r, k) => [r.x + r.w - 1, r.y + k] }
  ];
  const SYM = /* @__PURE__ */ new Set(["car", "bed", "gurney", "wheelchair"]);
  const addWallProp = (type, s, cx, cy, wid, len, h, extra = {}) => {
    const gap = WALL_T / 2 + 0.12;
    let x, z, w, d, ry;
    if (s === "N") {
      x = (cx + 0.5) * CS;
      z = cy * CS + gap + len / 2;
      w = wid;
      d = len;
      ry = 0;
    } else if (s === "S") {
      x = (cx + 0.5) * CS;
      z = (cy + 1) * CS - gap - len / 2;
      w = wid;
      d = len;
      ry = Math.PI;
    } else if (s === "W") {
      x = cx * CS + gap + len / 2;
      z = (cy + 0.5) * CS;
      w = len;
      d = wid;
      ry = Math.PI / 2;
    } else {
      x = (cx + 1) * CS - gap - len / 2;
      z = (cy + 0.5) * CS;
      w = len;
      d = wid;
      ry = -Math.PI / 2;
    }
    const box = { x0: x - w / 2, z0: z - d / 2, x1: x + w / 2, z1: z + d / 2, h };
    if (rectHits(box, 0.3)) return false;
    layout.solids.push(box);
    layout.props.push({ type, x, z, ry: ry + (SYM.has(type) && rnd() < 0.5 ? Math.PI : 0), w, d, h, side: s, solid: true, ...extra });
    return true;
  };
  const fillRooms = (type, wid, len, h, prob, minDepth, skipCorners, extraFn) => {
    for (const r of rooms) {
      if (r.id === spawnRoom.id || poolRoom.has(r.id)) continue;
      for (const sd of SIDES) {
        if (sd.depth(r) < minDepth) continue;
        const L2 = sd.lat(r);
        for (let k = 0; k < L2; k++) {
          if (skipCorners && (k === 0 || k === L2 - 1)) continue;
          const [cx, cy] = sd.cell(r, k);
          if (wallAt(cx, cy, sd.s) !== 1) continue;
          if (rnd() < prob) addWallProp(type, sd.s, cx, cy, wid, len, h, extraFn ? extraFn() : {});
        }
      }
    }
  };
  const carColors = [7020319, 2043733, 3815994, 8092530, 2378292, 9071135, 12171696, 2763306];
  if (themeKey === "parking") {
    fillRooms("car", 1.85, 4.2, 1.5, 0.6, 3, true, () => ({ color: carColors[Math.floor(rnd() * carColors.length)], flat: rnd() < 0.15, dusty: 0.3 + rnd() * 0.5 }));
    for (const r of rooms) {
      if (r.id === spawnRoom.id) continue;
      if (rnd() < 0.5) {
        const x = (r.x + 0.5 + rnd() * (r.w - 1)) * CS, z = (r.y + 0.5 + rnd() * (r.h - 1)) * CS;
        const box = { x0: x - 0.3, z0: z - 0.3, x1: x + 0.3, z1: z + 0.3 };
        if (!rectHits(box, 0.4)) layout.props.push({ type: rnd() < 0.6 ? "cone" : "trash", x, z, ry: rnd() * 6.28, solid: false });
      }
    }
  } else if (themeKey === "hospital") {
    fillRooms("bed", 1, 2.1, 0.95, 0.55, 2, true, () => ({ stain: rnd() < 0.5 }));
    fillRooms("cabinet", 0.9, 0.5, 1.9, 0.18, 2, false);
    for (let y = 0; y < H; y++)
      for (let x = 0; x < W; x++) {
        if (roomId[idx(x, y)] !== -1 || rnd() > 0.07) continue;
        for (const s of ["N", "S", "W", "E"]) {
          if (wallAt(x, y, s) !== 1) continue;
          const isGurney = rnd() < 0.5;
          if (s === "N" || s === "S") addWallProp(isGurney ? "gurney" : "wheelchair", s, x, y, isGurney ? 2 : 0.7, isGurney ? 0.8 : 0.7, isGurney ? 0.9 : 1);
          else addWallProp(isGurney ? "gurney" : "wheelchair", s, x, y, isGurney ? 2 : 0.7, isGurney ? 0.8 : 0.7, isGurney ? 0.9 : 1);
          break;
        }
      }
  } else if (themeKey === "pool") {
    fillRooms("locker", 1.8, 0.5, 1.9, 0.5, 2, true, () => ({ color: [3104646, 4160090, 8011583][Math.floor(rnd() * 3)] }));
    fillRooms("bench", 1.6, 0.5, 0.5, 0.12, 2, true);
    for (let i = 0; i < 6; i++) {
      const x = (1 + rnd() * (W - 2)) * CS, z = (1 + rnd() * (H - 2)) * CS;
      const box = { x0: x - 0.3, z0: z - 0.3, x1: x + 0.3, z1: z + 0.3 };
      if (!rectHits(box, 0.4)) layout.props.push({ type: "wetsign", x, z, ry: rnd() * 6.28, solid: false });
    }
  }
  const decalType = { parking: "oil", hospital: "blood", pool: "puddle", backrooms: "stain" }[themeKey];
  const nDecals = themeKey === "backrooms" ? 0 : 16;
  for (let i = 0; i < nDecals; i++) layout.props.push({ type: "decal", kind: decalType, x: (0.5 + rnd() * (W - 1)) * CS, z: (0.5 + rnd() * (H - 1)) * CS, ry: rnd() * 6.28, size: 0.8 + rnd() * 1.6, solid: false });
  const grid = buildGrid(layout);
  const rndI = mulberry32(((seed ^ 2654435769) >>> 0) + 17);
  let nid = 0;
  const placeItem = (type) => {
    for (let t = 0; t < 200; t++) {
      const cx = Math.floor(rndI() * W), cy = Math.floor(rndI() * H);
      if (inSpawnRoom(cx, cy) || reservedCell(cx, cy)) continue;
      if (dist[idx(cx, cy)] < 2) continue;
      const x = (cx + 0.15 + rndI() * 0.7) * CS, z = (cy + 0.15 + rndI() * 0.7) * CS;
      if (isBlocked(layout, grid, x, z, 0.75)) continue;
      if (layout.items.some((o) => Math.hypot(o.x - x, o.z - z) < 2)) continue;
      layout.items.push({ id: nid++, type, x, z });
      return true;
    }
    return false;
  };
  const scale = W * H / 576;
  for (const [type, n] of Object.entries(ITEM_COUNTS)) for (let i = 0; i < Math.max(1, Math.round(n * scale)); i++) placeItem(type);
  return layout;
}
function buildBoxes(L) {
  const { W, H, wallE, wallS, pillars } = L;
  const t = WALL_T / 2;
  const boxes = [];
  const width = W * CS, depth = H * CS;
  boxes.push({ x0: -t, z0: -t, x1: width + t, z1: t });
  boxes.push({ x0: -t, z0: depth - t, x1: width + t, z1: depth + t });
  boxes.push({ x0: -t, z0: -t, x1: t, z1: depth + t });
  boxes.push({ x0: width - t, z0: -t, x1: width + t, z1: depth + t });
  const g = DOOR_W / 2;
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const i = y * W + x;
      if (x < W - 1) {
        const s = wallE[i], X = (x + 1) * CS, z0 = y * CS, z1 = z0 + CS, m = (z0 + z1) / 2;
        if (s === 1) boxes.push({ x0: X - t, z0: z0 - t, x1: X + t, z1: z1 + t });
        else if (s === 2) {
          boxes.push({ x0: X - t, z0: z0 - t, x1: X + t, z1: m - g });
          boxes.push({ x0: X - t, z0: m + g, x1: X + t, z1: z1 + t });
        }
      }
      if (y < H - 1) {
        const s = wallS[i], Z = (y + 1) * CS, x0 = x * CS, x1 = x0 + CS, m = (x0 + x1) / 2;
        if (s === 1) boxes.push({ x0: x0 - t, z0: Z - t, x1: x1 + t, z1: Z + t });
        else if (s === 2) {
          boxes.push({ x0: x0 - t, z0: Z - t, x1: m - g, z1: Z + t });
          boxes.push({ x0: m + g, z0: Z - t, x1: x1 + t, z1: Z + t });
        }
      }
    }
  for (const p of pillars) boxes.push({ x0: p.x - 0.35, z0: p.z - 0.35, x1: p.x + 0.35, z1: p.z + 0.35, pillar: true });
  return boxes;
}
function buildGrid(L) {
  const cells = new Array(L.W * L.H);
  for (let i = 0; i < cells.length; i++) cells[i] = [];
  const all = L.solids && L.solids.length ? L.boxes.concat(L.solids) : L.boxes;
  for (const b of all) {
    const x0 = Math.max(0, Math.floor((b.x0 - 0.6) / CS)), x1 = Math.min(L.W - 1, Math.floor((b.x1 + 0.6) / CS));
    const z0 = Math.max(0, Math.floor((b.z0 - 0.6) / CS)), z1 = Math.min(L.H - 1, Math.floor((b.z1 + 0.6) / CS));
    for (let z = z0; z <= z1; z++) for (let x = x0; x <= x1; x++) cells[z * L.W + x].push(b);
  }
  return cells;
}
function isBlocked(L, grid, x, z, r = PLAYER_R) {
  if (x < r || z < r || x > L.width - r || z > L.depth - r) return true;
  const cx = Math.min(L.W - 1, Math.max(0, Math.floor(x / CS)));
  const cz = Math.min(L.H - 1, Math.max(0, Math.floor(z / CS)));
  for (const b of grid[cz * L.W + cx]) {
    const nx = Math.max(b.x0, Math.min(x, b.x1)), nz = Math.max(b.z0, Math.min(z, b.z1));
    if ((x - nx) ** 2 + (z - nz) ** 2 < r * r) return true;
  }
  return false;
}
function segmentBlock(L, x0, z0, x1, z1) {
  const dx = x1 - x0, dz = z1 - z0;
  let tmin = 1;
  const test = (b) => {
    let t0 = 0, t1 = 1;
    if (Math.abs(dx) < 1e-9) {
      if (x0 < b.x0 || x0 > b.x1) return;
    } else {
      let a = (b.x0 - x0) / dx, c = (b.x1 - x0) / dx;
      if (a > c) {
        const t = a;
        a = c;
        c = t;
      }
      t0 = Math.max(t0, a);
      t1 = Math.min(t1, c);
    }
    if (Math.abs(dz) < 1e-9) {
      if (z0 < b.z0 || z0 > b.z1) return;
    } else {
      let a = (b.z0 - z0) / dz, c = (b.z1 - z0) / dz;
      if (a > c) {
        const t = a;
        a = c;
        c = t;
      }
      t0 = Math.max(t0, a);
      t1 = Math.min(t1, c);
    }
    if (t0 <= t1 && t0 < tmin) tmin = t0;
  };
  for (const b of L.boxes) test(b);
  for (const b of L.solids) if (b.h >= 1.6) test(b);
  return tmin;
}

// src/game.js
var CFG = {
  MAX_PLAYERS: 8,
  MIN_PLAYERS: 2,
  COUNTDOWN_MS: 8e3,
  GAME_MS: 12 * 60 * 1e3,
  END_MS: 15e3,
  REPAIR_S: 10,
  // 혼자 퓨즈 하나를 고치는 데 걸리는 시간
  SURVIVOR_HP: 2,
  TF_FIRST_MS: 2e4,
  // 시작 후 첫 변신까지
  TF_DUR_MS: 15e3,
  // 변신 지속
  TF_CD_MS: 6e4,
  // 변신 끝난 뒤 재사용 대기
  ATTACK_RANGE: 2,
  ATTACK_CD_MS: 1500,
  // 헛손질 후 재공격 대기
  KILL_CD_MS: 3e4,
  // 공격이 적중한 뒤 다음 공격까지 대기 (킬 쿨타임)
  FINALE_KILL_CD_MS: 15e3,
  // 출구가 열린 뒤(막판 추격전)에는 쿨타임이 줄어듦
  MAX_SPEED: 11,
  // m/s, 이보다 빠르게 움직이면 순간이동으로 간주
  DISCONNECT_GRACE_MS: 2e4,
  POS_MIN_INTERVAL_MS: 40,
  FUSE_RANGE_TOL: 0.9,
  PING_EVERY_MS: 4e3,
  // ── 아이템/총 (임시 규칙 — 마음대로 조절하세요) ──
  FRIENDLY_FIRE: true,
  // true: 총알이 생존자도 맞힘(HP -1). false: 괴물만 맞힘
  MONSTER_HP: 5,
  // 괴물이 총에 맞고 버티는 횟수. 0 이 되면 생존자 승리
  PISTOL_MAG: 6,
  // 권총을 주울 때 들어있는 탄
  AMMO_PACK: 6,
  // 탄약 상자 1개
  AMMO_MAX: 30,
  MEDKIT_MAX: 2,
  DRINK_MAX: 2,
  SHOOT_CD_MS: 480,
  SHOOT_RANGE: 40,
  SHOT_RADIUS: 0.55,
  // 몸통 판정 반지름
  STAGGER_MS: 4e3,
  // 총에 맞은 괴물이 비틀거리는(공격·변신 불가) 시간
  BOOST_MS: 8e3,
  // 에너지드링크 지속
  BOOST_MULT: 1.35,
  HEAL_CD_MS: 1500,
  // ── 미션 / 긴급 회의 / 처형 ──
  TASKS_PER_PLAYER: 5,
  // 한 사람이 받는 미션 수 (괴물은 가짜 미션)
  TASK_RANGE_TOL: 0.9,
  TASK_MIN_MS: { wires: 3e3, code: 3500, download: 7e3, card: 2e3, fuel: 3e3, align: 3e3, switches: 2500, numbers: 3500, scan: 4e3, simon: 5e3, dials: 3500, wipe: 3500 },
  TASK_TOL_MS: 500,
  // 최소 시간에서 이만큼은 네트워크 지연으로 봐줌
  EMERGENCY_CALLS: 1,
  // 한 사람당 긴급 회의 소집 횟수
  EMERGENCY_FIRST_MS: 15e3,
  // 게임 시작 후 이 시간 전엔 소집 불가
  MEETING_COOLDOWN_MS: 2e4,
  // 회의가 끝난 뒤 다시 소집할 수 있을 때까지
  MEET_DISCUSS_MS: 6e4,
  // 회의(채팅) 시간
  MEET_VOTE_MS: 1e4,
  // 투표 시간
  MEET_RESULT_MS: 5e3,
  // 투표 결과 보여주는 시간
  EXEC_MS: 12e3,
  // 처형 연출 시간
  REPORT_RANGE: 3.2,
  REPORT_TOL: 1,
  MEET_RANGE_TOL: 1,
  // ── 괴물 사보타주 ──
  BLACKOUT_MS: 12e3,
  BLACKOUT_CD_MS: 45e3,
  JAM_CD_MS: 3e4,
  JAM_RANGE: 4.5,
  JAM_AMOUNT: 0.4,
  VENT_CD_MS: 25e3,
  // ── 생존자 도구 ──
  TRAP_START: 1,
  FLASH_START: 1,
  TOOL_MAX: 3,
  TOOL_CD_MS: 900,
  TRAP_R: 1.1,
  TRAP_STUN_MS: 3500,
  FLASH_RANGE: 9,
  FLASH_STUN_MS: 3e3,
  // ── 막판 추격전 / 랜덤 이벤트 ──
  FINALE_MS: 9e4,
  EVENT_FIRST_MS: 7e4,
  EVENT_MIN_MS: 8e4,
  EVENT_MAX_MS: 14e4,
  EVENT_BLACKOUT_MS: 1e4,
  EVENT_BOOST_MS: 7e3
};
var COLORS = ["#e8c547", "#5ec8e5", "#e86f6f", "#7ddc7a", "#c58cf0", "#f5a25d", "#f2f2f2", "#6f8cff"];
var r2 = (n) => Math.round(n * 100) / 100;
var freshInv = () => ({ tasks: [], tdone: [], tcur: -1, tbeginAt: 0, calls: CFG.EMERGENCY_CALLS, gun: false, ammo: 0, medkit: 0, drink: 0, boostUntil: 0, staggerUntil: 0, lastShoot: 0, lastHeal: 0, shots: 0, sub: "", trap: 0, flash: 0, lastTool: 0, killReadyAt: 0, sabAt: { bo: 0, jam: 0, vent: 0 }, stuns: 0, sabs: 0, hits: 0 });
var num = (v, d = 0) => typeof v === "number" && Number.isFinite(v) ? v : d;
var Game = class _Game {
  constructor(code, io) {
    this.code = code;
    this.io = io;
    this.players = /* @__PURE__ */ new Map();
    this.nextId = 1;
    this.hostId = null;
    this.phase = "lobby";
    this.phaseEnd = 0;
    this.seed = 0;
    this.layout = null;
    this.fuseState = [];
    this.exitOpen = false;
    this.monsterId = null;
    this.initialSurvivors = 0;
    this.startedAt = 0;
    this.result = null;
    this.theme = "random";
    this.themeUsed = "backrooms";
    this.taken = /* @__PURE__ */ new Set();
    this.monsterHp = CFG.MONSTER_HP;
    this.meeting = null;
    this.lastMeetingEnd = 0;
    this.bodies = /* @__PURE__ */ new Map();
    this.gone = /* @__PURE__ */ new Set();
    this.lastProg = "";
    this.traps = [];
    this.trapSeq = 1;
    this.blackoutUntil = 0;
    this.finale = false;
    this.nextEventAt = 0;
  }
  // ───── 유틸 ─────
  send(id, msg) {
    this.io.send(id, msg);
  }
  broadcast(msg, exceptId = null, filter = null) {
    for (const p of this.players.values()) {
      if (p.id === exceptId || !p.connected) continue;
      if (filter && !filter(p)) continue;
      this.io.send(p.id, msg);
    }
  }
  isGhost(p) {
    return p.left || !p.alive || p.escaped;
  }
  publicPlayer(p) {
    return { id: p.id, name: p.name, color: p.color, connected: p.connected };
  }
  lobbyMsg() {
    return { t: "lobby", code: this.code, host: this.hostId, phase: this.phase, theme: this.theme, players: [...this.players.values()].map((p) => this.publicPlayer(p)) };
  }
  connectedCount() {
    let n = 0;
    for (const p of this.players.values()) if (p.connected) n++;
    return n;
  }
  // ───── 접속 / 퇴장 ─────
  join({ name, token }, now) {
    name = String(name || "").replace(/[\u0000-\u001f<>]/g, "").trim().slice(0, 12) || "플레이어";
    token = typeof token === "string" ? token.slice(0, 64) : "";
    if (token) {
      for (const p2 of this.players.values()) {
        if (p2.token === token) {
          p2.connected = true;
          p2.discAt = 0;
          p2.name = name;
          return { ok: true, id: p2.id, reconnect: true };
        }
      }
    }
    if (this.phase !== "lobby") return { ok: false, reason: "inprogress" };
    if (this.players.size >= CFG.MAX_PLAYERS) return { ok: false, reason: "full" };
    const used = new Set([...this.players.values()].map((p2) => p2.color));
    const color = COLORS.find((c) => !used.has(c)) || COLORS[this.players.size % COLORS.length];
    const id = "p" + this.nextId++;
    const p = {
      id,
      token: token || id + Math.random().toString(36).slice(2),
      name,
      color,
      connected: true,
      discAt: 0,
      left: false,
      x: 0,
      z: 0,
      ry: 0,
      pt: 0,
      a: 0,
      f: 0,
      lastPos: 0,
      role: "survivor",
      alive: true,
      escaped: false,
      hp: CFG.SURVIVOR_HP,
      repairLast: 0,
      lastAttack: 0,
      lastChat: 0,
      tfUntil: 0,
      tfReadyAt: 0,
      kills: 0,
      fuseWork: 0,
      ...freshInv()
    };
    this.players.set(id, p);
    if (!this.hostId) this.hostId = id;
    return { ok: true, id, reconnect: false, token: p.token };
  }
  disconnect(id, now) {
    const p = this.players.get(id);
    if (!p) return;
    p.connected = false;
    p.discAt = now;
    if (this.phase === "lobby" || this.phase === "ended") {
      this.players.delete(id);
      this.fixHost();
      this.broadcast(this.lobbyMsg());
    }
  }
  fixHost() {
    if (this.hostId && this.players.has(this.hostId) && this.players.get(this.hostId).connected) return;
    this.hostId = null;
    for (const p of this.players.values()) if (p.connected) {
      this.hostId = p.id;
      break;
    }
  }
  // ───── 시작 ─────
  start(id, now) {
    if (id !== this.hostId) return { ok: false, reason: "host_only" };
    if (this.phase !== "lobby") return { ok: false, reason: "busy" };
    const list = [...this.players.values()].filter((p) => p.connected);
    if (list.length < CFG.MIN_PLAYERS) return { ok: false, reason: "need_players" };
    for (const p of [...this.players.values()]) if (!p.connected) this.players.delete(p.id);
    this.seed = Math.floor(Math.random() * 2147483646) + 1 >>> 0;
    this.themeUsed = THEME_KEYS.includes(this.theme) ? this.theme : THEME_KEYS[Math.floor(Math.random() * THEME_KEYS.length)];
    this.layout = generate(this.seed, { theme: this.themeUsed });
    this.taken = /* @__PURE__ */ new Set();
    this.monsterHp = CFG.MONSTER_HP;
    this.fuseState = this.layout.fuses.map((f) => ({ id: f.id, progress: 0, done: false, lastSent: 0, lastPing: 0 }));
    this.exitOpen = false;
    this.result = null;
    const ids = [...this.players.keys()];
    this.monsterId = ids[Math.floor(Math.random() * ids.length)];
    this.initialSurvivors = ids.length - 1;
    ids.forEach((pid, i) => {
      const p = this.players.get(pid);
      const sp = this.layout.spawns[i % this.layout.spawns.length];
      Object.assign(p, {
        x: sp.x,
        z: sp.z,
        ry: 0,
        pt: 0,
        a: 0,
        f: 0,
        lastPos: now,
        role: pid === this.monsterId ? "monster" : "survivor",
        alive: true,
        escaped: false,
        left: false,
        hp: CFG.SURVIVOR_HP,
        repairLast: 0,
        lastAttack: 0,
        tfUntil: 0,
        tfReadyAt: 0,
        kills: 0,
        fuseWork: 0,
        ...freshInv()
      });
    });
    this.meeting = null;
    this.lastMeetingEnd = 0;
    this.lastProg = "";
    this.bodies = /* @__PURE__ */ new Map();
    this.gone = /* @__PURE__ */ new Set();
    this.traps = [];
    this.trapSeq = 1;
    this.blackoutUntil = 0;
    this.finale = false;
    this.nextEventAt = 0;
    {
      const sv = ids.filter((i) => i !== this.monsterId);
      for (let i = sv.length - 1; i > 0; i--) {
        const j = Math.floor(Math.random() * (i + 1));
        [sv[i], sv[j]] = [sv[j], sv[i]];
      }
      const subs = ["guard", "medic", "detective"], n = Math.min(3, Math.max(0, sv.length - 1));
      sv.forEach((pid, k) => {
        const q = this.players.get(pid);
        q.sub = k < n ? subs[k] : "";
        q.trap = CFG.TRAP_START;
        q.flash = CFG.FLASH_START;
        if (q.sub === "guard") {
          q.gun = true;
          q.ammo = CFG.PISTOL_MAG;
        }
        if (q.sub === "medic") q.medkit = CFG.MEDKIT_MAX;
      });
    }
    const stIds = this.layout.tasks.map((t) => t.id);
    for (const p of this.players.values()) {
      const pool = stIds.slice();
      for (let i = pool.length - 1; i > 0; i--) {
        const j = Math.floor(Math.random() * (i + 1));
        [pool[i], pool[j]] = [pool[j], pool[i]];
      }
      p.tasks = pool.slice(0, Math.min(CFG.TASKS_PER_PLAYER, pool.length));
    }
    this.phase = "countdown";
    this.phaseEnd = now + CFG.COUNTDOWN_MS;
    for (const p of this.players.values()) this.send(p.id, this.startMsg(p.id, now));
    return { ok: true };
  }
  startMsg(id, now) {
    const p = this.players.get(id);
    const L = this.layout;
    return {
      t: "start",
      seed: this.seed,
      theme: this.themeUsed,
      taken: [...this.taken],
      inv: this.invOf(p),
      mhp: this.monsterHp,
      role: p.role,
      sub: p.sub || "",
      me: id,
      phase: this.phase,
      remaining: Math.max(0, this.phaseEnd - now),
      cfg: { monsterHp: CFG.MONSTER_HP, boostMs: CFG.BOOST_MS, boostMult: CFG.BOOST_MULT, staggerMs: CFG.STAGGER_MS, shootCd: CFG.SHOOT_CD_MS, tfFirst: CFG.TF_FIRST_MS, tfDur: CFG.TF_DUR_MS, tfCd: CFG.TF_CD_MS, atkCd: CFG.ATTACK_CD_MS, killCd: CFG.KILL_CD_MS, sabCd: { bo: CFG.BLACKOUT_CD_MS, jam: CFG.JAM_CD_MS, vent: CFG.VENT_CD_MS }, hp: CFG.SURVIVOR_HP, repairS: CFG.REPAIR_S, need: Math.ceil(this.initialSurvivors / 2), survivors: this.initialSurvivors },
      cfg2: { discussMs: CFG.MEET_DISCUSS_MS, voteMs: CFG.MEET_VOTE_MS, execMs: CFG.EXEC_MS },
      fuses: L.fuses.map((f, i) => ({ id: f.id, x: r2(f.x), z: r2(f.z), nx: f.nx, nz: f.nz, p: r2(this.fuseState[i].progress), done: this.fuseState[i].done })),
      exit: { x: r2(L.exit.x), z: r2(L.exit.z), open: this.exitOpen },
      players: [...this.players.values()].map((q) => ({
        id: q.id,
        name: q.name,
        color: q.color,
        x: r2(q.x),
        z: r2(q.z),
        r: r2(q.ry),
        alive: q.alive,
        escaped: q.escaped,
        left: q.left,
        hp: q.hp,
        tf: q.tfUntil > now ? q.tfUntil - now : 0,
        stag: q.staggerUntil > now ? q.staggerUntil - now : 0,
        boost: q.boostUntil > now ? q.boostUntil - now : 0,
        gun: q.gun
      })),
      tfReadyIn: p.role === "monster" ? Math.max(0, p.tfReadyAt - now) : 0,
      atkIn: p.role === "monster" ? Math.max(0, p.killReadyAt - now) : 0,
      sabIn: p.role === "monster" ? { bo: Math.max(0, p.sabAt.bo - now), jam: Math.max(0, p.sabAt.jam - now), vent: Math.max(0, p.sabAt.vent - now) } : null,
      tasks: p.tasks.map((tid) => ({ id: tid, done: p.tdone.includes(tid) })),
      prog: this.taskProgress(),
      calls: p.calls,
      meeting: this.meetingMsg(now),
      bodies: [...this.bodies].map(([bid, b]) => ({ id: bid, x: b.x, z: b.z })),
      gone: [...this.gone],
      blackout: Math.max(0, this.blackoutUntil - now),
      finale: this.finale,
      traps: p.role === "monster" ? [] : this.traps.map((t) => ({ id: t.id, x: t.x, z: t.z }))
    };
  }
  // ───── 시간 흐름 ─────
  tick(now) {
    if (this.meeting && this.phase === "playing") {
      this.advanceMeeting(now);
    }
    if (this.phase === "playing" && !this.meeting) {
      if (this.nextEventAt && now >= this.nextEventAt) this.runEvent(now);
      for (const p of this.players.values()) {
        if (p.role === "monster" && p.tfUntil && p.tfUntil <= now) {
          p.tfUntil = 0;
          this.broadcast({ t: "tf", id: p.id, on: false });
        }
      }
      for (const p of this.players.values()) {
        if (!p.connected && !p.left && p.discAt && now - p.discAt >= CFG.DISCONNECT_GRACE_MS) this.markLeft(p, now);
      }
    }
    if (this.phase === "countdown" && now >= this.phaseEnd) {
      this.phase = "playing";
      this.startedAt = now;
      this.phaseEnd = now + CFG.GAME_MS;
      const m = this.players.get(this.monsterId);
      if (m) {
        m.tfReadyAt = now + CFG.TF_FIRST_MS;
        m.killReadyAt = 0;
      }
      this.nextEventAt = now + CFG.EVENT_FIRST_MS;
      for (const p of this.players.values()) p.lastPos = now;
      this.broadcast({ t: "go", remaining: CFG.GAME_MS });
    } else if (this.phase === "playing" && !this.meeting && now >= this.phaseEnd) {
      this.finishByTimeout(now);
    } else if (this.phase === "ended" && now >= this.phaseEnd) {
      this.resetToLobby();
    }
  }
  // 다음에 깨어나야 하는 시각 (없으면 null)
  nextWake(now) {
    let t = null;
    const min = (v) => {
      if (v > 0 && (t === null || v < t)) t = v;
    };
    if (this.phase === "countdown" || this.phase === "playing" && !this.meeting || this.phase === "ended") min(this.phaseEnd);
    if (this.phase === "playing" && this.meeting) min(this.meeting.until);
    if (this.phase === "playing" && !this.meeting) {
      for (const p of this.players.values()) {
        if (p.role === "monster" && p.tfUntil) min(p.tfUntil);
        if (this.nextEventAt) min(this.nextEventAt);
        if (!p.connected && !p.left && p.discAt) min(p.discAt + CFG.DISCONNECT_GRACE_MS);
      }
    }
    return t === null ? null : Math.max(t, now + 50);
  }
  markLeft(p, now) {
    p.left = true;
    p.alive = false;
    this.broadcast({ t: "left", id: p.id });
    this.fixHost();
    this.checkEnd(now);
  }
  resetToLobby() {
    this.phase = "lobby";
    this.layout = null;
    this.meeting = null;
    this.traps = [];
    this.blackoutUntil = 0;
    this.finale = false;
    this.nextEventAt = 0;
    this.taken = /* @__PURE__ */ new Set();
    for (const p of [...this.players.values()]) {
      if (!p.connected || p.left) {
        this.players.delete(p.id);
        continue;
      }
      Object.assign(p, { role: "survivor", alive: true, escaped: false, hp: CFG.SURVIVOR_HP, tfUntil: 0, tfReadyAt: 0, kills: 0, fuseWork: 0, ...freshInv() });
    }
    this.monsterId = null;
    this.fixHost();
    this.broadcast(this.lobbyMsg());
  }
  // ───── 위치 ─────
  onPos(id, m, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || this.meeting || this.isGhost(p)) return;
    const dtMs = now - p.lastPos;
    if (dtMs < CFG.POS_MIN_INTERVAL_MS) return;
    const x = num(m.x, p.x), z = num(m.z, p.z);
    const L = this.layout;
    const maxDist = CFG.MAX_SPEED * (p.boostUntil > now ? CFG.BOOST_MULT : 1) * (Math.min(dtMs, 2e3) / 1e3) + 1.2;
    if (Math.hypot(x - p.x, z - p.z) > maxDist || x < -1 || z < -1 || x > L.width + 1 || z > L.depth + 1) {
      this.send(id, { t: "tp", x: r2(p.x), z: r2(p.z) });
      p.lastPos = now;
      return;
    }
    p.x = x;
    p.z = z;
    p.ry = num(m.r, p.ry);
    if (p.role === "monster" && this.traps.length) this.checkTraps(p, now);
    p.pt = Math.max(-1.5, Math.min(1.5, num(m.pt, 0)));
    p.a = m.a === 2 ? 2 : m.a === 1 ? 1 : 0;
    p.f = m.f ? 1 : 0;
    p.lastPos = now;
    this.broadcast({ t: "p", i: id, x: r2(x), z: r2(z), r: r2(p.ry), pt: r2(p.pt), a: p.a, f: p.f }, id);
  }
  // ───── 퓨즈 수리 ─────
  onRepair(id, fuseId, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || this.meeting || p.role !== "survivor" || this.isGhost(p)) return;
    const fs = this.fuseState[fuseId | 0];
    const fz = this.layout.fuses[fuseId | 0];
    if (!fs || fs.done) return;
    if (Math.hypot(p.x - fz.x, p.z - fz.z) > FUSE_RANGE + CFG.FUSE_RANGE_TOL) return;
    let dt = now - p.repairLast;
    if (!p.repairLast || dt > 1500) dt = 400;
    dt = Math.min(dt, 750);
    p.repairLast = now;
    p.fuseWork += dt;
    fs.progress = Math.min(1, fs.progress + dt / 1e3 / CFG.REPAIR_S);
    const done = fs.progress >= 1;
    if (done) fs.done = true;
    if (done || fs.progress - fs.lastSent >= 0.03) {
      fs.lastSent = fs.progress;
      this.broadcast({ t: "fuse", id: fs.id, p: r2(fs.progress), done, by: id });
    }
    if (!done && now - fs.lastPing >= CFG.PING_EVERY_MS) {
      fs.lastPing = now;
      this.send(this.monsterId, { t: "ping", x: r2(fz.x), z: r2(fz.z) });
    }
    if (done && this.fuseState.every((f) => f.done)) {
      this.exitOpen = true;
      this.broadcast({ t: "exit" });
      this.startFinale(now);
    }
  }
  // ───── 괴물 ─────
  onTransform(id, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || this.meeting || p.role !== "monster" || this.isGhost(p)) return;
    if (p.tfUntil > now || now < p.tfReadyAt || p.staggerUntil > now) return;
    p.tfUntil = now + CFG.TF_DUR_MS;
    p.tfReadyAt = p.tfUntil + CFG.TF_CD_MS;
    this.broadcast({ t: "tf", id, on: true, dur: CFG.TF_DUR_MS });
  }
  onUntransform(id, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || p.role !== "monster" || p.tfUntil <= now) return;
    p.tfUntil = 0;
    p.tfReadyAt = now + CFG.TF_CD_MS;
    this.broadcast({ t: "tf", id, on: false });
    this.send(id, { t: "tfcd", ms: CFG.TF_CD_MS });
  }
  onAttack(id, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || this.meeting || p.role !== "monster" || this.isGhost(p)) return;
    if (p.tfUntil <= now || p.staggerUntil > now) return;
    if (now < p.killReadyAt - 80) return;
    p.lastAttack = now;
    this.broadcast({ t: "atk", id });
    const fx = -Math.sin(p.ry), fz = -Math.cos(p.ry);
    let target = null, best = 1e9;
    for (const q of this.players.values()) {
      if (q.role !== "survivor" || this.isGhost(q)) continue;
      const dx = q.x - p.x, dz = q.z - p.z, d = Math.hypot(dx, dz);
      if (d > CFG.ATTACK_RANGE + 0.5) continue;
      if (d > 0.6 && (dx * fx + dz * fz) / d < 0.2) continue;
      if (d < best) {
        best = d;
        target = q;
      }
    }
    if (!target) {
      p.killReadyAt = now + CFG.ATTACK_CD_MS;
      return;
    }
    const kcd = this.finale ? CFG.FINALE_KILL_CD_MS : CFG.KILL_CD_MS;
    p.killReadyAt = now + kcd;
    p.hits++;
    this.send(id, { t: "atkcd", ms: kcd });
    target.hp -= 1;
    this.broadcast({ t: "hit", id: target.id, hp: Math.max(0, target.hp), by: id });
    if (target.hp <= 0) {
      target.alive = false;
      p.kills++;
      this.bodies.set(target.id, { x: r2(target.x), z: r2(target.z), by: id, at: now });
      this.broadcast({ t: "dead", id: target.id, by: id, x: r2(target.x), z: r2(target.z), r: r2(target.ry) });
      this.checkEnd(now);
    }
  }
  // ───── 괴물 기절 / 함정 / 섬광탄 ─────
  stunMonster(m, ms, now, by, kind) {
    m.staggerUntil = Math.max(m.staggerUntil, now + ms);
    if (m.tfUntil > now) {
      m.tfUntil = 0;
      m.tfReadyAt = now + CFG.TF_CD_MS;
      this.broadcast({ t: "tf", id: m.id, on: false });
    }
    const q = this.players.get(by);
    if (q) q.stuns++;
    this.broadcast({ t: "stun", id: m.id, ms, kind, by });
  }
  checkTraps(m, now) {
    if (m.staggerUntil > now) return;
    for (let i = 0; i < this.traps.length; i++) {
      const t = this.traps[i];
      if (Math.hypot(m.x - t.x, m.z - t.z) <= CFG.TRAP_R) {
        this.traps.splice(i, 1);
        this.broadcast({ t: "trapgone", id: t.id, fired: true, x: t.x, z: t.z });
        this.stunMonster(m, CFG.TRAP_STUN_MS, now, t.by, "trap");
        return;
      }
    }
  }
  onTrap(id, now) {
    const p = this.players.get(id);
    if (!this.canAct(p) || p.role !== "survivor" || p.trap <= 0 || now - p.lastTool < CFG.TOOL_CD_MS) return;
    if (this.traps.filter((t2) => t2.by === id).length >= 3) {
      this.send(id, { t: "full", type: "trap" });
      return;
    }
    p.lastTool = now;
    p.trap--;
    const t = { id: this.trapSeq++, x: r2(p.x), z: r2(p.z), by: id };
    this.traps.push(t);
    this.broadcast({ t: "trap", id: t.id, x: t.x, z: t.z, by: id }, null, (q) => q.role !== "monster");
    this.sendInv(p);
  }
  onFlash(id, m, now) {
    const p = this.players.get(id);
    if (!this.canAct(p) || p.role !== "survivor" || p.flash <= 0 || now - p.lastTool < CFG.TOOL_CD_MS) return;
    p.lastTool = now;
    p.flash--;
    if (typeof m.r === "number" && Number.isFinite(m.r)) p.ry = m.r;
    const fx = p.x - Math.sin(p.ry) * 3, fz = p.z - Math.cos(p.ry) * 3;
    this.broadcast({ t: "flashnade", x: r2(fx), z: r2(fz), by: id });
    const mon = this.players.get(this.monsterId);
    if (mon && !this.isGhost(mon)) {
      const d = Math.hypot(mon.x - fx, mon.z - fz);
      if (d <= CFG.FLASH_RANGE && segmentBlock(this.layout, fx, fz, mon.x, mon.z) >= 0.999) this.stunMonster(mon, CFG.FLASH_STUN_MS, now, id, "flash");
    }
    this.sendInv(p);
  }
  // ───── 괴물 사보타주 ─────
  onSabotage(id, kind, now) {
    const p = this.players.get(id);
    if (!this.canAct(p) || p.role !== "monster" || p.staggerUntil > now) return;
    const cds = { bo: CFG.BLACKOUT_CD_MS, jam: CFG.JAM_CD_MS, vent: CFG.VENT_CD_MS };
    if (!(kind in cds)) return;
    if (now < p.sabAt[kind]) return;
    if (kind === "bo") {
      this.blackoutUntil = now + CFG.BLACKOUT_MS;
      this.broadcast({ t: "blackout", ms: CFG.BLACKOUT_MS, by: "monster" });
    } else if (kind === "jam") {
      let best = null, bd = CFG.JAM_RANGE;
      for (const f of this.fuseState) {
        if (f.done || f.progress <= 0) continue;
        const L = this.layout.fuses[f.id], d = Math.hypot(L.x - p.x, L.z - p.z);
        if (d < bd) {
          bd = d;
          best = f;
        }
      }
      if (!best) {
        this.send(id, { t: "sabfail", k: kind });
        return;
      }
      best.progress = Math.max(0, best.progress - CFG.JAM_AMOUNT);
      best.lastSent = best.progress;
      this.broadcast({ t: "fuse", id: best.id, p: r2(best.progress), done: false, by: -1, jam: true });
    } else if (kind === "vent") {
      if (p.tfUntil > now) {
        this.send(id, { t: "sabfail", k: kind, why: "tf" });
        return;
      }
      const L = this.layout, pts = [];
      for (const q of L.tasks) pts.push({ x: q.x + (q.nx || 0) * 0.9, z: q.z + (q.nz || 0) * 0.9 });
      for (const q of L.fuses) pts.push({ x: q.x + (q.nx || 0) * 0.9, z: q.z + (q.nz || 0) * 0.9 });
      const far = pts.filter((q) => Math.hypot(q.x - p.x, q.z - p.z) > 10);
      const dest = far.length ? far[Math.floor(Math.random() * far.length)] : null;
      if (!dest) {
        this.send(id, { t: "sabfail", k: kind });
        return;
      }
      const ox = p.x, oz = p.z;
      p.x = r2(dest.x);
      p.z = r2(dest.z);
      p.lastPos = now;
      this.send(id, { t: "tp", x: p.x, z: p.z });
      this.broadcast({ t: "vent", id, x: r2(ox), z: r2(oz), nx: p.x, nz: p.z });
    }
    p.sabAt[kind] = now + cds[kind];
    p.sabs++;
    this.send(id, { t: "sabcd", k: kind, ms: cds[kind] });
  }
  // ───── 막판 추격전 / 랜덤 이벤트 ─────
  startFinale(now) {
    if (this.finale) return;
    this.finale = true;
    this.phaseEnd = Math.min(this.phaseEnd, now + CFG.FINALE_MS);
    const m = this.players.get(this.monsterId);
    if (m) {
      m.tfReadyAt = Math.min(m.tfReadyAt, now);
      m.killReadyAt = Math.min(m.killReadyAt, now + 3e3);
      for (const k in m.sabAt) m.sabAt[k] = Math.min(m.sabAt[k], now + 5e3);
    }
    this.broadcast({ t: "finale", remaining: Math.max(0, this.phaseEnd - now) });
  }
  runEvent(now) {
    this.nextEventAt = now + CFG.EVENT_MIN_MS + Math.floor(Math.random() * (CFG.EVENT_MAX_MS - CFG.EVENT_MIN_MS));
    const kinds = ["blackout", "supply", "adrenaline"];
    const k = kinds[Math.floor(Math.random() * kinds.length)];
    if (k === "blackout") {
      this.blackoutUntil = now + CFG.EVENT_BLACKOUT_MS;
      this.broadcast({ t: "evt", k, ms: CFG.EVENT_BLACKOUT_MS });
      this.broadcast({ t: "blackout", ms: CFG.EVENT_BLACKOUT_MS, by: "event" });
    } else if (k === "supply") {
      this.broadcast({ t: "evt", k });
      for (const p of this.players.values()) {
        if (p.role !== "survivor" || this.isGhost(p)) continue;
        p.trap = Math.min(CFG.TOOL_MAX, p.trap + 1);
        p.flash = Math.min(CFG.TOOL_MAX, p.flash + 1);
        if (p.gun) p.ammo = Math.min(CFG.AMMO_MAX, p.ammo + 2);
        this.sendInv(p);
      }
    } else {
      this.broadcast({ t: "evt", k, ms: CFG.EVENT_BOOST_MS });
      for (const p of this.players.values()) {
        if (p.role !== "survivor" || this.isGhost(p)) continue;
        p.boostUntil = Math.max(p.boostUntil, now + CFG.EVENT_BOOST_MS);
        this.send(p.id, { t: "boost", ms: CFG.EVENT_BOOST_MS });
      }
    }
  }
  // ───── 아이템 / 총 ─────
  invOf(p) {
    return { gun: !!p.gun, ammo: p.ammo | 0, medkit: p.medkit | 0, drink: p.drink | 0, trap: p.trap | 0, flash: p.flash | 0, hp: p.hp };
  }
  sendInv(p) {
    this.send(p.id, { t: "inv", ...this.invOf(p) });
  }
  canAct(p) {
    return p && this.phase === "playing" && !this.meeting && !this.isGhost(p);
  }
  onTheme(id, v) {
    if (id !== this.hostId || this.phase !== "lobby") return;
    if (v !== "random" && !THEME_KEYS.includes(v)) return;
    this.theme = v;
    this.broadcast(this.lobbyMsg());
  }
  onPick(id, itemId, now) {
    const p = this.players.get(id);
    if (!this.canAct(p) || p.role !== "survivor") return;
    const it = this.layout.items[itemId | 0];
    if (!it || it.id !== (itemId | 0) || this.taken.has(it.id)) return;
    if (Math.hypot(p.x - it.x, p.z - it.z) > ITEM_RANGE + 0.9) return;
    let ok = true;
    if (it.type === "medkit") {
      if (p.medkit >= CFG.MEDKIT_MAX) ok = false;
      else p.medkit++;
    } else if (it.type === "drink") {
      if (p.drink >= CFG.DRINK_MAX) ok = false;
      else p.drink++;
    } else if (it.type === "ammo") {
      if (p.ammo >= CFG.AMMO_MAX) ok = false;
      else p.ammo = Math.min(CFG.AMMO_MAX, p.ammo + CFG.AMMO_PACK);
    } else if (it.type === "pistol") {
      p.ammo = Math.min(CFG.AMMO_MAX, p.ammo + (p.gun ? CFG.AMMO_PACK : CFG.PISTOL_MAG));
      p.gun = true;
    } else ok = false;
    if (!ok) {
      this.send(id, { t: "full", type: it.type });
      return;
    }
    this.taken.add(it.id);
    this.broadcast({ t: "got", i: it.id, by: id, type: it.type });
    this.sendInv(p);
  }
  onHeal(id, now) {
    const p = this.players.get(id);
    if (!this.canAct(p) || p.role !== "survivor" || p.medkit <= 0) return;
    if (now - p.lastHeal < CFG.HEAL_CD_MS) return;
    let who = p;
    if (p.hp >= CFG.SURVIVOR_HP) {
      if (p.sub !== "medic") return;
      who = null;
      let bd = 2.6;
      for (const q of this.players.values()) {
        if (q.id === id || q.role !== "survivor" || this.isGhost(q) || q.hp >= CFG.SURVIVOR_HP) continue;
        const d = Math.hypot(q.x - p.x, q.z - p.z);
        if (d < bd) {
          bd = d;
          who = q;
        }
      }
      if (!who) return;
    }
    p.lastHeal = now;
    p.medkit--;
    who.hp = CFG.SURVIVOR_HP;
    this.broadcast({ t: "healed", id: who.id, hp: who.hp, by: id });
    this.sendInv(p);
    if (who !== p) this.sendInv(who);
  }
  onDrink(id, now) {
    const p = this.players.get(id);
    if (!this.canAct(p) || p.role !== "survivor" || p.drink <= 0 || p.boostUntil > now) return;
    p.drink--;
    p.boostUntil = now + CFG.BOOST_MS;
    this.send(id, { t: "boost", ms: CFG.BOOST_MS });
    this.broadcast({ t: "drank", id }, id);
    this.sendInv(p);
  }
  onShoot(id, m, now) {
    const p = this.players.get(id);
    if (!this.canAct(p) || p.role !== "survivor" || !p.gun || p.ammo <= 0) return;
    if (now - p.lastShoot < CFG.SHOOT_CD_MS - 80) return;
    p.lastShoot = now;
    p.ammo--;
    if (typeof m.r === "number" && Number.isFinite(m.r)) p.ry = m.r;
    const dx = -Math.sin(p.ry), dz = -Math.cos(p.ry);
    const L = this.layout;
    const ox = p.x, oz = p.z;
    const tWall = segmentBlock(L, ox, oz, ox + dx * CFG.SHOOT_RANGE, oz + dz * CFG.SHOOT_RANGE) * CFG.SHOOT_RANGE;
    let target = null, bestT = tWall;
    for (const q of this.players.values()) {
      if (q.id === id || this.isGhost(q)) continue;
      if (q.role === "survivor" && !CFG.FRIENDLY_FIRE) continue;
      const rx = q.x - ox, rz = q.z - oz;
      const along = rx * dx + rz * dz;
      if (along < 0.3 || along > bestT) continue;
      const perp = Math.abs(rx * dz - rz * dx);
      if (perp > CFG.SHOT_RADIUS) continue;
      bestT = along;
      target = q;
    }
    const end = { x: r2(ox + dx * bestT), z: r2(oz + dz * bestT) };
    this.broadcast({ t: "shot", id, x: r2(ox), z: r2(oz), ex: end.x, ez: end.z, hit: target ? target.id : null });
    this.sendInv(p);
    if (!target) return;
    if (target.role === "monster") {
      this.monsterHp = Math.max(0, this.monsterHp - 1);
      target.staggerUntil = now + CFG.STAGGER_MS;
      if (target.tfUntil > now) {
        target.tfUntil = 0;
        target.tfReadyAt = now + CFG.TF_CD_MS;
        this.broadcast({ t: "tf", id: target.id, on: false });
      }
      this.broadcast({ t: "mhit", id: target.id, hp: this.monsterHp, by: id, ms: CFG.STAGGER_MS });
      if (this.monsterHp <= 0) this.endGame("survivors", "monster_down", now);
    } else {
      target.hp -= 1;
      this.broadcast({ t: "hit", id: target.id, hp: Math.max(0, target.hp), by: id });
      this.sendInv(target);
      if (target.hp <= 0) {
        target.alive = false;
        p.kills++;
        this.bodies.set(target.id, { x: r2(target.x), z: r2(target.z), by: id, at: now });
        this.broadcast({ t: "dead", id: target.id, by: id, x: r2(target.x), z: r2(target.z), r: r2(target.ry) });
        this.checkEnd(now);
      }
    }
  }
  // ───── 미션 ─────
  isTaskSurvivor(p) {
    return p.role === "survivor" && p.alive && !p.left;
  }
  taskProgress() {
    let done = 0, total = 0;
    for (const p of this.players.values()) {
      if (!this.isTaskSurvivor(p)) continue;
      total += p.tasks.length;
      done += p.tdone.length;
    }
    return { done, total };
  }
  // 진행도가 바뀌었으면 모두에게 알림. 100% 이면 true
  pushProgress() {
    const pr = this.taskProgress();
    const key = pr.done + "/" + pr.total;
    if (key !== this.lastProg) {
      this.lastProg = key;
      this.broadcast({ t: "tp2", ...pr });
    }
    return pr.total > 0 && pr.done >= pr.total;
  }
  taskInRange(p, st) {
    return Math.hypot(p.x - st.x, p.z - st.z) <= TASK_RANGE + CFG.TASK_RANGE_TOL;
  }
  onTaskBegin(id, tid, now) {
    const p = this.players.get(id);
    if (!this.canAct(p)) return;
    tid |= 0;
    const st = this.layout.tasks[tid];
    if (!st || !p.tasks.includes(tid) || p.tdone.includes(tid) || !this.taskInRange(p, st)) return;
    p.tcur = tid;
    p.tbeginAt = now;
  }
  onTaskDone(id, tid, now) {
    const p = this.players.get(id);
    if (!this.canAct(p)) return;
    tid |= 0;
    const st = this.layout.tasks[tid];
    if (!st || p.tcur !== tid || !p.tasks.includes(tid) || p.tdone.includes(tid)) return;
    if (!this.taskInRange(p, st)) return;
    const need = (CFG.TASK_MIN_MS[st.type] || 2e3) - CFG.TASK_TOL_MS;
    if (now - p.tbeginAt < need) return;
    p.tcur = -1;
    p.tdone.push(tid);
    this.send(id, { t: "tok", i: tid });
    if (p.role === "monster") return;
    if (this.pushProgress()) this.endGame("survivors", "tasks", now);
  }
  // ───── 긴급 회의 ─────
  meetingMsg(now) {
    const m = this.meeting;
    if (!m) return null;
    return { mode: m.mode, remaining: Math.max(0, m.until - now), caller: m.caller, seats: m.seats, voters: m.voters, voted: Object.keys(m.votes), exec: m.exec || null, result: m.result || null, body: m.body || null, gone: [...this.gone], skipn: (m.skipd || []).length, skipNeed: Math.floor(m.voters.length / 2) + 1, skipd: m.skipd || [] };
  }
  eligible(p) {
    return p.alive && !p.left && !p.escaped;
  }
  onCallMeeting(id, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || this.meeting || !this.eligible(p) || p.calls <= 0) return;
    if (now - this.startedAt < CFG.EMERGENCY_FIRST_MS) {
      this.send(id, { t: "meetno", why: "early", ms: CFG.EMERGENCY_FIRST_MS - (now - this.startedAt) });
      return;
    }
    if (this.lastMeetingEnd && now - this.lastMeetingEnd < CFG.MEETING_COOLDOWN_MS) {
      this.send(id, { t: "meetno", why: "cooldown", ms: CFG.MEETING_COOLDOWN_MS - (now - this.lastMeetingEnd) });
      return;
    }
    const M = this.layout.meeting;
    if (Math.hypot(p.x - M.x, p.z - M.z) > M.range + CFG.MEET_RANGE_TOL) return;
    p.calls--;
    this.beginMeeting(p, now, null);
  }
  // 시체 신고: 가까이 있으면 누구든(괴물 포함) 즉시 회의를 연다. 횟수/쿨다운 제한 없음
  onReport(id, bid, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || this.meeting || !this.eligible(p)) return;
    const b = this.bodies.get(bid);
    if (!b) return;
    if (Math.hypot(p.x - b.x, p.z - b.z) > CFG.REPORT_RANGE + CFG.REPORT_TOL) return;
    this.beginMeeting(p, now, bid);
  }
  detectiveClue(bodyId, now) {
    const b = this.bodies.get(bodyId);
    if (!b) return;
    const killer = this.players.get(b.by), vic = this.players.get(bodyId);
    const sec = Math.max(0, Math.round(((b.at || now) - this.startedAt) / 1e3));
    const text = `🔍 ${vic ? vic.name : "희생자"}의 사인 조사 — 범인의 이름은 ${killer ? [...killer.name].length : "?"}글자, 사망 시각은 게임 시작 ${Math.floor(sec / 60)}분 ${sec % 60}초 후`;
    for (const q of this.players.values()) if (q.sub === "detective" && q.connected) this.send(q.id, { t: "clue", text });
  }
  beginMeeting(p, now, bodyId) {
    if (bodyId != null) this.detectiveClue(bodyId, now);
    const id = p.id, M = this.layout.meeting;
    const voters = [...this.players.values()].filter((q) => this.eligible(q)).map((q) => q.id);
    const seats = {};
    voters.forEach((pid, i) => {
      seats[pid] = i;
      const q = this.players.get(pid), st = M.seats[i % M.seats.length];
      q.x = st.x;
      q.z = st.z;
      q.ry = st.r;
      q.pt = 0;
      q.lastPos = now;
      q.repairLast = 0;
      q.tcur = -1;
      if (q.role === "monster") {
        q.staggerUntil = 0;
        if (q.tfUntil) {
          q.tfUntil = 0;
          q.tfReadyAt = Math.max(q.tfReadyAt, now + CFG.TF_CD_MS);
        }
      }
    });
    for (const bid of this.bodies.keys()) this.gone.add(bid);
    this.bodies.clear();
    this.meeting = { mode: "discuss", startedAt: now, until: now + CFG.MEET_DISCUSS_MS, caller: id, votes: {}, seats, voters, body: bodyId, skipd: [] };
    this.broadcast({ t: "meeting", ...this.meetingMsg(now), callerName: p.name, bodyName: bodyId && this.players.get(bodyId) ? this.players.get(bodyId).name : null });
  }
  // 토론 건너뛰기: 살아 있는 사람 과반이 동의하면 바로 투표로 넘어감
  onSkipDiscuss(id, now) {
    const m = this.meeting, p = this.players.get(id);
    if (!m || m.mode !== "discuss" || !p || !m.voters.includes(id) || !this.eligible(p)) return;
    if (!m.skipd) m.skipd = [];
    if (m.skipd.includes(id)) return;
    m.skipd.push(id);
    const need = Math.floor(m.voters.length / 2) + 1;
    this.broadcast({ t: "skipd", id, n: m.skipd.length, need });
    if (m.skipd.length >= need) m.until = now;
  }
  onVote(id, target, now) {
    const m = this.meeting, p = this.players.get(id);
    if (!m || m.mode !== "vote" || !p || !m.voters.includes(id) || m.votes[id] !== void 0) return;
    if (target !== "skip") {
      if (target === id || !m.voters.includes(target)) return;
    }
    m.votes[id] = target;
    this.broadcast({ t: "voted", id });
    const waiting = m.voters.filter((v) => m.votes[v] === void 0 && this.players.get(v).connected);
    if (!waiting.length) m.until = now;
  }
  advanceMeeting(now) {
    for (let guard = 0; guard < 6 && this.meeting && now >= this.meeting.until; guard++) {
      const m = this.meeting;
      if (m.mode === "discuss") {
        m.mode = "vote";
        m.until = m.until + CFG.MEET_VOTE_MS;
        if (m.until < now) m.until = now + CFG.MEET_VOTE_MS;
        this.broadcast({ t: "mvote", remaining: m.until - now, voters: m.voters });
      } else if (m.mode === "vote") {
        const counts = {};
        let skips = 0;
        for (const v of m.voters) {
          const t = m.votes[v];
          if (t === void 0 || t === "skip") skips++;
          else counts[t] = (counts[t] || 0) + 1;
        }
        let top = null, topN = 0, tie = false;
        for (const [pid, n] of Object.entries(counts)) {
          if (n > topN) {
            top = pid;
            topN = n;
            tie = false;
          } else if (n === topN) tie = true;
        }
        const executed = top && !tie && topN > skips ? top : null;
        m.mode = "result";
        m.until = now + CFG.MEET_RESULT_MS;
        m.result = { counts, skips, executed };
        this.broadcast({ t: "mresult", counts, skips, executed, remaining: CFG.MEET_RESULT_MS });
      } else if (m.mode === "result") {
        if (m.result.executed) this.startExec(m.result.executed, now);
        else this.endMeeting(now);
      } else if (m.mode === "exec") {
        this.finishExec(now);
      } else break;
    }
  }
  startExec(victimId, now) {
    const m = this.meeting, v = this.players.get(victimId);
    const others = m.voters.filter((x) => x !== victimId && this.players.get(x) && this.eligible(this.players.get(x)));
    for (let i = others.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [others[i], others[j]] = [others[j], others[i]];
    }
    const holders = others.slice(0, 2);
    const shooter = others.length >= 3 ? others[2] : others[0] || null;
    const M = this.layout.meeting;
    const stage = { x: r2(M.x), z: r2(M.z + 5.4) };
    m.mode = "exec";
    m.until = now + CFG.EXEC_MS;
    m.exec = { victim: victimId, holders, shooter, role: v.role, stage, dur: CFG.EXEC_MS };
    this.broadcast({ t: "exec", ...m.exec, victimName: v.name });
  }
  finishExec(now) {
    const m = this.meeting, e = m.exec, v = this.players.get(e.victim);
    this.endMeeting(now);
    if (!v || this.phase !== "playing") return;
    v.alive = false;
    v.x = e.stage.x;
    v.z = e.stage.z;
    this.broadcast({ t: "dead", id: v.id, by: null, exec: true, role: v.role, x: r2(v.x), z: r2(v.z), r: 0 });
    if (v.role === "monster") return this.endGame("survivors", "monster_executed", now);
    this.checkEnd(now);
  }
  endMeeting(now) {
    const m = this.meeting;
    if (!m) return;
    const dur = Math.max(0, now - m.startedAt);
    this.phaseEnd += dur;
    if (this.nextEventAt) this.nextEventAt += dur;
    if (this.blackoutUntil) this.blackoutUntil += dur;
    for (const q of this.players.values()) if (q.role === "monster") {
      q.killReadyAt += dur;
      for (const k in q.sabAt) q.sabAt[k] += dur;
    }
    for (const p of this.players.values()) {
      if (p.role === "monster") p.tfReadyAt = Math.max(p.tfReadyAt + dur, now + 3e3);
      if (!p.connected && p.discAt) p.discAt += dur;
      p.lastPos = now;
    }
    this.meeting = null;
    this.lastMeetingEnd = now;
    this.broadcast({
      t: "mend",
      remaining: Math.max(0, this.phaseEnd - now),
      players: [...this.players.values()].filter((q) => this.eligible(q)).map((q) => ({ id: q.id, x: r2(q.x), z: r2(q.z), r: r2(q.ry) }))
    });
  }
  // ───── 탈출 ─────
  onEscape(id, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || this.meeting || p.role !== "survivor" || this.isGhost(p) || !this.exitOpen) return;
    const e = this.layout.exit;
    if (Math.hypot(p.x - e.x, p.z - e.z) > EXIT_RANGE + 0.9) return;
    p.escaped = true;
    this.broadcast({ t: "esc", id });
    this.checkEnd(now);
  }
  // ───── 채팅 ─────
  onChat(id, text, now) {
    const p = this.players.get(id);
    if (!p || typeof text !== "string") return;
    text = text.replace(/[\u0000-\u001f<>]/g, "").trim().slice(0, 80);
    if (!text || now - p.lastChat < 800) return;
    p.lastChat = now;
    const inGame = this.phase === "playing" || this.phase === "countdown";
    const ghost = inGame && this.isGhost(p);
    if (this.phase === "playing" && !ghost) {
      if (!this.meeting || this.meeting.mode === "exec") {
        this.send(id, { t: "nochat" });
        return;
      }
    }
    const msg = { t: "chat", id, name: p.name, text, ghost };
    this.broadcast(msg, null, ghost ? (q) => this.isGhost(q) : null);
  }
  // ───── 종료 판정 ─────
  checkEnd(now) {
    if (this.phase !== "playing") return;
    const m = this.players.get(this.monsterId);
    if (!m || m.left) return this.endGame("survivors", "monster_left", now);
    if (this.pushProgress()) return this.endGame("survivors", "tasks", now);
    let active = 0, escaped = 0;
    for (const p of this.players.values()) {
      if (p.role !== "survivor") continue;
      if (p.escaped) escaped++;
      else if (p.alive && !p.left) active++;
    }
    const need = Math.ceil(this.initialSurvivors / 2);
    if (active === 0) {
      return this.endGame(escaped >= need ? "survivors" : "monster", escaped >= need ? "escaped" : "caught", now);
    }
    if (escaped + active < need) return this.endGame("monster", "caught", now);
  }
  finishByTimeout(now) {
    let escaped = 0;
    for (const p of this.players.values()) if (p.role === "survivor" && p.escaped) escaped++;
    const need = Math.ceil(this.initialSurvivors / 2);
    this.endGame(escaped >= need ? "survivors" : "monster", "timeout", now);
  }
  endGame(winner, reason, now) {
    if (this.phase === "ended") return;
    this.phase = "ended";
    this.meeting = null;
    this.phaseEnd = now + CFG.END_MS;
    const m = this.players.get(this.monsterId);
    this.result = {
      t: "end",
      winner,
      reason,
      monster: m ? { id: m.id, name: m.name } : null,
      players: [...this.players.values()].map((p) => ({
        id: p.id,
        name: p.name,
        color: p.color,
        role: p.role,
        state: p.role === "monster" ? "monster" : p.escaped ? "escaped" : p.alive && !p.left ? "trapped" : "dead",
        kills: p.kills,
        fuseSec: Math.round(p.fuseWork / 1e3),
        tasks: p.tdone.length,
        sub: p.sub || "",
        stuns: p.stuns | 0,
        sabs: p.sabs | 0,
        hits: p.hits | 0,
        score: p.role === "monster" ? p.kills * 5 + p.sabs * 2 + p.hits : p.tdone.length * 3 + Math.round(p.fuseWork / 5e3) + (p.escaped ? 6 : 0) + p.stuns * 3
      })),
      mvp: null,
      time: Math.max(0, Math.round((now - this.startedAt) / 1e3)),
      next: CFG.END_MS
    };
    {
      let b = null;
      for (const q of this.result.players) if (!b || q.score > b.score) b = q;
      this.result.mvp = b && b.score > 0 ? b.id : null;
    }
    this.broadcast(this.result);
  }
  // ───── 저장/복원 (Durable Object 가 잠들었다 깨어도 이어가도록) ─────
  toJSON() {
    return {
      code: this.code,
      nextId: this.nextId,
      hostId: this.hostId,
      phase: this.phase,
      phaseEnd: this.phaseEnd,
      seed: this.seed,
      fuseState: this.fuseState,
      exitOpen: this.exitOpen,
      monsterId: this.monsterId,
      initialSurvivors: this.initialSurvivors,
      startedAt: this.startedAt,
      result: this.result,
      theme: this.theme,
      themeUsed: this.themeUsed,
      taken: [...this.taken],
      monsterHp: this.monsterHp,
      meeting: this.meeting,
      lastMeetingEnd: this.lastMeetingEnd,
      bodies: [...this.bodies],
      gone: [...this.gone],
      traps: this.traps,
      trapSeq: this.trapSeq,
      blackoutUntil: this.blackoutUntil,
      finale: this.finale,
      nextEventAt: this.nextEventAt,
      players: [...this.players.values()]
    };
  }
  static fromJSON(data, io) {
    const g = new _Game(data.code, io);
    Object.assign(g, {
      nextId: data.nextId,
      hostId: data.hostId,
      phase: data.phase,
      phaseEnd: data.phaseEnd,
      seed: data.seed,
      fuseState: data.fuseState || [],
      exitOpen: !!data.exitOpen,
      monsterId: data.monsterId,
      initialSurvivors: data.initialSurvivors || 0,
      startedAt: data.startedAt || 0,
      result: data.result || null,
      theme: data.theme || "random",
      themeUsed: data.themeUsed || "backrooms",
      taken: new Set(data.taken || []),
      monsterHp: typeof data.monsterHp === "number" ? data.monsterHp : CFG.MONSTER_HP,
      meeting: data.meeting || null,
      lastMeetingEnd: data.lastMeetingEnd || 0,
      bodies: new Map(data.bodies || []),
      gone: new Set(data.gone || []),
      traps: data.traps || [],
      trapSeq: data.trapSeq || 1,
      blackoutUntil: data.blackoutUntil || 0,
      finale: !!data.finale,
      nextEventAt: data.nextEventAt || 0
    });
    for (const p of data.players || []) {
      p.connected = false;
      p.discAt = 0;
      g.players.set(p.id, { ...freshInv(), ...p });
    }
    if (g.phase !== "lobby" && g.seed) g.layout = generate(g.seed, { theme: g.themeUsed });
    return g;
  }
};

// src/room.js
var PERSIST_EVERY_MS = 3e3;
var MAX_MSG_LEN = 600;
var MAX_MSGS_PER_SEC = 60;
var Room = class extends DurableObject {
  constructor(ctx, env) {
    super(ctx, env);
    this.game = null;
    this.socks = /* @__PURE__ */ new Map();
    this.rate = /* @__PURE__ */ new Map();
    this.lastPersist = 0;
    this.code = null;
    ctx.blockConcurrencyWhile(async () => {
      const saved = await ctx.storage.get("game");
      if (saved) {
        this.code = saved.code;
        this.game = Game.fromJSON(saved, this.io());
        const now = Date.now();
        for (const ws of ctx.getWebSockets()) {
          const att = ws.deserializeAttachment();
          if (att && att.id && this.game.players.has(att.id)) {
            this.socks.set(att.id, ws);
            this.game.players.get(att.id).connected = true;
          }
        }
        for (const p of this.game.players.values()) if (!p.connected) p.discAt = now;
      }
    });
    ctx.setWebSocketAutoResponse(new WebSocketRequestResponsePair("ping", "pong"));
  }
  io() {
    return {
      send: (id, msg) => {
        const ws = this.socks.get(id);
        if (!ws) return;
        try {
          ws.send(JSON.stringify(msg));
        } catch {
        }
      },
      now: () => Date.now()
    };
  }
  async fetch(request) {
    if (request.headers.get("Upgrade") !== "websocket") return new Response("Expected WebSocket", { status: 426 });
    const code = (request.headers.get("x-room-code") || "XXXX").toUpperCase();
    const pair = new WebSocketPair();
    const [client, server] = Object.values(pair);
    this.acceptSocket(server, code);
    return new Response(null, { status: 101, webSocket: client });
  }
  acceptSocket(ws, code) {
    if (!this.game) {
      this.code = code;
      this.game = new Game(code, this.io());
    }
    this.ctx.acceptWebSocket(ws);
  }
  // ───── 메시지 ─────
  async webSocketMessage(ws, data) {
    if (typeof data !== "string" || data.length > MAX_MSG_LEN || !this.game) return;
    let msg;
    try {
      msg = JSON.parse(data);
    } catch {
      return;
    }
    if (!msg || typeof msg.t !== "string") return;
    const g = this.game;
    const now = Date.now();
    g.tick(now);
    if (msg.t === "hello") {
      this.onHello(ws, msg, now);
      return this.after(now, true);
    }
    const att = ws.deserializeAttachment();
    const id = att && att.id;
    if (!id || this.socks.get(id) !== ws) return;
    const sec = now / 1e3 | 0;
    const r = this.rate.get(id) || { sec, n: 0 };
    if (r.sec !== sec) {
      r.sec = sec;
      r.n = 0;
    }
    if (++r.n > MAX_MSGS_PER_SEC) {
      this.rate.set(id, r);
      return;
    }
    this.rate.set(id, r);
    let structural = true;
    switch (msg.t) {
      case "p":
        g.onPos(id, msg, now);
        structural = false;
        break;
      case "repair":
        g.onRepair(id, msg.f, now);
        structural = false;
        break;
      case "tf":
        g.onTransform(id, now);
        break;
      case "untf":
        g.onUntransform(id, now);
        break;
      case "atk":
        g.onAttack(id, now);
        break;
      case "esc":
        g.onEscape(id, now);
        break;
      case "pick":
        g.onPick(id, msg.i, now);
        break;
      case "heal":
        g.onHeal(id, now);
        break;
      case "drink":
        g.onDrink(id, now);
        break;
      case "shoot":
        g.onShoot(id, msg, now);
        structural = false;
        break;
      case "theme":
        g.onTheme(id, msg.v);
        break;
      case "tbegin":
        g.onTaskBegin(id, msg.i, now);
        break;
      case "tdone":
        g.onTaskDone(id, msg.i, now);
        break;
      case "meet":
        g.onCallMeeting(id, now);
        break;
      case "report":
        g.onReport(id, msg.i, now);
        break;
      case "skipd":
        g.onSkipDiscuss(id, now);
        break;
      case "trap":
        g.onTrap(id, now);
        break;
      case "flash":
        g.onFlash(id, msg, now);
        break;
      case "sab":
        g.onSabotage(id, msg.k, now);
        break;
      case "vote":
        g.onVote(id, msg.v, now);
        break;
      case "chat":
        g.onChat(id, msg.text, now);
        structural = false;
        break;
      case "start": {
        const res = g.start(id, now);
        if (!res.ok) this.io().send(id, { t: "error", reason: res.reason });
        break;
      }
      default:
        return;
    }
    this.after(now, structural);
  }
  onHello(ws, msg, now) {
    const g = this.game;
    const res = g.join({ name: msg.name, token: msg.token }, now);
    const send = (m) => {
      try {
        ws.send(JSON.stringify(m));
      } catch {
      }
    };
    if (!res.ok) {
      send({ t: "error", reason: res.reason });
      try {
        ws.close(1e3, res.reason);
      } catch {
      }
      return;
    }
    const old = this.socks.get(res.id);
    if (old && old !== ws) {
      try {
        old.close(1e3, "replaced");
      } catch {
      }
    }
    ws.serializeAttachment({ id: res.id });
    this.socks.set(res.id, ws);
    const p = g.players.get(res.id);
    send({ t: "welcome", id: res.id, token: p.token, code: g.code, host: g.hostId, phase: g.phase });
    if (g.phase === "lobby") g.broadcast(g.lobbyMsg());
    else {
      send(g.startMsg(res.id, now));
      if (g.phase === "ended" && g.result) send(g.result);
    }
  }
  async webSocketClose(ws, code, reason, wasClean) {
    this.onGone(ws);
  }
  async webSocketError(ws) {
    this.onGone(ws);
  }
  onGone(ws) {
    try {
      ws.close(1e3, "bye");
    } catch {
    }
    const att = ws.deserializeAttachment && ws.deserializeAttachment();
    const id = att && att.id;
    if (!id || !this.game) return;
    if (this.socks.get(id) !== ws) return;
    this.socks.delete(id);
    this.rate.delete(id);
    const now = Date.now();
    this.game.tick(now);
    this.game.disconnect(id, now);
    this.after(now, true);
  }
  async alarm() {
    if (!this.game) return;
    const now = Date.now();
    this.game.tick(now);
    this.after(now, true);
  }
  // 저장 + 다음 알람 예약
  after(now, structural) {
    const g = this.game;
    if (g.players.size === 0 && g.phase === "lobby") {
      this.ctx.storage.deleteAll();
      this.ctx.storage.deleteAlarm();
      this.game = null;
      return;
    }
    if (structural || now - this.lastPersist >= PERSIST_EVERY_MS) {
      this.lastPersist = now;
      this.ctx.storage.put("game", g.toJSON());
    }
    if (structural) {
      const wake = g.nextWake(now);
      if (wake) this.ctx.storage.setAlarm(wake);
      else this.ctx.storage.deleteAlarm();
    }
  }
};

// single/assets.generated.js
var assets_generated_default = { "/index.html": '<!doctype html>\n<html lang="ko">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n<title>BACKROOMS: 탈출 — 협동 임포스터</title>\n<style>\n  :root { --y:#e8d36a; --y2:#b8a43c; --bg:#0c0a05; --ink:#f3ecc8; --red:#e0483a; --green:#59e08a; }\n  * { box-sizing:border-box; }\n  html,body { margin:0; height:100%; background:#000; color:var(--ink); font-family:"Malgun Gothic","Apple SD Gothic Neo","Noto Sans KR",system-ui,sans-serif; overflow:hidden; user-select:none; }\n  #view { position:fixed; inset:0; }\n  #view canvas { display:block; width:100%; height:100%; }\n  .layer { position:fixed; inset:0; pointer-events:none; }\n  #vignette { background:radial-gradient(ellipse at center, rgba(0,0,0,0) 45%, rgba(0,0,0,.72) 100%); }\n  #grain { opacity:.09; mix-blend-mode:overlay; background-size:160px 160px; animation:grain .5s steps(4) infinite; }\n  @keyframes grain { 0%{background-position:0 0} 25%{background-position:-40px 30px} 50%{background-position:30px -50px} 75%{background-position:-20px -20px} 100%{background-position:0 0} }\n  #hurt { background:radial-gradient(ellipse at center, rgba(180,0,0,0) 30%, rgba(190,10,10,.75) 100%); opacity:0; transition:opacity .5s; }\n  #ghostfx { background:rgba(120,140,160,.13); backdrop-filter:grayscale(.85) contrast(1.05); display:none; }\n  #flashfx { background:#fff; opacity:0; }\n\n  .screen { position:fixed; inset:0; display:none; align-items:center; justify-content:center; flex-direction:column; z-index:20; }\n  .screen.show { display:flex; }\n  #menu, #lobby, #result { background:radial-gradient(ellipse at center, #2c2508 0%, #0c0a05 75%); }\n  h1 { font-size:clamp(34px,6vw,68px); margin:0 0 4px; letter-spacing:.06em; color:var(--y); text-shadow:0 0 18px rgba(232,211,106,.35), 3px 0 rgba(255,0,60,.35), -3px 0 rgba(0,200,255,.3); font-weight:900; }\n  .sub { color:var(--y2); margin:0 0 28px; letter-spacing:.2em; font-size:14px; }\n  .card { background:rgba(20,17,6,.85); border:1px solid #4a4116; border-radius:14px; padding:22px 24px; width:min(92vw,460px); box-shadow:0 10px 40px rgba(0,0,0,.6); }\n  .card label { display:block; font-size:12px; color:var(--y2); margin:10px 0 5px; letter-spacing:.08em; }\n  input[type=text] { width:100%; padding:12px 14px; background:#120f05; color:var(--ink); border:1px solid #5a4f1c; border-radius:9px; font-size:17px; outline:none; user-select:text; }\n  input[type=text]:focus { border-color:var(--y); }\n  button { cursor:pointer; font:inherit; border:0; border-radius:10px; padding:12px 18px; font-weight:800; font-size:16px; background:var(--y); color:#201a02; transition:transform .08s, filter .15s; }\n  button:hover { filter:brightness(1.1); } button:active { transform:scale(.97); }\n  button.ghost { background:transparent; color:var(--y); border:1px solid #6a5c1e; }\n  button:disabled { opacity:.35; cursor:not-allowed; }\n  .row { display:flex; gap:10px; margin-top:14px; } .row > * { flex:1; }\n  .hint { font-size:12px; color:#9b9055; margin-top:12px; line-height:1.6; }\n  #err { color:var(--red); min-height:18px; font-size:13px; margin-top:8px; }\n  #plist { list-style:none; padding:0; margin:12px 0 0; }\n  #plist li { display:flex; align-items:center; gap:10px; padding:8px 10px; border-radius:8px; background:#16130a; margin-bottom:6px; }\n  .dot { width:14px; height:14px; border-radius:50%; flex:none; box-shadow:0 0 8px currentColor; }\n  .badge { font-size:11px; padding:2px 7px; border-radius:6px; background:#3a3210; color:var(--y); margin-left:auto; }\n  .code { font-size:44px; font-weight:900; letter-spacing:.3em; color:var(--y); text-align:center; margin:2px 0; text-shadow:0 0 14px rgba(232,211,106,.3); }\n  .clickable { cursor:pointer; }\n\n  #blocker { background:rgba(0,0,0,.72); cursor:pointer; text-align:center; z-index:15; }\n  #blocker b { font-size:26px; color:var(--y); } #blocker p { color:#cdc38a; line-height:1.9; font-size:14px; }\n  kbd { background:#2a2410; border:1px solid #5a4f1c; border-bottom-width:3px; border-radius:5px; padding:1px 7px; font-size:12px; color:var(--y); }\n\n  #role { background:rgba(0,0,0,.88); z-index:18; text-align:center; }\n  #role .big { font-size:clamp(34px,7vw,80px); font-weight:900; }\n  #role .big.mon { color:var(--red); text-shadow:0 0 26px rgba(224,72,58,.6); }\n  #role .big.sur { color:var(--green); text-shadow:0 0 26px rgba(89,224,138,.4); }\n  #role p { max-width:640px; line-height:1.8; color:#d6cc92; padding:0 20px; }\n  #cd { font-size:70px; font-weight:900; color:var(--y); margin-top:12px; }\n\n  #hud { position:fixed; inset:0; pointer-events:none; z-index:10; display:none; }\n  #hud.show { display:block; }\n  .hudbox { position:absolute; background:rgba(8,6,2,.55); border:1px solid rgba(232,211,106,.22); border-radius:10px; padding:9px 13px; font-size:15px; backdrop-filter:blur(2px); }\n  #objective { top:14px; left:14px; min-width:210px; line-height:1.7; }\n  #objective .t { color:var(--y); font-size:12px; letter-spacing:.12em; }\n  #timer { top:14px; right:14px; font-size:26px; font-weight:900; font-variant-numeric:tabular-nums; color:var(--y); }\n  #timer.low { color:var(--red); animation:blink 1s steps(2) infinite; } @keyframes blink { 50%{opacity:.35} }\n  #vitals { bottom:16px; left:14px; min-width:230px; }\n  .bar { height:9px; background:#1c180a; border-radius:6px; overflow:hidden; margin-top:6px; } .bar > i { display:block; height:100%; width:100%; background:linear-gradient(90deg,#c9a82a,#f0dc78); transition:width .1s; }\n  .bar.cd > i { background:linear-gradient(90deg,#8a1f16,#e0483a); }\n  #hearts { font-size:22px; letter-spacing:4px; }\n  .bar.boost > i { background:linear-gradient(90deg,#1aa0e8,#8ef0ff); }\n  #inv { display:flex; gap:8px; margin-top:10px; }\n  #inv .slot { display:flex; flex-direction:column; align-items:center; min-width:62px; padding:5px 8px 4px; border:1px solid #5a4f1c; border-radius:8px; background:rgba(20,16,4,.6); line-height:1.15; }\n  #inv .slot span { font-size:20px; } #inv .slot b { font-size:16px; } #inv .slot small { font-size:10px; opacity:.7; letter-spacing:.06em; }\n  #inv .slot.off { opacity:.38; }\n  #themeRow { align-items:center; margin:10px 0 4px; } #themeRow .lbl { flex:0 0 auto; color:var(--y); font-weight:700; }\n  #themeSel { flex:1; background:#1a1608; color:#f0e6b8; border:1px solid #5a4f1c; border-radius:8px; padding:9px 10px; font:inherit; }\n  #themeShow { flex:1; font-weight:700; }\n  .maptag { display:inline-block; margin:0 0 10px; padding:4px 12px; border:1px solid #5a4f1c; border-radius:20px; background:rgba(30,24,6,.7); font-size:14px; }\n  #prompt { left:50%; top:62%; transform:translateX(-50%); font-size:18px; text-align:center; display:none; }\n  #prompt .bar { width:200px; margin:8px auto 0; height:10px; }\n  #cross { left:50%; top:50%; width:6px; height:6px; margin:-3px 0 0 -3px; border-radius:50%; background:rgba(255,255,255,.65); box-shadow:0 0 4px #000; position:absolute; padding:0; border:0; }\n  #feed { position:fixed; z-index:11; bottom:16px; left:50%; transform:translateX(-50%); display:flex; flex-direction:column; align-items:center; gap:5px; pointer-events:none; }\n  #feed .m { background:rgba(8,6,2,.7); border-left:3px solid var(--y); padding:6px 14px; border-radius:6px; font-size:15px; animation:fin .25s ease-out; }\n  #feed .m.bad { border-color:var(--red); } #feed .m.good { border-color:var(--green); }\n  @keyframes fin { from{opacity:0; transform:translateY(8px)} to{opacity:1; transform:none} }\n  #chat { left:14px; bottom:130px; width:min(46vw,380px); }\n  #chatlog { display:flex; flex-direction:column; gap:3px; font-size:14px; text-shadow:0 1px 3px #000; }\n  #chatlog .c { background:rgba(8,6,2,.5); padding:3px 8px; border-radius:5px; transition:opacity 1s; } #chatlog .c.old { opacity:0; }\n  #chatlog .c.ghost { color:#9fb3c8; font-style:italic; }\n  #chatinput { pointer-events:auto; display:none; margin-top:6px; }\n  #radar { right:14px; bottom:16px; width:150px; height:150px; border-radius:50%; padding:0; display:none; }\n  #ghostbar { top:64px; left:50%; transform:translateX(-50%); display:none; text-align:center; color:#b8c7d8; border-color:#6a7d90; }\n  #conn { background:rgba(0,0,0,.8); z-index:40; font-size:22px; color:var(--y); text-align:center; }\n  #toast { position:fixed; top:90px; left:50%; transform:translateX(-50%); z-index:50; background:#1a1608; border:1px solid var(--y); padding:10px 18px; border-radius:10px; display:none; }\n  #resultlist { width:100%; margin:14px 0 0; padding:0; list-style:none; }\n  #resultlist li { display:flex; gap:10px; align-items:center; padding:8px 10px; background:#16130a; border-radius:8px; margin-bottom:6px; font-size:15px; }\n  #resultlist .st { margin-left:auto; font-size:13px; color:#cdc38a; }\n  #winner { text-align:center; font-size:38px; font-weight:900; margin-bottom:2px; }\n  #chatlobby { margin-top:12px; } #lobbylog { max-height:110px; overflow:auto; font-size:13px; color:#d6cc92; user-select:text; }\n\n  /* 회의 / 미션 / 처형 */\n  #meet { position:fixed; inset:0; z-index:12; display:none; pointer-events:none; }\n  #meet.show { display:block; }\n  #meet .panel { position:absolute; inset:0; width:auto; background:radial-gradient(ellipse at 50% 30%,#1c1706 0%,#0a0803 70%); padding:22px max(14px, calc(50vw - 470px)); display:flex; flex-direction:column; gap:10px; pointer-events:auto; overflow:auto; }\n  #meet.ghostview .panel { inset:auto; right:14px; top:70px; width:min(94vw,360px); max-height:calc(100vh - 100px); background:rgba(8,6,2,.9); border:1px solid #5a4f1c; border-radius:12px; padding:12px; gap:7px; overflow:hidden; box-shadow:0 8px 30px rgba(0,0,0,.6); }\n  #meet .top { display:flex; align-items:center; gap:10px; } #meet .ttl { font-size:26px; font-weight:900; color:var(--red); }\n  #meet .mtimer { margin-left:auto; font-size:34px; font-weight:900; color:var(--y); font-variant-numeric:tabular-nums; }\n  #meet .sub2 { font-size:15px; color:#cdc38a; line-height:1.5; }\n  #mcards { display:grid; grid-template-columns:repeat(auto-fill,minmax(210px,1fr)); gap:8px; } #meet.ghostview #mcards { grid-template-columns:1fr 1fr; gap:6px; max-height:30vh; overflow:auto; }\n  .mcard { display:flex; align-items:center; gap:7px; padding:7px 9px; background:#16130a; border:1px solid #3a3210; border-radius:8px; font-size:14px; min-height:40px; }\n  .mcard.dead { opacity:.35; } .mcard.sel { border-color:var(--y); background:#2a2410; }\n  .mcard .nm { overflow:hidden; text-overflow:ellipsis; white-space:nowrap; flex:1; }\n  .mcard .vb { padding:4px 9px; font-size:12px; border-radius:6px; } .mcard .tag { font-size:12px; color:var(--green); } .mcard .cnt { font-size:13px; font-weight:900; color:var(--red); }\n  #mskip { padding:8px; font-size:14px; }\n  #mlog { flex:1; min-height:120px; background:rgba(0,0,0,.25); border:1px solid #2e2810; border-radius:8px; padding:8px; font-size:16px; overflow:auto; display:flex; flex-direction:column; gap:4px; user-select:text; } #meet.ghostview #mlog { height:170px; flex:none; font-size:14px; padding:0; border:0; background:none; }\n  #__old_mlog { overflow:auto; font-size:14px; display:flex; flex-direction:column; gap:3px; user-select:text; }\n  #mlog .c { background:rgba(30,24,6,.6); padding:4px 8px; border-radius:5px; } #mlog .c.ghost { color:#9fb3c8; font-style:italic; }\n  #minput { pointer-events:auto; }\n  #mres { font-size:16px; font-weight:800; text-align:center; min-height:22px; color:var(--y); }\n  #meet .mbtns { display:flex; gap:6px; } #meet .mbtns button { flex:1; padding:8px 6px; font-size:13px; }\n  #meet.novchat #mlog, #meet.novchat #minput { display:none; }\n  #meet.novchat .mcard { min-height:64px; font-size:19px; } #meet.novchat.ghostview #mcards { grid-template-columns:1fr; max-height:46vh; } #meet.novchat.ghostview .mcard { min-height:46px; font-size:16px; }\n  #meet.novchat #mres { font-size:18px; }\n  #tasks { top:150px; left:14px; min-width:210px; font-size:13px; line-height:1.55; display:none; }\n  #tasks .t { color:var(--y); font-size:12px; letter-spacing:.1em; } #tasks .ok { color:var(--green); text-decoration:line-through; opacity:.7; }\n  #tasks .tbar { height:7px; background:#1c180a; border-radius:5px; overflow:hidden; margin:5px 0 7px; } #tasks .tbar i { display:block; height:100%; background:linear-gradient(90deg,#2aa84a,#7bf59a); }\n  #cine { position:fixed; inset:0; z-index:14; pointer-events:none; display:none; }\n  #cine.show { display:block; }\n  #cine .bar { position:absolute; left:0; right:0; height:12vh; background:#000; } #cine .b1 { top:0; } #cine .b2 { bottom:0; }\n  #cine .ban { position:absolute; left:0; right:0; bottom:16vh; text-align:center; font-size:clamp(24px,4.5vw,52px); font-weight:900; text-shadow:0 2px 12px #000; opacity:0; transition:opacity .5s; }\n  #cine .ban.show { opacity:1; }\n  #cine .ttl2 { position:absolute; left:0; right:0; top:15vh; text-align:center; font-size:clamp(18px,2.6vw,30px); font-weight:800; color:#f3ecc8; text-shadow:0 2px 8px #000; }\n  #cine .bar { animation:barIn .9s ease-out both; }\n  @keyframes barIn { from { height:0; } to { height:12vh; } }\n  #cine .vig { position:absolute; inset:0; background:radial-gradient(ellipse at 50% 50%, rgba(0,0,0,0) 38%, rgba(0,0,0,.55) 80%, rgba(0,0,0,.92) 100%); }\n  #cine .grain { position:absolute; inset:-60px; opacity:.11; mix-blend-mode:overlay; animation:grain .5s steps(5) infinite; }\n  @keyframes grain { 0%{transform:translate(0,0)} 20%{transform:translate(-30px,18px)} 40%{transform:translate(22px,-34px)} 60%{transform:translate(-12px,40px)} 80%{transform:translate(34px,8px)} 100%{transform:translate(0,0)} }\n  #cine .tint { position:absolute; inset:0; background:linear-gradient(180deg,rgba(20,34,60,.22),rgba(60,30,10,.12)); mix-blend-mode:multiply; }\n  #cine .ttl2 { animation:ttl 3.4s ease-out both; letter-spacing:.35em; font-weight:300 !important; }\n  @keyframes ttl { 0%{opacity:0; transform:translateY(8px)} 15%{opacity:1; transform:none} 75%{opacity:1} 100%{opacity:0} }\n  #cine .fade { position:absolute; inset:0; background:#000; opacity:0; animation:fadeOut 12s linear both; }\n  @keyframes fadeOut { 0%,92%{opacity:0} 100%{opacity:1} }\n  body.cine #hud, body.cine #feed, body.cine #prompt, body.cine #toast, body.cine #tasks, body.cine #vignette { display:none !important; }\n  #cinefx { position:fixed; inset:0; z-index:13; pointer-events:none; opacity:0; }\n\n  /* ===== POLISH v13 ===== */\n  #menu, #lobby, #result { background:\n    radial-gradient(ellipse at 50% 38%, rgba(70,58,12,.55) 0%, rgba(12,10,5,0) 60%),\n    repeating-linear-gradient(90deg, rgba(232,211,106,.035) 0 2px, transparent 2px 120px),\n    repeating-linear-gradient(0deg, rgba(232,211,106,.03) 0 2px, transparent 2px 120px),\n    linear-gradient(#120f05,#070602); overflow-x:hidden; overflow-y:auto; justify-content:center; justify-content:safe center; padding:18px 0; box-sizing:border-box; }\n  #menu::before, #lobby::before, #result::before { content:""; position:absolute; inset:-20% 0 auto 0; height:40%; pointer-events:none;\n    background:linear-gradient(180deg, rgba(255,244,170,.16), rgba(255,244,170,0)); animation:lightsweep 7s ease-in-out infinite; }\n  #menu::after, #lobby::after, #result::after { content:""; position:absolute; inset:0; pointer-events:none;\n    background:repeating-linear-gradient(0deg, rgba(0,0,0,.22) 0 1px, transparent 1px 3px); mix-blend-mode:multiply; }\n  @keyframes lightsweep { 0%,100%{opacity:.25; transform:translateY(0)} 50%{opacity:.9; transform:translateY(60px)} 47%{opacity:.4} 53%{opacity:.35} }\n  #lobby h1 { margin-bottom:16px; }\n  h1 { font-size:clamp(40px,8vw,96px); letter-spacing:.14em; margin-bottom:0; position:relative; animation:glitch 5s infinite; }\n  @keyframes glitch { 0%,92%,100%{transform:none; text-shadow:0 0 22px rgba(232,211,106,.4),3px 0 rgba(255,0,60,.35),-3px 0 rgba(0,200,255,.3)}\n    93%{transform:translateX(-5px) skewX(8deg); text-shadow:6px 0 rgba(255,0,60,.7),-6px 0 rgba(0,200,255,.6)}\n    95%{transform:translateX(6px) skewX(-6px); text-shadow:-6px 0 rgba(255,0,60,.7),6px 0 rgba(0,200,255,.6); opacity:.75} 96%{transform:none; opacity:1} }\n  .sub { letter-spacing:.38em; font-size:13px; text-transform:uppercase; position:relative; }\n  .sub::before, .sub::after { content:""; display:inline-block; width:38px; height:1px; background:var(--y2); vertical-align:middle; margin:0 12px; opacity:.6; }\n  .card { position:relative; z-index:1; background:linear-gradient(160deg, rgba(34,28,8,.92), rgba(12,10,4,.94)); border:1px solid rgba(232,211,106,.28);\n    border-radius:8px; box-shadow:0 0 0 1px rgba(0,0,0,.6), 0 18px 60px rgba(0,0,0,.7); backdrop-filter:blur(3px); }\n  .card::before, .card::after { content:""; position:absolute; width:18px; height:18px; pointer-events:none; border:2px solid var(--y); opacity:.7; }\n  .card::before { top:-1px; left:-1px; border-right:0; border-bottom:0; border-top-left-radius:8px; }\n  .card::after { bottom:-1px; right:-1px; border-left:0; border-top:0; border-bottom-right-radius:8px; }\n  button { border-radius:3px; letter-spacing:.06em; position:relative; overflow:hidden; background:linear-gradient(180deg,#f3df78,#c7ae36); box-shadow:0 2px 0 #7a6a14, 0 6px 18px rgba(232,211,106,.18); }\n  button:hover { filter:brightness(1.12); transform:translateY(-1px); }\n  button.ghost { background:rgba(232,211,106,.04); box-shadow:none; }\n  button.ghost:hover { background:rgba(232,211,106,.14); }\n  button:not(.ghost)::after { content:""; position:absolute; top:0; left:-60%; width:40%; height:100%; background:linear-gradient(100deg,transparent,rgba(255,255,255,.55),transparent); transform:skewX(-20deg); transition:left .5s; }\n  button:not(.ghost):hover::after { left:130%; }\n  input[type=text] { border-radius:3px; background:rgba(0,0,0,.45); }\n  input[type=text]:focus { box-shadow:0 0 0 2px rgba(232,211,106,.25); }\n  #plist li { border-radius:3px; background:linear-gradient(90deg, rgba(232,211,106,.09), rgba(20,17,6,.6)); border-left:3px solid var(--y2); animation:fin .3s ease-out; }\n  .code { font-family:Consolas,"Courier New",monospace; padding:6px 0; border-top:1px solid rgba(232,211,106,.2); border-bottom:1px solid rgba(232,211,106,.2); }\n  /* role reveal */\n  #role { background:radial-gradient(ellipse at center, rgba(0,0,0,.55), rgba(0,0,0,.96) 80%); }\n  #role .big { letter-spacing:.2em; animation:rolein .9s cubic-bezier(.2,.9,.2,1) both; }\n  @keyframes rolein { 0%{opacity:0; transform:scale(1.6); filter:blur(14px)} 60%{opacity:1} 100%{transform:none; filter:none} }\n  #role p { animation:fin 1.2s .5s both; }\n  #cd { font-family:Consolas,monospace; border:2px solid rgba(232,211,106,.4); border-radius:50%; width:104px; height:104px; display:flex; align-items:center; justify-content:center; font-size:54px; box-shadow:0 0 30px rgba(232,211,106,.2), inset 0 0 20px rgba(232,211,106,.1); }\n  /* HUD */\n  .hudbox { border-radius:3px; background:linear-gradient(135deg, rgba(14,11,3,.72), rgba(8,6,2,.5)); border:1px solid rgba(232,211,106,.25); border-left:3px solid var(--y); box-shadow:0 4px 18px rgba(0,0,0,.5); }\n  #timer { font-family:Consolas,monospace; letter-spacing:.08em; border-left:1px solid rgba(232,211,106,.25); border-right:3px solid var(--y); }\n  #timer.low { animation:lowpulse .8s ease-in-out infinite; text-shadow:0 0 14px rgba(224,72,58,.9); border-right-color:var(--red); }\n  @keyframes lowpulse { 0%,100%{transform:scale(1); opacity:1} 50%{transform:scale(1.08); opacity:.6} }\n  #inv .slot { border-radius:3px; background:linear-gradient(180deg, rgba(34,28,8,.7), rgba(10,8,2,.7)); }\n  .bar { border-radius:1px; box-shadow:inset 0 0 0 1px rgba(232,211,106,.15); }\n  #cross { box-shadow:0 0 0 1px rgba(0,0,0,.7), 0 0 8px rgba(255,255,255,.3); }\n  #grain { opacity:.12; }\n  #scan { background:repeating-linear-gradient(0deg, rgba(0,0,0,.16) 0 1px, transparent 1px 3px); opacity:.5; mix-blend-mode:multiply; }\n  /* result */\n  #winner { font-size:clamp(34px,6vw,72px); letter-spacing:.14em; animation:rolein .9s cubic-bezier(.2,.9,.2,1) both; }\n  #resultlist li { border-radius:3px; background:linear-gradient(90deg, rgba(232,211,106,.08), rgba(20,17,6,.6)); border-left:3px solid var(--y2); opacity:0; animation:fin .4s ease-out forwards; }\n  #resultlist li:nth-child(2){animation-delay:.1s} #resultlist li:nth-child(3){animation-delay:.2s} #resultlist li:nth-child(4){animation-delay:.3s}\n  #resultlist li:nth-child(5){animation-delay:.4s} #resultlist li:nth-child(6){animation-delay:.5s} #resultlist li:nth-child(7){animation-delay:.6s} #resultlist li:nth-child(8){animation-delay:.7s}\n  #blocker b { letter-spacing:.2em; animation:blink 1.6s steps(2) infinite; }\n  @media (prefers-reduced-motion: reduce) { h1, #menu::before, #lobby::before, #result::before { animation:none } }\n\n  #evtbanner { position:fixed; z-index:30; top:74px; left:50%; transform:translate(-50%,-20px); padding:12px 30px; font-size:22px; font-weight:900; letter-spacing:.06em; background:rgba(10,8,2,.85); border:1px solid var(--y); border-left:4px solid var(--y); color:var(--y); opacity:0; pointer-events:none; transition:opacity .3s, transform .3s; text-align:center; }\n  #evtbanner.show { opacity:1; transform:translate(-50%,0); } #evtbanner.bad { border-color:var(--red); color:#ff8a7c; } #evtbanner.good { border-color:var(--green); color:var(--green); }\n  .rolechip { display:inline-block; font-size:12px; font-weight:800; letter-spacing:.1em; color:var(--green); border:1px solid var(--green); padding:1px 8px; margin-bottom:6px; }\n  #resultlist .st small { opacity:.75; }\n  body.finale #vignette { box-shadow:inset 0 0 170px rgba(210,0,0,.5); animation:finalepulse 1.1s ease-in-out infinite; }\n  @keyframes finalepulse { 50% { box-shadow:inset 0 0 230px rgba(230,0,0,.75); } }\n  body.cine #evtbanner { display:none !important; }\n  #ver { position:fixed; right:10px; bottom:6px; z-index:5; font:11px Consolas,monospace; color:rgba(232,211,106,.45); pointer-events:none; }\n</style>\n</head>\n<body>\n<div id="view"></div>\n<div id="ghostfx" class="layer"></div>\n<div id="vignette" class="layer"></div>\n<div id="grain" class="layer"></div>\n<div id="scan" class="layer"></div>\n<div id="hurt" class="layer"></div>\n<div id="flashfx" class="layer"></div>\n\n<!-- 메뉴 -->\n<div id="menu" class="screen show">\n  <h1>BACKROOMS</h1>\n  <p class="sub">협동 탈출 · 임포스터 — 4~8명</p>\n  <div class="card">\n    <label>이름</label>\n    <input id="name" type="text" maxlength="12" placeholder="닉네임 (최대 12자)" autocomplete="off">\n    <div class="row"><button id="btnCreate">새 방 만들기</button></div>\n    <label>또는 방 코드로 입장</label>\n    <div class="row"><input id="codeIn" type="text" maxlength="6" placeholder="예: K7PQ" autocomplete="off"><button id="btnJoin" class="ghost" style="flex:0 0 100px">입장</button></div>\n    <div id="err"></div>\n    <div class="hint">PC 브라우저(Chrome / Edge) 전용 · 마우스+키보드 · 헤드폰 권장<br>친구에게 방 코드(또는 주소)를 알려주면 같이 들어올 수 있어요.</div>\n  </div>\n</div>\n\n<!-- 로비 -->\n<div id="lobby" class="screen">\n  <h1 style="font-size:34px">대기실</h1>\n  <div class="card">\n    <div class="sub" style="margin:0; text-align:center">방 코드 (클릭해서 링크 복사)</div>\n    <div id="roomCode" class="code clickable">----</div>\n    <ul id="plist"></ul>\n    <div class="row" id="themeRow"><span class="lbl">맵</span><select id="themeSel"></select><span id="themeShow"></span></div>\n    <div class="row"><button id="btnStart">게임 시작</button><button id="btnLeave" class="ghost">나가기</button></div>\n    <div class="hint" id="lobbyHint"></div>\n    <div id="chatlobby"><div id="lobbylog"></div><input id="lobbyChat" type="text" maxlength="80" placeholder="Enter 로 채팅"></div>\n  </div>\n</div>\n\n<!-- 역할 공개 + 카운트다운 -->\n<div id="role" class="screen">\n  <div id="roleBig" class="big"></div>\n  <p id="roleText"></p>\n  <div id="cd">8</div>\n</div>\n\n<!-- 마우스 고정 안내 -->\n<div id="blocker" class="screen">\n  <b>클릭해서 조작 시작</b>\n  <p><kbd>W A S D</kbd> 이동 · <kbd>Shift</kbd> 달리기 · <kbd>마우스</kbd> 시점 · <kbd>F</kbd> 손전등<br>\n  <kbd>E</kbd> 길게: 퓨즈 수리 · <kbd>E</kbd> 짧게: 미션/긴급버튼 · <kbd>Enter</kbd> 채팅 · <kbd>Esc</kbd> 마우스 해제<br>\n  <kbd>H</kbd> 구급상자 · <kbd>G</kbd> 에너지드링크 · <kbd>좌클릭</kbd> 권총 발사 (생존자, 아이템은 가까이 가면 자동 획득)<br>\n  <kbd>R</kbd> 함정 설치 · <kbd>T</kbd> 섬광탄 (생존자)<br>\n  괴물: <kbd>Q</kbd> 변신 · <kbd>좌클릭</kbd> 공격(적중 후 킬 쿨타임 30초) · <kbd>Z</kbd> 정전 · <kbd>X</kbd> 퓨즈 방해 · <kbd>C</kbd> 환풍구 이동</p>\n</div>\n\n<!-- 결과 -->\n<div id="result" class="screen">\n  <div id="winner"></div>\n  <div class="sub" id="reason" style="margin-bottom:6px"></div>\n  <div class="card"><ul id="resultlist"></ul><div class="hint" id="nextHint"></div></div>\n</div>\n\n\n<!-- 회의 -->\n<div id="meet"><div class="panel">\n  <div class="top"><span class="ttl" id="mttl">긴급 회의</span><span class="mtimer" id="mtimer">1:00</span></div>\n  <div class="sub2" id="msub"></div>\n  <div class="mbtns"><button id="mchat" class="ghost">💬 채팅 끄기 (투표 화면)</button><button id="mnext" class="ghost">⏭ 투표로 넘어가기</button></div>\n  <div id="mcards"></div>\n  <button id="mskip" class="ghost" style="display:none">기권 (건너뛰기)</button>\n  <div id="mres"></div>\n  <div id="mlog"></div>\n  <input id="minput" type="text" maxlength="80" placeholder="회의 채팅 — Enter 로 전송" autocomplete="off">\n</div></div>\n<div id="cinefx"></div>\n<div id="cine"><div class="tint"></div><div class="vig"></div><div class="grain" id="cinegrain"></div><div class="fade"></div><div class="bar b1"></div><div class="bar b2"></div><div class="ttl2" id="cinettl"></div><div class="ban" id="cineban"></div></div>\n\n<div id="conn" class="screen"><div>연결 중…</div></div>\n<div id="toast"></div>\n<div id="evtbanner"></div>\n<div id="ver"></div>\n\n<!-- HUD -->\n<div id="hud">\n  <div id="objective" class="hudbox"></div>\n  <div id="timer" class="hudbox">12:00</div>\n  <div id="ghostbar" class="hudbox">관전 중 — <kbd>WASD</kbd> 이동 · <kbd>Space</kbd>/<kbd>C</kbd> 위/아래</div>\n  <div id="chat" class="hudbox" style="background:none;border:0;padding:0;backdrop-filter:none"><div id="chatlog"></div><input id="chatinput" type="text" maxlength="80" placeholder="메시지 입력 후 Enter"></div>\n  <div id="cross"></div>\n  <div id="prompt" class="hudbox"></div>\n  <div id="feed"></div>\n  <div id="tasks" class="hudbox"></div>\n  <div id="vitals" class="hudbox"></div>\n  <canvas id="radar" class="hudbox" width="150" height="150"></canvas>\n</div>\n\n<script type="importmap">\n{ "imports": { "three": "https://cdn.jsdelivr.net/npm/three@0.160.0/build/three.module.js", "three/addons/": "https://cdn.jsdelivr.net/npm/three@0.160.0/examples/jsm/" } }\n</script>\n<script type="module" src="/js/main.js"></script>\n</body>\n</html>\n', "/js/audio.js": "// 소리 파일 없이 WebAudio 로 직접 합성하는 효과음/분위기음.\nexport class Sound {\n  constructor() {\n    this.ctx = null; this.master = null; this.ready = false;\n    this.hbTimer = 0; this.hbRate = 0; this.hbVol = 0;\n    this.drone = null;\n  }\n\n  // 브라우저 정책상 사용자 클릭 뒤에 호출\n  init() {\n    if (this.ready) { if (this.ctx.state === 'suspended') this.ctx.resume(); return; }\n    const AC = window.AudioContext || window.webkitAudioContext;\n    if (!AC) return;\n    this.ctx = new AC();\n    this.master = this.ctx.createGain(); this.master.gain.value = 0.8;\n    const comp = this.ctx.createDynamicsCompressor();\n    this.master.connect(comp); comp.connect(this.ctx.destination);\n    this.noiseBuf = this.makeNoise(2);\n    this.startAmbient();\n    this.ready = true;\n  }\n\n  makeNoise(sec) {\n    const c = this.ctx, n = c.sampleRate * sec, b = c.createBuffer(1, n, c.sampleRate), d = b.getChannelData(0);\n    let last = 0;\n    for (let i = 0; i < n; i++) { const w = Math.random() * 2 - 1; last = (last + 0.02 * w) / 1.02; d[i] = last * 3.5; } // 갈색 잡음\n    return b;\n  }\n\n  noiseSrc(loop = true) {\n    const s = this.ctx.createBufferSource(); s.buffer = this.noiseBuf; s.loop = loop;\n    return s;\n  }\n\n  // 형광등 웅웅거림 + 환기구 바람 + 아주 낮은 불안한 드론\n  startAmbient() {\n    const c = this.ctx;\n    const hum = c.createGain(); hum.gain.value = 0.05; hum.connect(this.master);\n    for (const [f, g] of [[60, 1], [120, 0.55], [180, 0.25], [240, 0.12]]) {\n      const o = c.createOscillator(); o.type = 'sine'; o.frequency.value = f;\n      const gg = c.createGain(); gg.gain.value = g; o.connect(gg); gg.connect(hum); o.start();\n    }\n    const air = this.noiseSrc(); const lp = c.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 380;\n    const ag = c.createGain(); ag.gain.value = 0.16; air.connect(lp); lp.connect(ag); ag.connect(this.master); air.start();\n\n    const d = c.createOscillator(); d.type = 'sawtooth'; d.frequency.value = 38;\n    const df = c.createBiquadFilter(); df.type = 'lowpass'; df.frequency.value = 90;\n    const dg = c.createGain(); dg.gain.value = 0;\n    d.connect(df); df.connect(dg); dg.connect(this.master); d.start();\n    this.drone = dg;\n  }\n\n  setDread(v) { // 0~1: 괴물이 가까울수록 낮은 드론이 커짐\n    if (!this.ready) return;\n    this.drone.gain.setTargetAtTime(Math.max(0, Math.min(1, v)) * 0.22, this.ctx.currentTime, 0.3);\n  }\n\n  tone({ type = 'sine', f0 = 440, f1 = null, dur = 0.2, vol = 0.2, attack = 0.005, pan = 0 }) {\n    if (!this.ready) return;\n    const c = this.ctx, t = c.currentTime;\n    const o = c.createOscillator(); o.type = type; o.frequency.setValueAtTime(f0, t);\n    if (f1) o.frequency.exponentialRampToValueAtTime(Math.max(1, f1), t + dur);\n    const g = c.createGain(); g.gain.setValueAtTime(0.0001, t);\n    g.gain.exponentialRampToValueAtTime(vol, t + attack); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);\n    let out = g;\n    o.connect(g);\n    if (c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = pan; g.connect(p); out = p; }\n    out.connect(this.master); o.start(t); o.stop(t + dur + 0.05);\n  }\n\n  burst({ dur = 0.12, f = 400, q = 0.7, vol = 0.2, type = 'lowpass', pan = 0 }) {\n    if (!this.ready) return;\n    const c = this.ctx, t = c.currentTime;\n    const s = this.noiseSrc(false);\n    const flt = c.createBiquadFilter(); flt.type = type; flt.frequency.value = f; flt.Q.value = q;\n    const g = c.createGain(); g.gain.setValueAtTime(vol, t); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);\n    s.connect(flt); flt.connect(g);\n    let out = g;\n    if (c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = pan; g.connect(p); out = p; }\n    out.connect(this.master); s.start(t, Math.random() * 1.5, dur + 0.05);\n  }\n\n  step(run) { this.burst({ dur: run ? 0.11 : 0.15, f: run ? 520 : 380, vol: run ? 0.26 : 0.17 }); }\n  otherStep(vol, pan) { this.burst({ dur: 0.12, f: 340, vol: Math.min(0.2, vol), pan }); }\n  click() { this.tone({ type: 'square', f0: 1200, f1: 700, dur: 0.05, vol: 0.05 }); }\n  flashlight() { this.tone({ type: 'square', f0: 900, f1: 500, dur: 0.06, vol: 0.07 }); }\n  fuseTick() { this.tone({ type: 'square', f0: 620 + Math.random() * 80, dur: 0.05, vol: 0.05 }); this.burst({ dur: 0.04, f: 2500, type: 'highpass', vol: 0.05 }); }\n  fuseDone() { [520, 660, 880].forEach((f, i) => setTimeout(() => this.tone({ type: 'triangle', f0: f, dur: 0.25, vol: 0.18 }), i * 110)); }\n  alarm() { for (let i = 0; i < 6; i++) setTimeout(() => this.tone({ type: 'sawtooth', f0: 420, f1: 760, dur: 0.38, vol: 0.14 }), i * 420); }\n  chat() { this.tone({ type: 'sine', f0: 880, dur: 0.07, vol: 0.05 }); }\n\n  transform() {\n    this.tone({ type: 'sawtooth', f0: 90, f1: 30, dur: 1.4, vol: 0.35 });\n    this.burst({ dur: 1.2, f: 200, q: 1.5, vol: 0.4 });\n    this.tone({ type: 'square', f0: 1400, f1: 80, dur: 0.9, vol: 0.08 });\n  }\n  growl(pan = 0, vol = 0.3) {\n    this.tone({ type: 'sawtooth', f0: 110, f1: 55, dur: 0.9, vol, pan });\n    this.burst({ dur: 0.8, f: 260, q: 2, vol: vol * 0.8, pan });\n  }\n  swing(pan = 0) { this.burst({ dur: 0.18, f: 900, q: 0.5, type: 'bandpass', vol: 0.2, pan }); }\n  hit() {\n    this.tone({ type: 'sine', f0: 120, f1: 40, dur: 0.35, vol: 0.5 });\n    this.burst({ dur: 0.25, f: 700, vol: 0.4 });\n  }\n  // 총소리: 날카로운 폭발음 + 낮은 쿵 + 짧은 잔향\n  gun(pan = 0, vol = 0.8) {\n    this.burst({ dur: 0.07, f: 5200, type: 'highpass', vol: 0.55 * vol, pan });\n    this.burst({ dur: 0.22, f: 1500, q: 0.6, vol: 0.75 * vol, pan });\n    this.tone({ type: 'sine', f0: 190, f1: 45, dur: 0.22, vol: 0.55 * vol, pan });\n    setTimeout(() => this.burst({ dur: 0.5, f: 650, vol: 0.14 * vol, pan }), 70);   // 복도 울림\n  }\n  // ───── 처형 컷신 연출음 ─────\n  cineDrone() { // 낮은 긴장 드론 + 서서히 커지는 불협화음. 반환: 끄는 함수\n    if (!this.ready) return () => {};\n    const c = this.ctx, t = c.currentTime, g = c.createGain(); g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(0.22, t + 3); g.connect(this.master);\n    const os = [[55, 'sawtooth'], [58.3, 'sawtooth'], [110.5, 'triangle']].map(([f, ty]) => { const o = c.createOscillator(); o.type = ty; o.frequency.value = f; const lp = c.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.setValueAtTime(140, t); lp.frequency.exponentialRampToValueAtTime(520, t + 7); o.connect(lp); lp.connect(g); o.start(t); return o; });\n    return (fade = 0.6) => { const n = c.currentTime; g.gain.cancelScheduledValues(n); g.gain.setValueAtTime(Math.max(0.0001, g.gain.value), n); g.gain.exponentialRampToValueAtTime(0.0001, n + fade); os.forEach((o) => { try { o.stop(n + fade + 0.05); } catch { /* noop */ } }); };\n  }\n  thump(vol = 0.5) { this.tone({ type: 'sine', f0: 62, f1: 38, dur: 0.16, vol, attack: 0.004 }); setTimeout(() => this.tone({ type: 'sine', f0: 54, f1: 34, dur: 0.14, vol: vol * 0.7, attack: 0.004 }), 150); }\n  duck(level = 0.12, ms = 1400) { if (!this.ready) return; const g = this.master.gain, t = this.ctx.currentTime; g.cancelScheduledValues(t); g.setValueAtTime(g.value, t); g.linearRampToValueAtTime(level, t + 0.02); g.linearRampToValueAtTime(0.8, t + ms / 1000); }\n  cineShot() { // 실내에서 울리는 큰 총성 + 메아리 + 귀울림\n    this.gun(0, 1.0); this.tone({ type: 'sine', f0: 90, f1: 28, dur: 0.9, vol: 0.7 });\n    [110, 260, 480].forEach((d, i) => setTimeout(() => { this.burst({ dur: 0.35, f: 900 - i * 220, vol: 0.28 / (i + 1) }); this.tone({ type: 'sine', f0: 120, f1: 40, dur: 0.3, vol: 0.2 / (i + 1) }); }, d));\n    this.duck(0.18, 2600);\n    setTimeout(() => this.tone({ type: 'sine', f0: 4300, dur: 2.2, vol: 0.05, attack: 0.05 }), 60);\n  }\n  wet() { this.burst({ dur: 0.18, f: 700, q: 1.2, vol: 0.3 }); this.tone({ type: 'sine', f0: 150, f1: 60, dur: 0.2, vol: 0.25 }); }\n  grab() { this.burst({ dur: 0.1, f: 600, vol: 0.25 }); this.tone({ type: 'sine', f0: 100, f1: 70, dur: 0.12, vol: 0.2 }); }\n  thud() { this.tone({ type: 'sine', f0: 80, f1: 32, dur: 0.3, vol: 0.55 }); this.burst({ dur: 0.18, f: 300, vol: 0.35 }); }\n  casing() { this.tone({ type: 'triangle', f0: 3200, f1: 2400, dur: 0.08, vol: 0.06 }); setTimeout(() => this.tone({ type: 'triangle', f0: 2800, f1: 2000, dur: 0.06, vol: 0.04 }), 120); }\n  cock() { this.burst({ dur: 0.05, f: 2800, type: 'highpass', vol: 0.18 }); setTimeout(() => this.burst({ dur: 0.05, f: 2200, type: 'highpass', vol: 0.22 }), 120); }\n  sab(k) { if (k === 'bo') { this.tone({ type: 'sawtooth', f0: 220, f1: 40, dur: 0.9, vol: 0.2 }); } else if (k === 'jam') { this.burst({ dur: 0.25, f: 1800, q: 1.5, type: 'bandpass', vol: 0.22 }); this.tone({ type: 'square', f0: 300, f1: 90, dur: 0.2, vol: 0.12 }); } else { this.burst({ dur: 0.4, f: 500, q: 0.6, vol: 0.22 }); } }\n  blackout() { this.tone({ type: 'sawtooth', f0: 180, f1: 30, dur: 1.1, vol: 0.25 }); this.burst({ dur: 0.5, f: 200, vol: 0.2 }); this.thump(0.5); }\n  vent(pan = 0, vol = 0.3) { this.burst({ dur: 0.5, f: 700, q: 0.5, type: 'bandpass', vol, pan }); this.tone({ type: 'triangle', f0: 120, f1: 70, dur: 0.4, vol: vol * 0.6 }); }\n  trapSnap() { this.burst({ dur: 0.08, f: 2400, type: 'highpass', vol: 0.3 }); this.tone({ type: 'square', f0: 800, f1: 150, dur: 0.18, vol: 0.2 }); }\n  flashBang() { this.burst({ dur: 0.35, f: 3000, type: 'highpass', vol: 0.4 }); this.tone({ type: 'sine', f0: 4200, f1: 3800, dur: 1.1, vol: 0.08 }); this.duck(0.25, 900); }\n  evt() { [440, 330, 440].forEach((f, i) => setTimeout(() => this.tone({ type: 'square', f0: f, dur: 0.16, vol: 0.12 }), i * 190)); }\n  empty() { this.tone({ type: 'square', f0: 1600, f1: 1100, dur: 0.04, vol: 0.06 }); }\n  pickup() { [660, 990].forEach((f, i) => setTimeout(() => this.tone({ type: 'triangle', f0: f, dur: 0.12, vol: 0.14 }), i * 70)); this.burst({ dur: 0.06, f: 2600, type: 'highpass', vol: 0.06 }); }\n  heal() { [523, 659, 784, 1047].forEach((f, i) => setTimeout(() => this.tone({ type: 'sine', f0: f, dur: 0.35, vol: 0.12 }), i * 90)); }\n  drink() { this.burst({ dur: 0.35, f: 3800, type: 'highpass', vol: 0.12 }); [0, 140, 280].forEach((d) => setTimeout(() => this.tone({ type: 'sine', f0: 220, f1: 130, dur: 0.1, vol: 0.12 }), d + 120)); setTimeout(() => this.tone({ type: 'triangle', f0: 440, f1: 880, dur: 0.4, vol: 0.12 }), 500); }\n  scream() { this.tone({ type: 'sawtooth', f0: 900, f1: 260, dur: 0.7, vol: 0.12 }); this.tone({ type: 'square', f0: 1300, f1: 400, dur: 0.6, vol: 0.05 }); }\n  ping() { this.tone({ type: 'sine', f0: 300, f1: 160, dur: 0.6, vol: 0.18 }); }\n  win() { [523, 659, 784, 1047].forEach((f, i) => setTimeout(() => this.tone({ type: 'triangle', f0: f, dur: 0.5, vol: 0.2 }), i * 160)); }\n  lose() { [330, 262, 196, 131].forEach((f, i) => setTimeout(() => this.tone({ type: 'sawtooth', f0: f, dur: 0.6, vol: 0.15 }), i * 260)); }\n\n  // 심장 박동: 괴물이 가까울수록 빨라지고 커짐 (rate 0 이면 정지)\n  setHeartbeat(rate, vol) { this.hbRate = rate; this.hbVol = vol; }\n  tickHeartbeat(dt) {\n    if (!this.ready || this.hbRate <= 0) return;\n    this.hbTimer -= dt;\n    if (this.hbTimer > 0) return;\n    this.hbTimer = 1 / this.hbRate;\n    const v = this.hbVol;\n    this.tone({ type: 'sine', f0: 62, f1: 38, dur: 0.16, vol: 0.55 * v });\n    setTimeout(() => this.tone({ type: 'sine', f0: 52, f1: 34, dur: 0.18, vol: 0.4 * v }), 170);\n  }\n}\n", "/js/avatars.js": "// 플레이어 모델 v2\n//  · 사람: 어깨-팔꿈치-손, 엉덩이-무릎-발 관절이 따로 꺾이는 뼈대 구조. 가방, 머리 모양, 손전등을 든 자세.\n//  · 괴물: 2.8m 의 길쭈한 변종. 팔이 무릎까지 늘어지고, 갈비뼈·등뼈 가시·빛나는 눈·이빨이 둘러진 입.\n// 모델은 -Z 방향(카메라 정면)을 보고 서 있고, 발바닥이 y=0 입니다.\nimport * as THREE from 'three';\nimport { buildHazmat, JOINTS } from './hazmat.js';\nimport { merge as mergeMeshes, toGeometry as meshToGeometry } from './mesh.js';\nconst GEO_CACHE = new Map();\nimport { makeNameSprite, makeMonsterFace, makeGlow } from './textures.js';\nimport { makePistolModel } from './props.js';\n\nconst SKINS = [0xf0c8a0, 0xd9a577, 0xb07b50, 0x8d5a3a, 0xf5d5b8];\nconst HAIRS = [0x1b1208, 0x3a2412, 0x0e0e0e, 0x5a3a1a, 0x8a6a3a];\nconst PANTS = [0x2a3140, 0x3b3b3b, 0x4a3b2a, 0x23303a];\nlet _gt = null; const glowTexFor = () => _gt || (_gt = makeGlow('255,200,90'));\nconst clamp = (v, a, b) => Math.max(a, Math.min(b, v));\n\nlet monsterFaceTex = null, glowTex = null;\n\n// ───── 사람 캐릭터: 인터넷의 3D 모델(.glb) 사용 ─────\n// 다른 모델로 바꾸고 싶으면 url / 크기 / 방향 / 애니메이션 이름만 고치면 돼요. 불러오기에 실패하면 예전 직접 만든 모델로 자동 대체됩니다.\nexport const MODEL = {\n  enabled: false,      // false = 직접 만든 방호복 모델(기본). true 로 바꾸면 아래 .glb 군인 모델을 인터넷에서 받아 대신 사용\n  url: 'https://cdn.jsdelivr.net/npm/three@0.160.0/examples/models/gltf/Soldier.glb',   // three.js 공식 예제 모델 (Mixamo 군인)\n  scale: 1,            // 키가 너무 크거나 작으면 조절\n  yaw: Math.PI,        // 모델이 바라보는 방향 보정 (앞이 반대면 0 으로)\n  anims: { idle: 'Idle', walk: 'Walk', run: 'Run' },\n  handBone: 'mixamorigRightHand', headBone: 'mixamorigHead',\n  tint: 0.32,          // 플레이어 색을 옷에 섞는 정도 (0~1)\n};\nlet modelPromise = null;\nfunction loadModel() {\n  if (!modelPromise) {\n    modelPromise = Promise.all([import('three/addons/loaders/GLTFLoader.js'), import('three/addons/utils/SkeletonUtils.js')])\n      .then(([a, b]) => new Promise((res, rej) => {\n        const loader = new a.GLTFLoader();\n        loader.load(MODEL.url, (gltf) => res({ gltf, clone: b.clone }), undefined, rej);\n        setTimeout(() => rej(new Error('timeout')), 20000);\n      }))\n      .catch((e) => { console.warn('캐릭터 모델을 못 불러와 기본 모델을 씁니다:', e && e.message); return null; });\n  }\n  return modelPromise;\n}\n\nfunction mat(color, rough = 0.85, metal = 0) { return new THREE.MeshStandardMaterial({ color, roughness: rough, metalness: metal }); }\nfunction pivot(x, y, z) { const g = new THREE.Group(); g.position.set(x, y, z); return g; }\nfunction put(parent, mesh, x, y, z) { mesh.position.set(x, y, z); parent.add(mesh); return mesh; }\nfunction cap(r, len, m, shadow = true) { const k = new THREE.Mesh(new THREE.CapsuleGeometry(r, len, 4, 10), m); k.castShadow = shadow; return k; }\nfunction box(w, h, d, m) { return new THREE.Mesh(new THREE.BoxGeometry(w, h, d), m); }\nfunction ball(r, m, sx = 1, sy = 1, sz = 1) { const k = new THREE.Mesh(new THREE.SphereGeometry(r, 14, 10), m); k.scale.set(sx, sy, sz); return k; }\nfunction hash(str) { let h = 0; for (let i = 0; i < str.length; i++) h = (h * 31 + str.charCodeAt(i)) | 0; return Math.abs(h); }\n\nexport class Avatar {\n  constructor(id, name, color) {\n    this.id = id; this.name = name;\n    this.group = new THREE.Group();\n    this.yaw = 0; this.pitch = 0;\n    this.target = { x: 0, z: 0, r: 0, pt: 0 };\n    this.speed = 0; this.phase = 0; this.anim = 0; this.time = Math.random() * 50;\n    this.form = 'human'; this.state = 'alive'; this.flash = false;\n    this.swingT = 0; this.twitch = 0;\n    this.human = this.buildHuman(color, hash(id + name));\n    this.monster = this.buildMonster();\n    this.monster.root.visible = false;\n    this.group.add(this.human.root, this.monster.root);\n    this.tag = makeNameSprite(name, color);\n    this.tag.position.y = 2.05;\n    this.group.add(this.tag);\n    this.setFlash(false);\n    this.model = null; this.hasGun = false; this.itemsVisible = false; this.disposed = false;\n    if (MODEL.enabled) loadModel().then((m) => { if (m && !this.disposed) this.useModel(m, color); });\n  }\n\n  // 불러온 3D 모델로 사람 모습을 교체\n  useModel(m, color) {\n    let holder;\n    try {\n      const obj = m.clone(m.gltf.scene);\n      holder = new THREE.Group();\n      obj.scale.setScalar(MODEL.scale); obj.rotation.y = MODEL.yaw;\n      holder.add(obj);\n      const tint = new THREE.Color(color);\n      let hand = null, head = null;\n      obj.traverse((o) => {\n        if (o.name === MODEL.handBone) hand = o;\n        if (o.name === MODEL.headBone) head = o;\n        if (o.isMesh || o.isSkinnedMesh) {\n          o.castShadow = true; o.frustumCulled = false; o.userData.sharedModel = true;\n          const ms = (Array.isArray(o.material) ? o.material : [o.material]).map((mm) => { const c = mm.clone(); if (c.color) c.color.lerp(tint, MODEL.tint); c.userData.ownMat = true; return c; });\n          o.material = Array.isArray(o.material) ? ms : ms[0];\n        }\n      });\n      const mixer = new THREE.AnimationMixer(obj), acts = {};\n      for (const k of ['idle', 'walk', 'run']) {\n        const clip = THREE.AnimationClip.findByName(m.gltf.animations, MODEL.anims[k]);\n        if (clip) { acts[k] = mixer.clipAction(clip); acts[k].play(); acts[k].setEffectiveWeight(k === 'idle' ? 1 : 0); }\n      }\n      if (!acts.idle && !acts.walk) throw new Error('애니메이션 이름이 맞지 않음');\n      // 손전등 빛줄기: 머리 높이에서 시선(pitch)을 따라감\n      const pitchG = pivot(0, 1.55, 0); holder.add(pitchG);\n      const cone = this.human.cone; this.human.headG.remove(cone); pitchG.add(cone); cone.position.set(0.1, -0.12, -0.2);\n      // 권총: 오른손 뼈에 붙임\n      const gun = makePistolModel(); gun.scale.setScalar(0.0); gun.visible = false;\n      const gp = pivot(0, 0, 0); gp.add(gun); (hand || holder).add(gp);\n      gun.scale.setScalar(hand ? 90 : 1.2); gun.rotation.set(0, Math.PI / 2, Math.PI / 2); gun.position.set(0, 0.06, 0.02);\n      const mf = new THREE.Sprite(new THREE.SpriteMaterial({ map: glowTexFor(), transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, opacity: 0 }));\n      mf.scale.set(0.5, 0.5, 1); mf.position.set(0, 0.3, 0.14); gun.add(mf);\n      this.model = { holder, mixer, acts, pitchG, gun, mf, hand };\n      this.human.root.visible = false;\n      holder.visible = this.form === 'human';\n      this.group.add(holder);\n      if (this.state === 'dead') { holder.rotation.x = Math.PI / 2; holder.position.set(0, 0.2, -0.8); }\n      this.setGun(this.hasGun); this.setFlash(this.flash);\n    } catch (e) {\n      console.warn('캐릭터 모델 적용 실패, 기본 모델 유지:', e && e.message);\n      if (holder && holder.parent) holder.parent.remove(holder);\n      this.model = null;\n    }\n  }\n\n  // ───────────────── 사람 ─────────────────\n  buildHuman(color, h) {\n    // 백룸 탐사대 방호복: hazmat.js 에서 깎고 눌러 만든 정밀 부품(약 2만 면)을 관절별로 합쳐 붙임. 플레이어 구분은 이마/팔/탱크 색 띠.\n    const MATS = {\n      suit: mat(0xe3c93a, 0.78), suitDk: mat(0xb39a22, 0.86), black: mat(0x101010, 0.55, 0.1),\n      metal: mat(0x7a7d80, 0.32, 0.65), band: mat(new THREE.Color(color), 0.55), sole: mat(0x060606, 0.9),\n      visor: new THREE.MeshStandardMaterial({ color: 0x040506, roughness: 0.08, metalness: 0.85, emissive: 0x0a1418, emissiveIntensity: 0.5 }),\n      glass: new THREE.MeshBasicMaterial({ color: 0x9fc4d4, transparent: true, opacity: 0.32, depthWrite: false }),\n    };\n    const root = new THREE.Group();\n    const J = { root };\n    for (const k of Object.keys(JOINTS)) { const jd = JOINTS[k]; J[k] = pivot(jd.at[0], jd.at[1], jd.at[2]); J[jd.parent].add(J[k]); }\n    const groups = new Map();\n    for (const pt of buildHazmat()) { const key = pt.joint + '|' + pt.mat; if (!groups.has(key)) groups.set(key, []); groups.get(key).push(pt.mesh); }\n    for (const [key, list] of groups) {\n      const [joint, matName] = key.split('|');\n      let geo = GEO_CACHE.get(key); if (!geo) { geo = meshToGeometry(THREE, mergeMeshes(list)); GEO_CACHE.set(key, geo); }\n      const mm = new THREE.Mesh(geo, MATS[matName]); mm.castShadow = matName === 'suit' || matName === 'suitDk'; mm.frustumCulled = false; mm.userData.sharedModel = true; J[joint].add(mm);\n    }\n    const hips = J.hips, spine = J.spine, headG = J.headG;\n    // 손전등 빛줄기(머리에 붙어 시선을 따라감)\n    const coneGeo = new THREE.ConeGeometry(1.3, 7, 24, 1, true); coneGeo.translate(0, -3.5, 0);\n    const cone = new THREE.Mesh(coneGeo, new THREE.MeshBasicMaterial({ color: 0xfff2b0, transparent: true, opacity: 0.055, blending: THREE.AdditiveBlending, depthWrite: false, side: THREE.DoubleSide }));\n    cone.rotation.x = Math.PI / 2; put(headG, cone, 0.1, -0.12, -0.2);\n\n    const L = { shoulder: J.shoulderL, elbow: J.elbowL }, R = { shoulder: J.shoulderR, elbow: J.elbowR };\n    const torch = new THREE.Mesh(new THREE.CylinderGeometry(0.024, 0.03, 0.17, 10), MATS.black); torch.rotation.x = Math.PI / 2; put(R.elbow, torch, 0, -0.34, -0.09);\n    this.torch = torch;\n    // 권총: 총을 주우면 손전등 대신 오른손에 듦\n    const gunPivot = pivot(0, -0.36, 0); gunPivot.rotation.x = Math.PI / 2;\n    const gunM = makePistolModel(); gunM.rotation.z = Math.PI; gunM.scale.setScalar(1.15); gunPivot.add(gunM);\n    gunPivot.visible = false; R.elbow.add(gunPivot);\n    this.gunPivot = gunPivot;\n    const muzzleFlash = new THREE.Sprite(new THREE.SpriteMaterial({ map: glowTexFor(), transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, opacity: 0 }));\n    muzzleFlash.scale.set(0.5, 0.5, 1); muzzleFlash.position.set(0, -0.035, 0.3); gunPivot.add(muzzleFlash);\n    this.muzzleFlash = muzzleFlash;\n\n    const LL = { thigh: J.thighL, knee: J.kneeL }, RL = { thigh: J.thighR, knee: J.kneeR };\n    root.scale.setScalar(0.96);\n    return {\n      root, hips, spine, headG, cone,\n      armL: L.shoulder, elbowL: L.elbow, armR: R.shoulder, elbowR: R.elbow,\n      thighL: LL.thigh, kneeL: LL.knee, thighR: RL.thigh, kneeR: RL.knee,\n    };\n  }\n\n  // ───────────────── 괴물 ─────────────────\n  buildMonster() {\n    if (!monsterFaceTex) monsterFaceTex = makeMonsterFace();\n    if (!glowTex) glowTex = makeGlow('255,50,25');\n    const body = mat(0x0b0b0c, 0.38, 0.25);          // 젖은 듯 윤기 도는 검은 몸\n    const bone = mat(0xcfc6ae, 0.7);\n    const pale = mat(0xd8d2c0, 0.6);\n    const mouthM = new THREE.MeshBasicMaterial({ color: 0x120405 });\n    const toothM = mat(0xeee6cf, 0.35);\n\n    const root = new THREE.Group();\n    const hips = pivot(0, 1.1, 0); root.add(hips);\n    put(hips, ball(0.12, body, 1.2, 0.7, 0.8), 0, 0, 0);\n    const spine = pivot(0, 0.1, 0); hips.add(spine);\n    const torso = cap(0.11, 0.65, body); torso.scale.z = 0.72; put(spine, torso, 0, 0.43, 0);\n    for (let i = 0; i < 6; i++) {                                           // 앞으로 드러난 갈비뼈\n      const rib = new THREE.Mesh(new THREE.TorusGeometry(0.108 - Math.abs(i - 2.5) * 0.004, 0.0075, 6, 16, Math.PI), bone);\n      rib.rotation.x = -Math.PI / 2; rib.scale.set(1, 0.75, 1); put(spine, rib, 0, 0.3 + i * 0.075, 0);\n    }\n    for (let i = 0; i < 7; i++) {                                           // 등뼈 가시\n      const sp = new THREE.Mesh(new THREE.ConeGeometry(0.018, 0.13 - i * 0.008, 6), bone);\n      sp.rotation.x = Math.PI / 2 + 0.45; put(spine, sp, 0, 0.12 + i * 0.1, 0.1);\n    }\n    const neck = new THREE.Mesh(new THREE.CylinderGeometry(0.03, 0.04, 0.26, 8), pale); put(spine, neck, 0, 0.99, 0);\n\n    // 머리: 길쭉한 두개골 + 번뜩이는 눈 + 이빨 두른 입\n    const headG = pivot(0, 1.12, 0); spine.add(headG);\n    const skull = ball(0.17, pale, 0.8, 1.45, 0.95); skull.castShadow = true; put(headG, skull, 0, 0.26, 0);\n    const face = new THREE.Mesh(new THREE.CircleGeometry(0.15, 24), new THREE.MeshBasicMaterial({ map: monsterFaceTex }));\n    face.scale.set(0.82, 1.45, 1); face.rotation.y = Math.PI; put(headG, face, 0, 0.26, -0.158);\n    const eyes = [];\n    for (const s of [-1, 1]) {\n      put(headG, ball(0.02, new THREE.MeshBasicMaterial({ color: 0xff3a1a })), s * 0.058, 0.33, -0.162);\n      const glow = new THREE.Sprite(new THREE.SpriteMaterial({ map: glowTex, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: 0.95 }));\n      glow.scale.set(0.2, 0.2, 1); put(headG, glow, s * 0.058, 0.33, -0.17); eyes.push(glow);\n    }\n    const mouthG = pivot(0, 0.12, -0.152); headG.add(mouthG);\n    const mouth = new THREE.Mesh(new THREE.CircleGeometry(1, 24), mouthM); mouth.scale.set(0.105, 0.045, 1); mouth.rotation.y = Math.PI; mouthG.add(mouth);\n    const TEETH = 18;\n    for (let i = 0; i < TEETH; i++) {                                       // 입 둘레의 뾰족한 이빨\n      const th = (i / TEETH) * Math.PI * 2, x = Math.cos(th) * 0.105, y = Math.sin(th) * 0.045;\n      const tooth = new THREE.Mesh(new THREE.ConeGeometry(0.0085, 0.05 + (i % 3) * 0.012, 5), toothM);\n      tooth.position.set(x, y, -0.004);\n      tooth.rotation.z = Math.atan2(x, -y); // 끝이 입 중심을 향함\n      mouthG.add(tooth);\n    }\n\n    // 팔: 무릎까지 늘어진 긴 팔 + 갈고리 손톱\n    const mkArm = (s) => {\n      const shoulder = pivot(s * 0.2, 0.78, 0); spine.add(shoulder);\n      put(shoulder, cap(0.032, 0.69, body), 0, -0.375, 0);\n      const elbow = pivot(0, -0.75, 0); shoulder.add(elbow);\n      put(elbow, cap(0.028, 0.79, body), 0, -0.425, 0);\n      const hand = pivot(0, -0.85, 0); elbow.add(hand);\n      put(hand, ball(0.04, pale, 1, 1.3, 0.8), 0, -0.03, 0);\n      const claws = [];\n      for (let i = 0; i < 5; i++) {\n        const c = new THREE.Mesh(new THREE.ConeGeometry(0.007, 0.24, 5), bone);\n        c.rotation.x = Math.PI; c.rotation.z = (i - 2) * 0.13; c.position.set((i - 2) * 0.017, -0.17, 0);\n        hand.add(c); claws.push(c);\n      }\n      return { shoulder, elbow, hand, claws };\n    };\n    const L = mkArm(-1), R = mkArm(1);\n\n    // 다리: 길고 가는 다리 + 발톱\n    const mkLeg = (s) => {\n      const thigh = pivot(s * 0.09, 0, 0); hips.add(thigh);\n      put(thigh, cap(0.045, 0.51, body), 0, -0.3, 0);\n      const knee = pivot(0, -0.6, 0); thigh.add(knee);\n      put(knee, cap(0.035, 0.45, body), 0, -0.26, 0);\n      for (let i = 0; i < 3; i++) {\n        const c = new THREE.Mesh(new THREE.ConeGeometry(0.01, 0.12, 5), bone);\n        c.rotation.x = -Math.PI / 2; put(knee, c, (i - 1) * 0.03, -0.53, -0.06);\n      }\n      return { thigh, knee };\n    };\n    const LL = mkLeg(-1), RL = mkLeg(1);\n    return {\n      root, hips, spine, headG, eyes, mouthG,\n      armL: L.shoulder, elbowL: L.elbow, handL: L.hand, clawsL: L.claws,\n      armR: R.shoulder, elbowR: R.elbow, handR: R.hand, clawsR: R.claws,\n      thighL: LL.thigh, kneeL: LL.knee, thighR: RL.thigh, kneeR: RL.knee,\n    };\n  }\n\n  // ───────────────── 상태 ─────────────────\n  setGun(on) {\n    this.hasGun = !!on; this.refreshItems();\n  }\n  // 들고 있는 아이템은 다른 플레이어에게 보이지 않음 (컷신의 보안관만 예외로 setItemsVisible(true))\n  setItemsVisible(v) { this.itemsVisible = !!v; this.refreshItems(); }\n  gunShown() { return this.hasGun && !!this.itemsVisible; }\n  refreshItems() {\n    const show = this.gunShown();\n    this.gunPivot.visible = show && !this.model; this.torch.visible = !show;\n    if (this.model) this.model.gun.visible = show;\n    this.human.cone.visible = this.flash && !show && this.form === 'human' && this.state === 'alive';\n  }\n  fire() { this.recoil = 1; (this.model ? this.model.mf : this.muzzleFlash).material.opacity = 1; }\n\n  setFlash(on) {\n    this.flash = !!on; this.refreshItems();\n  }\n\n  setMonsterForm(on) {\n    this.form = on ? 'monster' : 'human';\n    if (this.model) this.model.holder.visible = !on; else this.human.root.visible = !on;\n    this.monster.root.visible = on;\n    this.tag.visible = !on && this.state === 'alive';\n    this.setFlash(this.flash);\n  }\n\n  setState(s) {\n    this.state = s;\n    const alive = s === 'alive';\n    this.group.visible = s !== 'ghost';\n    this.tag.visible = alive && this.form === 'human';\n    const b = this.form === 'monster' ? this.monster : this.model && this.form === 'human' ? { root: this.model.holder } : this.human;\n    if (s === 'dead') {\n      // 등을 대고 누운 자세 + 팔다리가 벌어지고 고개가 꺾임\n      b.root.rotation.x = Math.PI / 2; b.root.position.y = 0.2; b.root.position.z = -0.8;\n      if (b === this.human) {\n        const h = this.human;\n        h.armL.rotation.set(0.1, 0, -0.75); h.armR.rotation.set(0.1, 0, 0.75);\n        h.elbowL.rotation.x = 0.3; h.elbowR.rotation.x = 0.2;\n        h.thighL.rotation.set(0, 0, -0.16); h.thighR.rotation.set(0, 0, 0.12);\n        h.kneeL.rotation.x = -0.05; h.kneeR.rotation.x = -0.12;\n        h.headG.rotation.set(0.1, 0, 0.35);\n      }\n    } else {\n      b.root.rotation.x = 0; b.root.position.y = 0; b.root.position.z = 0;\n    }\n    this.setFlash(this.flash);\n  }\n\n  setTarget(x, z, r, pt, a, f) {\n    this.target.x = x; this.target.z = z; this.target.r = r; this.target.pt = pt || 0;\n    this.anim = a || 0;\n    this.setFlash(!!f);\n  }\n\n  teleport(x, z, r = 0) {\n    this.group.position.set(x, 0, z);\n    this.target.x = x; this.target.z = z; this.target.r = r; this.yaw = r;\n    this.group.rotation.y = r;\n  }\n\n  // ───────────────── 매 프레임 ─────────────────\n  update(dt, camPos) {\n    if (this.state === 'ghost') return;\n    const pos = this.group.position;\n    if (this.state === 'dead') { this.group.rotation.y = this.yaw; return; }\n    this.time += dt;\n    const k = 1 - Math.exp(-dt * 14);\n    const dx = this.target.x - pos.x, dz = this.target.z - pos.z;\n    const inst = Math.hypot(dx, dz) * k / Math.max(dt, 0.001);\n    this.speed += (inst - this.speed) * Math.min(1, dt * 8);\n    pos.x += dx * k; pos.z += dz * k;\n    let dr = this.target.r - this.yaw;\n    dr = Math.atan2(Math.sin(dr), Math.cos(dr));\n    this.yaw += dr * k;\n    this.group.rotation.y = this.yaw;\n    this.pitch += (this.target.pt - this.pitch) * k;\n\n    const moving = clamp(this.speed / 3.2, 0, 1);\n    const run = clamp((this.speed - 3.6) / 2.2, 0, 1);\n    this.phase += dt * (2.4 + this.speed * 1.55);\n    if (this.form === 'monster') this.animMonster(dt, moving, run);\n    else if (this.model && !this.forceProc) this.animModel(dt, moving, run);\n    else if (this.cine) this.animCine(dt);\n    else this.animHuman(dt, moving, run);\n\n    if (camPos && this.tag.visible) {\n      const d = Math.hypot(camPos.x - pos.x, camPos.z - pos.z);\n      this.tag.material.opacity = d < 16 ? Math.min(1, (16 - d) / 5) : 0;\n    }\n  }\n\n  // ───── 처형 연출용 (직접 만든 관절 모델로만 연기함) ─────\n  forceProcedural(on) {\n    this.forceProc = !!on;\n    if (this.model) { this.model.holder.visible = !on && this.form === 'human'; this.human.root.visible = !!on && this.form === 'human'; }\n  }\n  // pose: 'hold'(양팔로 붙잡음) | 'held'(붙잡힌 채 버팀) | 'down'(바닥에 눕혀짐) | null\n  setCine(pose) {\n    this.cine = pose;\n    if (!pose) {\n      const h = this.human; h.root.rotation.set(0, 0, 0); h.root.position.set(0, 0, 0); h.headG.rotation.set(0, 0, 0);\n      h.armL.rotation.z = 0; h.armR.rotation.z = 0; this.cs = null;\n    }\n  }\n  // 포즈마다 '목표 관절값'을 정하고, 현재 값이 그쪽으로 부드럽게 따라가게 함 → 자세가 툭툭 튀지 않음\n  animCine(dt) {\n    const h = this.human, pose = this.cine, t = this.time, T = {};\n    const moving = clamp(this.speed / 3.2, 0, 1), sw = Math.sin(this.phase) * moving;\n    let wx = 0, wz = 0;\n    if (pose === 'hold') {\n      Object.assign(T, { aLx: 1.35, aRx: 1.35, aLz: -0.12, aRz: 0.12, eL: 0.3, eR: 0.3, rx: -0.2, rpz: -0.1 });\n      wz = Math.sin(t * 22) * 0.012;\n    } else if (pose === 'held') {\n      Object.assign(T, { aLx: 0.25, aRx: 0.25, aLz: -0.95, aRz: 0.95, eL: 0.15, eR: 0.15, hx: -0.45, rx: -0.14 });\n      wx = Math.sin(t * 38) * 0.015;                                         // 버둥거림\n    } else if (pose === 'kneel') {\n      Object.assign(T, { rpy: -0.42, rx: -0.1, tLx: 0.05, tRx: 0.05, kLx: -1.5, kRx: -1.5, aLx: 0.1, aRx: 0.1, aLz: -0.9, aRz: 0.9, eL: 0.2, eR: 0.2, hx: 0.5 });\n      wx = Math.sin(t * 30) * 0.008;\n    } else if (pose === 'down') {\n      Object.assign(T, { rx: Math.PI / 2, rpy: 0.2, rpz: -0.35, aLx: 0.1, aRx: 0.1, aLz: -0.75, aRz: 0.75, tLz: -0.16, tRz: 0.12, hx: 0.1, hz: 0.35 });\n    } else {                                                                 // 'relax': 팔을 내리고 걸어 나감\n      Object.assign(T, { aLx: sw * 0.55, aRx: -sw * 0.55, eL: 0.15, eR: 0.15, tLx: -sw * 0.5, tRx: sw * 0.5, kLx: -Math.max(0, sw) * 0.5, kRx: -Math.max(0, -sw) * 0.5 });\n    }\n    const cs = this.cs || (this.cs = {});\n    const k = 1 - Math.exp(-dt * ({ hold: 6, held: 5, kneel: 2.6, down: 3.4 }[pose] || 4));\n    for (const key of ['aLx', 'aRx', 'aLz', 'aRz', 'eL', 'eR', 'rx', 'rpy', 'rpz', 'tLx', 'tRx', 'tLz', 'tRz', 'kLx', 'kRx', 'hx', 'hz']) cs[key] = (cs[key] || 0) + ((T[key] || 0) - (cs[key] || 0)) * k;\n    h.armL.rotation.x = cs.aLx; h.armR.rotation.x = cs.aRx; h.armL.rotation.z = cs.aLz; h.armR.rotation.z = cs.aRz;\n    h.elbowL.rotation.x = cs.eL; h.elbowR.rotation.x = cs.eR;\n    h.thighL.rotation.x = cs.tLx; h.thighR.rotation.x = cs.tRx; h.thighL.rotation.z = cs.tLz; h.thighR.rotation.z = cs.tRz;\n    h.kneeL.rotation.x = cs.kLx; h.kneeR.rotation.x = cs.kRx;\n    h.root.rotation.x = cs.rx; h.root.position.set(wx, cs.rpy, cs.rpz + wz);\n    h.headG.rotation.set(cs.hx, 0, cs.hz + (pose === 'kneel' ? Math.sin(t * 5) * 0.06 : 0));\n    if (pose === 'down' && this.twitch > 0) {                                // 총 맞은 뒤 경련\n      this.twitch = Math.max(0, this.twitch - dt * 0.6); const q = this.twitch;\n      h.armL.rotation.x += Math.sin(t * 44) * 0.35 * q; h.armR.rotation.x += Math.sin(t * 37 + 1) * 0.3 * q;\n      h.thighL.rotation.x += Math.sin(t * 41) * 0.25 * q; h.thighR.rotation.x += Math.sin(t * 35) * 0.2 * q; h.headG.rotation.z += Math.sin(t * 50) * 0.18 * q;\n    }\n  }\n\n  animModel(dt, moving, run) {\n    const M = this.model, a = M.acts, k = Math.min(1, dt * 8);\n    const want = { idle: 1 - moving, walk: moving * (1 - run), run: moving * run };\n    for (const n of ['idle', 'walk', 'run']) if (a[n]) { const cur = a[n].getEffectiveWeight(); a[n].setEffectiveWeight(cur + (want[n] - cur) * k); }\n    if (a.walk) a.walk.timeScale = clamp(this.speed / 2.3, 0.6, 1.6);\n    M.mixer.update(dt);\n    M.pitchG.rotation.x = this.pitch * 0.8;\n    M.mf.material.opacity = Math.max(0, M.mf.material.opacity - dt * 14);\n  }\n\n  animHuman(dt, moving, run) {\n    const h = this.human, ph = this.phase, s = Math.sin(ph), c = Math.cos(ph), t = this.time;\n    const A = (0.5 + 0.38 * run) * moving;\n    h.thighL.rotation.x = s * A; h.thighR.rotation.x = -s * A;\n    const kb = 0.08 * moving, ks = (0.3 + 0.55 * run) * moving;\n    h.kneeL.rotation.x = -(kb + ks * Math.max(0, c));      // 다리를 앞으로 휘두를 때 무릎이 접힘\n    h.kneeR.rotation.x = -(kb + ks * Math.max(0, -c));\n    // 팔은 다리 반대로. 손전등을 켰으면 오른팔을 앞으로 들고 있음\n    h.armL.rotation.x = -s * A * 0.95; h.elbowL.rotation.x = 0.15 + 0.12 * moving + 0.6 * run * moving;\n    if (this.gunShown()) {                                                  // 총: 팔을 앞으로 쭉 뻗어 조준\n      this.recoil = Math.max(0, (this.recoil || 0) - dt * 6);\n      h.armR.rotation.x = 1.35 + this.recoil * 0.25; h.elbowR.rotation.x = 0.12;\n      this.muzzleFlash.material.opacity = Math.max(0, this.muzzleFlash.material.opacity - dt * 14);\n    } else if (this.flash) { h.armR.rotation.x = 0.55 + s * 0.03 * moving; h.elbowR.rotation.x = 0.95; }\n    else { h.armR.rotation.x = s * A * 0.95; h.elbowR.rotation.x = 0.15 + 0.12 * moving + 0.6 * run * moving; }\n    h.armL.rotation.z = -0.05 - 0.04 * (1 - moving); h.armR.rotation.z = this.flash || this.gunShown() ? 0.02 : 0.05 + 0.04 * (1 - moving);\n    h.hips.position.y = 0.95 + Math.abs(c) * (0.025 + 0.03 * run) * moving - 0.01 * run;\n    h.hips.rotation.y = -s * 0.06 * moving;\n    h.spine.rotation.y = s * 0.08 * moving;\n    h.spine.rotation.x = -0.03 * moving - 0.2 * run * moving;               // 달릴 땐 상체가 숙여짐\n    h.spine.scale.y = 1 + Math.sin(t * 1.7) * 0.008;                        // 숨쉬기\n    h.headG.rotation.x = this.pitch * 0.7 - h.spine.rotation.x;\n    h.headG.rotation.y = Math.sin(t * 0.55) * 0.12 * (1 - moving);          // 서 있을 땐 두리번\n  }\n\n  animMonster(dt, moving, run) {\n    const m = this.monster, ph = this.phase * 0.8, s = Math.sin(ph), c = Math.cos(ph), t = this.time;\n    const lunge = Math.max(0, this.swingT) / 0.35;\n    const A = (0.42 + 0.35 * run) * moving;\n    m.thighL.rotation.x = s * A; m.thighR.rotation.x = -s * A;\n    const ks = (0.5 + 0.5 * run) * moving;\n    m.kneeL.rotation.x = -(0.1 + ks * Math.max(0, c)); m.kneeR.rotation.x = -(0.1 + ks * Math.max(0, -c));\n    m.hips.position.y = 1.1 + Math.abs(c) * 0.035 * moving - 0.04 * run;\n    m.hips.rotation.z = s * 0.06 * moving;                                  // 비틀거리는 걸음\n    m.hips.rotation.y = -s * 0.1 * moving;\n    m.spine.rotation.x = -0.1 * moving - 0.38 * run * moving + lunge * 0.0; // 달릴 땐 몸을 앞으로 던짐\n    m.spine.scale.y = 1 + Math.sin(t * 1.3) * 0.012;\n    if (lunge <= 0) {\n      // 길게 늘어진 팔이 걸음에 맞춰 흔들림 (달리면 뒤로 젖혀짐)\n      const back = run * 0.9;\n      m.armL.rotation.x = -s * A * 0.5 + back; m.armR.rotation.x = s * A * 0.5 + back;\n      m.armL.rotation.z = 0.12 + Math.sin(t * 0.9) * 0.04; m.armR.rotation.z = -0.12 - Math.sin(t * 0.9 + 1) * 0.04;\n      m.elbowL.rotation.x = 0.28 + Math.sin(ph * 0.5 + 1) * 0.12; m.elbowR.rotation.x = 0.28 + Math.sin(ph * 0.5 + 2) * 0.12;\n    }\n    // 손가락 꿈틀\n    for (const claws of [m.clawsL, m.clawsR]) claws.forEach((cl, i) => { cl.rotation.x = Math.PI + Math.sin(t * 6 + i * 1.7) * 0.18; });\n    // 머리: 느리게 기울며 고개를 돌리다가 가끔 뚝 꺾임\n    this.twitch = Math.max(0, this.twitch - dt * 6);\n    if (Math.random() < dt * 0.6) this.twitch = 1;\n    m.headG.rotation.z = Math.sin(t * 0.8) * 0.16 + (this.twitch > 0.3 ? (Math.random() - 0.5) * 0.5 * this.twitch : 0);\n    m.headG.rotation.y = Math.sin(t * 0.5) * 0.3 * (1 - moving);\n    m.headG.rotation.x = this.pitch * 0.6 - m.spine.rotation.x;\n    // 눈이 심장박동처럼 번뜩임\n    const pulse = 0.75 + Math.sin(t * 5) * 0.2 + (Math.random() < 0.02 ? 0.3 : 0);\n    m.eyes.forEach((e) => { e.material.opacity = clamp(pulse, 0.3, 1); e.scale.set(0.2 * pulse + 0.03, 0.2 * pulse + 0.03, 1); });\n    // 가끔 몸이 지직거리듯 순간 떨림\n    m.root.position.x = Math.random() < dt * 0.25 ? (Math.random() - 0.5) * 0.12 : m.root.position.x * 0.6;\n  }\n\n  // 공격: 두 팔을 번쩍 들어 내리치며 앞으로 덮침\n  swing() { this.swingT = 0.35; }\n  tickSwing(dt) {\n    if (!(this.swingT > 0)) { if (this.swingT !== 0 && this.form === 'monster') this.monster.root.position.z = 0; this.swingT = 0; return; }\n    this.swingT -= dt;\n    const p = 1 - Math.max(0, this.swingT) / 0.35;                         // 0 → 1\n    const a = Math.sin(p * Math.PI);\n    const m = this.monster;\n    m.armL.rotation.x = -a * 2.6; m.armR.rotation.x = -a * 2.6;\n    m.elbowL.rotation.x = 0.2 + a * 0.4; m.elbowR.rotation.x = 0.2 + a * 0.4;\n    m.armL.rotation.z = 0.12 + a * 0.2; m.armR.rotation.z = -0.12 - a * 0.2;\n    m.spine.rotation.x = -a * 0.45;\n    m.root.position.z = -a * 0.5;\n    if (this.swingT <= 0) { m.root.position.z = 0; this.swingT = 0; }\n  }\n\n  dispose() {\n    this.disposed = true;\n    this.group.traverse((o) => {\n      if (o.userData && o.userData.sharedModel) {                // 모델의 도형/질감은 모두가 공유 → 내 재질 복사본만 정리\n        (Array.isArray(o.material) ? o.material : [o.material]).forEach((m) => m && m.dispose && m.dispose());\n        return;\n      }\n      if (o.geometry) o.geometry.dispose();\n      if (o.material) {\n        const ms = Array.isArray(o.material) ? o.material : [o.material];\n        ms.forEach((m) => { if (m.map && m.map !== monsterFaceTex && m.map !== glowTex) m.map.dispose(); m.dispose(); });\n      }\n    });\n  }\n}\n", "/js/cinematic.js": "// 처형 컷신: 영화처럼 여러 컷으로 나눠 찍는다.\n//  1) 낮은 와이드(사수 어깨 너머)  2) 피해자 얼굴 클로즈업  3) 측면: 무릎 꿇리고 눕힘  4) 총구 클로즈업\n//  5) 발사 순간 슬로모션(스파크·피·유리파편·탄피·연기)  6) 크레인으로 빠지는 롱샷\n// 조명은 어둡게 줄이고 차가운 스포트라이트 한 줄기만 남긴다. 생존자 피=빨강, 괴물 피=초록.\nimport * as THREE from 'three';\nimport { Avatar } from './avatars.js';\nimport { segmentBlock, isBlocked } from './mapgen.js';\n\nconst BLOOD = { survivor: 0xa10c0c, monster: 0x3be028 };\nconst NOM = 12;                                    // 컷 시간표의 기준 길이(초). 실제 길이(dur)에 맞춰 늘이고 줄임\nconst ease = (t) => t * t * (3 - 2 * t);\nconst lerp = (a, b, t) => a + (b - a) * t;\nconst mix3 = (a, b, t) => [lerp(a[0], b[0], t), lerp(a[1], b[1], t), lerp(a[2], b[2], t)];\nconst rnd = (a, b) => a + Math.random() * (b - a);\n\nexport class Execution {\n  // info: 서버 exec 메시지 {victim, holders[], shooter, role, stage{x,z}, dur}\n  // opts: { sound, renderer, fx(element) }\n  constructor(scene, camera, info, people, opts = {}) {\n    this.scene = scene; this.camera = camera; this.info = info; this.opts = opts; this.sound = opts.sound || null;\n    this.rt = 0; this.dur = (info.dur || 12000) / 1000; this.ts = 1; this.st = 0;\n    this.stage = info.stage; this.avs = new Map(); this.done = false; this.disposed = false;\n    this.flags = {}; this.parts = []; this.decals = []; this.extra = []; this.shake = 0; this.heartT = 0;\n    this.onReveal = null; this.onShot = null;\n    const S = this.stage;\n    this.L = opts.layout || null; this.grid = opts.grid || null; this.wallH = (this.L && this.L.wallH) || 3.1;\n    // 사방으로 얼마나 트여 있는지(벽까지 거리)를 재서, 배우들이 벽 속에 서지 않게 거리를 줄임\n    const room = (dx, dz) => { if (!this.L || !this.grid) return 9; let d = 0; while (d < 9 && !isBlocked(this.L, this.grid, S.x + dx * (d + 0.25), S.z + dz * (d + 0.25), 0.4)) d += 0.25; return d; };\n    this.room = { pz: room(0, 1), nz: room(0, -1), px: room(1, 0), nx: room(-1, 0) };\n    this.sd0 = Math.max(2.2, Math.min(6.2, this.room.pz - 0.3)); this.sd1 = Math.min(2.45, this.sd0 - 0.1);   // 사수 시작/최종 거리\n    this.hd = (side) => Math.max(1.5, Math.min(4.4, (side < 0 ? this.room.nx : this.room.px) - 0.3));\n    this.hout = (side) => Math.max(1.6, Math.min(2.7, (side < 0 ? this.room.nx : this.room.px) - 0.3));\n    const mk = (id, x, z, r) => {\n      const p = people.get(id) || { name: '?', color: '#cccccc' };\n      const a = new Avatar('cine_' + id, p.name, p.color);\n      a.forceProcedural(true); a.teleport(x, z, r); a.tag.visible = false; scene.add(a.group); this.avs.set(id, a); return a;\n    };\n    this.victim = mk(info.victim, S.x, S.z, Math.PI);                       // 피해자는 사수 쪽(+z)을 바라봄\n    this.holders = (info.holders || []).map((id, i) => { const side = i === 0 ? -1 : 1; return { id, side, av: mk(id, S.x + side * this.hd(side), S.z - 0.3, side < 0 ? -Math.PI / 2 : Math.PI / 2) }; });\n    const sid = info.shooter;\n    this.shooter = sid && sid !== info.victim ? (this.avs.get(sid) || mk(sid, S.x, S.z + this.sd0, 0)) : null;\n    if (this.shooter) { this.shooter.teleport(S.x, S.z + this.sd0, 0); this.shooter.setItemsVisible(true); this.shooter.setGun(true); }\n    this.col = BLOOD[info.role] || BLOOD.survivor;\n    // 공유 지오메트리/재질(피 입자)\n    this.gDrop = new THREE.SphereGeometry(1, 6, 5); this.gDecal = new THREE.CircleGeometry(1, 14);\n    this.mBlood = new THREE.MeshBasicMaterial({ color: this.col });\n    this.mMist = new THREE.MeshBasicMaterial({ color: this.col, transparent: true, opacity: 0.35, depthWrite: false });\n    this.mGlass = new THREE.MeshBasicMaterial({ color: 0xcfe8f4, transparent: true, opacity: 0.75 });\n    this.mSmoke = new THREE.MeshBasicMaterial({ color: 0x9a9a9a, transparent: true, opacity: 0.22, depthWrite: false });\n    this.mBrass = new THREE.MeshBasicMaterial({ color: 0xd8a830 });\n    this.mDecal = new THREE.MeshBasicMaterial({ color: this.col, transparent: true, opacity: 0.93, depthWrite: false });\n    // 조명: 월드 조명을 어둡게, 무대 위에 차가운 스포트라이트 + 바닥 쪽 림라이트\n    this.dimmed = [];\n    if (scene.traverse) scene.traverse((o) => { if (o.isLight) this.dimmed.push({ o, i: o.intensity }); });\n    this.spot = new THREE.SpotLight(0xd6e6ff, 360, 18, 0.5, 0.65, 2); this.spot.position.set(S.x + 0.6, 5.6, S.z + 1.2);\n    this.spot.target.position.set(S.x, 0, S.z + 0.8); scene.add(this.spot); scene.add(this.spot.target);\n    this.rim = new THREE.PointLight(0x6a86ff, 5, 9, 2); this.rim.position.set(S.x - 2.2, 1.0, S.z - 2.2); scene.add(this.rim);\n    this.blast = new THREE.PointLight(0xffe2a8, 0, 12, 2); scene.add(this.blast);\n    this.pool = null; this.poolLight = null;\n    this.exp0 = opts.renderer ? opts.renderer.toneMappingExposure : null; this.fov0 = camera.fov;\n    this.camPos = new THREE.Vector3(S.x, 1.5, S.z + 8); this.look = new THREE.Vector3(S.x, 1, S.z);\n    if (this.sound) { this.stopDrone = this.sound.cineDrone ? this.sound.cineDrone() : null; }\n  }\n\n  // ───── 컷(샷) 정의: [시작, 끝, 위치A, 위치B, 바라볼곳A, 바라볼곳B, 화각] (스테이지 기준 좌표) ─────\n  _shots() {\n    const S = this.stage, a = this.sd0, b = this.sd1, hd = [S.x, 1.18, S.z - 0.05];\n    const P = (x, y, z) => [S.x + x, y, S.z + z];\n    const gun = P(0.2, 1.28, b - 0.7), face = [S.x, 1.2, S.z];\n    return [\n      [0.0, 2.2, P(2.4, 0.55, a + 1.4), P(1.4, 0.8, a + 0.4), P(0, 1.0, 0), P(0, 1.1, 0.2), 40],               // 1 낮은 와이드(사수 어깨 너머)\n      [2.2, 4.0, P(0.45, 1.55, 3.0), P(0.12, 1.5, 1.4), P(0, 1.55, 0), P(0, 1.45, 0), 30],                     // 2 얼굴 클로즈업(들어가며)\n      [4.0, 5.9, P(3.1, 1.0, 2.0), P(2.5, 0.75, 1.5), P(0, 0.85, 0), P(0, 0.6, 0), 36],                        // 3 측면: 꿇리는 모습\n      [5.9, 6.8, P(-0.9, 1.25, b + 0.7), P(-0.6, 1.3, b + 0.1), gun, face, 26],                                 // 4 총구 → 피해자 랙포커스\n      [6.8, 8.4, P(-1.5, 1.2, 0.7), P(-1.0, 1.0, 0.25), hd, [S.x, 0.6, S.z - 0.7], 32],                         // 5 발사 슬로모션(옆모습, 쓰러짐을 따라감)\n      [8.4, 20, P(3.0, 2.0, 4.2), P(2.2, 3.5, 3.2), P(0, 0.2, -0.9), P(0, 0.1, -0.9), 44],                      // 6 크레인 롱샷\n    ];\n  }\n\n  _spawnBlood(n, spread, speed) {\n    const S = this.stage, hx = S.x, hy = 1.12, hz = S.z - 0.12;\n    for (let k = 0; k < n; k++) {\n      const big = Math.random() < 0.25, mist = Math.random() < 0.3;\n      const m = new THREE.Mesh(this.gDrop, mist ? this.mMist : this.mBlood);\n      const r = mist ? rnd(0.04, 0.09) : big ? rnd(0.022, 0.034) : rnd(0.008, 0.02);\n      m.scale.set(r, r * (mist ? 1 : rnd(1, 1.7)), r); m.position.set(hx + rnd(-0.03, 0.03), hy + rnd(0, 0.05), hz + rnd(-0.03, 0.03));\n      // 총알이 들어온 반대쪽(−z 와 위쪽)으로 뿜어져 나옴\n      const a = rnd(-spread, spread), e = rnd(0.2, 1.1);\n      const sp = speed * rnd(0.4, 1.0);\n      this.parts.push({ m, vx: Math.sin(a) * sp * 0.7, vy: Math.sin(e) * sp * 0.9 + 0.6, vz: -Math.cos(a) * sp * rnd(0.3, 1), land: false, mist, life: rnd(0.4, 1.0) });\n      this.scene.add(m);\n    }\n  }\n  _spawnGlass(n) {\n    const S = this.stage;\n    for (let k = 0; k < n; k++) {\n      const m = new THREE.Mesh(this.gDrop, this.mGlass); const r = rnd(0.008, 0.02); m.scale.set(r, r * 0.3, r * 1.6);\n      m.position.set(S.x + rnd(-0.06, 0.06), 1.1, S.z - 0.15 + rnd(-0.05, 0.05)); m.rotation.set(rnd(0, 3), rnd(0, 3), rnd(0, 3));\n      this.parts.push({ m, vx: rnd(-2.2, 2.2), vy: rnd(1.5, 4.2), vz: rnd(-3, 1.4), land: false, spin: rnd(-12, 12), life: 9 });\n      this.scene.add(m);\n    }\n  }\n  _smoke() {\n    if (!this.shooter) return; const g = this.shooter.group.position;\n    for (let k = 0; k < 7; k++) {\n      const m = new THREE.Mesh(this.gDrop, this.mSmoke); const r = rnd(0.03, 0.06); m.scale.setScalar(r); m.position.set(g.x + 0.2 + rnd(-0.03, 0.03), 1.2 + rnd(-0.03, 0.03), g.z - 0.75 - k * 0.05);\n      this.parts.push({ m, vx: rnd(-0.1, 0.1), vy: rnd(0.15, 0.35), vz: rnd(-0.4, -0.1), land: false, grow: 1.6, smoke: true, life: rnd(1.4, 2.4), age: 0 });\n      this.scene.add(m);\n    }\n  }\n  _casing() {\n    if (!this.shooter) return; const g = this.shooter.group.position;\n    const m = new THREE.Mesh(new THREE.CylinderGeometry(0.004, 0.004, 0.019, 6), this.mBrass); m.position.set(g.x + 0.25, 1.2, g.z - 0.35);\n    this.extra.push(m.geometry); this.parts.push({ m, vx: 1.6, vy: 2.2, vz: 0.5, land: false, spin: 18, life: 9, casing: true }); this.scene.add(m);\n  }\n\n  _step(dt) {            // 입자 물리 (슬로모션 적용된 dt)\n    for (let i = this.parts.length - 1; i >= 0; i--) {\n      const b = this.parts[i];\n      if (b.smoke) { b.age += dt; b.m.position.x += b.vx * dt; b.m.position.y += b.vy * dt; b.m.position.z += b.vz * dt; b.m.scale.multiplyScalar(1 + b.grow * dt); b.m.material.opacity = Math.max(0, 0.22 * (1 - b.age / b.life)); if (b.age > b.life) { this.scene.remove(b.m); this.parts.splice(i, 1); } continue; }\n      if (b.land) continue;\n      b.vy -= 9.8 * dt; b.m.position.x += b.vx * dt; b.m.position.y += b.vy * dt; b.m.position.z += b.vz * dt;\n      if (b.spin) { b.m.rotation.x += b.spin * dt; b.m.rotation.z += b.spin * 0.7 * dt; }\n      if (b.mist) { b.life -= dt; b.m.scale.multiplyScalar(1 + 0.8 * dt); if (b.life <= 0) { this.scene.remove(b.m); this.parts.splice(i, 1); continue; } }\n      if (b.m.position.y <= 0.03) {\n        b.m.position.y = 0.03;\n        if (b.casing && !b.bounced) { b.bounced = true; b.vy = 0.9; b.vx *= 0.4; b.vz *= 0.4; if (this.sound && this.sound.casing) this.sound.casing(); continue; }\n        b.land = true;\n        if (b.mist) { this.scene.remove(b.m); this.parts.splice(i, 1); continue; }\n        if (!b.spin && !b.casing && this.decals.length < 90) {   // 바닥에 튄 자국\n          const sz = b.m.scale.x * rnd(2.2, 4.5);\n          const d = new THREE.Mesh(this.gDecal, this.mDecal); d.rotation.x = -Math.PI / 2; d.position.set(b.m.position.x, 0.012 + this.decals.length * 0.00005, b.m.position.z); d.scale.set(sz * rnd(0.8, 1.6), sz, 1);\n          this.scene.add(d); this.decals.push(d); this.scene.remove(b.m); this.parts.splice(i, 1);\n        } else b.m.scale.y = Math.max(b.m.scale.y * 0.4, 0.003);\n      }\n    }\n  }\n\n  update(dtReal) {\n    if (this.done) { this._camera(0); return; }\n    const S = this.stage, k = NOM / this.dur;\n    this.rt += dtReal; const T = this.rt * k;                 // 시간표 기준 시각(초)\n    // 슬로모션: 발사 순간 거의 정지 → 느리게 → 서서히 복귀\n    let ts = 1;\n    if (T > 6.8 && T < 9.4) ts = T < 6.92 ? 0.03 : T < 8.4 ? 0.26 : 0.26 + (T - 8.4) / 1.0 * 0.74;\n    this.ts = ts; const dt = dtReal * ts, tdt = dtReal; void tdt;\n    this.st += dt;\n\n    // ── 연기 타임라인 ──\n    const FACE = (side) => (side < 0 ? -Math.PI / 2 : Math.PI / 2);\n    if (T < 2.2) {   // 두 명이 양옆에서 다가와 팔을 뻗음\n      for (const h of this.holders) { const d = this.hd(h.side); h.av.setTarget(S.x + h.side * lerp(d, 1.15, ease(Math.min(1, T / 2.0))), S.z - 0.1, FACE(h.side), 0, T < 1.95 ? 1 : 0, 0); }\n      if (this.shooter) this.shooter.setTarget(S.x, S.z + lerp(this.sd0, this.sd0 - 0.9, ease(Math.min(1, T / 2.2))), 0, -0.1, 0.6, 0);\n    }\n    if (T >= 2.1 && !this.flags.grab) { this.flags.grab = 1; for (const h of this.holders) h.av.setCine('hold'); this.victim.setCine('held'); if (this.sound) this.sound.grab(); }\n    if (T >= 3.2 && !this.flags.struggle) { this.flags.struggle = 1; if (this.sound) { this.sound.grab(); this.sound.scream(); } }\n    if (T >= 2.2 && T < 5.5) for (const h of this.holders) h.av.setTarget(S.x + h.side * lerp(1.15, 1.0, ease(Math.min(1, (T - 3.4) / 1.2))), S.z - 0.05, FACE(h.side), 0, 0, 0);   // 붙잡고 선 채 버팀(다리는 가만히)\n    if (T >= 3.9 && !this.flags.kneel) { this.flags.kneel = 1; this.victim.setCine('kneel'); if (this.sound) this.sound.thud(); }   // 잡힌 채 천천히 꿇림\n    if (T >= 5.4 && !this.flags.release) { this.flags.release = 1; for (const h of this.holders) h.av.setCine('relax'); }\n    if (T >= 5.4) for (const h of this.holders) h.av.setTarget(S.x + h.side * lerp(1.0, this.hout(h.side), ease(Math.min(1, (T - 5.4) / 1.3))), S.z + 0.2, FACE(h.side), 0, 0, 0);\n    if (this.shooter && T >= 2.2 && T < 6.8) this.shooter.setTarget(S.x + 0.06, S.z + lerp(this.sd0 - 0.9, this.sd1, ease(Math.min(1, (T - 2.2) / 3.4))), 0, -0.55, T < 5.6 ? 1 : 0, 0);\n    if (T >= 5.6 && !this.flags.cock) { this.flags.cock = 1; if (this.sound) this.sound.cock(); }\n    if (T >= 6.8 && !this.flags.shot) {\n      this.flags.shot = 1; this.shake = 1;\n      if (this.shooter) this.shooter.fire();\n      this.victim.twitch = 1; this.victim.setCine('down'); this._spawnBlood(70, 1.1, 4.6); this._spawnGlass(12); this._smoke(); this._casing();\n      this.pool = new THREE.Mesh(this.gDecal, this.mDecal); this.pool.rotation.x = -Math.PI / 2; this.pool.position.set(S.x, 0.02, S.z - 0.9); this.pool.scale.setScalar(0.04); this.scene.add(this.pool);\n      this.poolLight = new THREE.PointLight(this.col, 6, 7, 2); this.poolLight.position.set(S.x, 0.25, S.z - 0.8); this.scene.add(this.poolLight);\n      this.blast.position.set(S.x, 1.2, S.z + 0.9); this.blast.intensity = 220; this.flags.blastT = 0;\n      if (this.sound) { this.sound.cineShot(); setTimeout(() => this.sound.wet && this.sound.wet(), 160); }\n      if (this.opts.fx) { const f = this.opts.fx; f.style.transition = 'none'; f.style.background = '#fff'; f.style.opacity = '0.95'; requestAnimationFrame(() => { f.style.transition = 'opacity 0.9s, background 0.9s'; f.style.background = '#' + this.col.toString(16).padStart(6, '0'); f.style.opacity = '0.32'; setTimeout(() => { f.style.transition = 'opacity 1.6s'; f.style.opacity = '0'; }, 500); }); }\n      if (this.onShot) this.onShot(this.info.role);\n    }\n    if (this.flags.shot && T < 8.6 && this.flags.sprayT === undefined) this.flags.sprayT = 0;\n    if (this.flags.shot && T < 7.6) { this.flags.sprayT = (this.flags.sprayT || 0) + dt; if (Math.random() < dtReal * 30 * ts / 0.3 && this.flags.sprayT < 0.5) this._spawnBlood(3, 0.9, 3.2); }\n    if (T >= 8.3 && !this.reveal) { this.reveal = true; if (this.onReveal) this.onReveal(this.info.role); }\n    if (this.pool) { const q = Math.min(1, (T - 6.8) / 4.5); this.pool.scale.setScalar(0.04 + 0.62 * (1 - (1 - q) * (1 - q))); }\n    if (this.flags.blastT !== undefined) { this.flags.blastT += dtReal; this.blast.intensity = Math.max(0, 220 * Math.exp(-this.flags.blastT * 22)); }\n\n    // 심장 박동음(총을 쏘기 전 점점 빨라짐)\n    if (this.sound && T > 2 && T < 6.8) { this.heartT -= dtReal; if (this.heartT <= 0) { this.sound.thump(0.35 + (T - 2) * 0.06); this.heartT = lerp(0.95, 0.42, (T - 2) / 4.8); } }\n    if (T >= 6.8 && this.stopDrone) { this.stopDrone(0.4); this.stopDrone = null; }\n\n    // ── 조명 ──\n    const dim = 0.2 + (this.flags.shot ? 0.05 : 0);\n    for (const d of this.dimmed) d.o.intensity = d.i * dim;\n    const fl = (T > 4 && T < 6.8) ? 0.82 + Math.sin(T * 41) * 0.1 + (Math.random() < 0.06 ? -0.35 : 0) : 1;     // 긴장 구간 깜박임\n    this.spot.intensity = 360 * fl; this.rim.intensity = 5 + (this.poolLight ? 0 : 0);\n    if (this.opts.renderer && this.exp0 != null) this.opts.renderer.toneMappingExposure = this.exp0 * 0.9;\n    if (this.poolLight) this.poolLight.intensity = 4 + 2 * Math.sin(T * 3);\n\n    this._step(dt);\n    for (const a of this.avs.values()) a.update(dt, this.camPos);\n    for (const a of this.avs.values()) a.tickSwing(dt);\n    this._camera(dtReal, T);\n    if (this.rt >= this.dur) this.done = true;\n  }\n\n  _camera(dtReal, Tin) {\n    const T = Tin === undefined ? NOM : Tin, shots = this._shots();\n    let sh = shots[shots.length - 1]; for (const s of shots) if (T >= s[0] && T < s[1]) { sh = s; break; }\n    const u = ease(Math.min(1, Math.max(0, (T - sh[0]) / Math.max(0.01, Math.min(sh[1], NOM + 2) - sh[0]))));\n    const p = mix3(sh[2], sh[3], u), l = mix3(sh[4], sh[5], u);\n    // 핸드헬드 흔들림 + 발사 충격\n    this.shake = Math.max(0, this.shake - dtReal * 2.4);\n    const t = this.rt, hs = 0.012 + (T > 2.2 && T < 4 ? 0.02 : 0) + this.shake * 0.12;\n    const nx = Math.sin(t * 7.3) + Math.sin(t * 13.1) * 0.5, ny = Math.sin(t * 8.7 + 1) + Math.sin(t * 11.9) * 0.5, nz = Math.sin(t * 6.1 + 2);\n    this.camPos.set(p[0] + nx * hs, p[1] + ny * hs, p[2] + nz * hs * 0.6);\n    const pulled = this._keepInside(this.camPos);\n    this.look.set(l[0] + nx * hs * 0.5, l[1] + ny * hs * 0.5, l[2]);\n    this.camera.position.copy(this.camPos);\n    const dx = this.look.x - this.camPos.x, dy = this.look.y - this.camPos.y, dz = this.look.z - this.camPos.z;\n    const roll = (T > 2.2 && T < 4 ? 0.045 : 0) + this.shake * 0.05 * Math.sin(t * 40) + (T > 4 && T < 5.9 ? -0.025 : 0);\n    this.camera.rotation.set(Math.atan2(dy, Math.hypot(dx, dz)), Math.atan2(-dx, -dz), roll, 'YXZ');\n    // 화각: 컷마다 + 발사 순간 줌 펀치\n    const punch = this.flags.shot ? Math.max(0, 1 - (T - 6.8) / 0.5) * 9 : 0;\n    const fov = sh[6] - punch + pulled * 16;\n    if (Math.abs(this.camera.fov - fov) > 0.01) { this.camera.fov = fov; if (this.camera.updateProjectionMatrix) this.camera.updateProjectionMatrix(); }\n  }\n\n  // 카메라가 벽/기둥/천장 뒤로 넘어가지 않게: 무대 중심에서 카메라 쪽으로 쏜 선이 막히면 그 앞까지만 당겨 옴. 당긴 정도(0~1)를 돌려줌\n  _keepInside(pos) {\n    const S = this.stage; let pulled = 0;\n    pos.y = Math.min(pos.y, this.wallH - 0.3); pos.y = Math.max(pos.y, 0.15);\n    if (!this.L) return 0;\n    const fx = S.x, fz = S.z, dx = pos.x - fx, dz = pos.z - fz;\n    const t = segmentBlock(this.L, fx, fz, pos.x, pos.z);\n    let k = 1;\n    if (t < 1) k = Math.max(0.15, t - 0.12 / Math.max(0.5, Math.hypot(dx, dz)));\n    if (this.grid) while (k > 0.15 && isBlocked(this.L, this.grid, fx + dx * k, fz + dz * k, 0.12)) k -= 0.06;\n    if (k < 1) { pos.x = fx + dx * k; pos.z = fz + dz * k; pulled = 1 - k; }\n    return pulled;\n  }\n\n  dispose() {\n    if (this.disposed) return; this.disposed = true;\n    if (this.stopDrone) { this.stopDrone(0.3); this.stopDrone = null; }\n    for (const d of this.dimmed) d.o.intensity = d.i;\n    if (this.opts.renderer && this.exp0 != null) this.opts.renderer.toneMappingExposure = this.exp0;\n    this.camera.fov = this.fov0; if (this.camera.updateProjectionMatrix) this.camera.updateProjectionMatrix();\n    this.camera.rotation.set(0, 0, 0, 'YXZ');\n    for (const a of this.avs.values()) { this.scene.remove(a.group); a.dispose(); }\n    for (const b of this.parts) this.scene.remove(b.m);\n    for (const d of this.decals) this.scene.remove(d);\n    for (const o of [this.pool, this.poolLight, this.spot, this.spot.target, this.rim, this.blast]) if (o) this.scene.remove(o);\n    for (const g of [this.gDrop, this.gDecal, ...this.extra]) g.dispose && g.dispose();\n    for (const m of [this.mBlood, this.mMist, this.mGlass, this.mSmoke, this.mBrass, this.mDecal]) m.dispose && m.dispose();\n    this.avs.clear(); this.parts = []; this.decals = [];\n  }\n}\n", "/js/gun.js": "// 보안관의 리볼버 — 입체도형을 깎고 눌러서 만든 정밀 모델 (mesh.js)\n// 좌표: 총구가 +z, 위가 +y, 손잡이는 아래(-y)·뒤(-z). 길이 약 0.33m.\n// 부품은 재질별로 합쳐서 반환: { steel, steelHi, brass, wood, black } → mesh.js 메시 (three.js 없이 테스트 가능)\nimport * as M from './mesh.js';\n\nconst TAU = Math.PI * 2;\n// y축 회전체를 +z 방향(총구 방향)으로 눕힘\nconst along = (m) => M.rotX(m, Math.PI / 2);\n\nlet CACHE = null;\nexport function buildRevolver() {\n  if (CACHE) return CACHE;\n  const P = { steel: [], steelHi: [], brass: [], wood: [], black: [] };\n\n  // ── 총열: 속이 빈 관 + 총구 테두리 + 가늠쇠 ──\n  {\n    const bar = M.lathe([[0.0128, 0.02], [0.0122, 0.08], [0.0112, 0.19], [0.0108, 0.215], [0.0132, 0.2165], [0.0132, 0.231], [0.0105, 0.233], [0.0062, 0.233], [0.0062, 0.02]], 26);\n    P.steel.push(M.translateM(along(bar), 0, 0.03, 0));\n    // 총열 위 리브(윗면 가늘고 긴 홈 느낌)\n    P.steelHi.push(M.translateM(M.pill(0.0042, 0.0032, 0.19, 0.0012), 0, 0.0452, 0.125));\n    // 가늠쇠(총구 쪽 작은 쐐기)\n    P.steelHi.push(M.translateM(M.pill(0.0045, 0.012, 0.016, 0.0016), 0, 0.0475, 0.222));\n    // 탈피봉 통(총열 아래)과 끝 마개\n    const rod = M.lathe([[0.0072, 0.045], [0.0072, 0.19], [0.0085, 0.192], [0.0085, 0.205], [0.0045, 0.206], [0.0, 0.206]], 16);\n    P.steel.push(M.translateM(along(rod), 0.0, 0.0035, 0));\n    // 총열 밑 연결 블록(프레임 앞부분)\n    P.steel.push(M.translateM(M.pill(0.027, 0.064, 0.05, 0.008), 0, 0.016, 0.062));\n  }\n\n  // ── 실린더(탄창 드럼): 길이 방향 홈 6개 + 앞면 약실 구멍 ──\n  {\n    const prof = [[0, -0.031], [0.0215, -0.031], [0.0275, -0.0285], [0.0295, -0.02], [0.0295, 0.02], [0.0275, 0.0285], [0.0215, 0.031], [0, 0.031]];\n    const drum = M.lathe(prof, 36);\n    // 홈(flute): 둘레를 따라 6곳을 안쪽으로 눌러서 파냄 (가운데 구간에만)\n    M.deform(drum, (x, y, z) => {\n      const r = Math.hypot(x, z); if (r < 0.026) return [x, y, z];\n      const a = Math.atan2(z, x), w = Math.max(0, 1 - Math.abs(y) / 0.0165);        // 길이 방향 가운데일수록 깊게\n      const groove = Math.pow(Math.max(0, Math.cos(a * 6)), 6) * w;                // 6개의 골\n      const k = 1 - 0.1 * groove; return [x * k, y, z * k];\n    });\n    P.steelHi.push(M.translateM(along(drum), 0, 0.026, 0.0));\n    // 약실 구멍 6개 (앞면에 박힌 검은 원판)\n    for (let c = 0; c < 6; c++) {\n      const a = (c / 6) * TAU + TAU / 12, hole = M.disc(0.0072, 0.002, 12);\n      P.black.push(M.translateM(M.rotX(hole, Math.PI / 2), Math.cos(a) * 0.0185, 0.026 + Math.sin(a) * 0.0185, 0.0315));\n    }\n    // 실린더 축(중심 핀)\n    P.steel.push(M.translateM(along(M.lathe([[0, 0], [0.0045, 0], [0.0045, 0.006], [0, 0.006]], 12)), 0, 0.026, 0.0312));\n  }\n\n  // ── 프레임: 방아쇠 뒤 몸통, 위 스트랩, 아래 다리 ──\n  {\n    P.steel.push(M.translateM(M.pill(0.03, 0.088, 0.05, 0.009), 0, 0.016, -0.052));           // 뒤쪽 몸통(리코일 실드)\n    P.steel.push(M.translateM(M.pill(0.021, 0.011, 0.13, 0.004), 0, 0.0575, -0.004));        // 윗 스트랩\n    P.steel.push(M.translateM(M.pill(0.021, 0.012, 0.09, 0.004), 0, -0.0045, 0.012));        // 아랫 다리\n    P.steelHi.push(M.translateM(M.pill(0.0028, 0.012, 0.012, 0.001), 0, 0.0605, -0.07));     // 뒷가늠(홈)\n    // 프레임 옆 나사 2개\n    for (const sx of [-1, 1]) {\n      const sc = M.rotZ(M.disc(0.0042, 0.0016, 10), -sx * Math.PI / 2);\n      P.black.push(M.translateM(sc, sx * 0.0153, 0.03, -0.045), M.translateM(M.rotZ(M.disc(0.0035, 0.0016, 10), -sx * Math.PI / 2), sx * 0.0128, 0.012, 0.045));\n    }\n  }\n\n  // ── 해머(공이치기): 구부러진 박차 + 미끄럼 방지 홈 ──\n  {\n    const path = [[0, 0.036, -0.066], [0, 0.05, -0.076], [0, 0.064, -0.088], [0, 0.072, -0.1], [0, 0.07, -0.108]];\n    const hm = M.tube(M.curve(path, 4), (u) => 0.0052 - 0.0012 * u, 8);\n    P.steelHi.push(hm);\n    P.black.push(M.translateM(M.pill(0.0094, 0.0016, 0.012, 0.0006), 0, 0.0755, -0.105));    // 홈 파인 머리 윗면\n  }\n\n  // ── 방아쇠 + 방아쇠울 ──\n  {\n    const guard = M.tube(M.curve([[0, -0.01, -0.034], [0, -0.032, -0.036], [0, -0.052, -0.02], [0, -0.055, 0.004], [0, -0.04, 0.03], [0, -0.012, 0.038]], 5), 0.0034, 8);\n    P.steel.push(guard);\n    const trig = M.pill(0.0042, 0.024, 0.007, 0.0016); M.rotX(trig, -0.35);\n    P.steelHi.push(M.translateM(trig, 0, -0.022, -0.004));\n  }\n\n  // ── 손잡이(나무): 옆면 윤곽을 그대로 두껍게 뽑아 모서리를 둥글림 ──\n  {\n    // (gz, gy) 옆모습. loft 는 XY 평면 기준이라 x=-gz 로 넣고 마지막에 Y축으로 돌려 맞춤\n    const prof = [[-0.044, 0.036], [-0.072, 0.034], [-0.093, 0.016], [-0.104, -0.012], [-0.114, -0.048], [-0.114, -0.088], [-0.098, -0.118], [-0.058, -0.124], [-0.036, -0.106], [-0.03, -0.064], [-0.034, -0.02]];\n    const poly = prof.map(([gz, gy]) => [-gz, gy]);\n    const g = M.loft(poly, [{ z: -0.0155, s: 0.84 }, { z: -0.0125, s: 0.94 }, { z: -0.007, s: 0.99 }, { z: 0, s: 1 }, { z: 0.007, s: 0.99 }, { z: 0.0125, s: 0.94 }, { z: 0.0155, s: 0.84 }]);\n    M.rotY(g, Math.PI / 2);\n    // 손에 쥐는 뒷면은 불룩, 앞쪽은 살짝 홈이 들어가게\n    M.deform(g, (x, y, z) => [x * (1 + 0.1 * Math.max(0, -z - 0.04) * 4), y, z]);\n    P.wood.push(g);\n    // 손잡이 아래 쇠 마개 + 장식 원판\n    P.brass.push(M.translateM(M.pill(0.034, 0.008, 0.074, 0.003), 0, -0.1245, -0.078));\n    P.brass.push(M.translateM(M.rotX(M.disc(0.0014, 0.007, 6), 0), 0, -0.116, -0.04));\n    for (const sx of [-1, 1]) P.brass.push(M.translateM(M.rotZ(M.disc(0.0075, 0.0018, 14), -sx * Math.PI / 2), sx * 0.0158, -0.058, -0.074));\n    // 앞쪽 손잡이 연결부(프레임 아래 뼈대)\n    P.steel.push(M.translateM(M.pill(0.022, 0.034, 0.02, 0.006), 0, -0.02, -0.026));\n  }\n\n  CACHE = {};\n  for (const k of Object.keys(P)) CACHE[k] = P[k].length ? M.merge(P[k]) : null;\n  return CACHE;\n}\n", "/js/hazmat.js": "// 백룸 탐사대 방호복 — 입체도형을 깎고 눌러서 만든 정밀 모델 (모든 부품은 mesh.js 로 직접 조각)\nimport * as M from './mesh.js';\n\n// 관절 위치(부모 기준). avatars.js 의 pivot 과 동일해야 함\nexport const JOINTS = {\n  hips: { parent: 'root', at: [0, 0.95, 0] },\n  spine: { parent: 'hips', at: [0, 0.06, 0] },\n  headG: { parent: 'spine', at: [0, 0.58, 0] },\n  shoulderL: { parent: 'spine', at: [-0.26, 0.5, 0] }, shoulderR: { parent: 'spine', at: [0.26, 0.5, 0] },\n  elbowL: { parent: 'shoulderL', at: [0, -0.3, 0] }, elbowR: { parent: 'shoulderR', at: [0, -0.3, 0] },\n  thighL: { parent: 'hips', at: [-0.11, 0, 0] }, thighR: { parent: 'hips', at: [0.11, 0, 0] },\n  kneeL: { parent: 'thighL', at: [0, -0.43, 0] }, kneeR: { parent: 'thighR', at: [0, -0.43, 0] },\n};\n\nconst TAU = Math.PI * 2;\nconst lerpProfile = (prof, y) => { // y 에서의 반지름 (y 는 증가 순서)\n  const a = prof.slice().sort((p, q) => p[1] - q[1]);\n  if (y <= a[0][1]) return a[0][0]; if (y >= a[a.length - 1][1]) return a[a.length - 1][0];\n  for (let k = 0; k < a.length - 1; k++) if (y <= a[k + 1][1]) { const u = (y - a[k][1]) / (a[k + 1][1] - a[k][1] || 1); return a[k][0] + (a[k + 1][0] - a[k][0]) * u; }\n  return a[0][0];\n};\n// 옷감 주름: 반지름 방향으로 살짝 밀고 당김 (cx,cz: 중심, amp: 크기, fy: 주름 간격, env(y): 어디에 줄지)\nconst wrinkle = (m, o) => M.deform(m, (x, y, z) => {\n  const e = o.env(y); if (e <= 0) return [x, y, z];\n  const ang = Math.atan2(z / (o.sz || 1), x / (o.sx || 1)), d = o.amp * e * (Math.sin(y * o.fy + ang * o.fa + (o.ph || 0)) * 0.7 + Math.sin(y * o.fy * 1.9 - ang * 2 + 1.3) * 0.3);\n  const rr = Math.hypot(x, z) || 1; return [x + (x / rr) * d, y, z + (z / rr) * d];\n});\nconst ring = (r0, r1, y0, y1, seg = 24, sx = 1, sz = 1) => M.lathe([[r0, y0], [r1, y0], [r1, y1], [r0, y1], [r0, y0]], seg, sx, sz);\n\nlet CACHE = null;\nexport function buildHazmat() {\n  if (CACHE) return CACHE;\n  const parts = [];\n  const add = (joint, mat, m) => { if (m && m.p.length) parts.push({ joint, mat, mesh: m }); };\n\n  // ───────────── 골반 + 벨트 ─────────────\n  {\n    const pelvisProf = [[0, -0.14], [0.14, -0.14], [0.185, -0.1], [0.2, -0.03], [0.202, 0.03], [0.193, 0.08], [0.17, 0.1], [0, 0.1]];\n    const pel = M.lathe(pelvisProf, 28, 1, 0.78);\n    wrinkle(pel, { env: (y) => (y > 0.05 ? 1 : 0.3), amp: 0.004, fy: 60, fa: 3, sz: 0.78 });\n    add('hips', 'suit', pel);\n    const belt = ring(0.199, 0.214, 0.035, 0.095, 32, 1, 0.78); add('hips', 'black', belt);\n    add('hips', 'metal', M.translateM(M.pill(0.07, 0.05, 0.016, 0.006), 0, 0.065, -0.17 * 1.0 - 0.012 + 0.012 - 0.0));\n    // 허리 주머니 두 개 + 덮개 + 단추\n    for (const s of [-1, 1]) {\n      const sz = s > 0 ? 1 : 0.85;\n      const pouch = M.pill(0.1 * sz, 0.12 * sz, 0.07, 0.014); M.rotY(pouch, s * 0.2); M.translateM(pouch, s * 0.215, -0.045, s > 0 ? -0.025 : 0.02);\n      const flap = M.pill(0.1 * sz, 0.04, 0.078, 0.008); M.rotY(flap, s * 0.2); M.translateM(flap, s * 0.216, 0.0, s > 0 ? -0.025 : 0.02);\n      add('hips', 'black', pouch); add('hips', 'black', flap);\n    }\n    // 가랑이 이음 (바지 안쪽 주름)\n    add('hips', 'suitDk', M.scaleM(M.sphere(0.07, 0.06, 0.07, 14, 10), 1, 1, 0.9));\n  }\n\n  // ───────────── 몸통 ─────────────\n  const torsoProf = [[0, 0.0], [0.15, 0.0], [0.165, 0.06], [0.176, 0.14], [0.192, 0.24], [0.212, 0.34], [0.224, 0.42], [0.217, 0.48], [0.192, 0.527], [0.14, 0.557], [0.105, 0.575], [0, 0.578]];\n  const TZ = 0.78;\n  {\n    const t = M.lathe(torsoProf, 36, 1, TZ);\n    wrinkle(t, { env: (y) => Math.max(0, 1 - Math.abs(y - 0.07) / 0.1) + 0.5 * Math.max(0, 1 - Math.abs(y - 0.38) / 0.12), amp: 0.0055, fy: 52, fa: 3, sz: TZ, ph: 0.4 });\n    add('spine', 'suit', t);\n    // 어깨 요크(옷감 뭉침)와 어깨 둥근 덮개\n    for (const s of [-1, 1]) {\n      const y = M.scaleM(M.sphere(0.1, 0.075, 0.095, 18, 12), 1, 1, 1); M.translateM(y, s * 0.205, 0.5, 0); add('spine', 'suit', y);\n    }\n    // 가슴 지퍼 이음선 + 덮개\n    const rz = (y) => lerpProfile(torsoProf, y) * TZ;\n    const zip = []; for (let y = 0.03; y <= 0.55; y += 0.04) zip.push([0, y, -(rz(y) + 0.0015)]);\n    add('spine', 'suitDk', M.tube(zip, 0.0065, 6));\n    for (let k = 0; k < 5; k++) { const y = 0.1 + k * 0.095, b = M.disc(0.0155, 0.007, 12); M.rotX(b, -Math.PI / 2); M.translateM(b, 0.052, y, -(rz(y) + 0.004)); add('spine', 'black', b); }\n    // 옆 솔기\n    for (const s of [-1, 1]) { const p = []; for (let y = 0.04; y <= 0.5; y += 0.05) p.push([s * lerpProfile(torsoProf, y), y, 0]); add('spine', 'suitDk', M.tube(p, 0.0055, 5)); }\n    // 가슴 주머니 덮개\n    for (const s of [-1, 1]) { const y = 0.37, f = M.pill(0.085, 0.05, 0.012, 0.005); M.rotY(f, s * 0.35); M.translateM(f, s * 0.095, y, -(rz(y) - 0.002) - 0.006); add('spine', 'suitDk', f); }\n    // 목 고무 링 + 후드 아래 접히는 옷깃\n    add('spine', 'black', ring(0.098, 0.126, 0.558, 0.592, 24, 1, 0.95));\n    // 등 팩: 둥근 본체, 보조 판, 탱크 2개, 밸브, 호스\n    const pack = M.pill(0.31, 0.4, 0.15, 0.028); M.translateM(pack, 0, 0.3, 0.255); add('spine', 'suitDk', pack);\n    const plate = M.pill(0.26, 0.3, 0.02, 0.007); M.translateM(plate, 0, 0.3, 0.338); add('spine', 'black', plate);\n    for (const s of [-1, 1]) {\n      const tank = M.lathe([[0, -0.17], [0.034, -0.168], [0.048, -0.15], [0.05, -0.1], [0.05, 0.1], [0.048, 0.15], [0.034, 0.168], [0, 0.17]], 18);\n      M.translateM(tank, s * 0.082, 0.3, 0.375); add('spine', 'metal', tank);\n      const cap = M.lathe([[0, 0.17], [0.016, 0.17], [0.016, 0.205], [0.026, 0.215], [0, 0.22]], 10); M.translateM(cap, s * 0.082, 0.3, 0.375); add('spine', 'black', cap);\n      const bd = ring(0.05, 0.056, 0.1, 0.135, 18); M.translateM(bd, s * 0.082, 0.3, 0.375); add('spine', 'band', bd);          // 플레이어 색 띠\n      const bd2 = ring(0.05, 0.056, -0.12, -0.105, 18); M.translateM(bd2, s * 0.082, 0.3, 0.375); add('spine', 'black', bd2);\n    }\n    const hose = M.curve([[-0.082, 0.52, 0.375], [-0.1, 0.6, 0.31], [-0.14, 0.62, 0.15], [-0.12, 0.6, 0.0]], 6);\n    add('spine', 'black', M.tube(hose, 0.014, 8));\n    // 어깨끈 (앞가슴 지나 팩으로)\n    for (const s of [-1, 1]) { const p = M.curve([[s * 0.13, 0.545, 0.16], [s * 0.13, 0.5, -0.1], [s * 0.1, 0.3, -rz(0.3) - 0.006], [s * 0.1, 0.12, -rz(0.12) - 0.006]], 6); add('spine', 'black', M.tube(p, 0.0125, 6)); }\n  }\n\n  // ───────────── 머리: 후드 + 바이저 ─────────────\n  {\n    const cy = 0.15, A = 0.162, B = 0.192, C = 0.176;\n    const shell = M.sphere(A, B, C, 48, 32); M.translateM(shell, 0, cy, 0.012);\n    // 정수리가 살짝 납작하고 뒤로 처진 후드 모양\n    M.deform(shell, (x, y, z) => { const t = (y - cy) / B; const sag = t > 0.5 ? (t - 0.5) * 0.04 : 0; return [x * (1 + (t < -0.3 ? 0.06 * -t : 0)), y - Math.max(0, t - 0.8) * 0.02, z + sag]; });\n    wrinkle(shell, { env: (y) => 1, amp: 0.0045, fy: 70, fa: 4, sx: A, sz: C, ph: 1.1 });\n    // 얼굴 구멍: 앞쪽(−z)에서 타원 안의 삼각형 삭제\n    const inFace = (k) => (x, y, z) => z < -0.02 && (x / (0.1 * k)) ** 2 + ((y - 0.15) / (0.122 * k)) ** 2 < 1;\n    const hood = M.cut(shell, (x, y, z) => !inFace(1)(x, y, z) && y > 0.005);\n    add('headG', 'suit', hood);\n    // 바이저: 같은 곡면을 약간 안쪽에서, 얼굴 구멍 안만 남김\n    const vis = M.cut(M.sphere(A * 0.97, B * 0.97, C * 0.97, 48, 32), (x, y, z) => inFace(1.06)(x, y + 0 - cy, z));\n    // (위 cut 은 sphere 중심이 원점이므로 y 보정이 필요) → 직접 이동 후 다시 자름\n    const vs = M.sphere(A * 0.975, B * 0.975, C * 0.975, 48, 32); M.translateM(vs, 0, cy, 0.012);\n    add('headG', 'visor', M.cut(vs, (x, y, z) => inFace(1.07)(x, y, z)));\n    void vis;\n    // 얼굴 테두리(조임끈) — 타원을 따라 튜브\n    const rim = [], band = [], ringPts = 40;\n    const zOn = (x, y, kk) => { const u = (x / (A * kk)) ** 2 + ((y - cy) / (B * kk)) ** 2; return 0.012 - C * kk * Math.sqrt(Math.max(0.02, 1 - u)); };\n    for (let k = 0; k < ringPts; k++) { const a = (k / ringPts) * TAU, x = Math.cos(a) * 0.103, y = cy - 0.005 + Math.sin(a) * 0.126; rim.push([x, y, zOn(x, y, 1.012) - 0.004]); }\n    add('headG', 'suitDk', M.tube(rim, 0.0125, 8, true));\n    // 이마 색 띠(플레이어 구분)\n    for (let k = 4; k <= 16; k++) { const a = (k / ringPts) * TAU * 0.5 + 0.1 * Math.PI, x = Math.cos(a) * 0.123, y = cy + 0.003 + Math.sin(a) * 0.147; band.push([x, y, zOn(x, y, 1.02) - 0.006]); }\n    add('headG', 'band', M.tube(band, 0.0095, 6));\n    // 정수리 중앙 솔기 + 목덜미 주름 + 후드 아래 처진 천\n    const seam = []; for (let k = 0; k <= 16; k++) { const a = 0.04 + (k / 16) * 1.9; seam.push([0, cy + Math.cos(a) * B * 1.004, 0.012 + Math.sin(a) * C * 1.004]); }\n    add('headG', 'suitDk', M.tube(seam, 0.0055, 5));\n    const skirt = M.lathe([[0.1, 0.02], [0.118, -0.012], [0.138, -0.006], [0.15, 0.025], [0.142, 0.055], [0.125, 0.068]], 28, 1, 0.95);\n    wrinkle(skirt, { env: () => 1, amp: 0.006, fy: 65, fa: 6, sz: 0.95 }); add('headG', 'suit', skirt);\n    // 얼굴 아래 호흡기(필터 통) + 양쪽 작은 밸브\n    const filt = M.lathe([[0, 0], [0.026, 0], [0.034, 0.008], [0.034, 0.03], [0.03, 0.04], [0.036, 0.046], [0.036, 0.062], [0.02, 0.066], [0, 0.066]], 16);\n    M.rotX(filt, -Math.PI / 2); M.translateM(filt, 0, 0.062, -0.16); add('headG', 'black', filt);\n    for (const s of [-1, 1]) { const v = M.sphere(0.018, 0.018, 0.012, 10, 8); M.translateM(v, s * 0.075, 0.06, -0.15); add('headG', 'black', v); }\n    // 바이저 하이라이트(렌즈의 둥근 광택)\n    const gl = M.sphere(0.03, 0.05, 0.004, 10, 8); M.rotZ(gl, -0.5); M.translateM(gl, -0.05, cy + 0.06, zOn(-0.05, cy + 0.06, 0.985) - 0.002); add('headG', 'glass', gl);\n  }\n\n  // ───────────── 팔 ─────────────\n  const upProf = [[0, 0.088], [0.05, 0.086], [0.078, 0.07], [0.088, 0.045], [0.087, 0.0], [0.082, -0.08], [0.076, -0.16], [0.07, -0.24], [0.068, -0.29], [0.066, -0.305]];\n  const foreProf = [[0, 0.045], [0.05, 0.043], [0.068, 0.025], [0.07, -0.03], [0.064, -0.12], [0.057, -0.2], [0.053, -0.265], [0.052, -0.29]];\n  for (const s of [-1, 1]) {\n    const sh = 'shoulder' + (s < 0 ? 'L' : 'R'), el = 'elbow' + (s < 0 ? 'L' : 'R');\n    const up = M.lathe(upProf, 20, 1, 0.95);\n    wrinkle(up, { env: (y) => Math.max(0, 1 - Math.abs(y + 0.27) / 0.07) + 0.5 * Math.max(0, 1 - Math.abs(y - 0.0) / 0.05), amp: 0.0055, fy: 85, fa: 2, ph: s });\n    add(sh, 'suit', up);\n    add(sh, 'band', ring(lerpProfile(upProf, -0.125) - 0.001, lerpProfile(upProf, -0.125) + 0.008, -0.145, -0.115, 20, 1, 0.95));   // 팔 색 띠\n    const fa = M.lathe(foreProf, 20, 1, 0.95);\n    wrinkle(fa, { env: (y) => Math.max(0, 1 - Math.abs(y + 0.2) / 0.1), amp: 0.004, fy: 95, fa: 2, ph: 2 + s });\n    add(el, 'suit', fa);\n    add(el, 'black', ring(0.05, 0.061, -0.31, -0.268, 18, 1, 0.95));              // 소매 끝 고무 밴드\n    // 장갑: 손바닥 + 접힌 손가락 4개 + 엄지\n    const palm = M.sphere(0.047, 0.056, 0.03, 14, 10); M.translateM(palm, 0, -0.355, 0); add(el, 'black', palm);\n    for (let f = 0; f < 4; f++) {\n      const x = -0.031 + f * 0.0207, len = [0.044, 0.05, 0.048, 0.04][f];\n      const a = M.capsule(0.0105, len, 8); M.scaleM(a, 1, -1, 1); M.translateM(a, 0, 0, 0); // 아래로 뻗는 캡슐(원점이 위끝)\n      const a1 = M.clone(a); M.rotX(a1, -0.55); M.translateM(a1, x, -0.395, -0.012);\n      const a2 = M.clone(a); M.scaleM(a2, 0.92, 0.7, 0.92); M.rotX(a2, -1.55); M.translateM(a2, x, -0.395 - Math.cos(0.55) * len * 0.92, -0.012 - Math.sin(0.55) * len * 0.92);\n      add(el, 'black', a1); add(el, 'black', a2);\n    }\n    const th = M.capsule(0.0125, 0.04, 8); M.scaleM(th, 1, -1, 1); M.rotZ(th, s * 0.9); M.rotX(th, -0.6); M.translateM(th, -s * 0.036, -0.35, -0.02); add(el, 'black', th);\n  }\n\n  // ───────────── 다리 ─────────────\n  const thProf = [[0, 0.1], [0.07, 0.098], [0.1, 0.065], [0.108, 0.0], [0.106, -0.1], [0.099, -0.22], [0.091, -0.34], [0.086, -0.43]];\n  const shProf = [[0, 0.045], [0.078, 0.045], [0.088, 0.0], [0.087, -0.1], [0.081, -0.2], [0.075, -0.3], [0.073, -0.375]];\n  for (const s of [-1, 1]) {\n    const th = 'thigh' + (s < 0 ? 'L' : 'R'), kn = 'knee' + (s < 0 ? 'L' : 'R');\n    const t = M.lathe(thProf, 22, 1, 0.95);\n    wrinkle(t, { env: (y) => Math.max(0, 1 - Math.abs(y + 0.4) / 0.07) + 0.4 * Math.max(0, 1 - Math.abs(y - 0.03) / 0.06), amp: 0.005, fy: 80, fa: 3, ph: s });\n    add(th, 'suit', t);\n    const sh = M.lathe(shProf, 22, 1, 0.95);\n    wrinkle(sh, { env: (y) => Math.max(0, 1 - Math.abs(y - 0.0) / 0.07) + Math.max(0, 1 - Math.abs(y + 0.3) / 0.09), amp: 0.0055, fy: 75, fa: 3, ph: 1 + s });\n    add(kn, 'suit', sh);\n    // 무릎 접힘(앞)\n    const kneeFold = M.sphere(0.05, 0.03, 0.02, 12, 8); M.translateM(kneeFold, 0, 0.0, -0.082); add(kn, 'suitDk', kneeFold);\n    // 바지 밑단(부츠 위로 주름져 내려옴)\n    const hem = M.lathe([[0.073, -0.33], [0.087, -0.345], [0.092, -0.39], [0.088, -0.435], [0.078, -0.44], [0.074, -0.42]], 22, 1, 0.97);\n    wrinkle(hem, { env: () => 1, amp: 0.005, fy: 90, fa: 5, ph: s }); add(kn, 'suit', hem);\n    // 부츠: 측면 윤곽을 압출해서 만든 정교한 신발 + 얇은 밑창\n    const f = (a, b) => [-a, b]; // (앞쪽, y) → (x=−z 방향 좌표, y)\n    const sil = [f(-0.088, -0.36), f(0.09, -0.36), f(0.096, -0.425), f(0.13, -0.452), f(0.18, -0.468), f(0.212, -0.485), f(0.226, -0.505), f(0.22, -0.521), f(-0.092, -0.521), f(-0.1, -0.46)].map((q) => [-q[0], q[1]]);\n    const boot = M.loft(sil.map((q) => [q[0], q[1]]), [-0.066, -0.058, 0, 0.058, 0.066].map((z, k) => ({ z, s: [0.86, 0.97, 1, 0.97, 0.86][k] })));\n    M.rotY(boot, Math.PI / 2); M.deform(boot, (x, y, z) => { const fw = Math.min(1, Math.max(0, (-z - 0.09) / 0.13)); return [x * (1 - 0.32 * fw * fw), y, z]; }); add(kn, 'black', boot);\n    const sole = M.loft([[-0.1, -0.502], [0.222, -0.502], [0.226, -0.526], [-0.104, -0.526]].map((q) => [-q[0], q[1]]), [-0.072, -0.066, 0.066, 0.072].map((z, k) => ({ z, s: [0.9, 1, 1, 0.9][k] })));\n    M.rotY(sole, Math.PI / 2); M.deform(sole, (x, y, z) => { const fw = Math.min(1, Math.max(0, (-z - 0.09) / 0.13)); return [x * (1 - 0.32 * fw * fw), y, z]; }); add(kn, 'sole', sole);\n    // 부츠 끝 보강 + 발목 끈\n    const strap = ring(0.062, 0.073, -0.41, -0.395, 18, 1, 0.9); add(kn, 'black', strap);\n  }\n  CACHE = parts; return parts;\n}\n", "/js/main.js": "// 게임 본체: 화면 전환, 입력, 이동, 서버 메시지 처리, HUD\nimport * as THREE from 'three';\nimport { generate, FUSE_RANGE, EXIT_RANGE, ITEM_RANGE, THEMES, THEME_KEYS, TASK_RANGE, MEETING_RANGE } from './mapgen.js';\nimport { World, TUNE, VIS } from './world.js';\nimport { makePistolModel, ITEM_INFO } from './props.js';\nimport { Avatar } from './avatars.js';\nimport { Sound } from './audio.js';\nimport { Net } from './net.js';\nimport { Execution } from './cinematic.js';\nimport { TASKS, openTask } from './minigames.js';\n\nconst $ = (id) => document.getElementById(id);\nconst clamp = (v, a, b) => Math.max(a, Math.min(b, v));\nwindow.__BUILD = 'v23';\nconst now = () => performance.now();\ndocument.getElementById('ver').textContent = 'build ' + window.__BUILD;\n\n// ───────────────────────── 렌더러 / 장면 ─────────────────────────\nconst renderer = new THREE.WebGLRenderer({ antialias: true, powerPreference: 'high-performance' });\nrenderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 1.75));\nrenderer.setSize(innerWidth, innerHeight);\nrenderer.toneMapping = THREE.ACESFilmicToneMapping;\nrenderer.toneMappingExposure = TUNE.exposure;\nrenderer.shadowMap.enabled = true;\nrenderer.shadowMap.type = THREE.PCFSoftShadowMap;\n$('view').appendChild(renderer.domElement);\n\nconst scene = new THREE.Scene();\nscene.background = new THREE.Color(0x0a0803);\nscene.fog = new THREE.FogExp2(TUNE.fogColor, TUNE.fogDensity);\nconst camera = new THREE.PerspectiveCamera(72, innerWidth / innerHeight, 0.05, 90);\nscene.add(camera);\nconst hemi = new THREE.HemisphereLight(0xfff1b0, 0x6b5a22, TUNE.hemi);\nscene.add(hemi);\nfunction applyTheme(theme) {\n  const V = VIS[theme] || VIS.backrooms;\n  scene.background.set(V.bg); scene.fog.color.set(V.fog); scene.fog.density = V.fogD;\n  hemi.color.set(V.sky); hemi.groundColor.set(V.ground); hemi.intensity = V.hemi;\n  renderer.toneMappingExposure = V.exposure;\n}\n// 총구 섬광(모든 총소리에 공용 — 조명 개수가 변하면 렌더가 끊기므로 하나만 만들어 재사용)\nconst muzzle = new THREE.PointLight(0xffd080, 0, 10, 2);\nscene.add(muzzle);\nconst tracers = [];\nfunction spawnTracer(x0, y0, z0, x1, y1, z1) {\n  const dx = x1 - x0, dy = y1 - y0, dz = z1 - z0, len = Math.hypot(dx, dy, dz) || 1;\n  const m = new THREE.Mesh(new THREE.BoxGeometry(0.035, 0.035, 1), new THREE.MeshBasicMaterial({ color: 0xffe9a0, transparent: true, opacity: 0.9, blending: THREE.AdditiveBlending, depthWrite: false }));\n  m.position.set((x0 + x1) / 2, (y0 + y1) / 2, (z0 + z1) / 2);\n  m.scale.set(1, 1, len);\n  m.rotation.set(0, Math.atan2(dx, dz), 0);\n  scene.add(m); tracers.push({ m, t: 0 });\n}\n\n// 손전등\nconst flash = new THREE.SpotLight(0xfff4d0, TUNE.flash, 30, 0.52, 0.55, 1.6);\nflash.castShadow = true; flash.shadow.mapSize.set(1024, 1024); flash.shadow.bias = -0.0005;\nflash.shadow.camera.near = 0.2; flash.shadow.camera.far = 30;\nflash.position.set(0.18, -0.12, 0);\nflash.target.position.set(0, 0, -6);\ncamera.add(flash); camera.add(flash.target);\n// 괴물 시야(변신 중엔 손전등 대신 붉은 야간시야)\nconst nightVis = new THREE.PointLight(0xff5a3a, 0, 11, 2);\ncamera.add(nightVis);\n\n// 1인칭 괴물 팔\nconst viewArms = new THREE.Group();\n{\n  const m = new THREE.MeshStandardMaterial({ color: 0x0b0b0b, roughness: 0.9 });\n  for (const s of [-1, 1]) {\n    const arm = new THREE.Mesh(new THREE.CylinderGeometry(0.03, 0.06, 0.9, 8), m);\n    arm.position.set(s * 0.42, -0.5, -0.55); arm.rotation.x = Math.PI / 2.4; arm.rotation.z = -s * 0.15;\n    const claw = new THREE.Mesh(new THREE.ConeGeometry(0.05, 0.28, 6), m);\n    claw.position.set(s * 0.46, -0.38, -1.0); claw.rotation.x = -Math.PI / 2;\n    viewArms.add(arm, claw);\n  }\n  viewArms.visible = false;\n  camera.add(viewArms);\n}\n\n// 1인칭 권총 (생존자가 총을 주우면 보임)\nconst viewGun = new THREE.Group();\n{\n  const gun = makePistolModel(); gun.scale.setScalar(1.5); gun.rotation.y = Math.PI;\n  const sleeve = new THREE.Mesh(new THREE.BoxGeometry(0.09, 0.09, 0.5), new THREE.MeshStandardMaterial({ color: 0x3a3a2c, roughness: 0.9 }));\n  sleeve.position.set(0.02, -0.07, 0.3);\n  const hand = new THREE.Mesh(new THREE.BoxGeometry(0.075, 0.08, 0.1), new THREE.MeshStandardMaterial({ color: 0xd9a98a, roughness: 0.8 }));\n  hand.position.set(0, -0.1, 0.02);\n  viewGun.add(gun, sleeve, hand);\n  viewGun.position.set(0.24, -0.24, -0.5); viewGun.visible = false;\n  camera.add(viewGun);\n}\n\n// 필름 그레인\n{\n  const c = document.createElement('canvas'); c.width = c.height = 160;\n  const g = c.getContext('2d'), img = g.createImageData(160, 160);\n  for (let i = 0; i < img.data.length; i += 4) { const v = Math.random() * 255; img.data[i] = img.data[i + 1] = img.data[i + 2] = v; img.data[i + 3] = 255; }\n  g.putImageData(img, 0, 0);\n  $('grain').style.backgroundImage = `url(${c.toDataURL()})`;\n}\n\n// ───────────────────────── 상태 ─────────────────────────\nconst sound = new Sound();\nlet net = null, world = null;\nconst G = {\n  phase: 'menu', me: null, host: null, code: '', name: '', role: 'survivor', cfg: null, joined: false,\n  players: new Map(),            // id -> {id,name,color,state,avatar}\n  lobbyPlayers: [], fuseDone: [], exitOpen: false,\n  endAt: 0, countdownEnd: 0, myForm: false, tfUntil: 0, tfReadyAt: 0,\n  theme: 'random', inv: { gun: false, ammo: 0, medkit: 0, drink: 0, trap: 0, flash: 0 }, sub: '', atkReadyAt: 0, sabReady: { bo: 0, jam: 0, vent: 0 }, blackoutUntil: 0, dim: 0, trapMeshes: new Map(), finale: false, mhp: 8, boostUntil: 0, boostMult: 1.35, staggerUntil: 0, gunKick: 0, muzzleT: 0,\n  meet: null, exec: null, task: null, bodies: new Map(), myTasks: new Map(), prog: { done: 0, total: 0 }, calls: 1, frozenRem: 0, hidden: [],\n  chatOpen: false, pings: [], armsT: 0, shake: 0, hurtT: 0, over: false, lastSend: 0, lastSentState: '',\n};\nconst S = {\n  x: 0, z: 0, yaw: 0, pitch: 0, gy: 1.6, alive: true, ghost: false, escaped: false, hp: 2, stamina: 1, lock: 0,\n  flash: true, bob: 0, stepDist: 0, speed: 0, deadT: 0, moving: 0, sprint: false,\n};\nconst keys = {};\nlet locked = false, nolock = false, lastGesture = 0, holdE = false, lastRepair = 0, lastEsc = 0, lastAtk = 0, lastShoot = 0;\nconst itemCool = new Map();\n\n// ───────────────────────── 화면 ─────────────────────────\nfunction setScreen(name) {\n  for (const id of ['menu', 'lobby', 'role', 'result']) $(id).classList.toggle('show', id === name);\n  $('hud').classList.toggle('show', name === 'game');\n  updateBlocker();\n}\nconst active = () => locked || nolock;\nfunction updateBlocker() {\n  const need = G.phase === 'playing' && !active() && !G.chatOpen && !G.over && !(G.meet && !S.ghost) && !G.exec && !G.task && $('conn').classList.contains('show') === false;\n  $('blocker').classList.toggle('show', need);\n}\nfunction toast(msg, ms = 2800) {\n  const t = $('toast'); t.textContent = msg; t.style.display = 'block';\n  clearTimeout(toast.h); toast.h = setTimeout(() => (t.style.display = 'none'), ms);\n}\nfunction feed(text, cls = '') {\n  const f = $('feed'), d = document.createElement('div'); d.className = 'm ' + cls; d.textContent = text; f.appendChild(d);\n  while (f.children.length > 4) f.removeChild(f.firstChild);\n  setTimeout(() => d.remove(), 4800);\n}\nfunction addChat(box, name, text, ghost, color) {\n  const d = document.createElement('div'); d.className = 'c' + (ghost ? ' ghost' : '');\n  const b = document.createElement('b'); b.textContent = (ghost ? '👻 ' : '') + name + ': '; if (color) b.style.color = color;\n  d.appendChild(b); d.appendChild(document.createTextNode(text));\n  box.appendChild(d);\n  while (box.children.length > 7) box.removeChild(box.firstChild);\n  box.scrollTop = box.scrollHeight;\n  if (box.id === 'chatlog') { setTimeout(() => d.classList.add('old'), 9000); setTimeout(() => d.remove(), 10500); }\n}\nconst ERR = { inprogress: '이미 게임이 진행 중인 방이에요.', full: '방이 가득 찼어요 (최대 8명).', host_only: '방장만 시작할 수 있어요.',  need_players: '최소 2명이 있어야 시작할 수 있어요.', busy: '지금은 시작할 수 없어요.' };\n\n// ───────────────────────── 메뉴 / 로비 ─────────────────────────\nconst CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';\nfunction randomCode() { let s = ''; for (let i = 0; i < 4; i++) s += CODE_CHARS[Math.floor(Math.random() * CODE_CHARS.length)]; return s; }\ntry { $('name').value = localStorage.getItem('br_name') || ''; } catch { /* noop */ }\n{\n  const q = new URLSearchParams(location.search).get('room');\n  if (q) $('codeIn').value = q.toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6);\n}\n\nfunction enter(code) {\n  const name = $('name').value.trim().slice(0, 12);\n  if (!name) { $('err').textContent = '이름을 먼저 입력해 주세요.'; $('name').focus(); return; }\n  try { localStorage.setItem('br_name', name); } catch { /* noop */ }\n  $('err').textContent = '';\n  sound.init();\n  G.name = name; G.joined = false;\n  if (net) net.close();\n  net = new Net({ onMessage, onStatus });\n  $('conn').querySelector('div').textContent = '연결 중…';\n  $('conn').classList.add('show');\n  net.connect(code, name);\n}\n$('btnCreate').onclick = () => enter(randomCode());\n$('btnJoin').onclick = () => {\n  const c = $('codeIn').value.trim().toUpperCase().replace(/[^A-Z0-9]/g, '');\n  if (c.length < 3) { $('err').textContent = '방 코드를 입력해 주세요.'; return; }\n  enter(c);\n};\n$('codeIn').addEventListener('keydown', (e) => { if (e.key === 'Enter') $('btnJoin').click(); });\n$('name').addEventListener('keydown', (e) => { if (e.key === 'Enter') $('btnCreate').click(); });\n$('btnLeave').onclick = leaveRoom;\n$('themeSel').onchange = (e) => net && net.send({ t: 'theme', v: e.target.value });\n$('btnStart').onclick = () => { sound.init(); net && net.send({ t: 'start' }); };\n$('roomCode').onclick = () => {\n  const url = `${location.origin}/?room=${G.code}`;\n  (navigator.clipboard ? navigator.clipboard.writeText(url) : Promise.reject()).then(() => toast('초대 링크를 복사했어요!'), () => toast('링크: ' + url, 6000));\n};\n$('lobbyChat').addEventListener('keydown', (e) => {\n  e.stopPropagation();\n  if (e.key === 'Enter') { const v = e.target.value.trim(); if (v) net.send({ t: 'chat', text: v }); e.target.value = ''; }\n});\n\nfunction leaveRoom() {\n  if (net) { try { sessionStorage.removeItem('br_token_' + G.code); } catch { /* noop */ } net.close(); net = null; }\n  disposeGame(); G.phase = 'menu'; G.joined = false; G.over = false;\n  document.exitPointerLock && document.exitPointerLock();\n  $('conn').classList.remove('show');\n  setScreen('menu');\n}\n\nfunction renderLobby() {\n  $('roomCode').textContent = G.code;\n  const ul = $('plist'); ul.innerHTML = '';\n  for (const p of G.lobbyPlayers) {\n    const li = document.createElement('li');\n    const dot = document.createElement('span'); dot.className = 'dot'; dot.style.background = p.color; dot.style.color = p.color;\n    const nm = document.createElement('span'); nm.textContent = p.name + (p.id === G.me ? ' (나)' : '');\n    li.append(dot, nm);\n    if (p.id === G.host) { const b = document.createElement('span'); b.className = 'badge'; b.textContent = '방장'; li.appendChild(b); }\n    ul.appendChild(li);\n  }\n  const n = G.lobbyPlayers.length, isHost = G.me === G.host;\n  const tn = (k) => (k === 'random' ? '🎲 랜덤' : '📍 ' + THEMES[k].name);\n  const sel = $('themeSel');\n  if (!sel.options.length) for (const k of ['random', ...THEME_KEYS]) { const o = document.createElement('option'); o.value = k; o.textContent = tn(k); sel.appendChild(o); }\n  sel.value = G.theme; sel.style.display = isHost ? '' : 'none';\n  $('themeShow').style.display = isHost ? 'none' : ''; $('themeShow').textContent = tn(G.theme);\n  $('btnStart').disabled = !(isHost && n >= 2);\n  $('btnStart').style.display = isHost ? '' : 'none';\n  $('lobbyHint').textContent = `${n}/8명 · ` + (isHost ? (n >= 2 ? '준비되면 게임 시작을 눌러요.' : '친구가 더 들어와야 시작할 수 있어요 (최소 2명).') : '방장이 시작하길 기다리는 중…') + ' 4~8명일 때 가장 재밌어요. 한 명이 몰래 괴물이 됩니다.';\n}\n\nfunction onStatus(s) {\n  const c = $('conn');\n  if (s === 'open') { c.classList.remove('show'); updateBlocker(); }\n  else if (s === 'reconnecting') { c.querySelector('div').textContent = '연결이 끊겼어요. 다시 연결하는 중…'; c.classList.add('show'); document.exitPointerLock && document.exitPointerLock(); updateBlocker(); }\n  else if (s === 'failed' || s === 'error') {\n    c.querySelector('div').textContent = '연결에 실패했어요.';\n    setTimeout(() => { c.classList.remove('show'); leaveRoom(); $('err').textContent = '서버에 연결할 수 없어요. 잠시 뒤 다시 시도해 주세요.'; }, 1800);\n  }\n}\n\n// ───────────────────────── 게임 시작/종료 ─────────────────────────\nfunction clearTraps() { for (const m of G.trapMeshes.values()) { scene.remove(m); m.geometry.dispose(); m.material.dispose(); } G.trapMeshes.clear(); }\nfunction addTrap(id, x, z) {\n  if (G.trapMeshes.has(id)) return;\n  const m = new THREE.Mesh(new THREE.CylinderGeometry(0.55, 0.55, 0.05, 20), new THREE.MeshBasicMaterial({ color: 0xff3a2a, transparent: true, opacity: 0.55 }));\n  m.position.set(x, 0.04, z); scene.add(m); G.trapMeshes.set(id, m);\n}\nconst SUBS = { guard: ['경비', '권총을 들고 시작합니다. 괴물을 쏴서 막으세요.'], medic: ['의사', '구급상자 2개로 시작하고, 동료 곁에서 <kbd>H</kbd> 를 누르면 동료를 치료합니다.'], detective: ['탐정', '시체를 신고하면 범인에 대한 단서를 몰래 받습니다.'] };\nfunction banner(text, cls = '') { const b = $('evtbanner'); b.textContent = text; b.className = 'show ' + cls; clearTimeout(banner.h); banner.h = setTimeout(() => { b.className = ''; }, 3800); }\nfunction disposeGame() {\n  for (const p of G.players.values()) if (p.avatar) { scene.remove(p.avatar.group); p.avatar.dispose(); }\n  G.players.clear();\n  if (world) { world.dispose(); world = null; }\n  G.pings = []; G.fuseDone = []; G.exitOpen = false; G.myForm = false; G.tfUntil = 0; G.tfReadyAt = 0;\n  viewArms.visible = false; nightVis.intensity = 0; viewGun.visible = false; muzzle.intensity = 0;\n  for (const tr of tracers) scene.remove(tr.m); tracers.length = 0;\n  G.inv = { gun: false, ammo: 0, medkit: 0, drink: 0, trap: 0, flash: 0 }; G.mhp = 8; clearTraps(); G.blackoutUntil = 0; G.dim = 0; G.finale = false; document.body.classList.remove('finale'); G.sub = ''; G.atkReadyAt = 0; G.sabReady = { bo: 0, jam: 0, vent: 0 }; G.boostUntil = 0; G.staggerUntil = 0; itemCool.clear();\n  $('ghostfx').style.display = 'none'; $('ghostbar').style.display = 'none'; $('radar').style.display = 'none';\n  $('chatlog').innerHTML = ''; $('feed').innerHTML = '';\n  sound.setHeartbeat(0, 0); sound.setDread(0);\n  clearMeetUI(); endExec(); if (G.task) { try { G.task.close(); } catch { /* noop */ } G.task = null; }\n  G.bodies = new Map(); G.myTasks = new Map(); G.prog = { done: 0, total: 0 }; $('tasks').style.display = 'none'; $('cinefx').style.opacity = '0';\n}\n\nfunction onStart(m) {\n  disposeGame();\n  G.over = false; G.me = m.me; G.role = m.role; G.cfg = m.cfg; G.phase = m.phase;\n  const layout = generate(m.seed, { theme: m.theme });\n  applyTheme(layout.theme);\n  world = new World(scene, layout);\n  for (const id of m.taken || []) world.removeItem(id);\n  G.sub = m.sub || ''; G.inv = m.inv || G.inv; G.mhp = m.mhp != null ? m.mhp : (m.cfg.monsterHp || 8);\n  G.boostMult = m.cfg.boostMult || 1.35;\n  G.fuseDone = layout.fuses.map(() => false);\n  for (const f of m.fuses) { world.setFuse(f.id, f.p, f.done); G.fuseDone[f.id] = !!f.done; }\n  clearTraps(); for (const t of m.traps || []) addTrap(t.id, t.x, t.z);\n  G.blackoutUntil = m.blackout > 0 ? now() + m.blackout : 0; G.dim = 0;\n  G.finale = !!m.finale; document.body.classList.toggle('finale', G.finale);\n  if (G.role === 'monster') { G.atkReadyAt = now() + (m.atkIn || 0); const si = m.sabIn || {}; G.sabReady = { bo: now() + (si.bo || 0), jam: now() + (si.jam || 0), vent: now() + (si.vent || 0) }; }\n  if (m.exit.open) { world.openExit(); G.exitOpen = true; world.exitOpenT = 1; world.exitObj.pivot.rotation.y = -1.9; }\n\n  for (const p of m.players) {\n    const st = p.left ? 'left' : p.escaped ? 'escaped' : !p.alive ? 'dead' : 'alive';\n    const rec = { id: p.id, name: p.name, color: p.color, state: st, avatar: null };\n    G.players.set(p.id, rec);\n    if (p.id === m.me) {\n      Object.assign(S, { x: p.x, z: p.z, yaw: p.r || 0, pitch: 0, gy: 1.6, alive: st === 'alive', escaped: st === 'escaped', ghost: st !== 'alive', hp: p.hp, stamina: 1, deadT: 0, speed: 0 });\n      if (p.tf > 0) { G.myForm = true; G.tfUntil = now() + p.tf; }\n      if (p.stag > 0) G.staggerUntil = now() + p.stag;\n      if (p.boost > 0) G.boostUntil = now() + p.boost;\n      continue;\n    }\n    const av = new Avatar(p.id, p.name, p.color);\n    av.teleport(p.x, p.z, p.r || 0);\n    if (p.tf > 0) av.setMonsterForm(true);\n    if (p.gun) av.setGun(true);\n    if (st === 'dead') av.setState('dead'); else if (st !== 'alive') av.setState('ghost');\n    scene.add(av.group); rec.avatar = av;\n  }\n  if (G.role === 'monster') G.tfReadyAt = now() + (m.tfReadyIn || 0);\n  G.myTasks = new Map((m.tasks || []).map((x) => [x.id, !!x.done])); G.prog = m.prog || { done: 0, total: 0 }; G.calls = m.calls != null ? m.calls : 1;\n  refreshStations(); renderTasks();\n  G.bodies = new Map((m.bodies || []).map((b) => [b.id, { x: b.x, z: b.z }]));\n  for (const id of m.gone || []) { const a = avatarOf(id); if (a) a.group.visible = false; }\n  setGhostUI();\n\n  if (m.phase === 'countdown') {\n    G.countdownEnd = now() + m.remaining;\n    $('roleBig').className = 'big ' + (G.role === 'monster' ? 'mon' : 'sur');\n    $('roleBig').textContent = G.role === 'monster' ? '당신은 괴물입니다' : '당신은 생존자입니다';\n    const mapTag = `<div class=\"maptag\">📍 맵: <b>${layout.themeName}</b></div>` + (G.sub && SUBS[G.sub] ? `<div class=\"maptag\" style=\"border-color:var(--green)\">🎖 역할: <b>${SUBS[G.sub][0]}</b> — ${SUBS[G.sub][1]}</div>` : '') + (G.role === 'monster' ? '<div class=\"maptag\" style=\"border-color:var(--red)\">🕷 사보타주: <kbd>Z</kbd> 정전 · <kbd>X</kbd> 퓨즈 방해 · <kbd>C</kbd> 환풍구 이동</div>' : '<div class=\"maptag\">🪤 <kbd>R</kbd> 함정 설치 · <kbd>T</kbd> 섬광탄</div>');\n    $('roleText').innerHTML = mapTag + (G.role === 'monster'\n      ? `중앙 로비의 <b>회의 테이블</b>에서 <kbd>E</kbd> 로 긴급 회의를 열 수 있어요. 투표로 몰리면 처형당하니 들키지 마세요. 미션을 하는 척도 필요해요.<br>사람인 척 섞여 있다가 <kbd>Q</kbd> 로 정체를 드러내 <b>좌클릭</b> 으로 생존자를 사냥하세요.<br>생존자가 퓨즈를 고치면 소음이 나서 위치 힌트가 레이더에 떠요. 첫 변신은 시작 ${Math.round(m.cfg.tfFirst / 1000)}초 뒤부터 가능해요.`\n      : `이 중 한 명은 몰래 괴물입니다. 중앙 로비 테이블에서 <kbd>E</kbd> 로 <b>긴급 회의</b>를 열어 괴물을 투표로 찾을 수 있어요. <b>미션(노란 !)</b> 을 <kbd>E</kbd> 로 모두 끝내도 승리! 또는 퓨즈 3개를 <b>E 길게</b> 눌러 고치고 출구로 탈출하세요 (<b>${m.cfg.need}명 이상</b> 탈출하면 승리).<br>괴물이 변신하면 심장 소리가 커져요. 누굴 믿어야 할까요?<br>맵 곳곳의 <b>🔫 권총·🩹 구급상자·🥤 에너지드링크·탄약</b> 은 가까이 가면 자동으로 주워요. 총은 괴물도, 오해받은 사람도 맞힐 수 있으니 조심!`);\n    setScreen('role');\n  } else if (m.phase === 'playing') {\n    G.endAt = now() + m.remaining; setScreen('game');\n  } else { setScreen('game'); }\n  $('radar').style.display = 'block';\n  updateObjective();\n  if (m.meeting && m.meeting.mode !== 'exec' && m.phase === 'playing') beginMeeting(m.meeting);\n  resize();\n}\n\nfunction onGo(m) {\n  G.phase = 'playing'; G.endAt = now() + m.remaining;\n  if (G.role === 'monster') G.tfReadyAt = now() + G.cfg.tfFirst;\n  setScreen('game');\n  feed(G.role === 'monster' ? '사냥 시작. 아직은 사람인 척하세요.' : '퓨즈 3개를 찾아 고치세요!', '');\n}\n\nfunction onEnd(m) {\n  G.phase = 'ended'; G.over = true; G.meet = null; $('meet').classList.remove('show'); if (G.task) { try { G.task.close(); } catch { /* noop */ } }\n  holdE = false; sound.setHeartbeat(0, 0);\n  const meMon = G.role === 'monster';\n  const won = (m.winner === 'survivors') !== meMon;\n  setTimeout(() => {\n    if (G.phase !== 'ended') return;\n    document.exitPointerLock && document.exitPointerLock();\n    $('winner').textContent = m.winner === 'survivors' ? '생존자 승리!' : '괴물 승리!';\n    $('winner').style.color = m.winner === 'survivors' ? 'var(--green)' : 'var(--red)';\n    const why = { escaped: '충분한 인원이 탈출했습니다.', caught: '탈출할 수 있는 생존자가 모자랍니다.', timeout: '시간이 다 됐습니다.', monster_left: '괴물이 도망쳤습니다.', monster_down: '괴물이 총에 맞고 쓰러졌습니다!', tasks: '모든 미션이 완료되었습니다!', monster_executed: '괴물이 투표로 처형되었습니다!' };\n    $('reason').textContent = (why[m.reason] || '') + (m.monster ? `  괴물은 \"${m.monster.name}\" 였어요.` : '') + (m.time != null ? `  ⏱ ${Math.floor(m.time / 60)}분 ${m.time % 60}초` : '');\n    const ul = $('resultlist'); ul.innerHTML = '';\n    const lab = { monster: '👹 괴물', escaped: '🚪 탈출 성공', trapped: '⛓ 갇힘', dead: '💀 사망' };\n    for (const p of m.players) {\n      const li = document.createElement('li');\n      const dot = document.createElement('span'); dot.className = 'dot'; dot.style.background = p.color; dot.style.color = p.color;\n      const nm = document.createElement('span'); nm.textContent = p.name + (p.id === G.me ? ' (나)' : '');\n      const st = document.createElement('span'); st.className = 'st';\n      const subN = p.sub && SUBS[p.sub] ? ` [${SUBS[p.sub][0]}]` : '';\n      nm.textContent = (p.id === m.mvp ? '👑 ' : '') + p.name + subN + (p.id === G.me ? ' (나)' : '');\n      st.innerHTML = (lab[p.state] || '') + '<br><small>' + (p.role === 'monster' ? `사냥 ${p.kills} · 사보타주 ${p.sabs | 0} · 공격 적중 ${p.hits | 0}` : `미션 ${p.tasks} · 수리 ${p.fuseSec}초 · 기절시킴 ${p.stuns | 0}`) + ` · 점수 ${p.score | 0}</small>`;\n      li.append(dot, nm, st); ul.appendChild(li);\n    }\n    let left = Math.round((m.next - 2200) / 1000);\n    $('nextHint').textContent = `${left}초 뒤 대기실로 돌아갑니다…`;\n    clearInterval(onEnd.h);\n    onEnd.h = setInterval(() => { left--; if (left <= 0 || G.phase !== 'ended') { clearInterval(onEnd.h); return; } $('nextHint').textContent = `${left}초 뒤 대기실로 돌아갑니다…`; }, 1000);\n    setScreen('result');\n    won ? sound.win() : sound.lose();\n  }, 2200);\n}\n\n\n// ───────────────────────── 미션 ─────────────────────────\nfunction refreshStations() {\n  if (!world) return;\n  for (const st of world.stations.values()) {\n    const id = st.t.id;\n    world.setStationState(id, G.myTasks.has(id) ? (G.myTasks.get(id) ? 'done' : 'todo') : 'none');\n  }\n}\nfunction renderTasks() {\n  const box = $('tasks');\n  if (!G.cfg || !G.myTasks.size) { box.style.display = 'none'; return; }\n  box.style.display = 'block';\n  const pct = G.prog.total ? Math.round((G.prog.done / G.prog.total) * 100) : 0;\n  let h = `<div class=\"t\">내 미션</div>`;\n  for (const [id, done] of G.myTasks) {\n    const st = world && world.stations.get(id);\n    const nm = st ? (TASKS[st.t.type] || { name: '미션' }).name : '미션';\n    h += `<div class=\"${done ? 'ok' : ''}\">${done ? '✔' : '▫'} ${nm}</div>`;\n  }\n  h += `<div class=\"t\" style=\"margin-top:6px\">전체 진행 ${pct}%</div><div class=\"tbar\"><i style=\"width:${pct}%\"></i></div>`;\n  box.innerHTML = h;\n}\nfunction startTask(st) {\n  if (G.task || G.meet || G.exec) return;\n  const id = st.t.id;\n  net.send({ t: 'tbegin', i: id });\n  document.exitPointerLock && document.exitPointerLock();\n  for (const k in keys) keys[k] = false; holdE = false;\n  let h = null;\n  h = G.task = openTask(st.t.type, {\n    onDone: () => { net && net.send({ t: 'tdone', i: id }); },\n    onClose: () => { if (G.task === h || G.task === null) { G.task = null; updateBlocker(); setTimeout(requestLock, 60); } },\n  });\n  updateBlocker();\n}\nfunction nearestBody() {\n  let best = null, bd = 3.0;\n  for (const [id, b] of G.bodies) { const d = Math.hypot(S.x - b.x, S.z - b.z); if (d < bd) { bd = d; best = id; } }\n  return best;\n}\nfunction tapE() {\n  if (G.task || G.meet || G.exec || !S.alive || !world || !active()) return;\n  const bd = nearestBody(); if (bd) { net.send({ t: 'report', i: bd }); return; }\n  const st = world.nearestStation(S.x, S.z, TASK_RANGE - 0.15, (q) => G.myTasks.get(q.t.id) === false);\n  if (st) { startTask(st); return; }\n  const M = world.L.meeting;\n  if (Math.hypot(S.x - M.x, S.z - M.z) <= MEETING_RANGE) net.send({ t: 'meet' });\n}\n\n// ───────────────────────── 긴급 회의 ─────────────────────────\nfunction seatOf(id) {\n  if (!G.meet || !world) return null;\n  const i = G.meet.seats[id]; if (i === undefined) return null;\n  const seats = world.L.meeting.seats; return seats[i % seats.length];\n}\nfunction beginMeeting(m) {\n  if (G.task) { try { G.task.close(); } catch { /* noop */ } G.task = null; }\n  endExec();\n  for (const id of m.gone || []) { const a = avatarOf(id); if (a) a.group.visible = false; }\n  G.bodies.clear();\n  G.frozenRem = Math.max(0, G.endAt - now());\n  G.meet = { chatOn: m.mode === 'discuss', skipn: m.skipn || 0, skipNeed: m.skipNeed || 1, skipped: (m.skipd || []).includes(G.me), body: m.body || null, mode: m.mode, until: now() + m.remaining, voters: m.voters || [], seats: m.seats || {}, voted: new Set(m.voted || []), myVote: null, result: m.result || null, caller: m.caller, t0: now() };\n  G.myForm = false; G.tfUntil = 0; if (G.role === 'monster') G.tfReadyAt = Math.max(G.tfReadyAt, now() + (G.cfg ? G.cfg.tfCd : 40000));\n  holdE = false; for (const k in keys) keys[k] = false;\n  for (const id of G.meet.voters) {\n    const st = seatOf(id); if (!st) continue;\n    if (id === G.me) { S.x = st.x; S.z = st.z; S.yaw = st.r; S.pitch = 0.12; }\n    else { const a = avatarOf(id); if (a) { a.setMonsterForm(false); a.teleport(st.x, st.z, st.r); } }\n  }\n  if (!S.ghost) document.exitPointerLock && document.exitPointerLock();\n  $('mlog').innerHTML = ''; $('mres').textContent = ''; $('minput').value = '';\n  $('meet').classList.add('show');\n  sound.alarm(); flashFx();\n  if (m.body) feed(`${m.callerName || nameOf(m.caller)} 님이 ${m.bodyName || nameOf(m.body)} 님의 시체를 발견했다!`, 'bad');\n  else if (m.callerName || m.caller) feed(`${m.callerName || nameOf(m.caller)} 님이 긴급 회의를 소집했다!`, 'bad');\n  renderMeet(); updateBlocker();\n}\nfunction renderMeet() {\n  const M = G.meet; if (!M) return;\n  const iVote = M.voters.includes(G.me) && S.alive;\n  const mode = M.mode;\n  $('mttl').textContent = mode === 'discuss' ? (M.body ? '🚨 시체 발견!' : '🚨 긴급 회의') : mode === 'vote' ? '🗳 투표 시간' : '📊 투표 결과';\n  $('msub').textContent = mode === 'discuss' ? '누가 괴물인지 이야기해 보세요. 곧 투표가 시작됩니다.' : mode === 'vote' ? (iVote ? (M.myVote ? '투표 완료. 다른 사람을 기다리는 중…' : '괴물이라고 생각하는 사람을 고르세요.') : '👻 관전 중 — 자유롭게 돌아다니며 지켜볼 수 있어요.') : '';\n  if (!iVote && mode !== 'result') $('msub').textContent = '👻 관전 중 — 자유롭게 돌아다니며 지켜볼 수 있어요. 죽은 사람끼리만 채팅할 수 있어요 (Enter).';\n  $('minput').placeholder = iVote ? '회의 채팅 — Enter 로 전송' : '👻 유령 채팅 (죽은 사람끼리만 보여요)';\n  $('mres').textContent = '';\n  $('meet').classList.toggle('novchat', !M.chatOn);\n  $('meet').classList.toggle('ghostview', !!S.ghost);\n  const cb = $('mchat'); cb.style.display = mode === 'result' ? 'none' : ''; cb.textContent = M.chatOn ? '💬 채팅 끄기 (투표 화면)' : '💬 채팅 켜기';\n  cb.onclick = () => { M.chatOn = !M.chatOn; if (!M.chatOn && document.activeElement === $('minput')) $('minput').blur(); renderMeet(); };\n  const nb = $('mnext'); nb.style.display = mode === 'discuss' && iVote ? '' : 'none';\n  nb.disabled = !!M.skipped; nb.textContent = (M.skipped ? '✔ 넘어가기 동의함' : '⏭ 투표로 넘어가기') + ` (${M.skipn}/${M.skipNeed})`;\n  nb.onclick = () => { if (!M.skipped) { M.skipped = true; net.send({ t: 'skipd' }); sound.click(); renderMeet(); } };\n  if (!M.chatOn && mode === 'discuss') $('msub').textContent = (iVote ? '토론 중 — 곧 투표가 시작돼요. 투표 시작 전엔 버튼이 잠겨 있어요. ' : '') + '(채팅을 켜면 대화를 볼 수 있어요)';\n  const cards = $('mcards'); cards.innerHTML = '';\n  for (const id of M.voters) {\n    const rec = G.players.get(id); if (!rec) continue;\n    const c = document.createElement('div'); c.className = 'mcard' + (M.myVote === id ? ' sel' : '');\n    const dot = document.createElement('span'); dot.className = 'dot'; dot.style.background = rec.color; dot.style.color = rec.color;\n    const nm = document.createElement('span'); nm.className = 'nm'; nm.textContent = rec.name + (id === G.me ? ' (나)' : '');\n    c.append(dot, nm);\n    if (mode === 'vote' && M.voted.has(id)) { const t = document.createElement('span'); t.className = 'tag'; t.textContent = '✔투표'; c.appendChild(t); }\n    if (!M.chatOn && mode === 'discuss' && iVote && id !== G.me) {\n      const b = document.createElement('button'); b.className = 'vb'; b.textContent = '투표'; b.disabled = true; c.appendChild(b);\n    }\n    if (mode === 'vote' && iVote && !M.myVote && id !== G.me) {\n      const b = document.createElement('button'); b.className = 'vb'; b.textContent = '투표';\n      b.onclick = () => { M.myVote = id; net.send({ t: 'vote', v: id }); sound.click(); renderMeet(); };\n      c.appendChild(b);\n    }\n    if (mode === 'result' && M.result) { const n = M.result.counts[id] || 0; if (n) { const t = document.createElement('span'); t.className = 'cnt'; t.textContent = n + '표'; c.appendChild(t); } }\n    cards.appendChild(c);\n  }\n  const sk = $('mskip'); sk.style.display = mode === 'vote' && iVote && !M.myVote ? 'block' : 'none';\n  sk.onclick = () => { M.myVote = 'skip'; net.send({ t: 'vote', v: 'skip' }); sound.click(); renderMeet(); };\n  if (mode === 'result' && M.result) {\n    const r = M.result;\n    $('mres').textContent = r.executed ? `${nameOf(r.executed)} 님이 가장 많은 표를 받았습니다…` : `동률이거나 기권이 많아 아무도 추방되지 않았습니다. (기권 ${r.skips})`;\n  }\n}\nfunction clearMeetUI() { G.meet = null; $('meet').classList.remove('show'); }\nfunction onMeetEnd(m) {\n  const M = G.meet; clearMeetUI();\n  if (G.exec) endExec();\n  G.endAt = now() + m.remaining;\n  if (G.role === 'monster') G.tfReadyAt = Math.max(G.tfReadyAt, now() + 3000);\n  for (const q of m.players || []) {\n    if (q.id === G.me) { S.x = q.x; S.z = q.z; S.yaw = q.r; S.pitch = 0; }\n    else { const a = avatarOf(q.id); if (a) a.teleport(q.x, q.z, q.r); }\n  }\n  void M; feed('회의 종료', '');\n  setTimeout(requestLock, 60); updateBlocker();\n}\nfunction startExec(m) {\n  if (!world) return;\n  $('meet').classList.remove('show');\n  if (G.meet) G.meet.mode = 'exec';\n  endExec();\n  const people = new Map(); for (const r of G.players.values()) people.set(r.id, { name: r.name, color: r.color });\n  const ex = new Execution(scene, camera, m, people, { sound, renderer, fx: $('cinefx'), layout: world.L, grid: world.grid });\n  G.hidden = [];\n  for (const r of G.players.values()) if (r.avatar && r.avatar.group.visible) { r.avatar.group.visible = false; G.hidden.push(r.avatar); }\n  ex.onShot = () => { G.shake = 0.7; };\n  ex.onReveal = (role) => {\n    const b = $('cineban'); b.textContent = role === 'monster' ? `${m.victimName} 님은 괴물이었다!` : `${m.victimName} 님은 생존자였다…`;\n    b.style.color = role === 'monster' ? '#59e08a' : '#e0483a'; b.classList.add('show');\n  };\n  G.exec = ex;\n  $('cinettl').textContent = `${m.victimName} 님이 처형됩니다`; $('cineban').classList.remove('show'); makeGrain(); $('cine').classList.remove('show'); void $('cine').offsetWidth; $('cine').classList.add('show'); document.body.classList.add('cine');\n  document.exitPointerLock && document.exitPointerLock(); updateBlocker();\n}\nfunction endExec() {\n  if (G.exec) { G.exec.dispose(); G.exec = null; }\n  for (const a of G.hidden) a.group.visible = true;\n  G.hidden = [];\n  $('cine').classList.remove('show'); $('cineban').classList.remove('show'); document.body.classList.remove('cine');\n}\nlet grainMade = false;\nfunction makeGrain() {\n  if (grainMade) return; grainMade = true;\n  try { const c = document.createElement('canvas'); c.width = c.height = 128; const x = c.getContext('2d'), d = x.createImageData(128, 128); for (let i = 0; i < d.data.length; i += 4) { const v = Math.random() * 255; d.data[i] = d.data[i + 1] = d.data[i + 2] = v; d.data[i + 3] = 255; } x.putImageData(d, 0, 0); $('cinegrain').style.backgroundImage = `url(${c.toDataURL()})`; } catch { /* noop */ }\n}\n\n// ───────────────────────── 서버 메시지 ─────────────────────────\nfunction avatarOf(id) { const p = G.players.get(id); return p && p.avatar; }\nfunction nameOf(id) { const p = G.players.get(id); return p ? p.name : '누군가'; }\nfunction panTo(x, z) {\n  const dx = x - S.x, dz = z - S.z, d = Math.hypot(dx, dz) || 1;\n  const rx = Math.cos(S.yaw), rz = -Math.sin(S.yaw);\n  return { d, pan: clamp((dx * rx + dz * rz) / d, -1, 1) };\n}\n\nfunction onMessage(m) {\n  switch (m.t) {\n    case 'welcome': G.me = m.id; G.host = m.host; G.code = m.code; G.joined = true; $('conn').classList.remove('show'); break;\n    case 'lobby':\n      if (G.phase !== 'menu' && G.phase !== 'lobby') { disposeGame(); G.over = false; document.exitPointerLock && document.exitPointerLock(); }\n      G.phase = 'lobby'; G.host = m.host; G.code = m.code; G.lobbyPlayers = m.players; G.theme = m.theme || 'random'; applyTheme('backrooms');\n      setScreen('lobby'); renderLobby(); break;\n    case 'start': onStart(m); break;\n    case 'go': onGo(m); break;\n    case 'p': { const a = avatarOf(m.i); if (a) a.setTarget(m.x, m.z, m.r, m.pt, m.a, m.f); break; }\n    case 'tp': S.x = m.x; S.z = m.z; break;\n    case 'fuse': {\n      if (!world) break;\n      world.setFuse(m.id, m.p, m.done);\n      if (m.jam) { feed(G.role === 'monster' ? '퓨즈를 망가뜨렸다' : '누군가 퓨즈를 방해했다! 진행도가 줄었다', G.role === 'monster' ? '' : 'bad'); sound.sab('jam'); }\n      if (m.done) {\n        G.fuseDone[m.id] = true; sound.fuseDone();\n        const n = G.fuseDone.filter(Boolean).length;\n        feed(`퓨즈 수리 완료 (${n}/${G.fuseDone.length})`, 'good'); updateObjective();\n      }\n      break;\n    }\n    case 'exit': if (world) { world.openExit(); G.exitOpen = true; feed('출구가 열렸다! 탈출하라!', 'good'); sound.alarm(); updateObjective(); } break;\n    case 'tf': {\n      if (m.id === G.me) {\n        G.myForm = m.on;\n        if (m.on) { G.tfUntil = now() + m.dur; sound.transform(); feed('정체를 드러냈다! 좌클릭으로 공격', 'bad'); }\n        else { G.tfUntil = 0; if (G.role === 'monster' && !m.noCd) G.tfReadyAt = Math.max(G.tfReadyAt, now() + (G.cfg ? G.cfg.tfCd : 40000)); feed('다시 사람으로 위장했다', ''); }\n        break;\n      }\n      const a = avatarOf(m.id); if (!a) break;\n      a.setMonsterForm(m.on);\n      if (m.on) {\n        const { d, pan } = panTo(a.group.position.x, a.group.position.z);\n        sound.growl(pan, clamp(1.2 - d / 25, 0.15, 0.8));\n        feed('괴물이 정체를 드러냈다!! 도망쳐!', 'bad'); flashFx();\n      } else feed('괴물이 다시 사람으로 위장했다…', '');\n      break;\n    }\n    case 'tfcd': G.tfReadyAt = now() + m.ms; break;\n    case 'atkcd': G.atkReadyAt = now() + m.ms; break;\n    case 'sabcd': G.sabReady[m.k] = now() + m.ms; sound.sab(m.k); break;\n    case 'sabfail': feed(m.k === 'jam' ? '근처에 수리 중인 퓨즈가 없다' : m.why === 'tf' ? '변신 중에는 환풍구를 쓸 수 없다' : '지금은 쓸 수 없다', ''); break;\n    case 'blackout': {\n      G.blackoutUntil = now() + m.ms; sound.blackout();\n      if (m.by === 'monster') feed(G.role === 'monster' ? '정전을 일으켰다! 어둠 속에서 눈이 밝아진다' : '정전!! 불이 모두 꺼졌다…', 'bad');\n      break;\n    }\n    case 'vent': {\n      const a = avatarOf(m.id);\n      if (a) a.teleport(m.nx, m.nz, a.group.rotation.y);\n      for (const [x, z] of [[m.x, m.z], [m.nx, m.nz]]) { const { d, pan } = panTo(x, z); if (d < 16 && m.id !== G.me) sound.vent(pan, clamp(1 - d / 16, 0.1, 0.8)); }\n      if (m.id === G.me) { feed('환풍구를 타고 이동했다', ''); }\n      else { const { d } = panTo(m.x, m.z); if (d < 12) feed('근처 환풍구에서 이상한 소리가 났다…', 'bad'); }\n      break;\n    }\n    case 'trap': addTrap(m.id, m.x, m.z); if (m.by === G.me) { sound.click(); feed('함정을 설치했다 (괴물은 못 본다)', 'good'); } break;\n    case 'trapgone': { const tm = G.trapMeshes.get(m.id); if (tm) { scene.remove(tm); tm.geometry.dispose(); tm.material.dispose(); G.trapMeshes.delete(m.id); } if (m.fired) sound.trapSnap(); break; }\n    case 'stun': {\n      const nm = nameOf(m.id), how = m.kind === 'trap' ? '함정에 걸렸다' : '섬광탄에 당했다';\n      if (m.id === G.me) { G.staggerUntil = now() + m.ms; G.shake = 0.7; flashFx(); feed(`${how}! 움직일 수 없다`, 'bad'); }\n      else { const a = avatarOf(m.id); if (a) a.setMonsterForm(false); feed(`${nm} 님이 ${how} — 그가 괴물이다!!`, 'good'); }\n      break;\n    }\n    case 'flashnade': {\n      sound.flashBang(); const { d } = panTo(m.x, m.z);\n      if (d < 14) { const f = $('flashfx'); f.style.transition = 'none'; f.style.opacity = String(clamp(1.1 - d / 14, 0.35, 1)); requestAnimationFrame(() => { f.style.transition = 'opacity 1.4s'; f.style.opacity = '0'; }); }\n      break;\n    }\n    case 'finale': {\n      G.finale = true; G.endAt = now() + m.remaining; document.body.classList.add('finale'); sound.alarm();\n      banner('🚨 막판 추격전 — 출구가 열렸다! 시간이 얼마 없다', 'bad');\n      break;\n    }\n    case 'evt': {\n      const names = { blackout: ['⚡ 랜덤 이벤트: 정전!', 'bad'], supply: ['📦 랜덤 이벤트: 보급품 투하! (함정·섬광탄 +1)', 'good'], adrenaline: ['💉 랜덤 이벤트: 아드레날린! 생존자 이동속도 UP', 'good'] };\n      const n = names[m.k]; if (n) { banner(n[0], n[1]); sound.evt(); }\n      break;\n    }\n    case 'clue': toast(m.text, 9000); feed('단서를 얻었다 (위 메시지 확인)', 'good'); sound.pickup(); break;\n    case 'inv': G.inv = { gun: m.gun, ammo: m.ammo, medkit: m.medkit, drink: m.drink, trap: m.trap | 0, flash: m.flash | 0 }; S.hp = m.hp; break;\n    case 'got': {\n      if (world) world.removeItem(m.i);\n      const info = ITEM_INFO[m.type] || { name: '아이템' };\n      if (m.by === G.me) { sound.pickup(); feed(`${info.name} 획득`, 'good'); }\n      else if (m.type === 'pistol') { const a = avatarOf(m.by); if (a) a.setGun(true); }\n      break;\n    }\n    case 'full': {\n      const info = ITEM_INFO[m.type] || { name: '아이템' }; toast(`${info.name}을(를) 더 들 수 없어요`, 1500);\n      if (world) for (const o of world.items.values()) if (o.type === m.type) itemCool.set(o.id, now() + 4000);\n      break;\n    }\n    case 'healed': if (m.id === G.me) { S.hp = m.hp; sound.heal(); feed(m.by && m.by !== G.me ? `${nameOf(m.by)} 님(의사)이 치료해줬다` : '구급상자로 체력을 회복했다', 'good'); } else if (m.by === G.me) { sound.heal(); feed(`${nameOf(m.id)} 님을 치료했다`, 'good'); } break;\n    case 'boost': G.boostUntil = now() + m.ms; S.stamina = 1; S.lock = 0; sound.drink(); feed('에너지 폭발! 잠깐 더 빨라진다', 'good'); break;\n    case 'shot': {\n      const mine = m.id === G.me, a = avatarOf(m.id);\n      const sx = mine ? S.x : m.x, sz = mine ? S.z : m.z;\n      spawnTracer(sx, mine ? 1.45 : 1.35, sz, m.ex, 1.3, m.ez);\n      muzzle.position.set(sx, 1.5, sz); muzzle.intensity = 55; G.muzzleT = 0.07;\n      if (mine) G.gunKick = 1; else if (a) a.fire();\n      const { d, pan } = panTo(sx, sz); sound.gun(mine ? 0 : pan, mine ? 0.8 : clamp(1.1 - d / 40, 0.15, 0.85));\n      break;\n    }\n    case 'mhit': {\n      G.mhp = m.hp;\n      if (m.id === G.me) { G.staggerUntil = now() + m.ms; G.shake = 0.6; G.hurtT = 0.6; sound.hit(); feed('총에 맞았다! 비틀거린다', 'bad'); }\n      else { const a = avatarOf(m.id); if (a) a.setMonsterForm(false); feed(`${nameOf(m.by)} 님의 총알이 ${nameOf(m.id)} 님(괴물)에게 명중!! 남은 체력 ${m.hp}`, 'good'); sound.hit(); }\n      updateObjective(); break;\n    }\n    case 'atk': {\n      if (m.id === G.me) { G.armsT = 0.3; sound.swing(0); break; }\n      const a = avatarOf(m.id); if (!a) break;\n      a.swing(); const { pan, d } = panTo(a.group.position.x, a.group.position.z);\n      sound.swing(pan); if (d < 10) sound.growl(pan, 0.25);\n      break;\n    }\n    case 'hit': {\n      if (m.id === G.me) { S.hp = m.hp; sound.hit(); G.hurtT = 1; G.shake = 0.5; feed('공격당했다!', 'bad'); }\n      else { const a = avatarOf(m.id); if (a) { const { pan, d } = panTo(a.group.position.x, a.group.position.z); if (d < 20) sound.hit(); } }\n      break;\n    }\n    case 'dead': {\n      const rec = G.players.get(m.id); if (rec) rec.state = 'dead';\n      if (m.exec) {\n        endExec();\n        if (m.id === G.me) { S.alive = false; S.ghost = true; S.deadT = 0; S.gy = 1.6; S.hp = 0; S.x = m.x; S.z = m.z; setGhostUI(); holdE = false; }\n        else { const a = avatarOf(m.id); if (a) { a.teleport(m.x, m.z, m.r || 0); a.setState('dead'); } }\n        feed(`${nameOf(m.id)} 님이 처형되었다 — ${m.role === 'monster' ? '괴물이었다!' : '생존자였다…'}`, m.role === 'monster' ? 'good' : 'bad');\n        updateObjective(); break;\n      }\n      G.bodies.set(m.id, { x: m.x, z: m.z });\n      if (m.id === G.me && G.task) { try { G.task.close(); } catch { /* noop */ } G.task = null; }\n      if (m.id === G.me) { S.alive = false; S.ghost = true; S.deadT = 0; S.gy = 1.6; S.hp = 0; sound.scream(); G.hurtT = 1.4; feed('당신은 괴물에게 잡혔습니다…', 'bad'); setGhostUI(); holdE = false; }\n      else { const a = avatarOf(m.id); if (a) { a.teleport(m.x, m.z, m.r); a.setState('dead'); } feed(`${nameOf(m.id)} 님이 잡혔다!`, 'bad'); sound.scream(); }\n      updateObjective(); break;\n    }\n    case 'esc': {\n      const rec = G.players.get(m.id); if (rec) rec.state = 'escaped';\n      if (m.id === G.me) { S.escaped = true; S.ghost = true; sound.win(); feed('탈출 성공!!', 'good'); setGhostUI(); holdE = false; }\n      else { const a = avatarOf(m.id); if (a) a.setState('ghost'); feed(`${nameOf(m.id)} 님이 탈출했다!`, 'good'); }\n      updateObjective(); break;\n    }\n    case 'left': {\n      const rec = G.players.get(m.id); if (rec) rec.state = 'left';\n      const a = avatarOf(m.id); if (a) a.setState('ghost');\n      feed(`${nameOf(m.id)} 님이 나갔다`, ''); updateObjective(); break;\n    }\n    case 'chat': {\n      const rec = G.players.get(m.id) || G.lobbyPlayers.find((p) => p.id === m.id);\n      addChat(G.phase === 'lobby' ? $('lobbylog') : (G.meet ? $('mlog') : $('chatlog')), m.name, m.text, m.ghost, rec && rec.color);\n      sound.chat(); break;\n    }\n    case 'ping': G.pings.push({ x: m.x, z: m.z, t: now() }); sound.ping(); feed('어딘가에서 수리 소음이 들린다', ''); break;\n    case 'tp2': G.prog = { done: m.done, total: m.total }; renderTasks(); break;\n    case 'tok': G.myTasks.set(m.i, true); refreshStations(); renderTasks(); sound.fuseDone(); feed('미션 완료!', 'good'); break;\n    case 'nochat': toast('살아 있는 사람은 회의 중에만 말할 수 있어요', 1800); break;\n    case 'meetno': toast(m.why === 'early' ? `게임 시작 후 ${Math.ceil(m.ms / 1000)}초 뒤부터 회의를 열 수 있어요` : `회의 쿨다운 ${Math.ceil(m.ms / 1000)}초 남음`, 2200); break;\n    case 'meeting': beginMeeting(m); break;\n    case 'skipd': if (G.meet) { G.meet.skipn = m.n; G.meet.skipNeed = m.need; if (m.id === G.me) G.meet.skipped = true; renderMeet(); } break;\n    case 'mvote': if (G.meet) { G.meet.chatOn = false; if (document.activeElement === $('minput')) $('minput').blur(); G.meet.mode = 'vote'; G.meet.until = now() + m.remaining; sound.alarm(); renderMeet(); } break;\n    case 'voted': if (G.meet) { G.meet.voted.add(m.id); renderMeet(); } break;\n    case 'mresult': if (G.meet) { G.meet.mode = 'result'; G.meet.until = now() + m.remaining; G.meet.result = m; renderMeet(); } break;\n    case 'exec': startExec(m); break;\n    case 'mend': onMeetEnd(m); break;\n    case 'end': onEnd(m); break;\n    case 'error':\n      if (!G.joined) { net && net.close(); net = null; $('conn').classList.remove('show'); setScreen('menu'); $('err').textContent = ERR[m.reason] || '입장할 수 없어요.'; }\n      else toast(ERR[m.reason] || '오류가 발생했어요.');\n      break;\n    default: break;\n  }\n}\n\nfunction flashFx() { const f = $('flashfx'); f.style.transition = 'none'; f.style.opacity = '0.55'; requestAnimationFrame(() => { f.style.transition = 'opacity .5s'; f.style.opacity = '0'; }); }\n\nfunction setGhostUI() {\n  const g = S.ghost && G.phase !== 'lobby';\n  $('ghostfx').style.display = g ? 'block' : 'none';\n  $('ghostbar').style.display = g ? 'block' : 'none';\n  $('ghostbar').firstChild && ($('ghostbar').innerHTML = (S.escaped ? '탈출 성공! 관전 중' : '관전 중') + ' — <kbd>WASD</kbd> 이동 · <kbd>Space</kbd>/<kbd>C</kbd> 위/아래 · <kbd>Shift</kbd> 빠르게');\n  if (g) { flash.intensity = 0; }\n}\n\n// ───────────────────────── 입력 ─────────────────────────\nfunction requestLock() {\n  if (G.phase !== 'playing' && G.phase !== 'countdown') return;\n  if (locked) return;\n  try { const p = renderer.domElement.requestPointerLock(); if (p && p.catch) p.catch(() => {}); } catch { /* noop */ }\n}\n// 사용자가 직접 클릭했는데도 마우스 고정이 안 되는 환경: '드래그 시점 모드'(마우스 버튼 누른 채 움직여 회전)로 자동 전환\nfunction enableNoLock() {\n  if (nolock || locked || G.phase !== 'playing') return;\n  nolock = true; updateBlocker();\n  toast('마우스 고정이 안 돼서 드래그 시점 모드로 바꿨어요 — 마우스 버튼을 누른 채 움직이면 시점이 돌아가요', 6000);\n}\nfunction userLock() {\n  sound.init(); lastGesture = now(); requestLock();\n  setTimeout(() => { if (!locked && !nolock && G.phase === 'playing' && !G.task && !G.chatOpen && !G.exec && !(G.meet && !S.ghost)) enableNoLock(); }, 900);\n}\n$('blocker').addEventListener('click', userLock);\n$('role').addEventListener('click', () => { sound.init(); requestLock(); });\n// 어떤 이유로든 마우스 고정이 풀린 채 게임 중이면, 화면 아무 곳이나 클릭해도 다시 고정 (미션 종료 후 먹통 방지)\ndocument.addEventListener('pointerdown', () => {\n  if (G.phase === 'playing' && !locked && !G.chatOpen && !G.over && !G.task && !G.exec && !(G.meet && !S.ghost)) userLock();\n}, true);\ndocument.addEventListener('pointerlockerror', () => { if (G.phase === 'playing') { updateBlocker(); if (now() - lastGesture < 1500) enableNoLock(); } });\n// 미션 창이 이미 사라졌는데 상태만 남아 입력이 막히는 경우를 자동 복구\nsetInterval(() => {\n  if (G.task && !document.getElementById('taskOverlay')) { G.task = null; updateBlocker(); setTimeout(requestLock, 30); }\n  if (G.phase === 'playing') updateBlocker();\n}, 400);\ndocument.addEventListener('contextmenu', (e) => { if (nolock) e.preventDefault(); });\ndocument.addEventListener('pointerlockchange', () => { locked = document.pointerLockElement === renderer.domElement; if (locked) nolock = false; updateBlocker(); if (!locked) { holdE = false; } });\n\ndocument.addEventListener('mousemove', (e) => {\n  if (G.chatOpen || G.task || !(locked || (nolock && e.buttons))) return;\n  S.yaw -= (e.movementX || 0) * 0.0022;\n  S.pitch = clamp(S.pitch - (e.movementY || 0) * 0.0022, -1.45, 1.45);\n});\ndocument.addEventListener('mousedown', (e) => {\n  if (!active() || e.button !== 0 || G.task || G.chatOpen) return;\n  if (G.role === 'monster') tryAttack(); else tryShoot();\n});\nfunction tryShoot() {\n  if (G.phase !== 'playing' || G.role !== 'survivor' || !S.alive || !G.inv.gun) return;\n  const t = now();\n  if (t - lastShoot < (G.cfg ? G.cfg.shootCd : 480) - 40) return;\n  lastShoot = t;\n  if (G.inv.ammo <= 0) { sound.empty(); feed('탄이 없다!', 'bad'); return; }\n  net.send({ t: 'shoot', r: +S.yaw.toFixed(3) });\n}\nfunction tryAttack() {\n  if (G.phase !== 'playing' || G.role !== 'monster' || !G.myForm || !S.alive || now() < G.staggerUntil) return;\n  const t = now();\n  if (t < G.atkReadyAt) { if (t - (tryAttack.warn || 0) > 1200) { tryAttack.warn = t; feed(`킬 쿨타임 ${Math.ceil((G.atkReadyAt - t) / 1000)}초`, ''); } return; }\n  if (t - lastAtk < (G.cfg ? G.cfg.atkCd : 1500) - 50) return;\n  lastAtk = t; net.send({ t: 'atk' });\n}\n\nfunction toggleChat(open) {\n  const inp = $('chatinput');\n  if (open) {\n    if (G.phase !== 'playing' && G.phase !== 'countdown') return;\n    G.chatOpen = true; inp.style.display = 'block'; inp.value = '';\n    document.exitPointerLock && document.exitPointerLock();\n    setTimeout(() => inp.focus(), 30);\n  } else {\n    G.chatOpen = false; inp.style.display = 'none'; inp.blur();\n    setTimeout(requestLock, 30);\n  }\n  updateBlocker();\n}\n$('chatinput').addEventListener('keydown', (e) => {\n  e.stopPropagation();\n  if (e.key === 'Enter') { const v = e.target.value.trim(); if (v && net) net.send({ t: 'chat', text: v }); toggleChat(false); }\n  else if (e.key === 'Escape') { G.chatOpen = false; e.target.style.display = 'none'; e.target.blur(); updateBlocker(); }\n});\n\n$('minput').addEventListener('keydown', (e) => {\n  e.stopPropagation();\n  if (e.key === 'Enter') { const v = e.target.value.trim(); if (v && net) net.send({ t: 'chat', text: v }); e.target.value = ''; if (S.ghost) e.target.blur(); }\n  else if (e.key === 'Escape') e.target.blur();\n});\n$('minput').addEventListener('focus', () => { if (S.ghost) { G.chatOpen = true; document.exitPointerLock && document.exitPointerLock(); updateBlocker(); } });\n$('minput').addEventListener('blur', () => { if (S.ghost && G.chatOpen) { G.chatOpen = false; if (G.meet) setTimeout(requestLock, 30); updateBlocker(); } });\naddEventListener('keydown', (e) => {\n  if (e.target && e.target.tagName === 'INPUT') return;\n  if (G.task) return;\n  if (e.code === 'Enter' && G.meet && G.meet.mode !== 'exec') { e.preventDefault(); if (!G.meet.chatOn) { G.meet.chatOn = true; renderMeet(); } $('minput').focus(); return; }\n  if ((G.meet && !S.ghost) || G.exec) return;\n  if (e.code === 'Enter' && (G.phase === 'playing' || G.phase === 'countdown')) { e.preventDefault(); toggleChat(true); return; }\n  if (e.repeat) return;\n  keys[e.code] = true;\n  if (['Space', 'ArrowUp', 'ArrowDown', 'Tab'].includes(e.code)) e.preventDefault();\n  if (G.phase !== 'playing') return;\n  if (e.code === 'KeyE') { holdE = true; tapE(); }\n  if (e.code === 'KeyF' && S.alive) { S.flash = !S.flash; sound.flashlight(); }\n  if (e.code === 'KeyR' && S.alive && G.role === 'survivor' && active()) { if (G.inv.trap > 0) net.send({ t: 'trap' }); else feed('함정이 없다', ''); }\n  if (e.code === 'KeyT' && S.alive && G.role === 'survivor' && active()) { if (G.inv.flash > 0) net.send({ t: 'flash', r: +S.yaw.toFixed(3) }); else feed('섬광탄이 없다', ''); }\n  if ((e.code === 'KeyZ' || e.code === 'KeyX' || e.code === 'KeyC') && G.role === 'monster' && S.alive && active()) {\n    const k = { KeyZ: 'bo', KeyX: 'jam', KeyC: 'vent' }[e.code], w = G.sabReady[k] - now();\n    if (w > 0) feed(`재사용까지 ${Math.ceil(w / 1000)}초`, ''); else net.send({ t: 'sab', k });\n  }\n  if (e.code === 'KeyH' && S.alive && G.role === 'survivor') { if (G.inv.medkit > 0 && (S.hp < (G.cfg ? G.cfg.hp : 2) || G.sub === 'medic')) net.send({ t: 'heal' }); else feed(G.inv.medkit > 0 ? '체력이 가득 차 있다' : '구급상자가 없다', ''); }\n  if (e.code === 'KeyG' && S.alive && G.role === 'survivor') { if (G.inv.drink > 0 && now() > G.boostUntil) net.send({ t: 'drink' }); else feed(G.inv.drink > 0 ? '이미 효과가 지속 중이다' : '에너지드링크가 없다', ''); }\n  if (e.code === 'KeyQ' && G.role === 'monster' && S.alive && active()) {\n    if (!G.myForm) { if (now() >= G.tfReadyAt) net.send({ t: 'tf' }); else feed('아직 변신할 수 없다', ''); }\n    else net.send({ t: 'untf' });\n  }\n});\naddEventListener('keyup', (e) => { keys[e.code] = false; if (e.code === 'KeyE') holdE = false; });\naddEventListener('blur', () => { for (const k in keys) keys[k] = false; holdE = false; });\n\nfunction resize() { renderer.setSize(innerWidth, innerHeight); camera.aspect = innerWidth / innerHeight; camera.updateProjectionMatrix(); }\naddEventListener('resize', resize);\n\n// ───────────────────────── 매 프레임 ─────────────────────────\nfunction walkSpeed() {\n  const t = now();\n  let v = G.role === 'monster' && G.myForm ? 4.7 : S.sprint ? 5.4 : 3.5;\n  if (t < G.boostUntil) v *= G.boostMult;\n  if (t < G.staggerUntil) v *= 0.3;           // 총에 맞은 괴물은 비틀거림\n  return v;\n}\n\nfunction updateMe(dt) {\n  const can = G.phase === 'playing' && active() && !G.chatOpen && (!G.meet || S.ghost) && !G.exec && !G.task;\n  let mx = 0, mz = 0;\n  if (can) {\n    if (keys.KeyW || keys.ArrowUp) mz -= 1;\n    if (keys.KeyS || keys.ArrowDown) mz += 1;\n    if (keys.KeyA || keys.ArrowLeft) mx -= 1;\n    if (keys.KeyD || keys.ArrowRight) mx += 1;\n  }\n  const len = Math.hypot(mx, mz); if (len > 0) { mx /= len; mz /= len; }\n  const sy = Math.sin(S.yaw), cy = Math.cos(S.yaw);\n  const dx = cy * mx + sy * mz, dz = -sy * mx + cy * mz;\n  const shift = !!(keys.ShiftLeft || keys.ShiftRight);\n\n  if (S.ghost) {\n    // 유령: 벽을 통과하며 자유 비행\n    const sp = shift ? 13 : 7;\n    S.x = clamp(S.x + dx * sp * dt, 0.3, (world ? world.L.width : 80) - 0.3);\n    S.z = clamp(S.z + dz * sp * dt, 0.3, (world ? world.L.depth : 80) - 0.3);\n    S.deadT += dt;\n    if (!S.alive && !S.escaped && S.deadT < 1.4) S.gy += (0.35 - S.gy) * Math.min(1, dt * 4);\n    else {\n      let vy = 0; if (can && keys.Space) vy += 1; if (can && (keys.KeyC || keys.ControlLeft)) vy -= 1;\n      S.gy = clamp(S.gy + vy * 5 * dt, 0.3, (world ? world.H : 3.1) - 0.2);\n    }\n    S.speed = 0; S.moving = 0;\n    return;\n  }\n\n  // 스태미나\n  const wantRun = shift && len > 0 && can;\n  if (wantRun && S.stamina > 0 && !S.lock) S.sprint = true; else S.sprint = false;\n  if (S.sprint && now() < G.boostUntil) { /* 드링크 효과 중엔 스태미나 무한 */ }\n  else if (S.sprint) { S.stamina -= dt * 0.26; if (S.stamina <= 0) { S.stamina = 0; S.lock = 1; } }\n  else { S.stamina = Math.min(1, S.stamina + dt * 0.16); if (S.lock && S.stamina > 0.3) S.lock = 0; }\n\n  const sp = walkSpeed();\n  let nx = S.x + dx * sp * dt, nz = S.z + dz * sp * dt;\n  if (world) { const r = world.collide(nx, nz); nx = r.x; nz = r.z; }\n  const moved = Math.hypot(nx - S.x, nz - S.z);\n  S.x = nx; S.z = nz;\n  S.speed = moved / Math.max(dt, 0.001);\n  S.moving = clamp(S.speed / 3.2, 0, 1);\n\n  // 발소리 / 머리 흔들림\n  S.bob += moved * 2.6;\n  S.stepDist += moved;\n  const stride = S.sprint || G.myForm ? 1.35 : 1.75;\n  if (S.stepDist > stride) { S.stepDist = 0; if (len > 0) sound.step(S.sprint); }\n}\n\nfunction sendPos(t) {\n  if (!net || !net.connected || G.phase !== 'playing' || !S.alive || G.meet || G.exec) return;\n  const a = S.speed > 0.4 ? (S.sprint || G.myForm ? 2 : 1) : 0;\n  const state = `${S.x.toFixed(1)},${S.z.toFixed(1)},${S.yaw.toFixed(1)},${S.pitch.toFixed(1)},${a},${S.flash && !G.myForm ? 1 : 0}`;\n  const gap = state === G.lastSentState ? 700 : 100;\n  if (t - G.lastSend < gap) return;\n  G.lastSend = t; G.lastSentState = state;\n  net.send({ t: 'p', x: +S.x.toFixed(2), z: +S.z.toFixed(2), r: +S.yaw.toFixed(2), pt: +S.pitch.toFixed(2), a, f: S.flash && !G.myForm ? 1 : 0 });\n}\n\nfunction interactions(t) {\n  const prompt = $('prompt');\n  let show = null;\n  if (G.meet || G.exec || G.task) { prompt.style.display = 'none'; return; }\n  if (G.phase === 'playing' && S.alive && world && nearestBody()) show = { type: 'body' };\n  else if (G.phase === 'playing' && S.alive && world) {\n    const st = world.nearestStation(S.x, S.z, TASK_RANGE - 0.15, (q) => G.myTasks.get(q.t.id) === false);\n    if (st) show = { type: 'task', st };\n    else { const M = world.L.meeting; if (Math.hypot(S.x - M.x, S.z - M.z) <= MEETING_RANGE) show = { type: 'meet' }; }\n  }\n  if (!show && G.phase === 'playing' && S.alive && G.role === 'survivor' && world) {\n    // 퓨즈\n    for (const o of world.fuseObjs) {\n      if (o.done) continue;\n      const d = Math.hypot(S.x - o.f.x, S.z - o.f.z);\n      if (d > FUSE_RANGE - 0.35) continue;\n      show = { type: 'fuse', o };\n      if (holdE && active() && t - lastRepair >= 400) { lastRepair = t; net.send({ t: 'repair', f: o.f.id }); sound.fuseTick(); }\n      break;\n    }\n    // 출구\n    if (G.exitOpen) {\n      const e = world.L.exit, d = Math.hypot(S.x - e.x, S.z - e.z);\n      if (d < EXIT_RANGE + 0.2) { show = { type: 'exit' }; if (t - lastEsc > 500) { lastEsc = t; net.send({ t: 'esc' }); } }\n    }\n  }\n  // 아이템: 가까이 가면 자동으로 줍기\n  if (!show && G.phase === 'playing' && S.alive && G.role === 'survivor' && world) {\n    const o = world.nearestItem(S.x, S.z, ITEM_RANGE);\n    if (o) {\n      show = { type: 'item', o };\n      if (t >= (itemCool.get(o.id) || 0)) { itemCool.set(o.id, t + 700); net.send({ t: 'pick', i: o.id }); }\n    }\n  }\n  if (!show) { prompt.style.display = 'none'; return; }\n  prompt.style.display = 'block';\n  if (show.type === 'fuse') {\n    const p = show.o.progress;\n    prompt.innerHTML = (holdE ? '수리 중…' : '<kbd>E</kbd> 길게 눌러 퓨즈 수리') + `<div class=\"bar\"><i style=\"width:${(p * 100).toFixed(0)}%\"></i></div>`;\n  } else if (show.type === 'task') {\n    prompt.innerHTML = `<kbd>E</kbd> 미션: <b>${(TASKS[show.st.t.type] || { name: '미션' }).name}</b>`;\n  } else if (show.type === 'body') {\n    prompt.innerHTML = '<kbd>E</kbd> <b style=\"color:var(--red)\">시체 신고</b>';\n  } else if (show.type === 'meet') {\n    prompt.innerHTML = '<kbd>E</kbd> <b style=\"color:var(--red)\">긴급 회의 소집</b>';\n  } else if (show.type === 'item') {\n    const info = ITEM_INFO[show.o.type]; prompt.innerHTML = `<b>${info.name}</b> <small>${info.hint}</small>`;\n  } else prompt.textContent = '탈출 중…';\n}\n\nfunction updateObjective() {\n  if (!G.cfg) return;\n  const total = G.fuseDone.length, done = G.fuseDone.filter(Boolean).length;\n  let alive = 0;\n  for (const p of G.players.values()) if (p.state === 'alive') alive++;\n  alive = Math.max(0, alive - 1); // 괴물 제외\n  let escaped = 0;\n  for (const p of G.players.values()) if (p.state === 'escaped') escaped++;\n  if (G.role === 'monster') {\n    $('objective').innerHTML = `<div class=\"t\">목표 — 사냥</div>남은 생존자 <b>${alive}</b>명<br>퓨즈 ${done}/${total} 수리됨` + (G.mhp < (G.cfg.monsterHp || 8) ? `<br>내 체력 <b style=\"color:var(--red)\">${G.mhp}/${G.cfg.monsterHp}</b>` : '') + (G.exitOpen ? '<br><b style=\"color:var(--green)\">출구 열림!</b>' : '');\n  } else {\n    $('objective').innerHTML = `<div class=\"t\">목표 — 탈출</div>퓨즈 <b>${done}/${total}</b> 수리<br>출구: ${G.exitOpen ? '<b style=\"color:var(--green)\">열림!</b>' : '잠김'}<br>탈출 <b>${escaped}</b> / 필요 ${G.cfg.need}명` + (G.mhp < (G.cfg.monsterHp || 8) ? `<br>괴물 체력 <b>${G.mhp}/${G.cfg.monsterHp}</b>` : '');\n  }\n}\n\nfunction updateVitals(t) {\n  const v = $('vitals');\n  if (G.role === 'monster') {\n    let status, pct, cd = true;\n    if (t < G.staggerUntil) { status = '<b style=\"color:var(--red)\">총에 맞아 비틀거리는 중…</b>'; pct = 0; cd = true; }\n    else if (G.myForm) { const left = Math.max(0, G.tfUntil - t); status = `변신 중 ${Math.ceil(left / 1000)}초 — <kbd>Q</kbd> 해제 · 좌클릭 공격`; pct = left / (G.cfg ? G.cfg.tfDur : 25000); cd = false; }\n    else {\n      const wait = Math.max(0, G.tfReadyAt - t);\n      status = wait > 0 ? `변신 재사용까지 ${Math.ceil(wait / 1000)}초` : '<b style=\"color:var(--red)\"><kbd>Q</kbd> 변신 가능!</b>';\n      pct = wait > 0 ? 1 - wait / (G.cfg ? G.cfg.tfCd : 40000) : 1;\n    }\n    const chip = (k, key, ic, nm, tot) => { const w = Math.max(0, G.sabReady[k] - t); return `<div class=\"slot ${w > 0 ? 'off' : ''}\"><span>${ic}</span><b>${w > 0 ? Math.ceil(w / 1000) : '준비'}</b><small>${key} ${nm}</small></div>`; };\n    const aw = Math.max(0, G.atkReadyAt - t);\n    const kill = `<div class=\"slot ${aw > 0 ? 'off' : ''}\"><span>🗡</span><b>${aw > 0 ? Math.ceil(aw / 1000) : '준비'}</b><small>킬 쿨타임</small></div>`;\n    v.innerHTML = `${status}<div class=\"bar ${cd ? 'cd' : ''}\"><i style=\"width:${clamp(pct, 0, 1) * 100}%\"></i></div><div id=\"inv\">${kill}${chip('bo', 'Z', '🌑', '정전')}${chip('jam', 'X', '🔧', '퓨즈방해')}${chip('vent', 'C', '🕳', '환풍구')}</div>`;\n  } else {\n    const max = G.cfg ? G.cfg.hp : 2;\n    const hearts = '❤'.repeat(Math.max(0, S.hp)) + '<span style=\"opacity:.25\">' + '❤'.repeat(Math.max(0, max - S.hp)) + '</span>';\n    const boosting = t < G.boostUntil;\n    const I = G.inv;\n    const slot = (ic, n, key, on) => `<div class=\"slot ${on ? '' : 'off'}\"><span>${ic}</span><b>${n}</b><small>${key}</small></div>`;\n    const inv = `<div id=\"inv\">${slot('🔫', I.gun ? I.ammo : '-', '클릭', I.gun && I.ammo > 0)}${slot('🩹', I.medkit, 'H', I.medkit > 0)}${slot('🥤', I.drink, 'G', I.drink > 0)}${slot('🪤', I.trap | 0, 'R 함정', I.trap > 0)}${slot('💥', I.flash | 0, 'T 섬광', I.flash > 0)}</div>`;\n    v.innerHTML = `${G.sub && SUBS[G.sub] ? `<div class=\"rolechip\">🎖 ${SUBS[G.sub][0]}</div>` : ''}<div id=\"hearts\">${hearts}</div>${boosting ? '⚡ 에너지 부스트' : '스태미나'}<div class=\"bar ${boosting ? 'boost' : ''}\"><i style=\"width:${boosting ? 100 : S.stamina * 100}%;${S.lock ? 'filter:saturate(.3)' : ''}\"></i></div>${inv}`;\n  }\n  const rem = G.meet || G.exec ? G.frozenRem : Math.max(0, G.endAt - t), mm = Math.floor(rem / 60000), ss = Math.floor((rem % 60000) / 1000);\n  const el = $('timer'); el.textContent = `${mm}:${String(ss).padStart(2, '0')}`; el.classList.toggle('low', rem < 60000 && G.phase === 'playing');\n}\n\n// 레이더: 생존자 = 남은 퓨즈/열린 출구 방향, 괴물 = 수리 소음 위치\nconst radar = $('radar'), rg = radar.getContext('2d');\nfunction drawRadar(t) {\n  if (!world) return;\n  const R = 75, W = 150;\n  rg.clearRect(0, 0, W, W);\n  rg.save(); rg.beginPath(); rg.arc(R, R, R - 1, 0, Math.PI * 2); rg.clip();\n  rg.fillStyle = 'rgba(8,6,2,.62)'; rg.fillRect(0, 0, W, W);\n  rg.strokeStyle = 'rgba(232,211,106,.16)'; rg.lineWidth = 1;\n  for (const r of [25, 50]) { rg.beginPath(); rg.arc(R, R, r, 0, Math.PI * 2); rg.stroke(); }\n  rg.beginPath(); rg.moveTo(R, 0); rg.lineTo(R, W); rg.moveTo(0, R); rg.lineTo(W, R); rg.stroke();\n  const RANGE = 42, sc = (R - 8) / RANGE;\n  const rx = Math.cos(S.yaw), rz = -Math.sin(S.yaw), fx = -Math.sin(S.yaw), fz = -Math.cos(S.yaw);\n  const plot = (x, z, color, size, edge = true, alpha = 1) => {\n    const dx = x - S.x, dz = z - S.z;\n    let sx = (dx * rx + dz * rz) * sc, sy = -(dx * fx + dz * fz) * sc;\n    const d = Math.hypot(sx, sy), lim = R - 8;\n    if (d > lim) { if (!edge) return; sx *= lim / d; sy *= lim / d; }\n    rg.globalAlpha = alpha; rg.fillStyle = color; rg.beginPath(); rg.arc(R + sx, R + sy, size, 0, Math.PI * 2); rg.fill(); rg.globalAlpha = 1;\n  };\n  if (G.role === 'survivor') {\n    for (const o of world.fuseObjs) if (!o.done) plot(o.f.x, o.f.z, '#ff9a2a', 4);\n    if (G.exitOpen) plot(world.L.exit.x, world.L.exit.z, '#4dff82', 5 + Math.sin(t / 150) * 1.2);\n  } else {\n    for (const o of world.fuseObjs) if (!o.done) plot(o.f.x, o.f.z, '#ff9a2a', 3, true, 0.45);\n    G.pings = G.pings.filter((p) => t - p.t < 7000);\n    for (const p of G.pings) { const age = (t - p.t) / 7000; plot(p.x, p.z, '#ff3a2a', 4 + age * 6, true, 1 - age); }\n  }\n  rg.restore();\n  rg.fillStyle = '#e8d36a'; rg.beginPath(); rg.moveTo(R, R - 6); rg.lineTo(R - 4, R + 4); rg.lineTo(R + 4, R + 4); rg.closePath(); rg.fill();\n  rg.strokeStyle = 'rgba(232,211,106,.5)'; rg.lineWidth = 2; rg.beginPath(); rg.arc(R, R, R - 1, 0, Math.PI * 2); rg.stroke();\n}\n\n// 다른 사람 발소리 + 괴물 근접 공포 연출\nconst stepTimers = new Map();\nfunction ambientAudio(dt) {\n  let nearest = 99;\n  for (const p of G.players.values()) {\n    const a = p.avatar; if (!a || a.state !== 'alive') continue;\n    const d = Math.hypot(a.group.position.x - S.x, a.group.position.z - S.z);\n    if (a.form === 'monster') nearest = Math.min(nearest, d);\n    if (a.speed > 1.5 && d < 15) {\n      let tm = (stepTimers.get(p.id) || 0) - dt;\n      if (tm <= 0) { tm = a.speed > 4 ? 0.3 : 0.48; const { pan } = panTo(a.group.position.x, a.group.position.z); sound.otherStep(0.2 * (1 - d / 15), pan); }\n      stepTimers.set(p.id, tm);\n    }\n  }\n  const dread = G.role === 'survivor' && S.alive ? clamp(1 - nearest / 20, 0, 1) : 0;\n  sound.setDread(dread);\n  sound.setHeartbeat(dread > 0.04 ? 1 + dread * 2.2 : 0, dread * 0.9);\n  sound.tickHeartbeat(dt);\n  document.getElementById('vignette').style.opacity = String(0.85 + dread * 0.15);\n}\n\nlet last = now(), uiTimer = 0, errored = false;\nfunction frame() {\n  requestAnimationFrame(frame);\n  const t = now();\n  const dt = Math.min(0.05, (t - last) / 1000); last = t;\n  if (!world || (G.phase !== 'playing' && G.phase !== 'countdown' && G.phase !== 'ended')) { return; }\n  try {\n    if (G.phase === 'countdown') {\n      $('cd').textContent = String(Math.max(0, Math.ceil((G.countdownEnd - t) / 1000)));\n    }\n    updateMe(dt);\n    // 카메라\n    const bobY = S.ghost ? 0 : Math.sin(S.bob) * 0.035 * S.moving;\n    const eye = S.ghost ? S.gy : (G.myForm ? 2.15 : 1.6) + bobY;\n    camera.position.set(S.x, eye, S.z);\n    let sh = 0; if (G.shake > 0) { G.shake = Math.max(0, G.shake - dt * 1.6); sh = G.shake; }\n    camera.rotation.set(S.pitch + (Math.random() - 0.5) * 0.06 * sh, S.yaw + (Math.random() - 0.5) * 0.06 * sh, Math.sin(S.bob * 0.5) * 0.004 * S.moving, 'YXZ');\n\n    if (G.exec) { G.exec.update(dt); if (G.exec && G.exec.done) { /* 서버의 dead/mend 를 기다림 */ } }\n    // 손전등 / 야간시야 / 팔\n    const monForm = G.role === 'monster' && G.myForm;\n    flash.intensity = S.alive && S.flash && !monForm && !G.exec ? TUNE.flash * (0.96 + Math.random() * 0.04) : 0;\n    nightVis.intensity = (monForm || (G.role === 'monster' && G.dim > 0.5)) && S.alive ? 4 : 0;\n    viewArms.visible = monForm && S.alive;\n    if (G.armsT > 0) { G.armsT -= dt; const a = Math.sin((1 - Math.max(0, G.armsT) / 0.3) * Math.PI); viewArms.rotation.x = -a * 0.7; viewArms.position.z = -a * 0.35; }\n    else { viewArms.rotation.x = 0; viewArms.position.z = 0; }\n\n    // 권총 / 총구 섬광 / 탄도선\n    viewGun.visible = G.role === 'survivor' && S.alive && G.inv.gun && !G.exec && !G.meet;\n    if (G.exec || G.meet) viewArms.visible = false;\n    if (G.gunKick > 0) G.gunKick = Math.max(0, G.gunKick - dt * 7);\n    viewGun.position.set(0.24, -0.24 + G.gunKick * 0.03 + Math.sin(S.bob) * 0.006 * S.moving, -0.5 + G.gunKick * 0.09);\n    viewGun.rotation.x = G.gunKick * 0.35;\n    if (G.muzzleT > 0) { G.muzzleT -= dt; if (G.muzzleT <= 0) muzzle.intensity = 0; }\n    for (let i = tracers.length - 1; i >= 0; i--) {\n      const tr = tracers[i]; tr.t += dt;\n      tr.m.material.opacity = Math.max(0, 0.9 - tr.t * 7);\n      if (tr.t > 0.13) { scene.remove(tr.m); tr.m.geometry.dispose(); tr.m.material.dispose(); tracers.splice(i, 1); }\n    }\n    { const target = t < G.blackoutUntil ? 1 : 0; G.dim += (target - G.dim) * Math.min(1, dt * (target ? 9 : 2.2)); if (Math.abs(G.dim - target) < 0.01) G.dim = target; world.dim = G.dim; hemi.intensity = (VIS[world.L.theme] || VIS.backrooms).hemi * (1 - 0.9 * G.dim); }\n    world.update(dt, S.x, S.z);\n    for (const p of G.players.values()) if (p.avatar) { p.avatar.update(dt, camera.position); p.avatar.tickSwing(dt); }\n\n    if (G.phase === 'playing') {\n      sendPos(t); interactions(t); ambientAudio(dt);\n      uiTimer -= dt;\n      if (uiTimer <= 0) {\n        uiTimer = 0.1; updateVitals(t); drawRadar(t);\n        if (G.meet) { const tot = Math.ceil(Math.max(0, G.meet.until - t) / 1000); $('mtimer').textContent = G.meet.mode === 'discuss' || G.meet.mode === 'vote' ? `${Math.floor(tot / 60)}:${String(tot % 60).padStart(2, '0')}` : ''; }\n      }\n    }\n    // 피격 화면 효과\n    if (G.hurtT > 0) { G.hurtT = Math.max(0, G.hurtT - dt * 1.2); $('hurt').style.opacity = String(Math.min(1, G.hurtT)); }\n    else if (S.hp === 1 && S.alive && G.role === 'survivor') $('hurt').style.opacity = String(0.25 + Math.sin(t / 380) * 0.1);\n    else $('hurt').style.opacity = '0';\n    renderer.render(scene, camera);\n  } catch (err) {\n    if (!errored) { errored = true; console.error('frame error', err); toast('화면 오류: ' + err.message, 6000); }\n  }\n}\nrequestAnimationFrame(frame);\n\nwindow.__game = { G, S, get world() { return world; }, get net() { return net; }, scene, camera };\n", "/js/mapgen.js": `// 맵 생성기 v2 — 서버(Durable Object)와 브라우저가 "같은 파일"을 공유합니다.
// 같은 (seed, theme) 이면 항상 똑같은 맵이 나오므로, 서버는 맵 전체를 전송하지 않고 seed 와 theme 만 보냅니다.

export const CS = 3.6;        // 칸(셀) 한 변 길이(m)
export const WALL_H = 3.1;    // (기본) 벽/천장 높이(m) — 테마마다 layout.wallH 로 달라짐
export const WALL_T = 0.28;   // 벽 두께(m)
export const DOOR_W = 1.9;    // 문 틈 폭(m)
export const PLAYER_R = 0.36; // 플레이어 반지름(m)
export const FUSE_RANGE = 2.3;
export const EXIT_RANGE = 1.9;
export const ITEM_RANGE = 1.25; // 아이템 줍는 거리

// 테마 설정: 방 크기/문 비율/기둥/조명 확률 등. (시각 요소는 world.js 의 VIS 에 있음)
export const THEMES = {
  backrooms: { key: 'backrooms', name: '백룸', wallH: 3.1, roomDiv: 26, roomMin: 2, roomMax: 4, doorProb: 0.55, loops: 0.07, pillars: 'room3', spawnArea: 6, lightRoom: 0.75, lightHall: 0.42, flicker: 0.12, pools: 0 },
  parking:   { key: 'parking', name: '지하 주차장', wallH: 2.7, roomDiv: 15, roomMin: 3, roomMax: 6, doorProb: 0.1, loops: 0.12, pillars: 'lattice', spawnArea: 9, lightRoom: 0.8, lightHall: 0.55, flicker: 0.3, pools: 0 },
  pool:      { key: 'pool', name: '폐수영장', wallH: 4.6, roomDiv: 20, roomMin: 2, roomMax: 5, doorProb: 0.5, loops: 0.08, pillars: 'none', spawnArea: 6, lightRoom: 0.7, lightHall: 0.5, flicker: 0.18, pools: 2 },
  hospital:  { key: 'hospital', name: '폐병원', wallH: 2.9, roomDiv: 11, roomMin: 2, roomMax: 3, doorProb: 0.92, loops: 0.05, pillars: 'none', spawnArea: 4, lightRoom: 0.85, lightHall: 0.7, flicker: 0.22, pools: 0 },
};
export const THEME_KEYS = Object.keys(THEMES);
export const TASK_TYPE_LIST = ['wires', 'code', 'download', 'card', 'fuel', 'align', 'switches', 'numbers', 'scan', 'simon', 'dials', 'wipe'];
export const TASK_RANGE = 1.9;       // 미션 스테이션 사용 거리
export const MEETING_RANGE = 3.2;    // 긴급 버튼(테이블 중심)과의 거리
export const TABLE_HALF = 1.3;       // 회의 테이블 반변
export const ITEM_COUNTS = { medkit: 6, pistol: 3, ammo: 6, drink: 6 };

export function mulberry32(a) {
  let s = a >>> 0;
  return function () {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// 상태값: 0 = 뻥 뚫림, 1 = 벽, 2 = 문(가운데만 뚫림)
export function generate(seed, opts = {}) {
  const themeKey = THEMES[opts.theme] ? opts.theme : 'backrooms';
  const T = THEMES[themeKey];
  const W = opts.W || 24;
  const H = opts.H || 24;
  const nFuses = opts.fuses || 3;
  const rnd = mulberry32(seed);
  const N = W * H;
  const idx = (x, y) => y * W + x;

  const wallE = new Uint8Array(N).fill(1); // (x,y) 와 (x+1,y) 사이
  const wallS = new Uint8Array(N).fill(1); // (x,y) 와 (x,y+1) 사이
  const roomId = new Int16Array(N).fill(-1);
  const rooms = [];

  // 0) 중앙 대형 로비 (회의 테이블이 놓이는 곳, 모든 테마 공통)
  if (W >= 14 && H >= 14) {
    const lw = 5, lh = 5, lx = (W - lw) >> 1, ly = (H - lh) >> 1;
    rooms.push({ id: 0, x: lx, y: ly, w: lw, h: lh, lobby: true });
    for (let j = ly; j < ly + lh; j++)
      for (let i = lx; i < lx + lw; i++) {
        roomId[idx(i, j)] = 0;
        if (i < lx + lw - 1) wallE[idx(i, j)] = 0;
        if (j < ly + lh - 1) wallS[idx(i, j)] = 0;
      }
  }

  // 1) 방(넓은 공간) 배치
  const wantRooms = Math.round(N / T.roomDiv);
  const span = T.roomMax - T.roomMin + 1;
  for (let tries = 0; tries < 500 && rooms.length < wantRooms; tries++) {
    const w = T.roomMin + Math.floor(rnd() * span);
    const h = T.roomMin + Math.floor(rnd() * span);
    const x = Math.floor(rnd() * (W - w + 1));
    const y = Math.floor(rnd() * (H - h + 1));
    let ok = true;
    for (let j = y; j < y + h && ok; j++)
      for (let i = x; i < x + w; i++) if (roomId[idx(i, j)] !== -1) { ok = false; break; }
    if (!ok) continue;
    const id = rooms.length;
    rooms.push({ id, x, y, w, h });
    for (let j = y; j < y + h; j++)
      for (let i = x; i < x + w; i++) {
        roomId[idx(i, j)] = id;
        if (i < x + w - 1) wallE[idx(i, j)] = 0;
        if (j < y + h - 1) wallS[idx(i, j)] = 0;
      }
  }

  // 2) 모든 칸이 이어지도록 (Kruskal) + 약간의 순환로
  const parent = new Int32Array(N);
  for (let i = 0; i < N; i++) parent[i] = i;
  const find = (a) => { while (parent[a] !== a) { parent[a] = parent[parent[a]]; a = parent[a]; } return a; };
  const union = (a, b) => { a = find(a); b = find(b); if (a !== b) parent[a] = b; };
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      if (x < W - 1 && wallE[idx(x, y)] === 0) union(idx(x, y), idx(x + 1, y));
      if (y < H - 1 && wallS[idx(x, y)] === 0) union(idx(x, y), idx(x, y + 1));
    }
  const cand = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      if (x < W - 1 && wallE[idx(x, y)] === 1) cand.push([x, y, 0]);
      if (y < H - 1 && wallS[idx(x, y)] === 1) cand.push([x, y, 1]);
    }
  for (let i = cand.length - 1; i > 0; i--) {
    const j = Math.floor(rnd() * (i + 1));
    [cand[i], cand[j]] = [cand[j], cand[i]];
  }
  const openWall = (x, y, dir) => {
    const st = rnd() < T.doorProb ? 2 : 0;
    if (dir === 0) wallE[idx(x, y)] = st; else wallS[idx(x, y)] = st;
  };
  const leftover = [];
  for (const c of cand) {
    const [x, y, dir] = c;
    const a = idx(x, y);
    const b = dir === 0 ? idx(x + 1, y) : idx(x, y + 1);
    if (find(a) !== find(b)) { openWall(x, y, dir); union(a, b); }
    else leftover.push(c);
  }
  for (const [x, y, dir] of leftover) if (rnd() < T.loops) openWall(x, y, dir);

  // 로비의 네 면에 출입구(문)를 적어도 하나씩 확보
  if (rooms.length && rooms[0].lobby) {
    const r = rooms[0];
    const mid = 2;
    const door = () => (rnd() < 0.5 ? 2 : 0);
    if (wallS[idx(r.x + mid, r.y - 1)] === 1) wallS[idx(r.x + mid, r.y - 1)] = door();
    if (wallS[idx(r.x + mid, r.y + r.h - 1)] === 1) wallS[idx(r.x + mid, r.y + r.h - 1)] = door();
    if (wallE[idx(r.x - 1, r.y + mid)] === 1) wallE[idx(r.x - 1, r.y + mid)] = door();
    if (wallE[idx(r.x + r.w - 1, r.y + mid)] === 1) wallE[idx(r.x + r.w - 1, r.y + mid)] = door();
  }
  const open = (x, y, dx, dy) => {
    const nx = x + dx, ny = y + dy;
    if (nx < 0 || ny < 0 || nx >= W || ny >= H) return false;
    if (dx === 1) return wallE[idx(x, y)] !== 1;
    if (dx === -1) return wallE[idx(nx, ny)] !== 1;
    if (dy === 1) return wallS[idx(x, y)] !== 1;
    return wallS[idx(nx, ny)] !== 1;
  };
  const wallAt = (x, y, side) => {
    if (side === 'N') return y === 0 ? 1 : wallS[idx(x, y - 1)];
    if (side === 'S') return y === H - 1 ? 1 : wallS[idx(x, y)];
    if (side === 'W') return x === 0 ? 1 : wallE[idx(x - 1, y)];
    return x === W - 1 ? 1 : wallE[idx(x, y)];
  };

  // 3) 스폰 방: 맵 중앙에 가장 가까운 넓은 방
  let spawnRoom = rooms[0] && rooms[0].lobby ? rooms[0] : null, best = 1e9;
  if (!spawnRoom)
  for (const r of rooms) {
    if (r.w * r.h < T.spawnArea) continue;
    const d = Math.hypot(r.x + r.w / 2 - W / 2, r.y + r.h / 2 - H / 2);
    if (d < best) { best = d; spawnRoom = r; }
  }
  if (!spawnRoom) spawnRoom = rooms.slice().sort((a, b) => b.w * b.h - a.w * a.h)[0] || { id: -1, x: W >> 1, y: H >> 1, w: 1, h: 1 };
  const spawnCell = {
    cx: spawnRoom.x + ((spawnRoom.w - 1) >> 1),
    cy: spawnRoom.y + ((spawnRoom.h - 1) >> 1),
  };
  const sx = (spawnCell.cx + 0.5) * CS, sz = (spawnCell.cy + 0.5) * CS;
  const spawns = [];
  for (let i = 0; i < 8; i++) {
    const a = (i / 8) * Math.PI * 2;
    const rad = spawnRoom.lobby ? 3.6 : 1.1;
    spawns.push({ x: sx + Math.cos(a) * rad, z: sz + Math.sin(a) * rad });
  }

  // 4) 수영장: 3x3 이상 큰 방 안쪽에 풀(들어갈 수 없는 구역)을 만든다. 가장자리 1.6m 는 걸을 수 있는 통로.
  const pools = [];
  const poolRoom = new Set();
  if (T.pools) {
    const elig = rooms.filter((r) => r.id !== spawnRoom.id && r.w >= 3 && r.h >= 3).sort((a, b) => b.w * b.h - a.w * a.h);
    for (const r of elig.slice(0, T.pools)) {
      poolRoom.add(r.id);
      pools.push({ room: r.id, x0: r.x * CS + 1.6, z0: r.y * CS + 1.6, x1: (r.x + r.w) * CS - 1.6, z1: (r.y + r.h) * CS - 1.6 });
    }
  }
  const reservedCell = (x, y) => { const id = roomId[idx(x, y)]; return id !== -1 && poolRoom.has(id); };
  const inSpawnRoom = (x, y) => spawnRoom.id !== -1 && roomId[idx(x, y)] === spawnRoom.id;

  // 5) 기둥 (주차장은 격자형으로 촘촘히)
  const pillars = [];
  if (T.pillars !== 'none') {
    const minW = T.pillars === 'lattice' ? 2 : 3;
    const pp = T.pillars === 'lattice' ? 0.9 : 0.75;
    for (const r of rooms) {
      if (r.id === spawnRoom.id || poolRoom.has(r.id) || r.w < minW || r.h < minW) continue;
      for (let i = 1; i < r.w; i++)
        for (let j = 1; j < r.h; j++)
          if (rnd() < pp) pillars.push({ x: (r.x + i) * CS, z: (r.y + j) * CS });
    }
  }

  // 6) BFS 거리 (스폰 칸 기준)
  const dist = new Int32Array(N).fill(-1);
  const q = [idx(spawnCell.cx, spawnCell.cy)];
  dist[q[0]] = 0;
  for (let h = 0; h < q.length; h++) {
    const c = q[h], x = c % W, y = (c / W) | 0;
    for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      if (!open(x, y, dx, dy)) continue;
      const n = idx(x + dx, y + dy);
      if (dist[n] === -1) { dist[n] = dist[c] + 1; q.push(n); }
    }
  }
  let maxD = 0;
  for (let i = 0; i < N; i++) if (dist[i] > maxD) maxD = dist[i];

  // 7) 출구: 바깥 벽에 붙은 칸 중 가장 먼 곳 (수영장 구역 제외)
  let exitCell = null, exitD = -1;
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      if (!(x === 0 || y === 0 || x === W - 1 || y === H - 1)) continue;
      if (reservedCell(x, y)) continue;
      const d = dist[idx(x, y)];
      if (d > exitD || (d === exitD && rnd() < 0.5)) { exitD = d; exitCell = { cx: x, cy: y }; }
    }
  let side = 'N', dx = 0, dz = -1;
  if (exitCell.cy === 0) { side = 'N'; dx = 0; dz = -1; }
  else if (exitCell.cy === H - 1) { side = 'S'; dx = 0; dz = 1; }
  else if (exitCell.cx === 0) { side = 'W'; dx = -1; dz = 0; }
  else { side = 'E'; dx = 1; dz = 0; }
  const ecx = (exitCell.cx + 0.5) * CS, ecz = (exitCell.cy + 0.5) * CS;
  const exit = {
    cx: exitCell.cx, cy: exitCell.cy, side,
    x: ecx + dx * (CS / 2 - 1.1), z: ecz + dz * (CS / 2 - 1.1),      // 탈출 판정 중심
    doorX: ecx + dx * (CS / 2), doorZ: ecz + dz * (CS / 2),          // 문이 달리는 벽 위치
    nx: -dx, nz: -dz,                                                 // 방 안쪽을 향한 방향
  };

  // 8) 퓨즈 박스: 서로, 그리고 스폰/출구에서 멀리
  const hasFace = (x, y) => ['N', 'E', 'S', 'W'].some((s) => wallAt(x, y, s) === 1);
  const okCell = (x, y) => !inSpawnRoom(x, y) && !reservedCell(x, y) && !(x === exitCell.cx && y === exitCell.cy) && hasFace(x, y);
  let pool = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const d = dist[idx(x, y)];
      if (d < maxD * 0.3 || d > maxD * 0.95) continue;
      if (okCell(x, y)) pool.push({ cx: x, cy: y });
    }
  if (pool.length < nFuses * 3) {
    pool = [];
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (okCell(x, y)) pool.push({ cx: x, cy: y });
  }
  const chosen = [];
  const minSep = Math.max(6, Math.floor(Math.min(W, H) / 4));
  for (let k = 0; k < nFuses && pool.length; k++) {
    let bestC = null, bestS = -1;
    for (let t = 0; t < 40; t++) {
      const c = pool[Math.floor(rnd() * pool.length)];
      if (chosen.some((o) => o.cx === c.cx && o.cy === c.cy)) continue;
      let s = Math.hypot(c.cx - spawnCell.cx, c.cy - spawnCell.cy);
      s = Math.min(s, Math.hypot(c.cx - exitCell.cx, c.cy - exitCell.cy));
      for (const o of chosen) s = Math.min(s, Math.hypot(c.cx - o.cx, c.cy - o.cy));
      if (s > bestS) { bestS = s; bestC = c; }
    }
    if (bestC) chosen.push(bestC);
  }
  const fuses = chosen.map((c, i) => {
    const cx = (c.cx + 0.5) * CS, cz = (c.cy + 0.5) * CS;
    const dirs = { N: [0, -1], S: [0, 1], W: [-1, 0], E: [1, 0] };
    let face = null;
    for (const s of ['N', 'E', 'S', 'W']) if (wallAt(c.cx, c.cy, s) === 1) { face = s; break; }
    let x = cx, z = cz, nx = 0, nz = 1;
    if (face) {
      const [ddx, ddz] = dirs[face];
      x = cx + ddx * (CS / 2 - 0.5); z = cz + ddz * (CS / 2 - 0.5);
      nx = -ddx; nz = -ddz;
    }
    return { id: i, cx: c.cx, cy: c.cy, x, z, nx, nz };
  });

  // 8.5) 미션 스테이션: 벽에 붙은 단말기. 서로·퓨즈·출구·로비에서 떨어뜨림
  const taskSpots = [];
  {
    const used = chosen.map((c) => ({ cx: c.cx, cy: c.cy }));
    const cells = [];
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (okCell(x, y) && dist[idx(x, y)] >= 2) cells.push({ cx: x, cy: y });
    const want = Math.max(12, Math.round((W * H) / 36));
    for (let k = 0; k < want && cells.length; k++) {
      let bestC = null, bestS = -1;
      for (let t = 0; t < 60; t++) {
        const c = cells[Math.floor(rnd() * cells.length)];
        let sc = 99;
        for (const o of used) sc = Math.min(sc, Math.hypot(c.cx - o.cx, c.cy - o.cy));
        for (const o of taskSpots) sc = Math.min(sc, Math.hypot(c.cx - o.cx, c.cy - o.cy));
        if (sc > bestS) { bestS = sc; bestC = c; }
      }
      if (!bestC || bestS < 2.2) break;
      taskSpots.push(bestC);
    }
  }
  const tOrder = TASK_TYPE_LIST.slice();
  for (let i = tOrder.length - 1; i > 0; i--) { const j = Math.floor(rnd() * (i + 1)); [tOrder[i], tOrder[j]] = [tOrder[j], tOrder[i]]; }
  const tasks = taskSpots.map((c, i) => {
    const cx = (c.cx + 0.5) * CS, cz = (c.cy + 0.5) * CS;
    const dirs = { N: [0, -1], S: [0, 1], W: [-1, 0], E: [1, 0] };
    let face = 'N';
    for (const sd of ['N', 'E', 'S', 'W']) if (wallAt(c.cx, c.cy, sd) === 1) { face = sd; break; }
    const [ddx, ddz] = dirs[face];
    return { id: i, type: tOrder[i % tOrder.length], cx: c.cx, cy: c.cy, x: cx + ddx * (CS / 2 - 0.5), z: cz + ddz * (CS / 2 - 0.5), nx: -ddx, nz: -ddz };
  });

  // 회의 테이블/좌석 (로비 중심)
  const meeting = { x: sx, z: sz, range: MEETING_RANGE, half: TABLE_HALF, seats: [] };
  for (let i = 0; i < 8; i++) {
    const a = (i / 8) * Math.PI * 2 + Math.PI / 8;
    const x = sx + Math.cos(a) * 2.4, z = sz + Math.sin(a) * 2.4;
    meeting.seats.push({ x, z, r: Math.atan2(sx - x, sz - z) + Math.PI });   // 정면(-z)이 테이블 중심을 향하는 yaw
  }

  // 9) 천장 조명 (칸 중앙, 일부는 깜빡임)
  const lights = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const inRoom = roomId[idx(x, y)] !== -1;
      const p = inRoom ? T.lightRoom : T.lightHall;
      if (rnd() < p) lights.push({ x: (x + 0.5) * CS, z: (y + 0.5) * CS, flicker: rnd() < T.flicker, phase: rnd() * 100 });
    }

  const layout = {
    seed, theme: themeKey, themeName: T.name, wallH: T.wallH,
    W, H, CS, wallE, wallS, roomId, rooms, spawnRoom: spawnRoom.id, spawnCell, spawns,
    pillars, dist, maxD, exit, fuses, tasks, meeting, lights, pools, poolRooms: [...poolRoom],
    props: [], solids: [], items: [],
    width: W * CS, depth: H * CS,
  };
  layout.boxes = buildBoxes(layout);
  for (const p of pools) layout.solids.push({ x0: p.x0, z0: p.z0, x1: p.x1, z1: p.z1, h: 0.4, pool: true });
  if (spawnRoom.lobby) {   // 회의 테이블(충돌 있음) + 의자(장식)
    layout.solids.push({ x0: sx - TABLE_HALF, z0: sz - TABLE_HALF, x1: sx + TABLE_HALF, z1: sz + TABLE_HALF, h: 0.8, table: true });
    layout.props.push({ type: 'table', x: sx, z: sz, ry: 0, solid: true });
    meeting.seats.forEach((st) => layout.props.push({ type: 'chair', x: st.x + (sx - st.x) * 0.12, z: st.z + (sz - st.z) * 0.12, ry: st.r, solid: false }));
  }

  // 10) 소품(충돌 있는 것/없는 것) — 스폰·퓨즈·출구 주변은 비워 둔다
  const keepOut = [{ x: sx, z: sz, r: 3.0 }, { x: exit.x, z: exit.z, r: 2.4 }];
  for (const t of tasks) keepOut.push({ x: t.x + t.nx * 1.0, z: t.z + t.nz * 1.0, r: 1.9 });
  for (const f of fuses) keepOut.push({ x: f.x + f.nx * 1.0, z: f.z + f.nz * 1.0, r: 2.0 });
  const rectHits = (b, m) => {
    for (const o of layout.boxes) if (b.x0 - m < o.x1 && b.x1 + m > o.x0 && b.z0 - m < o.z1 && b.z1 + m > o.z0) return true;
    for (const o of layout.solids) if (b.x0 - m < o.x1 && b.x1 + m > o.x0 && b.z0 - m < o.z1 && b.z1 + m > o.z0) return true;
    for (const k of keepOut) {
      const nx2 = Math.max(b.x0, Math.min(k.x, b.x1)), nz2 = Math.max(b.z0, Math.min(k.z, b.z1));
      if ((k.x - nx2) ** 2 + (k.z - nz2) ** 2 < k.r * k.r) return true;
    }
    return false;
  };
  const SIDES = [
    { s: 'N', depth: (r) => r.h, lat: (r) => r.w, cell: (r, k) => [r.x + k, r.y] },
    { s: 'S', depth: (r) => r.h, lat: (r) => r.w, cell: (r, k) => [r.x + k, r.y + r.h - 1] },
    { s: 'W', depth: (r) => r.w, lat: (r) => r.h, cell: (r, k) => [r.x, r.y + k] },
    { s: 'E', depth: (r) => r.w, lat: (r) => r.h, cell: (r, k) => [r.x + r.w - 1, r.y + k] },
  ];
  // 벽에 붙여 놓는 상자형 소품: wid = 벽을 따라 잰 폭, len = 벽에서 안쪽으로 뻗는 길이
  const SYM = new Set(['car', 'bed', 'gurney', 'wheelchair']);   // 앞뒤 구분 없는 소품만 무작위로 뒤집음
  const addWallProp = (type, s, cx, cy, wid, len, h, extra = {}) => {
    const gap = WALL_T / 2 + 0.12;
    let x, z, w, d, ry;
    if (s === 'N') { x = (cx + 0.5) * CS; z = cy * CS + gap + len / 2; w = wid; d = len; ry = 0; }
    else if (s === 'S') { x = (cx + 0.5) * CS; z = (cy + 1) * CS - gap - len / 2; w = wid; d = len; ry = Math.PI; }
    else if (s === 'W') { x = cx * CS + gap + len / 2; z = (cy + 0.5) * CS; w = len; d = wid; ry = Math.PI / 2; }
    else { x = (cx + 1) * CS - gap - len / 2; z = (cy + 0.5) * CS; w = len; d = wid; ry = -Math.PI / 2; }
    const box = { x0: x - w / 2, z0: z - d / 2, x1: x + w / 2, z1: z + d / 2, h };
    if (rectHits(box, 0.3)) return false;
    layout.solids.push(box);
    layout.props.push({ type, x, z, ry: ry + (SYM.has(type) && rnd() < 0.5 ? Math.PI : 0), w, d, h, side: s, solid: true, ...extra });
    return true;
  };
  const fillRooms = (type, wid, len, h, prob, minDepth, skipCorners, extraFn) => {
    for (const r of rooms) {
      if (r.id === spawnRoom.id || poolRoom.has(r.id)) continue;
      for (const sd of SIDES) {
        if (sd.depth(r) < minDepth) continue;
        const L2 = sd.lat(r);
        for (let k = 0; k < L2; k++) {
          if (skipCorners && (k === 0 || k === L2 - 1)) continue;
          const [cx, cy] = sd.cell(r, k);
          if (wallAt(cx, cy, sd.s) !== 1) continue;
          if (rnd() < prob) addWallProp(type, sd.s, cx, cy, wid, len, h, extraFn ? extraFn() : {});
        }
      }
    }
  };
  const carColors = [0x6b1f1f, 0x1f2f55, 0x3a3a3a, 0x7b7b72, 0x244a34, 0x8a6a1f, 0xb9b9b0, 0x2a2a2a];
  if (themeKey === 'parking') {
    fillRooms('car', 1.85, 4.2, 1.5, 0.6, 3, true, () => ({ color: carColors[Math.floor(rnd() * carColors.length)], flat: rnd() < 0.15, dusty: 0.3 + rnd() * 0.5 }));
    for (const r of rooms) {                                   // 기둥 옆 콘/쓰레기통(충돌 없음)
      if (r.id === spawnRoom.id) continue;
      if (rnd() < 0.5) {
        const x = (r.x + 0.5 + rnd() * (r.w - 1)) * CS, z = (r.y + 0.5 + rnd() * (r.h - 1)) * CS;
        const box = { x0: x - 0.3, z0: z - 0.3, x1: x + 0.3, z1: z + 0.3 };
        if (!rectHits(box, 0.4)) layout.props.push({ type: rnd() < 0.6 ? 'cone' : 'trash', x, z, ry: rnd() * 6.28, solid: false });
      }
    }
  } else if (themeKey === 'hospital') {
    fillRooms('bed', 1.0, 2.1, 0.95, 0.55, 2, true, () => ({ stain: rnd() < 0.5 }));
    fillRooms('cabinet', 0.9, 0.5, 1.9, 0.18, 2, false);
    for (let y = 0; y < H; y++)                                // 복도에 버려진 이동침대/휠체어
      for (let x = 0; x < W; x++) {
        if (roomId[idx(x, y)] !== -1 || rnd() > 0.07) continue;
        for (const s of ['N', 'S', 'W', 'E']) {
          if (wallAt(x, y, s) !== 1) continue;
          const isGurney = rnd() < 0.5;
          if (s === 'N' || s === 'S') addWallProp(isGurney ? 'gurney' : 'wheelchair', s, x, y, isGurney ? 2.0 : 0.7, isGurney ? 0.8 : 0.7, isGurney ? 0.9 : 1.0);
          else addWallProp(isGurney ? 'gurney' : 'wheelchair', s, x, y, isGurney ? 2.0 : 0.7, isGurney ? 0.8 : 0.7, isGurney ? 0.9 : 1.0);
          break;
        }
      }
  } else if (themeKey === 'pool') {
    fillRooms('locker', 1.8, 0.5, 1.9, 0.5, 2, true, () => ({ color: [0x2f5f86, 0x3f7a5a, 0x7a3f3f][Math.floor(rnd() * 3)] }));
    fillRooms('bench', 1.6, 0.5, 0.5, 0.12, 2, true);
    for (let i = 0; i < 6; i++) {                              // 미끄럼 주의 표지판(충돌 없음)
      const x = (1 + rnd() * (W - 2)) * CS, z = (1 + rnd() * (H - 2)) * CS;
      const box = { x0: x - 0.3, z0: z - 0.3, x1: x + 0.3, z1: z + 0.3 };
      if (!rectHits(box, 0.4)) layout.props.push({ type: 'wetsign', x, z, ry: rnd() * 6.28, solid: false });
    }
  }
  // 얼룩(바닥 데칼) — 충돌 없음
  const decalType = { parking: 'oil', hospital: 'blood', pool: 'puddle', backrooms: 'stain' }[themeKey];
  const nDecals = themeKey === 'backrooms' ? 0 : 16;
  for (let i = 0; i < nDecals; i++) layout.props.push({ type: 'decal', kind: decalType, x: (0.5 + rnd() * (W - 1)) * CS, z: (0.5 + rnd() * (H - 1)) * CS, ry: rnd() * 6.28, size: 0.8 + rnd() * 1.6, solid: false });

  // 11) 아이템 — 별도의 난수 흐름이라 위 지형을 바꾸지 않음
  const grid = buildGrid(layout);
  const rndI = mulberry32(((seed ^ 0x9e3779b9) >>> 0) + 17);
  let nid = 0;
  const placeItem = (type) => {
    for (let t = 0; t < 200; t++) {
      const cx = Math.floor(rndI() * W), cy = Math.floor(rndI() * H);
      if (inSpawnRoom(cx, cy) || reservedCell(cx, cy)) continue;
      if (dist[idx(cx, cy)] < 2) continue;
      const x = (cx + 0.15 + rndI() * 0.7) * CS, z = (cy + 0.15 + rndI() * 0.7) * CS;
      if (isBlocked(layout, grid, x, z, 0.75)) continue;
      if (layout.items.some((o) => Math.hypot(o.x - x, o.z - z) < 2.0)) continue;
      layout.items.push({ id: nid++, type, x, z });
      return true;
    }
    return false;
  };
  const scale = (W * H) / 576;
  for (const [type, n] of Object.entries(ITEM_COUNTS)) for (let i = 0; i < Math.max(1, Math.round(n * scale)); i++) placeItem(type);
  return layout;
}

// 충돌용 상자 목록 {x0,z0,x1,z1} — 벽 + 기둥 (화면에도 벽으로 그려짐)
export function buildBoxes(L) {
  const { W, H, wallE, wallS, pillars } = L;
  const t = WALL_T / 2;
  const boxes = [];
  const width = W * CS, depth = H * CS;
  boxes.push({ x0: -t, z0: -t, x1: width + t, z1: t });
  boxes.push({ x0: -t, z0: depth - t, x1: width + t, z1: depth + t });
  boxes.push({ x0: -t, z0: -t, x1: t, z1: depth + t });
  boxes.push({ x0: width - t, z0: -t, x1: width + t, z1: depth + t });
  const g = DOOR_W / 2;
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const i = y * W + x;
      if (x < W - 1) {
        const s = wallE[i], X = (x + 1) * CS, z0 = y * CS, z1 = z0 + CS, m = (z0 + z1) / 2;
        if (s === 1) boxes.push({ x0: X - t, z0: z0 - t, x1: X + t, z1: z1 + t });
        else if (s === 2) {
          boxes.push({ x0: X - t, z0: z0 - t, x1: X + t, z1: m - g });
          boxes.push({ x0: X - t, z0: m + g, x1: X + t, z1: z1 + t });
        }
      }
      if (y < H - 1) {
        const s = wallS[i], Z = (y + 1) * CS, x0 = x * CS, x1 = x0 + CS, m = (x0 + x1) / 2;
        if (s === 1) boxes.push({ x0: x0 - t, z0: Z - t, x1: x1 + t, z1: Z + t });
        else if (s === 2) {
          boxes.push({ x0: x0 - t, z0: Z - t, x1: m - g, z1: Z + t });
          boxes.push({ x0: m + g, z0: Z - t, x1: x1 + t, z1: Z + t });
        }
      }
    }
  for (const p of pillars) boxes.push({ x0: p.x - 0.35, z0: p.z - 0.35, x1: p.x + 0.35, z1: p.z + 0.35, pillar: true });
  return boxes;
}

// 충돌 격자: 상자(벽·기둥 + 소품·수영장)를 칸 단위로 색인
export function buildGrid(L) {
  const cells = new Array(L.W * L.H);
  for (let i = 0; i < cells.length; i++) cells[i] = [];
  const all = L.solids && L.solids.length ? L.boxes.concat(L.solids) : L.boxes;
  for (const b of all) {
    const x0 = Math.max(0, Math.floor((b.x0 - 0.6) / CS)), x1 = Math.min(L.W - 1, Math.floor((b.x1 + 0.6) / CS));
    const z0 = Math.max(0, Math.floor((b.z0 - 0.6) / CS)), z1 = Math.min(L.H - 1, Math.floor((b.z1 + 0.6) / CS));
    for (let z = z0; z <= z1; z++) for (let x = x0; x <= x1; x++) cells[z * L.W + x].push(b);
  }
  return cells;
}

// 원(플레이어)과 상자들의 충돌을 풀어서 보정된 좌표를 반환
export function resolveCollision(L, grid, x, z, r = PLAYER_R) {
  const cx = Math.min(L.W - 1, Math.max(0, Math.floor(x / CS)));
  const cz = Math.min(L.H - 1, Math.max(0, Math.floor(z / CS)));
  for (let pass = 0; pass < 3; pass++) {
    const list = grid[cz * L.W + cx];
    let moved = false;
    for (const b of list) {
      const nx = Math.max(b.x0, Math.min(x, b.x1));
      const nz = Math.max(b.z0, Math.min(z, b.z1));
      let dx = x - nx, dz = z - nz;
      const d2 = dx * dx + dz * dz;
      if (d2 >= r * r) continue;
      if (d2 > 1e-8) {
        const d = Math.sqrt(d2), push = r - d;
        x += (dx / d) * push; z += (dz / d) * push;
      } else {
        // 상자 안쪽으로 파고든 경우 → 가장 가까운 면으로 밀어냄
        const l = x - b.x0, rr = b.x1 - x, u = z - b.z0, dn = b.z1 - z;
        const m = Math.min(l, rr, u, dn);
        if (m === l) x = b.x0 - r; else if (m === rr) x = b.x1 + r;
        else if (m === u) z = b.z0 - r; else z = b.z1 + r;
      }
      moved = true;
    }
    if (!moved) break;
  }
  return { x, z };
}

// 이 자리에 반지름 r 짜리 원이 들어가면 어딘가에 닿는가?
export function isBlocked(L, grid, x, z, r = PLAYER_R) {
  if (x < r || z < r || x > L.width - r || z > L.depth - r) return true;
  const cx = Math.min(L.W - 1, Math.max(0, Math.floor(x / CS)));
  const cz = Math.min(L.H - 1, Math.max(0, Math.floor(z / CS)));
  for (const b of grid[cz * L.W + cx]) {
    const nx = Math.max(b.x0, Math.min(x, b.x1)), nz = Math.max(b.z0, Math.min(z, b.z1));
    if ((x - nx) ** 2 + (z - nz) ** 2 < r * r) return true;
  }
  return false;
}

// 총알 차폐: 선분 (x0,z0)→(x1,z1) 이 처음 막히는 비율 t(0~1). 막히지 않으면 1.
// 벽·기둥, 그리고 높이 1.6m 이상인 소품(사물함·캐비닛)만 막음. 자동차/침대/수영장 위로는 날아감.
export function segmentBlock(L, x0, z0, x1, z1) {
  const dx = x1 - x0, dz = z1 - z0;
  let tmin = 1;
  const test = (b) => {
    let t0 = 0, t1 = 1;
    if (Math.abs(dx) < 1e-9) { if (x0 < b.x0 || x0 > b.x1) return; }
    else { let a = (b.x0 - x0) / dx, c = (b.x1 - x0) / dx; if (a > c) { const t = a; a = c; c = t; } t0 = Math.max(t0, a); t1 = Math.min(t1, c); }
    if (Math.abs(dz) < 1e-9) { if (z0 < b.z0 || z0 > b.z1) return; }
    else { let a = (b.z0 - z0) / dz, c = (b.z1 - z0) / dz; if (a > c) { const t = a; a = c; c = t; } t0 = Math.max(t0, a); t1 = Math.min(t1, c); }
    if (t0 <= t1 && t0 < tmin) tmin = t0;
  };
  for (const b of L.boxes) test(b);
  for (const b of L.solids) if (b.h >= 1.6) test(b);
  return tmin;
}

export function cellOf(L, x, z) {
  return { cx: Math.min(L.W - 1, Math.max(0, Math.floor(x / L.CS))), cy: Math.min(L.H - 1, Math.max(0, Math.floor(z / L.CS))) };
}
`, "/js/mesh.js": "// 직접 만든 메시 도구: 입체도형(회전체·구·압출·튜브)을 만들고, 필요한 부분을 잘라내고(삼각형 삭제),\n// 정점을 눌러/주름 잡아(변형) 한 덩어리 조각처럼 다듬은 뒤 합쳐서 three.js 지오메트리로 바꿔요.\n// three.js 없이도 동작(테스트 가능). 마지막 toGeometry 에서만 THREE 를 씀.\n\nexport const mesh = () => ({ p: [], i: [] });\nconst vc = (m) => m.p.length / 3;\n\n// u(둘레) × v(길이) 격자 곡면\nexport function grid(nu, nv, fn) {\n  const m = mesh();\n  for (let j = 0; j <= nv; j++) for (let i = 0; i <= nu; i++) { const q = fn(i / nu, j / nv); m.p.push(q[0], q[1], q[2]); }\n  const w = nu + 1;\n  for (let j = 0; j < nv; j++) for (let i = 0; i < nu; i++) { const a = j * w + i, b = a + 1, c = a + w, d = c + 1; m.i.push(a, c, b, b, c, d); }\n  return fixWinding(m);\n}\n// 회전체: profile = [[반지름, y], ...]\nexport function lathe(profile, seg = 20, sx = 1, sz = 1) {\n  const n = profile.length - 1;\n  const at = (t) => { const f = t * n, k = Math.min(n - 1, Math.floor(f)), u = f - k; const a = profile[k], b = profile[k + 1]; return [a[0] + (b[0] - a[0]) * u, a[1] + (b[1] - a[1]) * u]; };\n  return grid(seg, n, (u, v) => { const [r, y] = n === 0 ? profile[0] : at(v); const a = u * Math.PI * 2; return [Math.cos(a) * r * sx, y, Math.sin(a) * r * sz]; });\n}\nexport function sphere(rx, ry, rz, ws = 24, hs = 16) {\n  const prof = []; for (let j = 0; j <= hs; j++) { const t = (j / hs) * Math.PI; prof.push([Math.sin(t), Math.cos(t)]); }\n  const m = lathe(prof, ws); scaleM(m, rx, ry, rz); return m;\n}\nexport function capsule(r, len, seg = 10) { // y 축, 아래쪽 끝이 0, 위로 len\n  const prof = [];\n  for (let j = 0; j <= 5; j++) { const t = (j / 5) * Math.PI / 2; prof.push([Math.sin(t) * r, -Math.cos(t) * r]); }\n  for (let j = 0; j <= 5; j++) { const t = (j / 5) * Math.PI / 2; prof.push([Math.cos(t) * r, len + Math.sin(t) * r]); }\n  const m = lathe(prof, seg); translateM(m, 0, 0, 0); return m;\n}\nexport function disc(r, h, seg = 14) { return lathe([[0, 0], [r, 0], [r, h], [0, h]], seg); }\n\n// ── 2D 다각형 삼각분할 (ear clipping) ──\nfunction area(poly) { let s = 0; for (let i = 0; i < poly.length; i++) { const a = poly[i], b = poly[(i + 1) % poly.length]; s += a[0] * b[1] - b[0] * a[1]; } return s / 2; }\nexport function triangulate(poly) {\n  const n = poly.length, idx = [...Array(n).keys()]; if (area(poly) < 0) idx.reverse();\n  const out = []; let guard = 0;\n  const inTri = (p, a, b, c) => { const s = (u, v, w) => (u[0] - w[0]) * (v[1] - w[1]) - (v[0] - w[0]) * (u[1] - w[1]); const d1 = s(p, a, b), d2 = s(p, b, c), d3 = s(p, c, a); return !((d1 < 0 || d2 < 0 || d3 < 0) && (d1 > 0 || d2 > 0 || d3 > 0)); };\n  while (idx.length > 3 && guard++ < 5000) {\n    let cut = false;\n    for (let k = 0; k < idx.length; k++) {\n      const ia = idx[(k + idx.length - 1) % idx.length], ib = idx[k], ic = idx[(k + 1) % idx.length];\n      const a = poly[ia], b = poly[ib], c = poly[ic];\n      if ((b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]) <= 1e-12) continue;\n      let ok = true; for (const j of idx) { if (j === ia || j === ib || j === ic) continue; if (inTri(poly[j], a, b, c)) { ok = false; break; } }\n      if (ok) { out.push(ia, ib, ic); idx.splice(k, 1); cut = true; break; }\n    }\n    if (!cut) break;\n  }\n  if (idx.length === 3) out.push(idx[0], idx[1], idx[2]);\n  return out;\n}\n// 다각형을 z 방향으로 불룩하게(pillow) 압출: layers=[{z, s}] (s = 중심 기준 크기)\nexport function loft(poly, layers) {\n  const m = mesh(); const n = poly.length;\n  let cx = 0, cy = 0; for (const q of poly) { cx += q[0]; cy += q[1]; } cx /= n; cy /= n;\n  for (const L of layers) for (const q of poly) m.p.push(cx + (q[0] - cx) * L.s, cy + (q[1] - cy) * L.s, L.z);\n  for (let l = 0; l < layers.length - 1; l++) for (let k = 0; k < n; k++) { const a = l * n + k, b = l * n + (k + 1) % n, c = a + n, d = b + n; m.i.push(a, b, c, b, d, c); }\n  const tri = triangulate(poly.map((q) => [q[0], q[1]]));\n  const last = (layers.length - 1) * n;\n  for (let t = 0; t < tri.length; t += 3) { m.i.push(tri[t], tri[t + 1], tri[t + 2]); m.i.push(last + tri[t], last + tri[t + 2], last + tri[t + 1]); }\n  return fixWinding(m);\n}\nexport function roundRect(w, h, r, seg = 4) {\n  const pts = [], cs = [[w / 2 - r, h / 2 - r, 0], [-w / 2 + r, h / 2 - r, 1], [-w / 2 + r, -h / 2 + r, 2], [w / 2 - r, -h / 2 + r, 3]];\n  for (const [cx, cy, q] of cs) for (let k = 0; k <= seg; k++) { const a = (q + k / seg) * Math.PI / 2; pts.push([cx + Math.cos(a) * r, cy + Math.sin(a) * r]); }\n  return pts;\n}\n// 모서리가 둥근 상자(압출 + 둥근 단면)\nexport function pill(w, h, d, r = 0.01) {\n  const e = Math.min(r, d / 2 - 0.0005), poly = roundRect(w, h, Math.min(r * 1.6, w / 2 - 0.001, h / 2 - 0.001), 3);\n  const zs = [-d / 2, -d / 2 + e * 0.35, -d / 2 + e, d / 2 - e, d / 2 - e * 0.35, d / 2], ss = [1 - 2 * e / Math.min(w, h), 1 - 1.2 * e / Math.min(w, h), 1, 1, 1 - 1.2 * e / Math.min(w, h), 1 - 2 * e / Math.min(w, h)];\n  return loft(poly, zs.map((z, k) => ({ z, s: Math.max(0.2, ss[k]) })));\n}\n// 경로를 따라가는 관(튜브)\nexport function tube(path, rad = 0.01, seg = 8, closed = false) {\n  const m = mesh(), N = path.length;\n  const rf = typeof rad === 'function' ? rad : () => rad;\n  const tang = (k) => { const a = path[Math.max(0, k - 1)], b = path[Math.min(N - 1, k + 1)]; if (closed) { const p = path[(k + N - 1) % N], q = path[(k + 1) % N]; return norm([q[0] - p[0], q[1] - p[1], q[2] - p[2]]); } return norm([b[0] - a[0], b[1] - a[1], b[2] - a[2]]); };\n  let nrm = null;\n  for (let k = 0; k < N; k++) {\n    const t = tang(k);\n    if (!nrm) { nrm = Math.abs(t[1]) < 0.9 ? cross(t, [0, 1, 0]) : cross(t, [1, 0, 0]); nrm = norm(nrm); }\n    else { nrm = norm(sub(nrm, mul(t, dot(nrm, t)))); }\n    const bn = cross(t, nrm), r = rf(k / Math.max(1, N - 1));\n    for (let s = 0; s <= seg; s++) { const a = (s / seg) * Math.PI * 2, c = Math.cos(a) * r, d = Math.sin(a) * r; m.p.push(path[k][0] + nrm[0] * c + bn[0] * d, path[k][1] + nrm[1] * c + bn[1] * d, path[k][2] + nrm[2] * c + bn[2] * d); }\n  }\n  const w = seg + 1, rings = closed ? N : N - 1;\n  for (let k = 0; k < rings; k++) { const k2 = (k + 1) % N; for (let s = 0; s < seg; s++) { const a = k * w + s, b = a + 1, c = k2 * w + s, d = c + 1; m.i.push(a, c, b, b, c, d); } }\n  if (!closed) for (const [ring, flip] of [[0, true], [N - 1, false]]) { const ci = vc(m); const c = path[ring]; m.p.push(c[0], c[1], c[2]); for (let s = 0; s < seg; s++) { const a = ring * w + s, b = a + 1; flip ? m.i.push(ci, b, a) : m.i.push(ci, a, b); } }\n  // 바깥쪽이 앞면이 되도록 (경로 중심 기준)\n  let vote = 0; const cen = (vi) => { const ring = Math.min(N - 1, Math.floor(vi / w)); return path[ring % N]; };\n  for (let t = 0; t < m.i.length; t += 3) { const a = m.i[t], b = m.i[t + 1], c = m.i[t + 2]; if (a >= w * N || b >= w * N || c >= w * N) continue; const n = triN(m, a, b, c), mid = triC(m, a, b, c), cc = cen(a); vote += dot(n, sub(mid, cc)); }\n  if (vote < 0) flip(m);\n  return m;\n}\n// 두 점 사이 곡선(부드럽게) — Catmull-Rom 점 샘플\nexport function curve(pts, per = 6) {\n  const out = [], n = pts.length;\n  for (let k = 0; k < n - 1; k++) {\n    const p0 = pts[Math.max(0, k - 1)], p1 = pts[k], p2 = pts[k + 1], p3 = pts[Math.min(n - 1, k + 2)];\n    for (let s = 0; s < per; s++) { const t = s / per, t2 = t * t, t3 = t2 * t; out.push([0, 1, 2].map((a) => 0.5 * ((2 * p1[a]) + (-p0[a] + p2[a]) * t + (2 * p0[a] - 5 * p1[a] + 4 * p2[a] - p3[a]) * t2 + (-p0[a] + 3 * p1[a] - 3 * p2[a] + p3[a]) * t3))); }\n  }\n  out.push(pts[n - 1]); return out;\n}\n\n// ── 벡터 ──\nconst sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]], mul = (a, s) => [a[0] * s, a[1] * s, a[2] * s], dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];\nconst cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];\nconst norm = (a) => { const l = Math.hypot(a[0], a[1], a[2]) || 1; return [a[0] / l, a[1] / l, a[2] / l]; };\nconst P = (m, i) => [m.p[i * 3], m.p[i * 3 + 1], m.p[i * 3 + 2]];\nconst triN = (m, a, b, c) => cross(sub(P(m, b), P(m, a)), sub(P(m, c), P(m, a)));\nconst triC = (m, a, b, c) => { const A = P(m, a), B = P(m, b), C = P(m, c); return [(A[0] + B[0] + C[0]) / 3, (A[1] + B[1] + C[1]) / 3, (A[2] + B[2] + C[2]) / 3]; };\n\nexport function flip(m) { for (let t = 0; t < m.i.length; t += 3) { const x = m.i[t + 1]; m.i[t + 1] = m.i[t + 2]; m.i[t + 2] = x; } return m; }\n// 면의 앞쪽이 바깥을 향하도록 정렬 (중심 기준 다수결)\nexport function fixWinding(m) {\n  const n = vc(m); let cx = 0, cy = 0, cz = 0; for (let k = 0; k < n; k++) { cx += m.p[k * 3]; cy += m.p[k * 3 + 1]; cz += m.p[k * 3 + 2]; } cx /= n; cy /= n; cz /= n;\n  let vote = 0; for (let t = 0; t < m.i.length; t += 3) { const nn = triN(m, m.i[t], m.i[t + 1], m.i[t + 2]), md = triC(m, m.i[t], m.i[t + 1], m.i[t + 2]); vote += dot(nn, sub(md, [cx, cy, cz])); }\n  if (vote < 0) flip(m); return m;\n}\n\n// ── 변형 ──\nexport function translateM(m, x, y, z) { for (let k = 0; k < m.p.length; k += 3) { m.p[k] += x; m.p[k + 1] += y; m.p[k + 2] += z; } return m; }\nexport function scaleM(m, x, y = x, z = x) { for (let k = 0; k < m.p.length; k += 3) { m.p[k] *= x; m.p[k + 1] *= y; m.p[k + 2] *= z; } if (x * y * z < 0) flip(m); return m; }\nexport function rotX(m, a) { const c = Math.cos(a), s = Math.sin(a); for (let k = 0; k < m.p.length; k += 3) { const y = m.p[k + 1], z = m.p[k + 2]; m.p[k + 1] = y * c - z * s; m.p[k + 2] = y * s + z * c; } return m; }\nexport function rotY(m, a) { const c = Math.cos(a), s = Math.sin(a); for (let k = 0; k < m.p.length; k += 3) { const x = m.p[k], z = m.p[k + 2]; m.p[k] = x * c + z * s; m.p[k + 2] = -x * s + z * c; } return m; }\nexport function rotZ(m, a) { const c = Math.cos(a), s = Math.sin(a); for (let k = 0; k < m.p.length; k += 3) { const x = m.p[k], y = m.p[k + 1]; m.p[k] = x * c - y * s; m.p[k + 1] = x * s + y * c; } return m; }\nexport function deform(m, fn) { for (let k = 0; k < m.p.length; k += 3) { const q = fn(m.p[k], m.p[k + 1], m.p[k + 2]); m.p[k] = q[0]; m.p[k + 1] = q[1]; m.p[k + 2] = q[2]; } return m; }\n// 삼각형 단위로 잘라내기: keep(cx,cy,cz) 가 false 인 삼각형을 삭제\nexport function cut(m, keep) {\n  const o = mesh(); o.p = m.p.slice(); for (let t = 0; t < m.i.length; t += 3) { const c = triC(m, m.i[t], m.i[t + 1], m.i[t + 2]); if (keep(c[0], c[1], c[2])) o.i.push(m.i[t], m.i[t + 1], m.i[t + 2]); }\n  return compact(o);\n}\nexport function compact(m) { // 안 쓰는 정점 제거\n  const map = new Map(), o = mesh();\n  for (const idx of m.i) { if (!map.has(idx)) { map.set(idx, vc(o)); o.p.push(m.p[idx * 3], m.p[idx * 3 + 1], m.p[idx * 3 + 2]); } o.i.push(map.get(idx)); }\n  return o;\n}\nexport function merge(list) {\n  const o = mesh(); for (const m of list) { if (!m) continue; const base = vc(o); for (const v of m.p) o.p.push(v); for (const k of m.i) o.i.push(base + k); }\n  return o;\n}\nexport const clone = (m) => ({ p: m.p.slice(), i: m.i.slice() });\nexport function at(m, x, y, z) { return translateM(m, x, y, z); }\n\n// 정점 노말: 같은 위치의 정점은 합쳐서 계산(이음매가 매끈하게)\nexport function normals(m) {\n  const n = vc(m), key = new Map(), rep = new Int32Array(n);\n  for (let k = 0; k < n; k++) { const kk = Math.round(m.p[k * 3] * 2e4) + ',' + Math.round(m.p[k * 3 + 1] * 2e4) + ',' + Math.round(m.p[k * 3 + 2] * 2e4); if (!key.has(kk)) key.set(kk, k); rep[k] = key.get(kk); }\n  const acc = new Float64Array(n * 3);\n  for (let t = 0; t < m.i.length; t += 3) { const a = m.i[t], b = m.i[t + 1], c = m.i[t + 2]; const f = triN(m, a, b, c); for (const v of [a, b, c]) { const r = rep[v]; acc[r * 3] += f[0]; acc[r * 3 + 1] += f[1]; acc[r * 3 + 2] += f[2]; } }\n  const out = new Float32Array(n * 3);\n  for (let k = 0; k < n; k++) { const r = rep[k], l = Math.hypot(acc[r * 3], acc[r * 3 + 1], acc[r * 3 + 2]) || 1; out[k * 3] = acc[r * 3] / l; out[k * 3 + 1] = acc[r * 3 + 1] / l; out[k * 3 + 2] = acc[r * 3 + 2] / l; }\n  return out;\n}\nexport function toGeometry(THREE, m) {\n  const g = new THREE.BufferGeometry();\n  g.setAttribute('position', new THREE.Float32BufferAttribute(new Float32Array(m.p), 3));\n  g.setAttribute('normal', new THREE.Float32BufferAttribute(normals(m), 3));\n  g.setIndex(m.i);\n  return g;\n}\nexport function stats(m) {\n  let bad = 0; for (const v of m.p) if (!Number.isFinite(v)) bad++;\n  const mn = [1e9, 1e9, 1e9], mx = [-1e9, -1e9, -1e9]; for (let k = 0; k < m.p.length; k += 3) for (let a = 0; a < 3; a++) { mn[a] = Math.min(mn[a], m.p[k + a]); mx[a] = Math.max(mx[a], m.p[k + a]); }\n  return { verts: vc(m), tris: m.i.length / 3, bad, min: mn, max: mx };\n}\n", "/js/minigames.js": "// minigames.js - Among-Us-style task mini-games shown in a modal overlay.\n// ES module, no imports, no external assets, no network.\n\nexport const TASKS = {\n  wires:    { name: '전선 연결',   hint: '같은 색 전선끼리 연결하세요',                         minMs: 3000 },\n  code:     { name: '코드 입력',   hint: '메모에 적힌 5자리 코드를 입력하세요',                 minMs: 3500 },\n  download: { name: '데이터 다운로드', hint: '다운로드를 시작하고 완료될 때까지 기다리세요',   minMs: 7000 },\n  card:     { name: '카드 긁기',   hint: '카드를 누른 채 적당한 속도로 오른쪽 끝까지 2번 긋기', minMs: 2000 },\n  fuel:     { name: '연료 주입',   hint: '버튼을 누르고 있다가 초록 구간에서 떼세요 (2회)',     minMs: 3000 },\n  align:    { name: '엔진 정렬',   hint: '세 슬라이더를 목표선에 맞추고 1초간 유지하세요',      minMs: 3000 },\n  switches: { name: '전원 스위치', hint: '모두 켜세요 (누르면 오른쪽 스위치도 함께 바뀜)',      minMs: 2500 },\n  numbers:  { name: '숫자 순서',   hint: '1부터 9까지 순서대로 누르세요',                       minMs: 3500 },\n  scan:     { name: '지문 인식',   hint: '스캐너를 4초 동안 누르고 있으세요',                   minMs: 4000 },\n  simon:    { name: '신호 패턴',   hint: '깜빡이는 순서를 기억해 똑같이 누르세요',              minMs: 5000 },\n  dials:    { name: '다이얼 조정', hint: '각 다이얼의 바늘을 표시 위치에 맞추세요',             minMs: 3500 },\n  wipe:     { name: '유리 닦기',   hint: '마우스를 누른 채 문질러 먼지를 닦아내세요',           minMs: 3500 },\n};\nexport const TASK_TYPES = Object.keys(TASKS);\n\n/* ------------------------------------------------------------------ */\n/* helpers                                                             */\n/* ------------------------------------------------------------------ */\nconst SVGNS = 'http://www.w3.org/2000/svg';\nconst rnd = (a, b) => a + Math.random() * (b - a);\nconst ri = (a, b) => Math.floor(rnd(a, b + 1));\nfunction shuffle(arr) {\n  const a = arr.slice();\n  for (let i = a.length - 1; i > 0; i--) { const j = ri(0, i); [a[i], a[j]] = [a[j], a[i]]; }\n  return a;\n}\nfunction el(tag, cls, props) {\n  const e = document.createElement(tag);\n  if (cls) e.className = cls;\n  if (props) for (const k in props) {\n    if (k === 'text') e.textContent = props[k];\n    else e.setAttribute(k, props[k]);\n  }\n  return e;\n}\nfunction svgEl(tag, attrs) {\n  const e = document.createElementNS(SVGNS, tag);\n  if (attrs) for (const k in attrs) e.setAttribute(k, attrs[k]);\n  return e;\n}\nconst angDiff = (a, b) => Math.abs(((a - b + 540) % 360 + 360) % 360 - 180);\n\nconst CSS = `\n#taskOverlay{position:fixed;left:0;top:0;right:0;bottom:0;z-index:9000;display:flex;align-items:center;justify-content:center;\n  background:radial-gradient(ellipse at center,rgba(30,24,6,.78),rgba(3,2,0,.9));font-family:\"Malgun Gothic\",Arial,sans-serif;\n  user-select:none;-webkit-user-select:none;touch-action:none;animation:tk-fade .18s ease-out}\n@keyframes tk-fade{from{opacity:0}to{opacity:1}}\n.tk-panel{position:relative;width:520px;min-height:420px;box-sizing:border-box;padding:16px 20px;border-radius:16px;\n  background:linear-gradient(160deg,#211a08,#0d0a02 70%);border:1px solid rgba(240,220,120,.4);\n  box-shadow:0 0 40px rgba(240,220,120,.12),0 20px 60px rgba(0,0,0,.75),inset 0 0 30px rgba(240,220,120,.05);\n  color:#efe6b0;display:flex;flex-direction:column;align-items:center;overflow:hidden}\n.tk-title{font-size:25px;font-weight:bold;color:#f0dc78;letter-spacing:1px;text-shadow:0 0 12px rgba(240,220,120,.45)}\n.tk-hint{font-size:15px;color:#c2b57c;margin:4px 0 10px;text-align:center;min-height:20px}\n.tk-area{position:relative;width:480px;height:270px;border-radius:10px;background:rgba(0,0,0,.28);\n  border:1px solid rgba(240,220,120,.12);transition:box-shadow .15s,background .15s;overflow:hidden}\n.tk-area.tk-bad{box-shadow:inset 0 0 40px rgba(224,72,58,.55);background:rgba(90,10,6,.35);animation:tk-shake .3s}\n@keyframes tk-shake{0%,100%{transform:translateX(0)}25%{transform:translateX(-5px)}75%{transform:translateX(5px)}}\n.tk-status{height:26px;margin-top:8px;font-size:17px;color:#c2b57c;text-align:center;line-height:26px}\n.tk-status.tk-bad{color:#e0483a}.tk-status.tk-ok{color:#6fdc84}\n.tk-close{margin-top:6px;padding:9px 26px;font-size:16px;font-family:inherit;color:#f0dc78;cursor:pointer;border-radius:9px;\n  background:linear-gradient(#2c2309,#171204);border:1px solid rgba(240,220,120,.4);transition:all .12s}\n.tk-close:hover{background:linear-gradient(#40330e,#221a06);box-shadow:0 0 12px rgba(240,220,120,.3)}\n.tk-close.tk-exit{background:linear-gradient(#5a7a24,#2f4510);color:#e9ffb8;border-color:#9fd04a;animation:tkExit 1s ease-in-out infinite}@keyframes tkExit{50%{box-shadow:0 0 22px rgba(160,220,80,.7)}}\n.tk-ver{margin-top:6px;font-size:11px;color:rgba(240,220,120,.4);text-align:center}\n.tk-close:active{transform:translateY(1px)}\n.tk-winfx{position:absolute;left:0;top:0;right:0;bottom:0;display:flex;align-items:center;justify-content:center;\n  font-size:56px;font-weight:bold;color:#7cf08f;background:rgba(10,40,16,.72);text-shadow:0 0 24px #3cd35a;\n  opacity:0;pointer-events:none;transition:opacity .2s;z-index:50}\n.tk-winfx.tk-show{opacity:1}\n.tk-solved .tk-area{pointer-events:none}\n.tk-btn{font-family:inherit;font-size:20px;font-weight:bold;color:#f0dc78;cursor:pointer;border-radius:10px;\n  background:linear-gradient(#352a0b,#1a1405);border:1px solid rgba(240,220,120,.45);transition:all .1s;box-sizing:border-box}\n.tk-btn:hover{background:linear-gradient(#4a3b10,#231b07);box-shadow:0 0 12px rgba(240,220,120,.3)}\n.tk-btn:active,.tk-btn.tk-down{transform:translateY(1px);background:linear-gradient(#5a4814,#2b2209)}\n.tk-btn[disabled]{opacity:.5;cursor:default}\n.tk-center{position:absolute;left:0;top:0;right:0;bottom:0;display:flex;flex-direction:column;align-items:center;justify-content:center}\n.tk-bar{position:relative;height:22px;border-radius:11px;background:#0a0801;border:1px solid rgba(240,220,120,.3);overflow:hidden}\n.tk-bar>i{position:absolute;left:0;top:0;bottom:0;width:0;background:linear-gradient(90deg,#9c8a28,#f0dc78);box-shadow:0 0 12px rgba(240,220,120,.6)}\n/* wires */\n.tk-wsock{cursor:pointer;transition:filter .1s}.tk-wsock:hover{filter:brightness(1.35) drop-shadow(0 0 5px #fff)}\n.tk-wsock.tk-sel{filter:brightness(1.6) drop-shadow(0 0 7px #fff)}\n/* code */\n.tk-row{display:flex;gap:14px;align-items:center;justify-content:center}\n.tk-memo{width:200px;height:50px;line-height:50px;text-align:center;font-size:32px;font-weight:bold;letter-spacing:6px;\n  background:linear-gradient(#f4e48a,#d9c256);color:#2a2205;border-radius:4px;transform:rotate(-1.5deg);box-shadow:0 3px 10px rgba(0,0,0,.6);font-family:\"Courier New\",monospace}\n.tk-entry{width:200px;height:50px;line-height:50px;text-align:center;font-size:32px;letter-spacing:6px;background:#050400;\n  border:1px solid rgba(240,220,120,.5);border-radius:6px;color:#7cf08f;font-family:\"Courier New\",monospace;box-shadow:inset 0 0 12px rgba(0,0,0,.9)}\n.tk-pad{display:grid;grid-template-columns:repeat(3,80px);gap:6px;margin-top:12px}\n.tk-pad .tk-btn{height:36px;font-size:20px;padding:0}\n.tk-pad .tk-ok{color:#7cf08f}.tk-pad .tk-clr{color:#e0483a}\n/* download */\n.tk-file{font-family:\"Courier New\",monospace;font-size:18px;color:#f0dc78;margin-bottom:6px}\n.tk-sub{font-size:15px;color:#a89c66;margin-bottom:16px}\n.tk-dots::after{content:'';animation:tk-dots 1.2s steps(4,end) infinite}\n@keyframes tk-dots{0%{content:''}25%{content:'.'}50%{content:'..'}75%{content:'...'}}\n/* card */\n.tk-ctrack{position:relative;width:460px;height:130px;margin:0 auto;border-radius:12px;background:linear-gradient(#0c0a03,#1a1405);\n  border:1px solid rgba(240,220,120,.2);overflow:hidden;box-shadow:inset 0 0 20px #000}\n.tk-reader{position:absolute;left:150px;top:0;width:160px;height:130px;background:linear-gradient(90deg,#17130a,#2a2310,#17130a);\n  border-left:2px solid #4a3d14;border-right:2px solid #4a3d14;z-index:1;pointer-events:none}\n.tk-reader .slot{position:absolute;left:0;right:0;top:48px;height:34px;background:rgba(0,0,0,.65);border-top:2px solid #000;border-bottom:2px solid #4a3d14}\n.tk-led{position:absolute;right:12px;top:10px;width:14px;height:14px;border-radius:50%;background:#e0483a;box-shadow:0 0 8px #e0483a;transition:all .15s}\n.tk-led.tk-g{background:#4cd964;box-shadow:0 0 10px #4cd964}\n.tk-led.tk-w{background:#f0dc78;box-shadow:0 0 10px #f0dc78}\n.tk-card{position:absolute;left:0;top:34px;width:104px;height:62px;border-radius:8px;z-index:0;cursor:grab;touch-action:none;\n  background:linear-gradient(135deg,#3a8be0,#1d4a8a);border:1px solid #9cc7ff;box-shadow:0 3px 10px rgba(0,0,0,.6)}\n.tk-card::before{content:'';position:absolute;left:0;right:0;top:12px;height:12px;background:#111}\n.tk-card::after{content:'ID';position:absolute;left:10px;bottom:6px;font-size:14px;color:#dfeaff;font-weight:bold}\n.tk-card.tk-back{transition:transform .25s}\n.tk-card:active{cursor:grabbing}\n/* fuel */\n.tk-fuelwrap{display:flex;gap:46px;align-items:center;justify-content:center;height:100%}\n.tk-tube{position:relative;width:70px;height:236px;border-radius:12px;background:#080600;border:2px solid rgba(240,220,120,.5);overflow:hidden;box-shadow:inset 0 0 14px #000}\n.tk-tube .fill{position:absolute;left:0;right:0;bottom:0;height:0;background:linear-gradient(0deg,#b8860b,#f0dc78);box-shadow:0 0 14px rgba(240,220,120,.7)}\n.tk-tube .band{position:absolute;left:0;right:0;background:rgba(76,217,100,.28);border-top:2px solid #4cd964;border-bottom:2px solid #4cd964;z-index:2}\n.tk-fuelbtn{width:190px;height:120px;font-size:26px;border-radius:16px}\n.tk-fuelcnt{margin-top:14px;font-size:20px;color:#f0dc78;text-align:center}\n/* align */\n.tk-aligngrid{position:absolute;left:0;top:0;right:0;bottom:0}\n.tk-atrack{position:absolute;top:14px;width:16px;height:210px;margin-left:-8px;border-radius:8px;background:#050400;border:1px solid rgba(240,220,120,.5);touch-action:none}\n.tk-atarget{position:absolute;left:-34px;width:84px;height:4px;margin-top:-2px;background:#f0dc78;box-shadow:0 0 8px #f0dc78;border-radius:2px;pointer-events:none}\n.tk-ahandle{position:absolute;left:-20px;width:56px;height:22px;margin-top:-11px;border-radius:7px;cursor:ns-resize;touch-action:none;\n  background:linear-gradient(#e0483a,#8a2218);border:1px solid #ff9d90;box-shadow:0 0 8px rgba(224,72,58,.6);transition:background .1s}\n.tk-ahandle.tk-aligned{background:linear-gradient(#4cd964,#1f7a30);border-color:#a5f5b3;box-shadow:0 0 10px rgba(76,217,100,.8)}\n/* switches */\n.tk-swrow{display:flex;gap:8px;justify-content:center;margin-top:36px}\n.tk-sw{position:relative;width:50px;height:120px;border-radius:9px;cursor:pointer;background:linear-gradient(#17130a,#0a0801);\n  border:1px solid rgba(240,220,120,.35);transition:box-shadow .12s,border-color .12s}\n.tk-sw:hover{border-color:#f0dc78}\n.tk-sw .knob{position:absolute;left:7px;right:7px;height:46px;border-radius:6px;bottom:8px;background:linear-gradient(#5a5030,#2c2610);transition:all .15s}\n.tk-sw .lamp{position:absolute;left:19px;top:8px;width:12px;height:12px;border-radius:50%;background:#3a1210;transition:all .15s}\n.tk-sw.tk-on{box-shadow:0 0 12px rgba(76,217,100,.45);border-color:#4cd964}\n.tk-sw.tk-on .knob{bottom:66px;background:linear-gradient(#7cf08f,#2f9c45)}\n.tk-sw.tk-on .lamp{background:#4cd964;box-shadow:0 0 8px #4cd964;top:96px}\n.tk-swnote{text-align:center;font-size:14px;color:#a89c66;margin-top:14px}\n/* numbers */\n.tk-ngrid{position:absolute;left:4px;top:3px;display:grid;grid-template-columns:repeat(4,112px);grid-template-rows:repeat(4,60px);gap:8px}\n.tk-num{font-size:30px;border-radius:10px}\n.tk-num.tk-done{opacity:.28;color:#7cf08f;border-color:#4cd964;cursor:default}\n.tk-num.tk-next{box-shadow:0 0 0 rgba(0,0,0,0)}\n/* scan */\n.tk-scanwrap{display:flex;gap:26px;align-items:center;justify-content:center;height:100%}\n.tk-scanner{position:relative;width:170px;height:220px;border-radius:14px;cursor:pointer;overflow:hidden;\n  background:radial-gradient(circle at 50% 40%,#1e1a08,#060500);border:2px solid rgba(240,220,120,.55);box-shadow:inset 0 0 24px #000,0 0 14px rgba(240,220,120,.15)}\n.tk-scanner.tk-hold{border-color:#6fdc84;box-shadow:inset 0 0 24px #000,0 0 22px rgba(111,220,132,.55)}\n.tk-scanner svg{position:absolute;left:0;top:0}\n.tk-scanbar{position:absolute;left:0;right:0;height:5px;top:0;background:#6fdc84;box-shadow:0 0 14px 4px rgba(111,220,132,.8);display:none}\n.tk-scanner.tk-hold .tk-scanbar{display:block;animation:tk-scan 1s ease-in-out infinite alternate}\n@keyframes tk-scan{from{top:0}to{top:215px}}\n.tk-scanside{width:170px;text-align:center}\n.tk-scanpct{font-size:34px;color:#f0dc78;margin-bottom:10px;font-family:\"Courier New\",monospace}\n/* simon */\n.tk-simon{position:absolute;left:84px;top:22px;display:grid;grid-template-columns:150px 150px;grid-template-rows:100px 100px;gap:12px}\n.tk-sp{border-radius:14px;cursor:pointer;opacity:.4;transition:opacity .08s,filter .08s,box-shadow .08s;border:2px solid rgba(255,255,255,.2)}\n.tk-sp:hover{opacity:.55}\n.tk-sp.tk-lit{opacity:1;filter:brightness(1.5);box-shadow:0 0 26px 4px currentColor}\n.tk-simoninfo{position:absolute;left:0;right:0;bottom:6px;text-align:center;font-size:15px;color:#a89c66}\n/* dials */\n.tk-dialrow{display:flex;gap:14px;justify-content:center;align-items:center;height:100%}\n.tk-dial{display:block;cursor:grab;touch-action:none}\n/* wipe */\n.tk-wipebox{position:absolute;left:0;top:0;width:480px;height:240px}\n.tk-clean{position:absolute;left:0;top:0;width:480px;height:240px;display:flex;flex-direction:column;align-items:center;justify-content:center;\n  background:linear-gradient(135deg,#9fb8a8,#5f7d6c);color:#1c3326;font-weight:bold}\n.tk-clean b{font-size:30px;letter-spacing:4px}.tk-clean span{font-size:15px;margin-top:6px}\n.tk-wipebox canvas{position:absolute;left:0;top:0;cursor:crosshair;touch-action:none}\n.tk-wipepct{position:absolute;left:0;right:0;bottom:0;height:30px;line-height:30px;text-align:center;font-size:15px;color:#c2b57c}\n`;\n\nfunction injectStyle() {\n  if (document.getElementById('taskStyle')) return;\n  const s = document.createElement('style');\n  s.id = 'taskStyle';\n  s.textContent = CSS;\n  document.head.appendChild(s);\n}\n\n/* ------------------------------------------------------------------ */\n/* games: each receives ctx = { area, solved, say, bad, win, on,       */\n/*                              timeout, interval, loop }              */\n/* ------------------------------------------------------------------ */\nconst GAMES = {};\n\n/* 1 wires ---------------------------------------------------------- */\nGAMES.wires = (c) => {\n  const W = 480, H = 270, LX = 56, RX = 424;\n  const colors = ['#e0483a', '#3aa0e8', '#f0dc78', '#d85ac8'];\n  const order = shuffle([0, 1, 2, 3]);\n  const yOf = (i) => 40 + i * 63;\n  const svg = svgEl('svg', { width: W, height: H, viewBox: `0 0 ${W} ${H}` });\n  svg.style.display = 'block';\n  c.area.appendChild(svg);\n  svg.appendChild(svgEl('rect', { x: 0, y: 8, width: 30, height: 254, rx: 6, fill: '#2a2108' }));\n  svg.appendChild(svgEl('rect', { x: 450, y: 8, width: 30, height: 254, rx: 6, fill: '#2a2108' }));\n  const linesG = svgEl('g'); svg.appendChild(linesG);\n  const tmp = svgEl('line', { stroke: '#fff', 'stroke-width': 7, 'stroke-linecap': 'round', opacity: 0.8, visibility: 'hidden' });\n  const socks = { l: [], r: [] };\n  for (let i = 0; i < 4; i++) {\n    svg.appendChild(svgEl('line', { x1: 0, y1: yOf(i), x2: LX, y2: yOf(i), stroke: colors[i], 'stroke-width': 10, 'stroke-linecap': 'round' }));\n    const cl = svgEl('circle', { cx: LX, cy: yOf(i), r: 14, fill: colors[i], stroke: '#000', 'stroke-width': 3, class: 'tk-wsock', 'data-tk': 'wire-l', 'data-color': i });\n    svg.appendChild(cl); socks.l.push(cl);\n    const col = order[i];\n    svg.appendChild(svgEl('line', { x1: W, y1: yOf(i), x2: RX, y2: yOf(i), stroke: colors[col], 'stroke-width': 10, 'stroke-linecap': 'round' }));\n    const cr = svgEl('circle', { cx: RX, cy: yOf(i), r: 14, fill: colors[col], stroke: '#000', 'stroke-width': 3, class: 'tk-wsock', 'data-tk': 'wire-r', 'data-color': col });\n    svg.appendChild(cr); socks.r.push(cr);\n  }\n  svg.appendChild(tmp);\n  const connected = new Set();\n  let sel = null, drag = null;\n  const pt = (e) => {\n    const r = svg.getBoundingClientRect();\n    return { x: (e.clientX - r.left) * W / r.width, y: (e.clientY - r.top) * H / r.height };\n  };\n  const hit = (side, p) => {\n    for (let i = 0; i < 4; i++) {\n      const x = side === 'l' ? LX : RX;\n      if (Math.hypot(p.x - x, p.y - yOf(i)) <= 26) return { idx: i, color: side === 'l' ? i : order[i] };\n    }\n    return null;\n  };\n  const updSel = () => socks.l.forEach((s, i) => s.classList.toggle('tk-sel', sel === i));\n  const attempt = (lc, rc) => {\n    if (connected.has(lc) || connected.has(rc)) return;\n    if (lc !== rc) { c.bad('색이 달라요'); return; }\n    connected.add(lc);\n    const rj = order.indexOf(lc);\n    linesG.appendChild(svgEl('line', { x1: LX, y1: yOf(lc), x2: RX, y2: yOf(rj), stroke: colors[lc], 'stroke-width': 8, 'stroke-linecap': 'round' }));\n    socks.l[lc].setAttribute('data-done', '1'); socks.r[rj].setAttribute('data-done', '1');\n    c.say(`연결 ${connected.size}/4`, 'ok');\n    if (connected.size === 4) c.win();\n  };\n  c.on(svg, 'pointerdown', (e) => {\n    if (c.solved) return;\n    const p = pt(e);\n    const L = hit('l', p);\n    if (L && !connected.has(L.color)) {\n      sel = L.color; drag = { from: L.color, sx: p.x, sy: p.y, moved: false };\n      tmp.setAttribute('x1', LX); tmp.setAttribute('y1', yOf(L.idx));\n      tmp.setAttribute('stroke', colors[L.color]);\n      updSel(); e.preventDefault(); return;\n    }\n    const R = hit('r', p);\n    if (R && sel !== null) { attempt(sel, R.color); sel = null; updSel(); }\n  });\n  c.on(document, 'pointermove', (e) => {\n    if (!drag) return;\n    const p = pt(e);\n    if (Math.hypot(p.x - drag.sx, p.y - drag.sy) > 6) { drag.moved = true; tmp.setAttribute('visibility', 'visible'); }\n    tmp.setAttribute('x2', p.x); tmp.setAttribute('y2', p.y);\n  });\n  c.on(document, 'pointerup', (e) => {\n    if (!drag) return;\n    const d = drag; drag = null; tmp.setAttribute('visibility', 'hidden');\n    if (d.moved) {\n      const R = hit('r', pt(e));\n      if (R) attempt(d.from, R.color);\n      sel = null; updSel();\n    }\n  });\n  c.say('왼쪽에서 오른쪽으로 끌어서 연결');\n};\n\n/* 2 code ----------------------------------------------------------- */\nGAMES.code = (c) => {\n  let code = ''; for (let i = 0; i < 5; i++) code += ri(0, 9);\n  let entry = '';\n  const wrap = el('div', 'tk-center'); c.area.appendChild(wrap);\n  const row = el('div', 'tk-row'); wrap.appendChild(row);\n  const memo = el('div', 'tk-memo', { 'data-tk': 'code-memo', text: code });\n  const disp = el('div', 'tk-entry', { 'data-tk': 'code-entry' });\n  row.appendChild(memo); row.appendChild(disp);\n  const show = () => { disp.textContent = entry.padEnd(5, '_'); };\n  show();\n  const pad = el('div', 'tk-pad'); wrap.appendChild(pad);\n  const keys = ['1', '2', '3', '4', '5', '6', '7', '8', '9', 'C', '0', 'OK'];\n  for (const k of keys) {\n    const b = el('button', 'tk-btn' + (k === 'OK' ? ' tk-ok' : k === 'C' ? ' tk-clr' : ''), { 'data-tk': 'code-key', 'data-key': k, text: k === 'C' ? '지움' : k, type: 'button' });\n    c.on(b, 'click', () => {\n      if (c.solved) return;\n      if (k === 'C') { entry = ''; show(); return; }\n      if (k === 'OK') {\n        if (entry === code) { disp.style.color = '#7cf08f'; c.win(); }\n        else { c.bad('틀렸어요'); entry = ''; show(); }\n        return;\n      }\n      if (entry.length < 5) { entry += k; show(); }\n    });\n    pad.appendChild(b);\n  }\n  c.say('메모의 숫자를 입력하고 OK');\n};\n\n/* 3 download ------------------------------------------------------- */\nGAMES.download = (c) => {\n  const names = ['ENTITY_LOG', 'LEVEL0_MAP', 'SECURITY_CAM', 'STAFF_LIST', 'NOCLIP_DATA'];\n  const file = `${names[ri(0, names.length - 1)]}_${ri(100, 999)}.dat`;\n  const wrap = el('div', 'tk-center'); c.area.appendChild(wrap);\n  wrap.appendChild(el('div', 'tk-file', { text: file }));\n  const sub = el('div', 'tk-sub', { text: '서버 → 단말기' }); wrap.appendChild(sub);\n  const bar = el('div', 'tk-bar'); bar.style.width = '380px'; bar.style.marginBottom = '12px';\n  const fill = el('i'); bar.appendChild(fill); wrap.appendChild(bar);\n  const pct = el('div', 'tk-file', { 'data-tk': 'download-pct', text: '0%' }); wrap.appendChild(pct);\n  const btn = el('button', 'tk-btn', { 'data-tk': 'download-start', text: '다운로드 시작', type: 'button' });\n  btn.style.cssText = 'padding:10px 28px;margin-top:8px';\n  wrap.appendChild(btn);\n  let started = false;\n  c.on(btn, 'click', () => {\n    if (started || c.solved) return;\n    started = true; btn.disabled = true;\n    const t0 = performance.now();\n    sub.textContent = '전송 중';\n    sub.classList.add('tk-dots');\n    c.say('전송 중...');\n    c.interval(() => {\n      const p = Math.min(100, (performance.now() - t0) / 7000 * 100);\n      fill.style.width = p + '%';\n      pct.textContent = Math.floor(p) + '%';\n      pct.dataset.pct = String(Math.floor(p));\n      if (p >= 100 && !c.solved) { sub.classList.remove('tk-dots'); sub.textContent = '전송 완료'; c.win(); }\n    }, 40);\n  });\n};\n\n/* 4 card ----------------------------------------------------------- */\nGAMES.card = (c) => {\n  const wrap = el('div', 'tk-center'); c.area.appendChild(wrap);\n  const track = el('div', 'tk-ctrack', { 'data-tk': 'card-track' });\n  const reader = el('div', 'tk-reader'); reader.appendChild(el('div', 'slot'));\n  const led = el('div', 'tk-led'); reader.appendChild(led);\n  const card = el('div', 'tk-card', { 'data-tk': 'card' });\n  track.appendChild(card); track.appendChild(reader); wrap.appendChild(track);\n  const cnt = el('div', 'tk-fuelcnt', { text: '성공 0/2' }); wrap.appendChild(cnt);\n  const TW = 460, CW = 104, MAX = TW - CW - 4;\n  let swipes = 0, drag = null;\n  const setX = (x) => { card.style.transform = `translateX(${x}px)`; };\n  const reset = () => { card.classList.add('tk-back'); setX(0); c.timeout(() => card.classList.remove('tk-back'), 280); };\n  const ledSet = (cls) => { led.className = 'tk-led' + (cls ? ' ' + cls : ''); };\n  c.on(card, 'pointerdown', (e) => {\n    if (c.solved) return;\n    card.classList.remove('tk-back');\n    drag = { sx: e.clientX, t0: performance.now() };\n    ledSet('tk-w'); e.preventDefault();\n  });\n  c.on(document, 'pointermove', (e) => {\n    if (!drag) return;\n    const x = Math.max(0, Math.min(MAX, e.clientX - drag.sx));\n    setX(x);\n    if (x >= MAX - 1) {\n      const dt = performance.now() - drag.t0; drag = null;\n      if (dt < 450) { ledSet(''); c.bad('너무 빨라요'); reset(); }\n      else if (dt > 1100) { ledSet(''); c.bad('너무 느려요'); reset(); }\n      else {\n        swipes++; ledSet('tk-g'); cnt.textContent = `성공 ${swipes}/2`;\n        c.say('인식되었습니다', 'ok');\n        if (swipes >= 2) c.win(); else { c.timeout(() => ledSet(''), 500); reset(); }\n      }\n    }\n  });\n  c.on(document, 'pointerup', () => {\n    if (!drag) return;\n    drag = null; ledSet(''); c.say('끝까지 긋고 떼세요', 'bad'); reset();\n  });\n  c.say('카드를 잡고 오른쪽으로 쓱!');\n};\n\n/* 5 fuel ----------------------------------------------------------- */\nGAMES.fuel = (c) => {\n  const RISE = 1600;\n  const wrap = el('div', 'tk-fuelwrap'); c.area.appendChild(wrap);\n  const tube = el('div', 'tk-tube', { 'data-tk': 'fuel-gauge', 'data-level': '0' });\n  const fill = el('div', 'fill'); const band = el('div', 'band');\n  tube.appendChild(fill); tube.appendChild(band); wrap.appendChild(tube);\n  const right = el('div'); wrap.appendChild(right);\n  const btn = el('button', 'tk-btn tk-fuelbtn', { 'data-tk': 'fuel-btn', text: '연료 주입', type: 'button' });\n  const cnt = el('div', 'tk-fuelcnt', { text: '주입 0/2' });\n  right.appendChild(btn); right.appendChild(cnt);\n  let lo, hi, fills = 0, holding = false, over = false, t0 = 0, lvl = 0;\n  const newBand = () => {\n    lo = ri(52, 72); hi = lo + 16;\n    band.style.bottom = lo + '%'; band.style.height = (hi - lo) + '%';\n    tube.dataset.lo = String(lo); tube.dataset.hi = String(hi);\n  };\n  newBand();\n  const setLvl = (v) => { lvl = v; fill.style.height = v + '%'; tube.dataset.level = v.toFixed(1); };\n  c.on(btn, 'pointerdown', (e) => {\n    if (c.solved || holding) return;\n    holding = true; over = false; t0 = performance.now();\n    fill.style.transition = 'none'; btn.classList.add('tk-down'); e.preventDefault();\n    c.say('초록 구간에서 떼세요');\n  });\n  c.on(document, 'pointerup', () => {\n    if (!holding) return;\n    holding = false; btn.classList.remove('tk-down');\n    const v = (performance.now() - t0) / RISE * 100;\n    fill.style.transition = 'height .25s';\n    if (!over && v >= lo && v <= hi) {\n      fills++; cnt.textContent = `주입 ${fills}/2`;\n      c.say('좋아요!', 'ok');\n      setLvl(0); newBand();\n      if (fills >= 2) c.win();\n    } else {\n      if (!over) c.bad(v < lo ? '부족해요' : '넘쳤어요');\n      setLvl(0);\n    }\n    over = false;\n  });\n  c.loop(() => {\n    if (!holding || over) return;\n    const v = (performance.now() - t0) / RISE * 100;\n    if (v >= 100) { over = true; setLvl(100); c.bad('넘쳤어요! 버튼을 떼세요'); return; }\n    setLvl(v);\n  });\n  c.say('버튼을 누르고 있으세요');\n};\n\n/* 6 align ---------------------------------------------------------- */\nGAMES.align = (c) => {\n  const H = 210, TOL = 0.035;\n  const grid = el('div', 'tk-aligngrid'); c.area.appendChild(grid);\n  const items = [];\n  for (let i = 0; i < 3; i++) {\n    const t = rnd(0.15, 0.85);\n    let p; do { p = rnd(0.05, 0.95); } while (Math.abs(p - t) < 0.28);\n    const track = el('div', 'tk-atrack', { 'data-tk': 'align-track' });\n    track.style.left = (120 + i * 120) + 'px';\n    const target = el('div', 'tk-atarget', { 'data-tk': 'align-target' });\n    target.style.top = (t * H) + 'px';\n    const handle = el('div', 'tk-ahandle', { 'data-tk': 'align-handle' });\n    track.appendChild(target); track.appendChild(handle); grid.appendChild(track);\n    const it = { track, handle, t, p };\n    items.push(it);\n  }\n  const hb = el('div', 'tk-bar'); hb.style.cssText = 'position:absolute;left:90px;right:90px;bottom:8px;height:10px';\n  const hf = el('i'); hb.appendChild(hf); grid.appendChild(hb);\n  const render = () => items.forEach((it) => {\n    it.handle.style.top = (it.p * H) + 'px';\n    it.handle.classList.toggle('tk-aligned', Math.abs(it.p - it.t) <= TOL);\n  });\n  render();\n  let drag = null;\n  items.forEach((it) => {\n    const start = (e) => { if (c.solved) return; drag = it; move(e); e.preventDefault(); };\n    c.on(it.handle, 'pointerdown', start);\n    c.on(it.track, 'pointerdown', start);\n  });\n  function move(e) {\n    if (!drag) return;\n    const r = drag.track.getBoundingClientRect();\n    drag.p = Math.max(0, Math.min(1, (e.clientY - r.top) / H));\n    render();\n  }\n  c.on(document, 'pointermove', move);\n  c.on(document, 'pointerup', () => { drag = null; });\n  let since = null;\n  c.interval(() => {\n    if (c.solved) return;\n    const all = items.every((it) => Math.abs(it.p - it.t) <= TOL);\n    const now = performance.now();\n    if (all) {\n      if (since === null) since = now;\n      const k = Math.min(1, (now - since) / 1000);\n      hf.style.width = (k * 100) + '%';\n      c.say('정렬 유지 중...', 'ok');\n      if (k >= 1) c.win();\n    } else {\n      if (since !== null) c.say('다시 맞추세요');\n      since = null; hf.style.width = '0';\n    }\n  }, 50);\n  c.say('빨간 손잡이를 노란 선에 맞추세요');\n};\n\n/* 7 switches ------------------------------------------------------- */\nGAMES.switches = (c) => {\n  const N = 8;\n  const state = new Array(N).fill(true);\n  const k = ri(4, 6);\n  const idxs = shuffle([...Array(N).keys()]).slice(0, k);\n  const flip = (i) => { state[i] = !state[i]; if (i + 1 < N) state[i + 1] = !state[i + 1]; };\n  idxs.forEach(flip);\n  const wrap = el('div', 'tk-center'); c.area.appendChild(wrap);\n  const row = el('div', 'tk-swrow'); row.style.marginTop = '0'; wrap.appendChild(row);\n  const nodes = [];\n  const render = () => nodes.forEach((n, i) => { n.classList.toggle('tk-on', state[i]); n.dataset.on = state[i] ? '1' : '0'; });\n  for (let i = 0; i < N; i++) {\n    const n = el('div', 'tk-sw', { 'data-tk': 'switch', 'data-i': i });\n    n.appendChild(el('div', 'lamp')); n.appendChild(el('div', 'knob'));\n    c.on(n, 'click', () => {\n      if (c.solved) return;\n      flip(i); render();\n      if (state.every(Boolean)) c.win();\n    });\n    row.appendChild(n); nodes.push(n);\n  }\n  wrap.appendChild(el('div', 'tk-swnote', { text: '스위치를 누르면 오른쪽 스위치도 함께 바뀝니다' }));\n  render();\n  c.say('모든 스위치를 켜세요');\n};\n\n/* 8 numbers -------------------------------------------------------- */\nGAMES.numbers = (c) => {\n  const grid = el('div', 'tk-ngrid'); c.area.appendChild(grid);\n  const cells = shuffle([...Array(16).keys()]).slice(0, 9);\n  const nums = shuffle([1, 2, 3, 4, 5, 6, 7, 8, 9]);\n  const byCell = {}; cells.forEach((cell, i) => { byCell[cell] = nums[i]; });\n  let next = 1;\n  const btns = [];\n  for (let i = 0; i < 16; i++) {\n    if (byCell[i] === undefined) { grid.appendChild(el('div')); continue; }\n    const n = byCell[i];\n    const b = el('button', 'tk-btn tk-num', { 'data-tk': 'num', 'data-n': n, text: String(n), type: 'button' });\n    c.on(b, 'click', () => {\n      if (c.solved || b.classList.contains('tk-done')) return;\n      if (n === next) {\n        b.classList.add('tk-done'); next++;\n        c.say(`${next - 1}/9`, 'ok');\n        if (next > 9) c.win();\n      } else {\n        c.bad(`틀렸어요! 1부터 다시`);\n        next = 1; btns.forEach((x) => x.classList.remove('tk-done'));\n      }\n    });\n    grid.appendChild(b); btns.push(b);\n  }\n  c.say('1부터 차례로 누르세요');\n};\n\n/* 9 scan ----------------------------------------------------------- */\nGAMES.scan = (c) => {\n  const DUR = 4000;\n  const wrap = el('div', 'tk-scanwrap'); c.area.appendChild(wrap);\n  const pad = el('div', 'tk-scanner', { 'data-tk': 'scan-pad' });\n  const svg = svgEl('svg', { width: 170, height: 220, viewBox: '0 0 170 220' });\n  for (let i = 0; i < 9; i++) {\n    const rx = 12 + i * 8.5, ry = 16 + i * 10;\n    svg.appendChild(svgEl('ellipse', {\n      cx: 85 + rnd(-2, 2), cy: 118, rx, ry, fill: 'none', stroke: '#f0dc78', 'stroke-width': 2.4, opacity: 0.55,\n      'stroke-dasharray': `${ri(30, 90)} ${ri(4, 12)}`, 'stroke-dashoffset': ri(0, 60),\n    }));\n  }\n  pad.appendChild(svg); pad.appendChild(el('div', 'tk-scanbar'));\n  const side = el('div', 'tk-scanside');\n  const pct = el('div', 'tk-scanpct', { 'data-tk': 'scan-pct', text: '0%' });\n  const bar = el('div', 'tk-bar'); const fill = el('i'); bar.appendChild(fill);\n  side.appendChild(pct); side.appendChild(bar);\n  wrap.appendChild(pad); wrap.appendChild(side);\n  let t0 = null;\n  const stop = (msg) => {\n    if (t0 === null) return;\n    t0 = null; pad.classList.remove('tk-hold');\n    fill.style.width = '0'; pct.textContent = '0%';\n    if (!c.solved) c.bad(msg);\n  };\n  c.on(pad, 'pointerdown', (e) => {\n    if (c.solved) return;\n    t0 = performance.now(); pad.classList.add('tk-hold'); c.say('스캔 중... 떼지 마세요'); e.preventDefault();\n  });\n  c.on(pad, 'pointerleave', () => stop('스캐너에서 벗어났어요'));\n  c.on(document, 'pointerup', () => stop('너무 일찍 뗐어요'));\n  c.interval(() => {\n    if (t0 === null || c.solved) return;\n    const p = Math.min(1, (performance.now() - t0) / DUR);\n    fill.style.width = (p * 100) + '%';\n    pct.textContent = Math.floor(p * 100) + '%';\n    if (p >= 1) { t0 = null; pad.classList.remove('tk-hold'); c.win(); }\n  }, 30);\n  c.say('스캐너를 누르고 계세요');\n};\n\n/* 10 simon --------------------------------------------------------- */\nGAMES.simon = (c) => {\n  const colors = ['#e0483a', '#3a8be0', '#f0dc78', '#4cc26a'];\n  const lens = [3, 5];\n  const grid = el('div', 'tk-simon'); c.area.appendChild(grid);\n  const info = el('div', 'tk-simoninfo'); c.area.appendChild(info);\n  const pads = colors.map((col, i) => {\n    const p = el('div', 'tk-sp', { 'data-tk': 'simon-pad', 'data-i': i });\n    p.style.background = col; p.style.color = col;\n    grid.appendChild(p); return p;\n  });\n  let round = 0, seq = [], pos = 0;\n  const setPhase = (ph) => { c.area.dataset.phase = ph; };\n  c.area.dataset.tk = 'simon';\n  const flash = (i, ms) => { pads[i].classList.add('tk-lit'); c.timeout(() => pads[i].classList.remove('tk-lit'), ms); };\n  function start(delay) {\n    seq = Array.from({ length: lens[round] }, () => ri(0, 3));\n    pos = 0;\n    c.area.dataset.seq = seq.join('');\n    c.area.dataset.round = String(round);\n    info.textContent = `라운드 ${round + 1}/2`;\n    setPhase('show');\n    c.say('잘 보세요');\n    let t = delay;\n    seq.forEach((s) => { c.timeout(() => flash(s, 450), t); t += 700; });\n    c.timeout(() => { setPhase('input'); c.say('따라 하세요'); }, t);\n  }\n  pads.forEach((p, i) => {\n    c.on(p, 'pointerdown', (e) => {\n      e.preventDefault();\n      if (c.solved || c.area.dataset.phase !== 'input') return;\n      flash(i, 180);\n      if (seq[pos] !== i) {\n        setPhase('wait'); c.bad('틀렸어요! 새 순서로 다시');\n        start(1100); return;\n      }\n      pos++;\n      if (pos >= seq.length) {\n        if (round === 0) { round = 1; setPhase('wait'); c.say('좋아요! 다음 라운드', 'ok'); start(1000); }\n        else { setPhase('wait'); c.win(); }\n      }\n    });\n  });\n  start(700);\n};\n\n/* 11 dials --------------------------------------------------------- */\nGAMES.dials = (c) => {\n  const TOL = 12;\n  const row = el('div', 'tk-dialrow'); c.area.appendChild(row);\n  const dials = [];\n  const normAng = (a) => ((a % 360) + 360) % 360;\n  for (let i = 0; i < 3; i++) {\n    const t = Math.round(rnd(0, 359));\n    let a; do { a = Math.round(rnd(0, 359)); } while (angDiff(a, t) < 50);\n    const svg = svgEl('svg', { width: 140, height: 140, viewBox: '0 0 140 140', class: 'tk-dial', 'data-tk': 'dial' });\n    svg.appendChild(svgEl('circle', { cx: 70, cy: 70, r: 64, fill: '#120e04', stroke: 'rgba(240,220,120,.55)', 'stroke-width': 3 }));\n    for (let k = 0; k < 12; k++) {\n      svg.appendChild(svgEl('line', { x1: 70, y1: 10, x2: 70, y2: 16, stroke: '#7d7239', 'stroke-width': 2, transform: `rotate(${k * 30} 70 70)` }));\n    }\n    const mark = svgEl('g', { transform: `rotate(${t} 70 70)` });\n    mark.appendChild(svgEl('circle', { cx: 70, cy: 22, r: 7, fill: '#f0dc78', stroke: '#000', 'stroke-width': 1.5, 'data-tk': 'dial-mark', 'data-target': t }));\n    svg.appendChild(mark);\n    const needle = svgEl('g', { transform: `rotate(${a} 70 70)` });\n    needle.appendChild(svgEl('line', { x1: 70, y1: 70, x2: 70, y2: 34, stroke: '#e0483a', 'stroke-width': 5, 'stroke-linecap': 'round' }));\n    svg.appendChild(needle);\n    svg.appendChild(svgEl('circle', { cx: 70, cy: 70, r: 8, fill: '#e0483a', stroke: '#000', 'stroke-width': 2 }));\n    row.appendChild(svg);\n    dials.push({ svg, needle, t, a });\n  }\n  const paint = () => dials.forEach((d) => {\n    d.needle.setAttribute('transform', `rotate(${d.a} 70 70)`);\n    const ok = angDiff(d.a, d.t) <= TOL;\n    d.needle.firstChild.setAttribute('stroke', ok ? '#4cd964' : '#e0483a');\n    d.svg.firstChild.setAttribute('stroke', ok ? '#4cd964' : 'rgba(240,220,120,.55)');\n    d.svg.dataset.ok = ok ? '1' : '0';\n  });\n  paint();\n  let drag = null;\n  const aim = (e) => {\n    const r = drag.svg.getBoundingClientRect();\n    const dx = e.clientX - (r.left + r.width / 2), dy = e.clientY - (r.top + r.height / 2);\n    if (Math.hypot(dx, dy) < 4) return;\n    drag.a = normAng(Math.atan2(dx, -dy) * 180 / Math.PI);\n    paint();\n  };\n  dials.forEach((d) => c.on(d.svg, 'pointerdown', (e) => { if (c.solved) return; drag = d; aim(e); e.preventDefault(); }));\n  c.on(document, 'pointermove', (e) => { if (drag) aim(e); });\n  c.on(document, 'pointerup', () => {\n    if (!drag) return;\n    drag = null;\n    if (dials.every((d) => angDiff(d.a, d.t) <= TOL)) c.win();\n  });\n  c.say('바늘을 끌어서 노란 점에 맞추세요');\n};\n\n/* 12 wipe ---------------------------------------------------------- */\nGAMES.wipe = (c) => {\n  const W = 480, H = 240, R = 22;\n  const box = el('div', 'tk-wipebox'); c.area.appendChild(box);\n  const clean = el('div', 'tk-clean'); clean.appendChild(el('b', null, { text: 'SECURITY PANEL' }));\n  clean.appendChild(el('span', null, { text: 'SYSTEM ONLINE' })); box.appendChild(clean);\n  const cv = el('canvas', null, { width: W, height: H, 'data-tk': 'wipe-canvas' });\n  box.appendChild(cv);\n  const g = cv.getContext('2d', { willReadFrequently: true });\n  g.fillStyle = 'rgba(58,46,14,0.92)'; g.fillRect(0, 0, W, H);\n  for (let i = 0; i < 320; i++) {\n    const x = rnd(0, W), y = rnd(0, H), r = rnd(8, 36);\n    const rr = ri(30, 80), gg = ri(22, 56), bb = ri(4, 22), a = rnd(0.5, 0.95);\n    const gr = g.createRadialGradient(x, y, 0, x, y, r);\n    gr.addColorStop(0, `rgba(${rr},${gg},${bb},${a})`);\n    gr.addColorStop(1, `rgba(${rr},${gg},${bb},0)`);\n    g.fillStyle = gr; g.beginPath(); g.arc(x, y, r, 0, Math.PI * 2); g.fill();\n  }\n  const pctEl = el('div', 'tk-wipepct', { text: '깨끗함 0%' });\n  c.area.appendChild(pctEl);\n  g.globalCompositeOperation = 'destination-out';\n  g.lineWidth = R * 2; g.lineCap = 'round'; g.lineJoin = 'round'; g.strokeStyle = '#000'; g.fillStyle = '#000';\n  let last = null;\n  const pos = (e) => { const r = cv.getBoundingClientRect(); return { x: e.clientX - r.left, y: e.clientY - r.top }; };\n  c.on(cv, 'pointerdown', (e) => {\n    if (c.solved) return;\n    last = pos(e);\n    g.beginPath(); g.arc(last.x, last.y, R, 0, Math.PI * 2); g.fill();\n    e.preventDefault();\n  });\n  c.on(document, 'pointermove', (e) => {\n    if (!last || c.solved) return;\n    const p = pos(e);\n    g.beginPath(); g.moveTo(last.x, last.y); g.lineTo(p.x, p.y); g.stroke();\n    last = p;\n  });\n  c.on(document, 'pointerup', () => { last = null; });\n  c.interval(() => {\n    if (c.solved) return;\n    const d = g.getImageData(0, 0, W, H).data;\n    let n = 0;\n    for (let i = 3; i < d.length; i += 4) if (d[i] < 40) n++;\n    const f = n / (W * H);\n    pctEl.textContent = `깨끗함 ${Math.min(100, Math.floor(f * 100))}%`;\n    if (f >= 0.92) c.win();\n  }, 200);\n  c.say('마우스를 누른 채 문지르세요');\n};\n\n/* ------------------------------------------------------------------ */\n/* overlay / lifecycle                                                 */\n/* ------------------------------------------------------------------ */\nlet current = null;\n\nexport function openTask(type, opts) {\n  const def = TASKS[type];\n  if (!def || !GAMES[type]) throw new Error('unknown task type: ' + type);\n  const { onDone, onClose } = opts || {};\n  injectStyle();\n  if (current) current.destroy();\n\n  const t0 = performance.now();\n  const cleanups = [];\n  let closed = false, solved = false;\n\n  const overlay = el('div', null, { id: 'taskOverlay' });\n  const panel = el('div', 'tk-panel');\n  panel.appendChild(el('div', 'tk-title', { text: def.name }));\n  panel.appendChild(el('div', 'tk-hint', { text: def.hint }));\n  const area = el('div', 'tk-area');\n  panel.appendChild(area);\n  const statusEl = el('div', 'tk-status');\n  panel.appendChild(statusEl);\n  const closeBtn = el('button', 'tk-close', { text: '닫기 (Esc)', type: 'button' });\n  panel.appendChild(closeBtn);\n  panel.appendChild(el('div', 'tk-ver', { text: 'build ' + (window.__BUILD || '?') + ' · 완료해도 자동으로 닫히지 않음' }));\n  const winEl = el('div', 'tk-winfx', { text: '완료!' });\n  panel.appendChild(winEl);\n  overlay.appendChild(panel);\n  document.body.appendChild(overlay);\n\n  const on = (target, ev, fn, o) => {\n    target.addEventListener(ev, fn, o);\n    cleanups.push(() => target.removeEventListener(ev, fn, o));\n  };\n  const timeout = (fn, ms) => {\n    const id = setTimeout(() => { if (!closed) fn(); }, ms);\n    cleanups.push(() => clearTimeout(id)); return id;\n  };\n  const interval = (fn, ms) => {\n    const id = setInterval(() => { if (!closed) fn(); }, ms);\n    cleanups.push(() => clearInterval(id)); return id;\n  };\n  const loop = (fn) => {\n    let id = 0;\n    const f = () => { if (closed) return; try { fn(); } finally { id = requestAnimationFrame(f); } };\n    id = requestAnimationFrame(f);\n    cleanups.push(() => cancelAnimationFrame(id));\n  };\n  let badTimer = 0, reported = false;\n  const say = (msg, kind) => {\n    statusEl.textContent = msg || '';\n    statusEl.className = 'tk-status' + (kind ? ' tk-' + kind : '');\n  };\n  const bad = (msg) => {\n    say(msg, 'bad');\n    area.classList.remove('tk-bad'); void area.offsetWidth; area.classList.add('tk-bad');\n    clearTimeout(badTimer);\n    badTimer = setTimeout(() => area.classList.remove('tk-bad'), 350);\n  };\n  cleanups.push(() => clearTimeout(badTimer));\n\n  const ctx = {\n    area, say, bad, on, timeout, interval, loop,\n    get solved() { return solved; },\n    win() {\n      if (solved || closed) return;\n      solved = true;\n      panel.classList.add('tk-solved');\n      winEl.classList.add('tk-show');\n      say('완료! 아래 버튼을 눌러 나가세요', 'ok');\n      closeBtn.textContent = '✔ 나가기 (Esc)'; closeBtn.classList.add('tk-exit');\n      // 창은 자동으로 닫지 않는다. 완료 보고만 최소 소요 시간이 지난 뒤 서버로 보낸다.\n      const wait = Math.max(300, t0 + def.minMs + 150 - performance.now());\n      timeout(() => { if (!reported) { reported = true; if (onDone) { try { onDone(); } catch (e) { console.error(e); } } } }, wait);\n    },\n  };\n\n  function destroy() {\n    if (closed) return;\n    closed = true;\n    for (const fn of cleanups.splice(0)) { try { fn(); } catch (e) { /* ignore */ } }\n    overlay.remove();\n    if (current === inst) current = null;\n  }\n  function cancel() {\n    if (closed) return;\n    if (solved) {                                  // 완료 후 닫기 → 창 닫고, 아직 보고 전이면 최소 시간 뒤에 완료 보고\n      const done = onDone, close = onClose, late = !reported, wait = Math.max(0, t0 + def.minMs + 150 - performance.now());\n      reported = true; destroy();\n      if (close) { try { close(); } catch (e) { console.error(e); } }\n      if (done && late) setTimeout(() => { try { done(); } catch (e) { console.error(e); } }, wait);\n      return;\n    }\n    const cb = onClose;\n    destroy();\n    if (cb) { try { cb(); } catch (e) { console.error(e); } }\n  }\n\n  // keep all keyboard events away from the host game while open\n  on(document, 'keydown', (e) => {\n    e.stopPropagation();\n    if (e.key === 'Escape') { e.preventDefault(); cancel(); }\n  }, true);\n  on(document, 'keyup', (e) => e.stopPropagation(), true);\n  on(document, 'keypress', (e) => e.stopPropagation(), true);\n  on(closeBtn, 'click', cancel);\n  on(overlay, 'contextmenu', (e) => e.preventDefault());\n\n  try { GAMES[type](ctx); } catch (err) { console.error(err); }\n\n  const inst = { destroy };\n  current = inst;\n  // close() just tears the overlay down silently (no onDone / onClose)\n  return { close: destroy, _win: () => ctx.win() };\n}\n", "/js/net.js": "// WebSocket 접속 + 자동 재접속. 토큰을 sessionStorage 에 저장해서 새로고침해도 같은 자리로 복귀합니다.\nexport class Net {\n  constructor({ onMessage, onStatus }) {\n    this.onMessage = onMessage; this.onStatus = onStatus;\n    this.ws = null; this.code = ''; this.name = ''; this.closedByUs = false;\n    this.tries = 0; this.pingTimer = 0; this.connected = false;\n  }\n\n  connect(code, name) {\n    this.code = code.toUpperCase(); this.name = name; this.closedByUs = false; this.tries = 0;\n    this.open();\n  }\n\n  open() {\n    const proto = location.protocol === 'https:' ? 'wss' : 'ws';\n    let ws;\n    try { ws = new WebSocket(`${proto}://${location.host}/ws/${this.code}`); }\n    catch { this.onStatus('error'); return; }\n    this.ws = ws;\n    ws.onopen = () => {\n      this.tries = 0; this.connected = true; this.onStatus('open');\n      let token = '';\n      try { token = sessionStorage.getItem('br_token_' + this.code) || ''; } catch { /* noop */ }\n      this.send({ t: 'hello', name: this.name, token });\n      clearInterval(this.pingTimer);\n      this.pingTimer = setInterval(() => { if (ws.readyState === 1) ws.send('ping'); }, 20000);\n    };\n    ws.onmessage = (ev) => {\n      if (ev.data === 'pong') return;\n      let m; try { m = JSON.parse(ev.data); } catch { return; }\n      if (m.t === 'welcome' && m.token) { try { sessionStorage.setItem('br_token_' + this.code, m.token); } catch { /* noop */ } }\n      this.onMessage(m);\n    };\n    ws.onclose = () => {\n      clearInterval(this.pingTimer);\n      this.connected = false;\n      if (this.closedByUs || ws !== this.ws) return;\n      if (this.tries >= 6) { this.onStatus('failed'); return; }\n      this.onStatus('reconnecting');\n      const wait = Math.min(5000, 800 * 2 ** this.tries++);\n      setTimeout(() => { if (!this.closedByUs) this.open(); }, wait);\n    };\n    ws.onerror = () => { /* onclose 에서 처리 */ };\n  }\n\n  send(obj) { if (this.ws && this.ws.readyState === 1) this.ws.send(JSON.stringify(obj)); }\n\n  close() {\n    this.closedByUs = true; clearInterval(this.pingTimer);\n    if (this.ws) { try { this.ws.close(); } catch { /* noop */ } }\n    this.connected = false;\n  }\n}\n", "/js/props.js": "// 소품(차·침대·사물함 …)과 아이템(구급상자·권총·탄약·드링크) 3D 모델. 전부 코드로 만든 도형이라 이미지 파일이 필요 없어요.\n// 모든 모델의 원점은 \"바닥 중앙\", 앞쪽(문/정면)은 +z, 가로(x)=폭, 깊이(z)=벽에서 안쪽으로 뻗는 길이.\nimport * as THREE from 'three';\nimport { buildRevolver } from './gun.js';\nimport { toGeometry } from './mesh.js';\nimport { makeDecal, makeLabel, makeGlow } from './textures.js';\n\nconst cache = new Map();\nconst geo = (k, f) => { if (!cache.has(k)) cache.set(k, f()); return cache.get(k); };\nconst mats = new Map();\nconst mat = (color, o = {}) => {\n  const hex = new THREE.Color(color).getHexString();\n  const k = hex + ':' + Object.entries(o).map(([a, b]) => a + '=' + (typeof b === 'object' ? 'obj' : b)).join(',');\n  if (o.map) return new THREE.MeshStandardMaterial({ color, roughness: 0.6, metalness: 0.1, ...o });   // 질감이 붙은 건 캐시하지 않음\n  if (!mats.has(k)) mats.set(k, new THREE.MeshStandardMaterial({ color, roughness: 0.6, metalness: 0.1, ...o }));\n  return mats.get(k);\n};\nconst box = (w, h, d, m, x = 0, y = 0, z = 0) => {\n  const me = new THREE.Mesh(geo(`b${w},${h},${d}`, () => new THREE.BoxGeometry(w, h, d)), m);\n  me.position.set(x, y, z); me.castShadow = true; me.receiveShadow = true; return me;\n};\nconst cyl = (r, h, m, x, y, z, rx = 0, rz = 0, seg = 14) => {\n  const me = new THREE.Mesh(geo(`c${r},${h},${seg}`, () => new THREE.CylinderGeometry(r, r, h, seg)), m);\n  me.position.set(x, y, z); me.rotation.set(rx, 0, rz); me.castShadow = true; return me;\n};\nconst mix = (hex, to, t) => new THREE.Color(hex).lerp(new THREE.Color(to), t);\n\n// ───────── 소품 ─────────\nfunction car(p) {\n  const g = new THREE.Group();\n  const paint = mat(mix(p.color || 0x444444, 0x666055, p.dusty || 0.3), { roughness: 0.45, metalness: 0.55 });\n  const glass = mat(0x0b1014, { roughness: 0.15, metalness: 0.8 });\n  const black = mat(0x111111, { roughness: 0.8 });\n  const h = p.flat ? 0.0 : 0.0;\n  g.add(box(1.85, 0.62, 4.2, paint, 0, 0.55 + h, 0));\n  g.add(box(1.7, 0.2, 1.3, paint, 0, 0.93, 1.35));                       // 보닛(+z 가 앞)\n  g.add(box(1.68, 0.56, 2.05, paint, 0, 1.2, -0.45));                    // 캐빈\n  g.add(box(1.6, 0.42, 0.04, glass, 0, 1.22, 0.58));                     // 앞유리\n  g.add(box(1.6, 0.42, 0.04, glass, 0, 1.22, -1.5));                     // 뒷유리\n  for (const sx of [-1, 1]) g.add(box(0.04, 0.4, 1.85, glass, sx * 0.85, 1.22, -0.45));\n  g.add(box(1.9, 0.22, 0.14, black, 0, 0.35, 2.08), box(1.9, 0.22, 0.14, black, 0, 0.35, -2.08));\n  const head = mat(0xfff2c0, { emissive: 0x554a20, emissiveIntensity: 0.5 }), tail = mat(0x661010, { emissive: 0x440000, emissiveIntensity: 0.6 });\n  for (const sx of [-1, 1]) { g.add(box(0.32, 0.14, 0.05, head, sx * 0.65, 0.66, 2.11)); g.add(box(0.3, 0.12, 0.05, tail, sx * 0.68, 0.7, -2.11)); }\n  const tire = mat(0x0d0d0d, { roughness: 0.95 }), rim = mat(0x9a9a9a, { metalness: 0.8, roughness: 0.3 });\n  for (const sx of [-1, 1]) for (const sz of [-1.3, 1.3]) {\n    const flat = p.flat && sx === 1 && sz === 1.3;\n    g.add(cyl(flat ? 0.26 : 0.33, 0.24, tire, sx * 0.9, flat ? 0.26 : 0.33, sz, 0, Math.PI / 2, 18));\n    g.add(cyl(0.17, 0.26, rim, sx * 0.9, flat ? 0.26 : 0.33, sz, 0, Math.PI / 2, 10));\n  }\n  if (p.flat) g.rotation.z = 0.025;\n  return g;\n}\nfunction cone() {\n  const g = new THREE.Group();\n  g.add(box(0.4, 0.04, 0.4, mat(0x222222), 0, 0.02, 0));\n  const c = new THREE.Mesh(geo('cone', () => new THREE.ConeGeometry(0.16, 0.65, 14)), mat(0xe8590c, { roughness: 0.5 }));\n  c.position.y = 0.37; c.castShadow = true; g.add(c);\n  const band = new THREE.Mesh(geo('coneb', () => new THREE.ConeGeometry(0.105, 0.14, 14)), mat(0xe8e8e8)); band.position.y = 0.4; g.add(band);\n  g.rotation.z = Math.random() < 0.25 ? 1.3 : 0; if (g.rotation.z) g.position.y = 0.12;\n  return g;\n}\nfunction trash() {\n  const g = new THREE.Group();\n  g.add(cyl(0.28, 0.85, mat(0x3a4a3a, { metalness: 0.4, roughness: 0.6 }), 0, 0.43, 0, 0, 0, 14));\n  g.add(cyl(0.3, 0.05, mat(0x2a352a), 0, 0.86, 0, 0, 0, 14));\n  return g;\n}\nfunction bed(p) {\n  const g = new THREE.Group();\n  const metal = mat(0x9aa09c, { metalness: 0.8, roughness: 0.35 }), sheet = mat(p.stain ? 0xb8a98a : 0xc9c6b8, { roughness: 0.95 });\n  g.add(box(0.9, 0.12, 2.0, metal, 0, 0.42, 0));\n  g.add(box(0.86, 0.16, 1.92, sheet, 0, 0.56, 0));\n  g.add(box(0.6, 0.1, 0.34, mat(0xd8d6cc, { roughness: 1 }), 0, 0.69, -0.7));\n  for (const sx of [-0.43, 0.43]) for (const sz of [-0.95, 0.95]) g.add(box(0.05, 0.4, 0.05, metal, sx, 0.2, sz));\n  g.add(box(0.94, 0.5, 0.05, metal, 0, 0.75, -1.02));\n  g.add(box(0.94, 0.38, 0.05, metal, 0, 0.7, 1.02));\n  if (p.stain) g.add(box(0.5, 0.012, 0.5, mat(0x4d0a0a, { roughness: 0.9 }), 0.1, 0.645, 0.2));\n  return g;\n}\nfunction gurney(p) {\n  const g = bed(p);\n  const wheel = mat(0x151515);\n  for (const sx of [-0.4, 0.4]) for (const sz of [-0.85, 0.85]) g.add(cyl(0.08, 0.06, wheel, sx, 0.08, sz, 0, Math.PI / 2, 10));\n  g.add(box(0.5, 0.012, 1.2, mat(0x4d0a0a), 0, 0.645, 0.1));\n  return g;\n}\nfunction wheelchair() {\n  const g = new THREE.Group();\n  const metal = mat(0x2c2c2c, { metalness: 0.8, roughness: 0.4 }), seat = mat(0x1d2a38, { roughness: 0.95 });\n  g.add(box(0.46, 0.06, 0.46, seat, 0, 0.5, 0));\n  g.add(box(0.46, 0.5, 0.06, seat, 0, 0.78, -0.23));\n  for (const sx of [-1, 1]) {\n    g.add(cyl(0.3, 0.04, mat(0x111111), sx * 0.3, 0.3, -0.05, 0, Math.PI / 2, 16));\n    g.add(box(0.03, 0.04, 0.5, metal, sx * 0.24, 0.62, 0));\n    g.add(box(0.03, 0.4, 0.03, metal, sx * 0.24, 0.3, 0.25));\n    g.add(cyl(0.07, 0.04, mat(0x111111), sx * 0.25, 0.07, 0.3, 0, Math.PI / 2, 10));\n  }\n  g.rotation.y = (Math.random() - 0.5) * 0.6;\n  return g;\n}\nfunction cabinet() {\n  const g = new THREE.Group();\n  const m = mat(0x7d8782, { metalness: 0.6, roughness: 0.5 });\n  g.add(box(0.9, 1.9, 0.5, m, 0, 0.95, 0));\n  for (const sx of [-0.225, 0.225]) {\n    g.add(box(0.42, 1.8, 0.02, mat(0x929c97, { metalness: 0.5, roughness: 0.45 }), sx, 0.95, 0.26));\n    g.add(box(0.02, 0.18, 0.04, mat(0x222222), sx * 0.2, 0.95, 0.28));\n  }\n  g.add(box(0.7, 0.1, 0.01, mat(0xeeeeee), 0, 1.65, 0.27));\n  return g;\n}\nfunction locker(p) {\n  const g = new THREE.Group();\n  const body = mat(p.color || 0x2f5f86, { metalness: 0.45, roughness: 0.55 });\n  g.add(box(1.8, 1.9, 0.5, mat(0x23262a, { roughness: 0.8 }), 0, 0.95, -0.02));\n  for (let i = 0; i < 4; i++) {\n    const x = -0.675 + i * 0.45, open = Math.random() < 0.18;\n    const door = box(0.42, 1.78, 0.03, body, 0, 0, 0);\n    const pivot = new THREE.Group(); pivot.position.set(x - 0.21, 0.95, 0.25);\n    door.position.set(0.21, 0, 0); pivot.add(door);\n    if (open) pivot.rotation.y = -1.1 - Math.random() * 0.5;\n    for (let v = 0; v < 4; v++) door.add(box(0.26, 0.015, 0.035, mat(0x111111), 0, 0.7 - v * 0.05, 0.0));\n    door.add(box(0.03, 0.12, 0.05, mat(0xbbbbbb, { metalness: 0.9, roughness: 0.3 }), 0.14, -0.1, 0.02));\n    g.add(pivot);\n  }\n  return g;\n}\nfunction bench() {\n  const g = new THREE.Group();\n  g.add(box(1.6, 0.06, 0.42, mat(0x6b5a45, { roughness: 0.9 }), 0, 0.46, 0));\n  for (const sx of [-0.7, 0.7]) g.add(box(0.06, 0.46, 0.4, mat(0x2a2a2a, { metalness: 0.7 }), sx, 0.23, 0));\n  return g;\n}\nfunction wetsign() {\n  const g = new THREE.Group();\n  const yel = mat(0xe8c100, { roughness: 0.4 });\n  const lab = new THREE.MeshBasicMaterial({ map: geo('wetlab', () => makeLabel('주의\\n미끄럼')) });\n  for (const s of [-1, 1]) {\n    const m = new THREE.Mesh(geo('wetp', () => new THREE.PlaneGeometry(0.4, 0.62)), s > 0 ? lab : yel);\n    m.position.set(0, 0.31, s * 0.1); m.rotation.x = -s * 0.22; if (s < 0) m.rotation.y = Math.PI; g.add(m);\n  }\n  return g;\n}\nfunction decal(p) {\n  const tex = geo('decal_' + p.kind, () => makeDecal(p.kind));\n  const m = new THREE.Mesh(geo('decalg', () => new THREE.PlaneGeometry(1, 1)),\n    mat(0xffffff, { map: tex, transparent: true, depthWrite: false, polygonOffset: true, polygonOffsetFactor: -2, roughness: p.kind === 'puddle' ? 0.05 : 0.9, metalness: p.kind === 'puddle' ? 0.6 : 0 }));\n  m.rotation.x = -Math.PI / 2; m.position.y = 0.012; m.scale.set(p.size || 1.5, p.size || 1.5, 1); m.receiveShadow = true;\n  return m;\n}\n\n// 회의 테이블: 둥근 금속 테이블 + 가운데 빨간 긴급 버튼\nfunction table() {\n  const g = new THREE.Group();\n  const top = mat(0x3b3f44, { metalness: 0.7, roughness: 0.35 }), edge = mat(0xc9a227, { metalness: 0.8, roughness: 0.3 });\n  g.add(cyl(1.5, 0.1, top, 0, 0.8, 0, 0, 0, 36));\n  g.add(cyl(1.53, 0.05, edge, 0, 0.77, 0, 0, 0, 36));\n  g.add(cyl(0.45, 0.78, mat(0x25282c, { metalness: 0.6, roughness: 0.5 }), 0, 0.39, 0, 0, 0, 20));\n  g.add(cyl(0.9, 0.06, mat(0x25282c, { metalness: 0.6 }), 0, 0.03, 0, 0, 0, 24));\n  g.add(cyl(0.32, 0.05, mat(0x1a1a1a, { metalness: 0.5 }), 0, 0.88, 0, 0, 0, 24));            // 버튼 받침\n  const btnMat = new THREE.MeshStandardMaterial({ color: 0xd01818, emissive: 0xff1010, emissiveIntensity: 1.2, roughness: 0.3 });\n  const btn = new THREE.Mesh(geo('btn', () => new THREE.CylinderGeometry(0.22, 0.24, 0.1, 24)), btnMat); btn.position.y = 0.96; g.add(btn);\n  const halo = new THREE.Sprite(new THREE.SpriteMaterial({ map: geo('glowred', () => makeGlow('255,40,30')), transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, opacity: 0.8 }));\n  halo.scale.set(1.9, 1.9, 1); halo.position.y = 1.0; g.add(halo);\n  g.userData.pulse = halo; g.userData.btn = btnMat;\n  for (let i = 0; i < 8; i++) {                                                                // 탁자 위 서류/컵 (장식)\n    const a = (i / 8) * Math.PI * 2 + 0.3;\n    if (i % 3 === 0) g.add(box(0.22, 0.012, 0.3, mat(0xe9e4cf, { roughness: 1 }), Math.cos(a) * 1.0, 0.865, Math.sin(a) * 1.0));\n    else g.add(cyl(0.05, 0.1, mat(i % 2 ? 0x8a2f2f : 0x2f5f86), Math.cos(a) * 1.05, 0.91, Math.sin(a) * 1.05, 0, 0, 10));\n  }\n  return g;\n}\nfunction chair() {\n  const g = new THREE.Group();\n  const m = mat(0x3a3f45, { metalness: 0.5, roughness: 0.6 }), cush = mat(0x6e2d2d, { roughness: 0.95 });\n  g.add(box(0.5, 0.07, 0.5, cush, 0, 0.48, 0));\n  g.add(box(0.5, 0.5, 0.06, cush, 0, 0.78, 0.23));\n  for (const sx of [-0.2, 0.2]) for (const sz of [-0.2, 0.2]) g.add(box(0.04, 0.46, 0.04, m, sx, 0.23, sz));\n  return g;\n}\n// 미션 단말기: 벽에 붙는 콘솔. nx,nz = 방 안쪽을 향한 방향\nexport function makeStation(t, label) {\n  const g = new THREE.Group();\n  const body = mat(0x2b2f33, { metalness: 0.6, roughness: 0.5 });\n  g.add(box(0.95, 1.3, 0.22, body, 0, 1.0, 0));\n  g.add(box(1.0, 0.08, 0.26, mat(0x14161a), 0, 1.68, 0));\n  const lab = new THREE.MeshBasicMaterial({ map: makeLabel(label, '#e8c547', '#201800', 256, 128, 'bold 34px \"Malgun Gothic\", Arial') });\n  const scr = new THREE.Mesh(geo('scr', () => new THREE.PlaneGeometry(0.8, 0.4)), lab); scr.position.set(0, 1.3, 0.115); g.add(scr);\n  const pad = mat(0x1a1d20, { roughness: 0.6 });\n  g.add(box(0.8, 0.34, 0.03, pad, 0, 0.9, 0.12));\n  for (let i = 0; i < 6; i++) g.add(box(0.1, 0.07, 0.04, mat(i % 3 === 0 ? 0xcc3b2f : 0x3f4a52), -0.25 + (i % 3) * 0.25, 0.96 - Math.floor(i / 3) * 0.12, 0.13));\n  // 위에 떠 있는 '!' 표시 (내게 배정된 미션일 때만 보임)\n  const mk = new THREE.Sprite(new THREE.SpriteMaterial({ map: geo('mark', () => makeLabel('!', '#ffd21f', '#1a1200', 64, 64, 'bold 52px Arial')), transparent: true, depthTest: false }));\n  mk.scale.set(0.5, 0.5, 1); mk.position.set(0, 2.15, 0.1); mk.visible = false; mk.renderOrder = 10; g.add(mk);\n  const halo = new THREE.Sprite(new THREE.SpriteMaterial({ map: geo('glowy', () => makeGlow('255,210,50')), transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, opacity: 0.0 }));\n  halo.scale.set(2.2, 2.2, 1); halo.position.set(0, 1.35, 0.4); g.add(halo);\n  g.position.set(t.x - t.nx * 0.28, 0, t.z - t.nz * 0.28);   // 벽에 가깝게\n  g.rotation.y = Math.atan2(t.nx, t.nz);                       // 앞면(+z)이 방 안쪽을 향하게\n  g.userData = { mark: mk, halo, screen: scr, lab };\n  return g;\n}\n\nconst PROPS = { table, chair, car, cone, trash, bed, gurney, wheelchair, cabinet, locker, bench, wetsign, decal };\nexport function makeProp(p) {\n  const f = PROPS[p.type];\n  if (!f) return null;\n  const g = f(p);\n  g.position.x += p.x; g.position.z += p.z;\n  if (p.type !== 'decal') g.rotation.y += p.ry || 0; else g.rotation.y = p.ry || 0;\n  return g;\n}\n\n// ───────── 아이템 ─────────\nexport const ITEM_INFO = {\n  medkit: { name: '구급상자', glow: '70,255,130', hint: '체력 회복 (H)' },\n  pistol: { name: '권총', glow: '255,205,90', hint: '좌클릭 발사' },\n  ammo: { name: '탄약', glow: '255,170,60', hint: '권총 탄 +6' },\n  drink: { name: '에너지드링크', glow: '80,205,255', hint: '잠깐 빨라짐 (G)' },\n};\n\nexport function makePistolModel() {\n  const g = new THREE.Group(), R = buildRevolver();\n  const mats = {\n    steel: mat(0x2b2f35, { metalness: 0.9, roughness: 0.3 }),\n    steelHi: mat(0x8d949c, { metalness: 0.95, roughness: 0.22 }),\n    brass: mat(0xc8a24a, { metalness: 0.9, roughness: 0.28 }),\n    wood: mat(0x5a3418, { roughness: 0.55 }),\n    black: mat(0x0b0b0d, { roughness: 0.8 }),\n  };\n  for (const k of Object.keys(R)) {\n    if (!R[k]) continue;\n    if (!GUN_GEO[k]) GUN_GEO[k] = toGeometry(THREE, R[k]);\n    g.add(new THREE.Mesh(GUN_GEO[k], mats[k]));\n  }\n  return g;\n}\nconst GUN_GEO = {};\n\nfunction itemModel(type) {\n  const g = new THREE.Group();\n  if (type === 'medkit') {\n    g.add(box(0.36, 0.26, 0.15, mat(0xf2f2ee, { roughness: 0.5 }), 0, 0.13, 0));\n    g.add(box(0.2, 0.05, 0.16, mat(0xcc1c1c, { roughness: 0.5 }), 0, 0.13, 0), box(0.05, 0.2, 0.16, mat(0xcc1c1c, { roughness: 0.5 }), 0, 0.13, 0));\n    g.add(box(0.16, 0.04, 0.05, mat(0x888888, { metalness: 0.5 }), 0, 0.28, 0));\n  } else if (type === 'pistol') {\n    const p = makePistolModel(); p.scale.setScalar(1.7); p.position.y = 0.16; g.add(p);\n  } else if (type === 'ammo') {\n    g.add(box(0.3, 0.14, 0.2, mat(0x4d5a2c, { roughness: 0.7 }), 0, 0.07, 0));\n    g.add(box(0.3, 0.02, 0.2, mat(0x38421f), 0, 0.15, 0));\n    for (let i = 0; i < 4; i++) g.add(cyl(0.018, 0.1, mat(0xc9a227, { metalness: 0.9, roughness: 0.3 }), -0.1 + i * 0.066, 0.19, 0, 0, 0, 8));\n    g.add(box(0.12, 0.05, 0.002, mat(0xe8e0b0), 0, 0.08, 0.101));\n  } else {\n    const can = mat(0x1a8fd8, { metalness: 0.85, roughness: 0.25 });\n    g.add(cyl(0.05, 0.2, can, 0, 0.1, 0, 0, 0, 16));\n    g.add(cyl(0.052, 0.04, mat(0xc8ccd0, { metalness: 0.95, roughness: 0.25 }), 0, 0.21, 0, 0, 0, 16));\n    g.add(cyl(0.052, 0.025, mat(0xc8ccd0, { metalness: 0.95, roughness: 0.25 }), 0, 0.005, 0, 0, 0, 16));\n    g.add(cyl(0.0505, 0.07, mat(0xffe600, { metalness: 0.5, roughness: 0.4 }), 0, 0.1, 0, 0, 0, 16));\n    g.scale.setScalar(1.35);\n  }\n  return g;\n}\n\n// 바닥에서 살짝 떠서 돌고 빛나는 아이템. 반환 객체의 update(t) 를 매 프레임 호출.\nexport function makeItem(it) {\n  const info = ITEM_INFO[it.type];\n  const root = new THREE.Group();\n  const body = itemModel(it.type);\n  const pivot = new THREE.Group(); pivot.add(body);\n  pivot.position.y = 0.45;\n  const glowTex = geo('glow' + info.glow, () => makeGlow(info.glow));\n  const halo = new THREE.Sprite(new THREE.SpriteMaterial({ map: glowTex, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, opacity: 0.85 }));\n  halo.scale.set(1.5, 1.5, 1); halo.position.y = 0.5;\n  const floor = new THREE.Mesh(geo('ring', () => new THREE.CircleGeometry(0.5, 24)),\n    new THREE.MeshBasicMaterial({ map: glowTex, transparent: true, depthWrite: false, blending: THREE.AdditiveBlending, opacity: 0.6 }));\n  floor.rotation.x = -Math.PI / 2; floor.position.y = 0.02;\n  root.add(floor, halo, pivot);   // (실제 조명은 성능 때문에 쓰지 않고 빛무리 스프라이트만)\n  root.position.set(it.x, 0, it.z);\n  const ph = (it.id * 1.7) % 6.28;\n  return {\n    id: it.id, type: it.type, group: root,\n    update(t) { pivot.rotation.y = t * 1.6 + ph; pivot.position.y = 0.45 + Math.sin(t * 2.2 + ph) * 0.07; halo.material.opacity = 0.65 + Math.sin(t * 3 + ph) * 0.2; },\n  };\n}\n", "/js/textures.js": "// 이미지 파일 없이 캔버스로 직접 그리는 백룸 질감들 (벽지/카펫/천장). 외부 에셋이 필요 없습니다.\nimport * as THREE from 'three';\n\nfunction canvas(size) {\n  const c = document.createElement('canvas');\n  c.width = c.height = size;\n  return c;\n}\n\nfunction noiseLayer(ctx, size, amount, bias = 0) {\n  const img = ctx.getImageData(0, 0, size, size);\n  const d = img.data;\n  for (let i = 0; i < d.length; i += 4) {\n    const n = (Math.random() - 0.5) * amount + bias;\n    d[i] += n; d[i + 1] += n; d[i + 2] += n * 0.8;\n  }\n  ctx.putImageData(img, 0, 0);\n}\n\nfunction toTexture(c, srgb = true) {\n  const t = new THREE.CanvasTexture(c);\n  t.wrapS = t.wrapT = THREE.RepeatWrapping;\n  t.anisotropy = 8;\n  if (srgb) t.colorSpace = THREE.SRGBColorSpace;\n  return t;\n}\n\n// 누런 벽지: 세로 줄무늬 + 얼룩 + 물 번짐\nexport function makeWallpaper() {\n  const S = 512, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#c9b552'; g.fillRect(0, 0, S, S);\n  for (let x = 0; x < S; x += 32) {          // 세로 무늬\n    g.fillStyle = 'rgba(120,98,30,0.16)'; g.fillRect(x, 0, 6, S);\n    g.fillStyle = 'rgba(255,240,170,0.10)'; g.fillRect(x + 14, 0, 3, S);\n  }\n  for (let y = 0; y < S; y += 64) {          // 은은한 마름모 문양\n    for (let x = 0; x < S; x += 64) {\n      g.fillStyle = 'rgba(110,88,25,0.10)';\n      g.beginPath(); g.moveTo(x + 32, y + 12); g.lineTo(x + 44, y + 32); g.lineTo(x + 32, y + 52); g.lineTo(x + 20, y + 32); g.closePath(); g.fill();\n    }\n  }\n  for (let i = 0; i < 26; i++) {              // 습기 얼룩\n    const x = Math.random() * S, y = Math.random() * S, r = 20 + Math.random() * 70;\n    const gr = g.createRadialGradient(x, y, 0, x, y, r);\n    gr.addColorStop(0, 'rgba(90,70,15,0.16)'); gr.addColorStop(1, 'rgba(90,70,15,0)');\n    g.fillStyle = gr; g.fillRect(x - r, y - r, r * 2, r * 2);\n  }\n  for (let i = 0; i < 14; i++) {              // 위에서 흘러내린 물자국\n    const x = Math.random() * S, w = 2 + Math.random() * 5, h = 80 + Math.random() * 300;\n    const gr = g.createLinearGradient(0, 0, 0, h);\n    gr.addColorStop(0, 'rgba(80,60,10,0.22)'); gr.addColorStop(1, 'rgba(80,60,10,0)');\n    g.fillStyle = gr; g.fillRect(x, 0, w, h);\n  }\n  noiseLayer(g, S, 16);\n  return toTexture(g.canvas);\n}\n\n// 눅눅한 카펫 + 울퉁불퉁 범프\nexport function makeCarpet() {\n  const S = 512, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#8d7d3c'; g.fillRect(0, 0, S, S);\n  for (let i = 0; i < 9000; i++) {\n    const x = Math.random() * S, y = Math.random() * S;\n    g.fillStyle = Math.random() < 0.5 ? 'rgba(60,48,12,0.22)' : 'rgba(190,170,90,0.18)';\n    g.fillRect(x, y, 2, 2);\n  }\n  for (let i = 0; i < 18; i++) {               // 곰팡이/물 얼룩\n    const x = Math.random() * S, y = Math.random() * S, r = 30 + Math.random() * 90;\n    const gr = g.createRadialGradient(x, y, 0, x, y, r);\n    gr.addColorStop(0, 'rgba(50,40,8,0.28)'); gr.addColorStop(1, 'rgba(50,40,8,0)');\n    g.fillStyle = gr; g.fillRect(x - r, y - r, r * 2, r * 2);\n  }\n  noiseLayer(g, S, 26);\n  return toTexture(g.canvas);\n}\n\nexport function makeCarpetBump() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#808080'; g.fillRect(0, 0, S, S);\n  for (let i = 0; i < 7000; i++) {\n    const v = 90 + Math.random() * 100 | 0;\n    g.fillStyle = `rgb(${v},${v},${v})`;\n    g.fillRect(Math.random() * S, Math.random() * S, 2, 2);\n  }\n  return toTexture(g.canvas, false);\n}\n\n// 흡음 천장 타일 (2x2 격자)\nexport function makeCeiling() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#cfc59a'; g.fillRect(0, 0, S, S);\n  for (let i = 0; i < 1800; i++) {\n    g.fillStyle = Math.random() < 0.5 ? 'rgba(90,80,40,0.35)' : 'rgba(255,250,210,0.3)';\n    g.fillRect(Math.random() * S, Math.random() * S, 2, 2);\n  }\n  g.strokeStyle = 'rgba(60,52,22,0.9)'; g.lineWidth = 4;\n  g.strokeRect(0, 0, S, S); g.beginPath(); g.moveTo(S / 2, 0); g.lineTo(S / 2, S); g.moveTo(0, S / 2); g.lineTo(S, S / 2); g.stroke();\n  noiseLayer(g, S, 14);\n  return toTexture(g.canvas);\n}\n\n// 비상구 표지판\nexport function makeExitSign() {\n  const c = document.createElement('canvas'); c.width = 256; c.height = 96;\n  const g = c.getContext('2d');\n  g.fillStyle = '#0b2'; g.fillRect(0, 0, 256, 96);\n  g.fillStyle = '#eaffea'; g.font = 'bold 58px Arial, sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle';\n  g.fillText('EXIT', 128, 52);\n  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; return t;\n}\n\n// 괴물 얼굴: 창백하게 말라붙은 피부 + 핏줄 + 움푹 꺼진 검은 눈구멍 (입은 3D 로 따로 만듦)\nexport function makeMonsterFace() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  const sk = g.createRadialGradient(128, 110, 20, 128, 128, 140);\n  sk.addColorStop(0, '#e2ddcd'); sk.addColorStop(1, '#8f8a78');\n  g.fillStyle = sk; g.fillRect(0, 0, S, S);\n  noiseLayer(g, S, 34);\n  g.strokeStyle = 'rgba(70,20,20,0.35)'; g.lineWidth = 1.4;               // 핏줄\n  for (let i = 0; i < 26; i++) {\n    let x = Math.random() * S, y = Math.random() * S; g.beginPath(); g.moveTo(x, y);\n    for (let k = 0; k < 6; k++) { x += (Math.random() - 0.5) * 34; y += (Math.random() - 0.5) * 34; g.lineTo(x, y); }\n    g.stroke();\n  }\n  for (const sx of [-1, 1]) {                                              // 눈구멍\n    const ex = 128 + sx * 46, ey = 96;\n    const gr = g.createRadialGradient(ex, ey, 4, ex, ey, 40);\n    gr.addColorStop(0, '#000'); gr.addColorStop(0.7, 'rgba(10,0,0,0.95)'); gr.addColorStop(1, 'rgba(10,0,0,0)');\n    g.fillStyle = gr; g.beginPath(); g.ellipse(ex, ey, 34, 44, sx * 0.25, 0, Math.PI * 2); g.fill();\n  }\n  g.fillStyle = 'rgba(30,10,10,0.55)';                                      // 코 구멍\n  g.beginPath(); g.ellipse(120, 150, 3, 7, 0, 0, Math.PI * 2); g.fill(); g.beginPath(); g.ellipse(136, 150, 3, 7, 0, 0, Math.PI * 2); g.fill();\n  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; return t;\n}\n\n// 눈에서 번지는 붉은 빛(가산 합성 스프라이트용)\nexport function makeGlow(rgb = '255,50,25') {\n  const c = canvas(64), g = c.getContext('2d');\n  const gr = g.createRadialGradient(32, 32, 0, 32, 32, 32);\n  gr.addColorStop(0, `rgba(${rgb},1)`); gr.addColorStop(0.35, `rgba(${rgb},0.45)`); gr.addColorStop(1, `rgba(${rgb},0)`);\n  g.fillStyle = gr; g.fillRect(0, 0, 64, 64);\n  return new THREE.CanvasTexture(c);\n}\n\nexport function makeNameSprite(text, color = '#ffffff') {\n  const c = document.createElement('canvas'); c.width = 256; c.height = 64;\n  const g = c.getContext('2d');\n  g.font = 'bold 34px \"Malgun Gothic\", Arial, sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle';\n  g.lineWidth = 7; g.strokeStyle = 'rgba(0,0,0,0.85)'; g.strokeText(text, 128, 34);\n  g.fillStyle = color; g.fillText(text, 128, 34);\n  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace;\n  const m = new THREE.SpriteMaterial({ map: t, transparent: true, depthWrite: false });\n  const s = new THREE.Sprite(m); s.scale.set(1.3, 0.325, 1);\n  return s;\n}\n\n// ───────────────────────── 테마별 질감 (v3) ─────────────────────────\nconst rnd = (a, b) => a + Math.random() * (b - a);\nfunction blobs(g, S, n, rMin, rMax, rgb, aMax) {\n  for (let i = 0; i < n; i++) {\n    const x = Math.random() * S, y = Math.random() * S, r = rnd(rMin, rMax);\n    const gr = g.createRadialGradient(x, y, 0, x, y, r);\n    gr.addColorStop(0, `rgba(${rgb},${rnd(aMax * 0.4, aMax)})`); gr.addColorStop(1, `rgba(${rgb},0)`);\n    g.fillStyle = gr; g.fillRect(x - r, y - r, r * 2, r * 2);\n  }\n}\nfunction drips(g, S, n, rgb, aMax, hMax = 320) {\n  for (let i = 0; i < n; i++) {\n    const x = Math.random() * S, w = rnd(2, 6), h = rnd(60, hMax), y = rnd(0, S * 0.5);\n    const gr = g.createLinearGradient(0, y, 0, y + h);\n    gr.addColorStop(0, `rgba(${rgb},${aMax})`); gr.addColorStop(1, `rgba(${rgb},0)`);\n    g.fillStyle = gr; g.fillRect(x, y, w, h);\n  }\n}\nfunction cracks(g, S, n, rgb = '20,20,20', a = 0.5) {\n  g.strokeStyle = `rgba(${rgb},${a})`; g.lineWidth = 1.3;\n  for (let i = 0; i < n; i++) {\n    let x = Math.random() * S, y = Math.random() * S; g.beginPath(); g.moveTo(x, y);\n    for (let k = 0; k < 9; k++) { x += rnd(-22, 22); y += rnd(4, 26); g.lineTo(x, y); }\n    g.stroke();\n  }\n}\n\n// 거친 콘크리트 벽 (거푸집 이음선 + 물때 + 균열)\nexport function makeConcreteWall(extra) {\n  const S = 512, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#7b7d79'; g.fillRect(0, 0, S, S);\n  blobs(g, S, 40, 30, 120, '60,62,58', 0.22);\n  blobs(g, S, 22, 30, 90, '150,152,146', 0.16);\n  g.strokeStyle = 'rgba(30,30,28,0.35)'; g.lineWidth = 2;                     // 거푸집 이음선\n  g.strokeRect(0, 0, S, S); g.beginPath(); g.moveTo(0, S / 2); g.lineTo(S, S / 2); g.stroke();\n  g.fillStyle = 'rgba(25,25,22,0.45)';                                       // 타이홀\n  for (const [x, y] of [[64, 64], [448, 64], [64, 320], [448, 320]]) { g.beginPath(); g.arc(x, y, 5, 0, 7); g.fill(); }\n  drips(g, S, 18, '35,38,30', 0.35);\n  cracks(g, S, 4);\n  noiseLayer(g, S, 40);\n  if (extra) extra(g, S);\n  return toTexture(g.canvas);\n}\n// 아랫단은 노랑/검정 안전 줄무늬를 두른 주차장 벽\nexport function makeGarageWall() {\n  return makeConcreteWall((g, S) => {\n    g.fillStyle = '#d4b012'; g.fillRect(0, S - 40, S, 40);\n    g.fillStyle = '#161616';\n    for (let x = -40; x < S + 40; x += 48) { g.beginPath(); g.moveTo(x, S); g.lineTo(x + 24, S); g.lineTo(x + 44, S - 40); g.lineTo(x + 20, S - 40); g.closePath(); g.fill(); }\n    g.fillStyle = 'rgba(0,0,0,0.25)'; g.fillRect(0, S - 44, S, 4);\n  });\n}\n// 주차장 바닥: 아스팔트 + 노란 주차선 + 기름/타이어 자국\nexport function makeAsphalt() {\n  const S = 512, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#3c3d3f'; g.fillRect(0, 0, S, S);\n  for (let i = 0; i < 6000; i++) { g.fillStyle = Math.random() < 0.5 ? 'rgba(10,10,10,0.35)' : 'rgba(170,170,170,0.18)'; g.fillRect(Math.random() * S, Math.random() * S, 2, 2); }\n  blobs(g, S, 18, 30, 110, '10,10,10', 0.3);\n  blobs(g, S, 4, 20, 50, '40,28,10', 0.35);                                  // 기름\n  g.fillStyle = 'rgba(215,190,30,0.85)'; g.fillRect(0, 0, 10, S * 0.82);      // 주차선\n  g.fillStyle = 'rgba(0,0,0,0.25)'; g.fillRect(2, 0, 3, S * 0.82);\n  g.strokeStyle = 'rgba(10,10,10,0.32)'; g.lineWidth = 16;                    // 타이어 자국\n  g.beginPath(); g.moveTo(190, 0); g.bezierCurveTo(210, 180, 280, 300, 250, S); g.stroke();\n  cracks(g, S, 3, '10,10,10', 0.6);\n  noiseLayer(g, S, 30);\n  return toTexture(g.canvas);\n}\nexport function makeConcreteCeiling() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#5f615f'; g.fillRect(0, 0, S, S);\n  blobs(g, S, 20, 20, 70, '25,25,22', 0.3);\n  g.fillStyle = 'rgba(25,25,25,0.7)'; g.fillRect(0, S / 2 - 6, S, 12);        // 배관/보\n  g.fillStyle = 'rgba(120,120,115,0.35)'; g.fillRect(0, S / 2 - 6, S, 3);\n  noiseLayer(g, S, 36);\n  return toTexture(g.canvas);\n}\n\n// 타일: 줄눈 + 오염. cols = 한 변 타일 수\nfunction tiled(base, grout, cols, grime, S = 512) {\n  const c = canvas(S), g = c.getContext('2d'), n = S / cols;\n  g.fillStyle = grout; g.fillRect(0, 0, S, S);\n  for (let j = 0; j < cols; j++) for (let i = 0; i < cols; i++) {\n    const v = rnd(-14, 14);\n    const col = base.map((b) => Math.max(0, Math.min(255, b + v)));\n    g.fillStyle = `rgb(${col[0]},${col[1]},${col[2]})`; g.fillRect(i * n + 2, j * n + 2, n - 4, n - 4);\n    g.fillStyle = 'rgba(255,255,255,0.12)'; g.fillRect(i * n + 2, j * n + 2, n - 4, 3);\n  }\n  blobs(g, S, 26, 30, 110, grime, 0.26);\n  drips(g, S, 16, grime, 0.3);\n  noiseLayer(g, S, 18);\n  return g;\n}\nexport function makePoolWall() {\n  const g = tiled([150, 196, 200], '#6d7774', 16, '30,60,40');\n  const S = 512;                                                               // 곰팡이 얼룩 + 파란 띠\n  g.fillStyle = 'rgba(30,90,140,0.9)'; g.fillRect(0, S * 0.55, S, 22);\n  g.fillStyle = 'rgba(25,80,60,0.18)'; g.fillRect(0, S * 0.78, S, S * 0.22);\n  return toTexture(g.canvas);\n}\nexport function makePoolFloor() { return toTexture(tiled([196, 190, 168], '#5f625a', 8, '40,50,30').canvas); }\nexport function makePoolBottom() {\n  const g = tiled([110, 170, 185], '#476065', 16, '20,60,40'), S = 512;\n  g.fillStyle = '#12303a'; g.fillRect(0, S / 2 - 3, S, 6);                      // 레인 라인\n  return toTexture(g.canvas);\n}\nexport function makePoolCeiling() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#9aa6a2'; g.fillRect(0, 0, S, S);\n  g.strokeStyle = 'rgba(40,50,48,0.75)'; g.lineWidth = 6; g.strokeRect(0, 0, S, S);\n  blobs(g, S, 16, 20, 70, '40,70,50', 0.3);\n  drips(g, S, 6, '40,70,50', 0.25, 120);\n  noiseLayer(g, S, 20);\n  return toTexture(g.canvas);\n}\n// 물결/카우스틱 (스크롤하며 가산 합성)\nexport function makeCaustics() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#0a3040'; g.fillRect(0, 0, S, S);\n  g.globalCompositeOperation = 'lighter';\n  for (let i = 0; i < 90; i++) {\n    const x = Math.random() * S, y = Math.random() * S, r = rnd(10, 36);\n    g.strokeStyle = `rgba(120,230,230,${rnd(0.08, 0.22)})`; g.lineWidth = rnd(1, 3);\n    for (const ox of [-S, 0, S]) for (const oy of [-S, 0, S]) {\n      g.beginPath(); g.ellipse(x + ox, y + oy, r, r * rnd(0.5, 0.9), rnd(0, 3), 0, 7); g.stroke();\n    }\n  }\n  return toTexture(g.canvas);\n}\n\n// 병원: 연녹색 페인트 벽 + 아랫단 짙은 청록 + 몰딩 + 벗겨짐/물때\nexport function makeHospitalWall() {\n  const S = 512, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#a9bdab'; g.fillRect(0, 0, S, S);\n  g.fillStyle = '#4f726b'; g.fillRect(0, S * 0.62, S, S * 0.38);              // 아래 도색\n  g.fillStyle = '#d9dccf'; g.fillRect(0, S * 0.6, S, 8);                      // 몰딩\n  g.fillStyle = 'rgba(0,0,0,0.25)'; g.fillRect(0, S * 0.6 + 8, S, 4);\n  blobs(g, S, 30, 30, 110, '70,80,55', 0.25);\n  blobs(g, S, 14, 20, 60, '215,215,200', 0.3);                                 // 페인트 벗겨짐\n  drips(g, S, 14, '60,50,30', 0.3);\n  noiseLayer(g, S, 24);\n  return toTexture(g.canvas);\n}\nexport function makeHospitalFloor() {\n  const S = 512, c = canvas(S), g = c.getContext('2d'), n = S / 8;\n  for (let j = 0; j < 8; j++) for (let i = 0; i < 8; i++) { g.fillStyle = (i + j) % 2 ? '#aeb2a2' : '#7e8b82'; g.fillRect(i * n, j * n, n, n); }\n  g.strokeStyle = 'rgba(30,30,30,0.3)'; g.lineWidth = 2;\n  for (let i = 0; i <= 8; i++) { g.beginPath(); g.moveTo(i * n, 0); g.lineTo(i * n, S); g.moveTo(0, i * n); g.lineTo(S, i * n); g.stroke(); }\n  blobs(g, S, 26, 30, 110, '20,20,15', 0.28);                                  // 때\n  g.strokeStyle = 'rgba(15,15,15,0.3)'; g.lineWidth = 6;                       // 바퀴 자국\n  g.beginPath(); g.moveTo(90, 0); g.bezierCurveTo(120, 200, 40, 330, 80, S); g.stroke();\n  noiseLayer(g, S, 22);\n  return toTexture(g.canvas);\n}\nexport function makeHospitalCeiling() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#d4d6cd'; g.fillRect(0, 0, S, S);\n  for (let i = 0; i < 900; i++) { g.fillStyle = 'rgba(80,80,70,0.25)'; g.fillRect(Math.random() * S, Math.random() * S, 2, 2); }\n  g.strokeStyle = 'rgba(60,60,55,0.8)'; g.lineWidth = 4; g.strokeRect(0, 0, S, S);\n  blobs(g, S, 8, 20, 60, '110,90,40', 0.35);                                   // 누수 얼룩\n  noiseLayer(g, S, 12);\n  return toTexture(g.canvas);\n}\n\n// 바닥 데칼 (투명 배경)\nexport function makeDecal(kind) {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  if (kind === 'oil') {\n    for (let i = 0; i < 9; i++) { const x = rnd(70, 190), y = rnd(70, 190), r = rnd(20, 55); const gr = g.createRadialGradient(x, y, 0, x, y, r); gr.addColorStop(0, 'rgba(8,6,3,0.85)'); gr.addColorStop(0.7, 'rgba(20,14,6,0.45)'); gr.addColorStop(1, 'rgba(20,14,6,0)'); g.fillStyle = gr; g.fillRect(x - r, y - r, r * 2, r * 2); }\n  } else if (kind === 'blood') {\n    g.fillStyle = 'rgba(75,5,5,0.88)';\n    for (let i = 0; i < 12; i++) { g.beginPath(); g.ellipse(rnd(80, 176), rnd(80, 176), rnd(10, 38), rnd(8, 24), rnd(0, 3), 0, 7); g.fill(); }\n    g.lineWidth = 12; g.lineCap = 'round'; g.strokeStyle = 'rgba(70,4,4,0.85)';        // 끌린 자국\n    g.beginPath(); g.moveTo(128, 120); g.bezierCurveTo(150, 170, 90, 210, 120, 250); g.stroke();\n    for (let i = 0; i < 26; i++) { g.beginPath(); g.arc(rnd(30, 226), rnd(30, 226), rnd(1.5, 5), 0, 7); g.fill(); }\n  } else if (kind === 'puddle') {\n    const gr = g.createRadialGradient(128, 128, 5, 128, 128, 120); gr.addColorStop(0, 'rgba(30,80,95,0.8)'); gr.addColorStop(0.8, 'rgba(30,70,85,0.55)'); gr.addColorStop(1, 'rgba(30,70,85,0)');\n    g.fillStyle = gr; g.beginPath(); g.ellipse(128, 128, 115, rnd(70, 105), rnd(0, 3), 0, 7); g.fill();\n    g.strokeStyle = 'rgba(200,240,245,0.35)'; g.lineWidth = 2; g.beginPath(); g.ellipse(110, 112, 40, 18, 0.5, 0, 4.5); g.stroke();\n  } else {\n    blobs(g, S, 6, 30, 80, '60,45,10', 0.5);\n  }\n  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; return t;\n}\n\n// 아이템/소품용 작은 라벨 (표지판 등)\nexport function makeLabel(text, bg = '#d8b400', fg = '#111', w = 256, h = 128, font = 'bold 40px \"Malgun Gothic\", Arial') {\n  const c = document.createElement('canvas'); c.width = w; c.height = h;\n  const g = c.getContext('2d'); g.fillStyle = bg; g.fillRect(0, 0, w, h);\n  g.strokeStyle = fg; g.lineWidth = 6; g.strokeRect(5, 5, w - 10, h - 10);\n  g.fillStyle = fg; g.font = font; g.textAlign = 'center'; g.textBaseline = 'middle';\n  const lines = String(text).split('\\n');\n  lines.forEach((l, i) => g.fillText(l, w / 2, h / 2 + (i - (lines.length - 1) / 2) * 46));\n  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; return t;\n}\n", "/js/world.js": "// 맵 데이터(layout) → 실제 3D 장면. 밝기/안개 같은 분위기 값은 TUNE 에서 바로 조절할 수 있어요.\nimport * as THREE from 'three';\nimport { CS, buildGrid, resolveCollision } from './mapgen.js';\nimport { makeWallpaper, makeCarpet, makeCarpetBump, makeCeiling, makeExitSign, makeConcreteWall, makeGarageWall, makeAsphalt, makeConcreteCeiling,\n  makePoolWall, makePoolFloor, makePoolBottom, makePoolCeiling, makeCaustics, makeHospitalWall, makeHospitalFloor, makeHospitalCeiling } from './textures.js';\nimport { makeProp, makeItem, makeStation } from './props.js';\nimport { TASKS } from './minigames.js';\n\nexport const TUNE = {\n  hemi: 1.05,          // 전체 기본 밝기 (올리면 밝아짐)\n  panelLight: 34,      // 천장 조명 한 개의 세기\n  poolSize: 7,         // 실제 빛을 내는 조명 개수 (가까운 순서대로 배정)\n  flash: 130,          // 손전등 세기\n  fogColor: 0x4a3f19,\n  fogDensity: 0.034,\n  exposure: 0.95,\n};\n\n// 테마별 분위기 (색·안개·조명). 맵 모양은 mapgen.js 의 THEMES 에 있어요.\nexport const VIS = {\n  backrooms: { light: [1, 0.97, 0.82], pointColor: 0xfff0c0, pointI: 34, pointDist: 13, fog: 0x4a3f19, fogD: 0.034, hemi: 1.05, sky: 0xfff1b0, ground: 0x6b5a22, bg: 0x0a0803, exposure: 0.95, base: 0x4b3a1c },\n  parking:   { light: [0.84, 0.92, 1], pointColor: 0xdbe6ff, pointI: 30, pointDist: 12, fog: 0x1d2025, fogD: 0.038, hemi: 0.95, sky: 0xc4cfe0, ground: 0x2b2d31, bg: 0x050608, exposure: 1.0, base: 0x2a2a2a },\n  pool:      { light: [0.78, 1, 1], pointColor: 0xc8f4ff, pointI: 62, pointDist: 17, fog: 0x1f4850, fogD: 0.026, hemi: 1.0, sky: 0xbfe8ee, ground: 0x1f4248, bg: 0x04100f, exposure: 1.0, base: 0x2f4f55 },\n  hospital:  { light: [0.9, 1, 0.9], pointColor: 0xe4ffe8, pointI: 30, pointDist: 12, fog: 0x232d27, fogD: 0.04, hemi: 0.95, sky: 0xd8f0dc, ground: 0x2c3a30, bg: 0x040706, exposure: 1.0, base: 0x2f4a45 },\n};\n\n// 벽 상자들을 하나의 메시로 합침 (세로 면만, UV 는 월드 좌표 기반이라 늘어나지 않음)\nfunction buildWallGeometry(boxes, H, tile = 3.0, inflate = 0) {\n  const pos = [], nor = [], uv = [], idx = [];\n  let v = 0;\n  const quad = (p, n, uvs) => {\n    for (const q of p) pos.push(q[0], q[1], q[2]);\n    for (let i = 0; i < 4; i++) nor.push(n[0], n[1], n[2]);\n    for (const u of uvs) uv.push(u[0], u[1]);\n    idx.push(v, v + 1, v + 2, v, v + 2, v + 3);\n    v += 4;\n  };\n  for (const b of boxes) {\n    const x0 = b.x0 - inflate, x1 = b.x1 + inflate, z0 = b.z0 - inflate, z1 = b.z1 + inflate, h = H, t = tile;\n    quad([[x1, 0, z1], [x1, 0, z0], [x1, h, z0], [x1, h, z1]], [1, 0, 0], [[-z1 / t, 0], [-z0 / t, 0], [-z0 / t, h / t], [-z1 / t, h / t]]);\n    quad([[x0, 0, z0], [x0, 0, z1], [x0, h, z1], [x0, h, z0]], [-1, 0, 0], [[z0 / t, 0], [z1 / t, 0], [z1 / t, h / t], [z0 / t, h / t]]);\n    quad([[x0, 0, z1], [x1, 0, z1], [x1, h, z1], [x0, h, z1]], [0, 0, 1], [[x0 / t, 0], [x1 / t, 0], [x1 / t, h / t], [x0 / t, h / t]]);\n    quad([[x1, 0, z0], [x0, 0, z0], [x0, h, z0], [x1, h, z0]], [0, 0, -1], [[-x1 / t, 0], [-x0 / t, 0], [-x0 / t, h / t], [-x1 / t, h / t]]);\n  }\n  const g = new THREE.BufferGeometry();\n  g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));\n  g.setAttribute('normal', new THREE.Float32BufferAttribute(nor, 3));\n  g.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2));\n  g.setIndex(idx);\n  return g;\n}\n\nfunction flickerValue(t, phase) {\n  // 대부분 켜져 있다가 가끔 툭툭 꺼지는 형광등\n  const a = Math.sin(t * 1.3 + phase) * Math.sin(t * 7.1 + phase * 2.3);\n  const burst = Math.sin(t * 23 + phase * 5.7) > 0.2 ? 1 : 0.12;\n  return a > 0.55 ? burst : 1;\n}\n\n// 바닥/천장용 사각형 (UV 를 월드 좌표 기준으로 만들어 어디서든 타일 크기가 같음)\nfunction flatRect(x0, z0, x1, z1, y, tile, material, up = true) {\n  const g = new THREE.PlaneGeometry(x1 - x0, z1 - z0);\n  const uv = g.attributes.uv, pos = g.attributes.position;\n  for (let i = 0; i < uv.count; i++) uv.setXY(i, (x0 + pos.getX(i) + (x1 - x0) / 2) / tile, (z0 + (z1 - z0) / 2 - pos.getY(i)) / tile);\n  const m = new THREE.Mesh(g, material);\n  m.rotation.x = up ? -Math.PI / 2 : Math.PI / 2; m.position.set((x0 + x1) / 2, y, (z0 + z1) / 2);\n  m.receiveShadow = true; return m;\n}\n// 사각형에서 구멍(수영장)들을 뺀 나머지 조각들\nfunction carve(rect, holes) {\n  let list = [rect];\n  for (const h of holes) {\n    const out = [];\n    for (const r of list) {\n      if (h.x1 <= r.x0 || h.x0 >= r.x1 || h.z1 <= r.z0 || h.z0 >= r.z1) { out.push(r); continue; }\n      if (h.z0 > r.z0) out.push({ x0: r.x0, x1: r.x1, z0: r.z0, z1: h.z0 });\n      if (h.z1 < r.z1) out.push({ x0: r.x0, x1: r.x1, z0: h.z1, z1: r.z1 });\n      const a = Math.max(r.z0, h.z0), b = Math.min(r.z1, h.z1);\n      if (h.x0 > r.x0) out.push({ x0: r.x0, x1: h.x0, z0: a, z1: b });\n      if (h.x1 < r.x1) out.push({ x0: h.x1, x1: r.x1, z0: a, z1: b });\n    }\n    list = out;\n  }\n  return list;\n}\n\nexport class World {\n  constructor(scene, layout) {\n    this.scene = scene;\n    this.L = layout;\n    this.grid = buildGrid(layout);\n    this.root = new THREE.Group();\n    scene.add(this.root);\n    this.time = 0;\n    this.fuseObjs = [];\n    this.exitObj = null;\n    this.exitOpenT = 0;\n    this.exitOpen = false;\n    this.poolTimer = 0;\n    this.H = layout.wallH || 3.1;\n    this.vis = VIS[layout.theme] || VIS.backrooms;\n    this.items = new Map();\n    this.stations = new Map();\n    this.pulsers = [];\n    this.waterTex = null;\n    this.build();\n  }\n\n  build() {\n    const L = this.L, W = L.width, D = L.depth;\n    const disposables = (this.disposables = []);\n\n    const H = this.H, V = this.vis, theme = L.theme || 'backrooms';\n    const holes = (L.pools || []).map((p) => ({ x0: p.x0, z0: p.z0, x1: p.x1, z1: p.z1 }));\n\n    // 벽 / 바닥 / 천장 질감 (테마별)\n    let wallTex, floorTex, bump = null, ceilTex, floorTile = 2.6, ceilTile = 2.4, wallTile = 3.0, bumpScale = 0;\n    if (theme === 'parking') { wallTex = makeGarageWall(); floorTex = makeAsphalt(); ceilTex = makeConcreteCeiling(); floorTile = 3.0; ceilTile = 3.0; wallTile = H; }\n    else if (theme === 'pool') { wallTex = makePoolWall(); floorTex = makePoolFloor(); ceilTex = makePoolCeiling(); floorTile = 3.2; ceilTile = 3.0; wallTile = H; }\n    else if (theme === 'hospital') { wallTex = makeHospitalWall(); floorTex = makeHospitalFloor(); ceilTex = makeHospitalCeiling(); floorTile = 3.0; ceilTile = 2.6; wallTile = H; }\n    else { wallTex = makeWallpaper(); floorTex = makeCarpet(); bump = makeCarpetBump(); ceilTex = makeCeiling(); bumpScale = 1.6; }\n    wallTex.repeat.set(1, 1);\n    const wallMat = new THREE.MeshStandardMaterial({ map: wallTex, roughness: theme === 'pool' ? 0.5 : 0.93, metalness: 0 });\n    const walls = new THREE.Mesh(buildWallGeometry(L.boxes, H, wallTile), wallMat);\n    walls.castShadow = true; walls.receiveShadow = true;\n    this.root.add(walls);\n    const baseMat = new THREE.MeshStandardMaterial({ color: V.base, roughness: 0.8 });\n    const base = new THREE.Mesh(buildWallGeometry(L.boxes, 0.13, 3, 0.012), baseMat);\n    base.receiveShadow = true;\n    this.root.add(base);\n    disposables.push(wallTex, wallMat, baseMat, walls.geometry, base.geometry);\n\n    // 바닥 (수영장은 구멍을 뚫고 아래로 파인 물 웅덩이를 만든다)\n    const floorMat = new THREE.MeshStandardMaterial({ map: floorTex, roughness: theme === 'pool' ? 0.4 : theme === 'hospital' ? 0.55 : 1, metalness: 0, ...(bump ? { bumpMap: bump, bumpScale } : {}) });\n    const ext = 6;\n    for (const r of carve({ x0: -ext, z0: -ext, x1: W + ext, z1: D + ext }, holes)) this.root.add(flatRect(r.x0, r.z0, r.x1, r.z1, 0, floorTile, floorMat, true));\n    disposables.push(floorTex, floorMat); if (bump) disposables.push(bump);\n\n    // 천장\n    const ceilMat = new THREE.MeshStandardMaterial({ map: ceilTex, roughness: 0.95 });\n    this.root.add(flatRect(-ext, -ext, W + ext, D + ext, H, ceilTile, ceilMat, false));\n    disposables.push(ceilTex, ceilMat);\n\n    // 수영장 구덩이\n    if (holes.length) {\n      const wTex = makePoolWall(), bTex = makePoolBottom();\n      const wMat = new THREE.MeshStandardMaterial({ map: wTex, roughness: 0.45, side: THREE.DoubleSide });\n      const bMat = new THREE.MeshStandardMaterial({ map: bTex, roughness: 0.4 });\n      this.waterTex = makeCaustics();\n      const water = new THREE.MeshStandardMaterial({ color: 0x2a8a8f, roughness: 0.08, metalness: 0.2, transparent: true, opacity: 0.74 });\n      const cMat = new THREE.MeshBasicMaterial({ map: this.waterTex, transparent: true, opacity: 0.22, blending: THREE.AdditiveBlending, depthWrite: false });\n      const rimMat = new THREE.MeshStandardMaterial({ color: 0xd9d4c0, roughness: 0.5 });\n      const DEPTH = 2.0, WL = 0.62;\n      for (const h of holes) {\n        const w = h.x1 - h.x0, d = h.z1 - h.z0, t = 3.0;\n        const quad = (pts, tw) => {\n          const g = new THREE.BufferGeometry();\n          g.setAttribute('position', new THREE.Float32BufferAttribute(pts.flat(), 3));\n          g.setAttribute('uv', new THREE.Float32BufferAttribute([0, 0, tw / t, 0, tw / t, DEPTH / t, 0, DEPTH / t], 2));\n          g.setIndex([0, 1, 2, 0, 2, 3]); g.computeVertexNormals();\n          return g;\n        };\n        for (const [a, b, c2, d2, len] of [[h.x0, h.z0, h.x1, h.z0, w], [h.x1, h.z0, h.x1, h.z1, d], [h.x1, h.z1, h.x0, h.z1, w], [h.x0, h.z1, h.x0, h.z0, d]]) {\n          const m = new THREE.Mesh(quad([[a, 0, b], [c2, 0, d2], [c2, -DEPTH, d2], [a, -DEPTH, b]], len), wMat); this.root.add(m); disposables.push(m.geometry);\n        }\n        const bot = flatRect(h.x0, h.z0, h.x1, h.z1, -DEPTH, 3.0, bMat, true); this.root.add(bot);\n        const wl = flatRect(h.x0, h.z0, h.x1, h.z1, -WL, 3.0, water, true); this.root.add(wl);\n        const ca = flatRect(h.x0, h.z0, h.x1, h.z1, -WL + 0.01, 2.4, cMat, true); this.root.add(ca);\n        for (const [x0, z0, x1, z1] of [[h.x0 - 0.12, h.z0 - 0.12, h.x1 + 0.12, h.z0], [h.x0 - 0.12, h.z1, h.x1 + 0.12, h.z1 + 0.12], [h.x0 - 0.12, h.z0, h.x0, h.z1], [h.x1, h.z0, h.x1 + 0.12, h.z1]]) {\n          const rim = new THREE.Mesh(new THREE.BoxGeometry(x1 - x0, 0.1, z1 - z0), rimMat); rim.position.set((x0 + x1) / 2, 0.05, (z0 + z1) / 2); rim.receiveShadow = true; this.root.add(rim); disposables.push(rim.geometry);\n        }\n        const dim = new THREE.PointLight(0x3fd0d8, 6, 12, 2); dim.position.set((h.x0 + h.x1) / 2, -0.2, (h.z0 + h.z1) / 2); this.root.add(dim);   // 물속에서 올라오는 푸른빛\n      }\n      disposables.push(wTex, bTex, wMat, bMat, water, cMat, rimMat, this.waterTex);\n    }\n\n    // 소품 / 아이템\n    for (const p of L.props || []) { const o = makeProp(p); if (o) { this.root.add(o); if (o.userData && o.userData.pulse) this.pulsers.push(o.userData); } }\n    for (const t of L.tasks || []) { const o = makeStation(t, (TASKS[t.type] || { name: '미션' }).name); this.stations.set(t.id, { t, group: o, ...o.userData, state: 'none' }); this.root.add(o); }\n    for (const it of L.items || []) { const o = makeItem(it); this.items.set(it.id, o); this.root.add(o.group); }\n\n    // 천장 조명 패널\n    const n = L.lights.length;\n    const panelGeo = new THREE.BoxGeometry(1.25, 0.05, 0.65);\n    const panelMat = new THREE.MeshBasicMaterial({ color: 0xffffff });\n    const panels = new THREE.InstancedMesh(panelGeo, panelMat, n);\n    const frameGeo = new THREE.BoxGeometry(1.4, 0.04, 0.8);\n    const frameMat = new THREE.MeshStandardMaterial({ color: 0x777058, roughness: 0.6 });\n    const frames = new THREE.InstancedMesh(frameGeo, frameMat, n);\n    const m4 = new THREE.Matrix4(), white = new THREE.Color(V.light[0], V.light[1], V.light[2]);\n    L.lights.forEach((l, i) => {\n      m4.makeTranslation(l.x, H - 0.03, l.z); panels.setMatrixAt(i, m4);\n      m4.makeTranslation(l.x, H - 0.01, l.z); frames.setMatrixAt(i, m4);\n      panels.setColorAt(i, white);\n    });\n    panels.instanceMatrix.needsUpdate = true; frames.instanceMatrix.needsUpdate = true;\n    this.root.add(frames, panels);\n    this.panels = panels; this.panelColor = white;\n    disposables.push(panelGeo, panelMat, frameGeo, frameMat);\n\n    // 실제 빛을 내는 조명 풀 (가까운 패널에 배정)\n    this.pool = [];\n    for (let i = 0; i < TUNE.poolSize; i++) {\n      const pl = new THREE.PointLight(V.pointColor, V.pointI, V.pointDist, 2);\n      pl.position.set(-999, H - 0.3, -999);\n      this.root.add(pl);\n      this.pool.push({ light: pl, idx: -1 });\n    }\n    this.flickerIdx = [];\n    L.lights.forEach((l, i) => { if (l.flicker) this.flickerIdx.push(i); });\n\n    // 퓨즈 박스\n    for (const f of L.fuses) this.fuseObjs.push(this.makeFuseBox(f));\n    // 비상구\n    this.exitObj = this.makeExit(L.exit);\n  }\n\n  makeFuseBox(f) {\n    const g = new THREE.Group();\n    const body = new THREE.Mesh(new THREE.BoxGeometry(0.85, 1.05, 0.28), new THREE.MeshStandardMaterial({ color: 0x3f4f43, roughness: 0.55, metalness: 0.5 }));\n    const door = new THREE.Mesh(new THREE.BoxGeometry(0.75, 0.95, 0.04), new THREE.MeshStandardMaterial({ color: 0x52645a, roughness: 0.5, metalness: 0.6 }));\n    door.position.z = 0.15;\n    const hazard = new THREE.Mesh(new THREE.PlaneGeometry(0.5, 0.12), new THREE.MeshBasicMaterial({ color: 0xe6c200 }));\n    hazard.position.set(0, 0.36, 0.175);\n    const back = new THREE.Mesh(new THREE.BoxGeometry(0.62, 0.11, 0.02), new THREE.MeshBasicMaterial({ color: 0x111111 }));\n    back.position.set(0, 0.05, 0.18);\n    const fillGeo = new THREE.BoxGeometry(1, 1, 1); fillGeo.translate(0.5, 0, 0);\n    const fill = new THREE.Mesh(fillGeo, new THREE.MeshBasicMaterial({ color: 0xff8a1e }));\n    fill.position.set(-0.28, 0.05, 0.195); fill.scale.set(0.0001, 0.07, 0.02);\n    const lamp = new THREE.Mesh(new THREE.SphereGeometry(0.045, 12, 8), new THREE.MeshBasicMaterial({ color: 0xff2a2a }));\n    lamp.position.set(0.3, -0.28, 0.2);\n    const light = new THREE.PointLight(0xff5a2a, 5, 5, 2);\n    light.position.set(0, 0.2, 0.7);\n    g.add(body, door, hazard, back, fill, lamp, light);\n    g.position.set(f.x - f.nx * 0.2, 1.35, f.z - f.nz * 0.2);\n    g.rotation.y = Math.atan2(f.nx, f.nz);\n    this.root.add(g);\n    return { f, group: g, fill, lamp, light, progress: 0, done: false };\n  }\n\n  makeExit(e) {\n    const g = new THREE.Group();\n    const dark = new THREE.MeshStandardMaterial({ color: 0x2b2b2b, roughness: 0.5, metalness: 0.6 });\n    const post1 = new THREE.Mesh(new THREE.BoxGeometry(0.12, 2.45, 0.2), dark); post1.position.set(-0.82, 1.22, 0);\n    const post2 = post1.clone(); post2.position.x = 0.82;\n    const top = new THREE.Mesh(new THREE.BoxGeometry(1.76, 0.12, 0.2), dark); top.position.set(0, 2.45, 0);\n    const glow = new THREE.Mesh(new THREE.PlaneGeometry(1.52, 2.4), new THREE.MeshBasicMaterial({ color: 0xffffff }));\n    glow.position.set(0, 1.2, 0.005);\n    const pivot = new THREE.Group(); pivot.position.set(-0.76, 0, 0.03);\n    const panel = new THREE.Mesh(new THREE.BoxGeometry(1.52, 2.4, 0.07), new THREE.MeshStandardMaterial({ color: 0x6a1d1d, roughness: 0.5, metalness: 0.4 }));\n    panel.position.set(0.76, 1.2, 0);\n    const bar = new THREE.Mesh(new THREE.BoxGeometry(0.9, 0.06, 0.05), new THREE.MeshStandardMaterial({ color: 0xb0b0b0, metalness: 0.9, roughness: 0.3 }));\n    bar.position.set(0.76, 1.05, 0.06);\n    pivot.add(panel, bar);\n    const sign = new THREE.Mesh(new THREE.PlaneGeometry(1.0, 0.375), new THREE.MeshBasicMaterial({ map: makeExitSign() }));\n    sign.position.set(0, 2.8, 0.11);\n    const light = new THREE.PointLight(0xff3030, 10, 8, 2);\n    light.position.set(0, 2.3, 1.2);\n    g.add(post1, post2, top, glow, pivot, sign, light);\n    g.position.set(e.doorX + e.nx * 0.15, 0, e.doorZ + e.nz * 0.15);\n    g.rotation.y = Math.atan2(e.nx, e.nz);\n    this.root.add(g);\n    return { group: g, pivot, panel, light, glow };\n  }\n\n  setFuse(id, p, done) {\n    const o = this.fuseObjs[id]; if (!o) return;\n    o.progress = p; o.done = !!done;\n    o.fill.scale.x = Math.max(0.0001, 0.56 * p);\n    if (done) {\n      o.fill.material.color.set(0x3dff6a); o.lamp.material.color.set(0x3dff6a); o.light.color.set(0x3dff6a);\n    }\n  }\n\n  openExit() {\n    if (this.exitOpen) return;\n    this.exitOpen = true;\n    this.exitObj.light.color.set(0x40ff70);\n    this.exitObj.panel.material.color.set(0x1f5a2c);\n  }\n\n  // 미션 단말기 표시: 'todo' = 내게 배정되어 아직 안 함 (노란 '!'), 'done' = 끝남(초록), 'none' = 평범\n  setStationState(id, state) {\n    const s = this.stations.get(id); if (!s) return;\n    s.state = state; s.mark.visible = state === 'todo';\n    s.halo.material.opacity = state === 'todo' ? 0.4 : state === 'done' ? 0.18 : 0;\n    s.halo.material.color.set(state === 'done' ? 0x44ff88 : 0xffffff);\n  }\n  nearestStation(x, z, range, only) {\n    let best = null, bd = range * range;\n    for (const s of this.stations.values()) {\n      if (only && !only(s)) continue;\n      const d = (s.t.x - x) ** 2 + (s.t.z - z) ** 2; if (d < bd) { bd = d; best = s; }\n    }\n    return best;\n  }\n  // 아이템 (줍기)\n  removeItem(id) { const o = this.items.get(id); if (!o) return; this.root.remove(o.group); this.items.delete(id); }\n  nearestItem(x, z, range) {\n    let best = null, bd = range * range;\n    for (const o of this.items.values()) { const g = o.group.position, d = (g.x - x) ** 2 + (g.z - z) ** 2; if (d < bd) { bd = d; best = o; } }\n    return best;\n  }\n  // 충돌 보정\n  collide(x, z) { return resolveCollision(this.L, this.grid, x, z); }\n\n  update(dt, camX, camZ) {\n    this.time += dt;\n    const t = this.time, L = this.L;\n\n    // 깜빡이는 형광등\n    if (this.flickerIdx.length) {\n      const c = this.panelColor.clone();\n      for (const i of this.flickerIdx) {\n        const l = L.lights[i], v = flickerValue(t, l.phase);\n        c.setRGB(this.vis.light[0] * v + 0.04, this.vis.light[1] * v + 0.04, this.vis.light[2] * v + 0.03);\n        this.panels.setColorAt(i, c);\n      }\n      this.panels.instanceColor.needsUpdate = true;\n    }\n\n    // 가까운 조명 배정 (0.2초마다)\n    this.poolTimer -= dt;\n    if (this.poolTimer <= 0) {\n      this.poolTimer = 0.2;\n      const best = [];\n      for (let i = 0; i < L.lights.length; i++) {\n        const l = L.lights[i], d = (l.x - camX) ** 2 + (l.z - camZ) ** 2;\n        if (best.length < this.pool.length) { best.push([d, i]); best.sort((a, b) => a[0] - b[0]); }\n        else if (d < best[best.length - 1][0]) { best[best.length - 1] = [d, i]; best.sort((a, b) => a[0] - b[0]); }\n      }\n      this.pool.forEach((p, k) => {\n        const b = best[k];\n        if (!b) { p.idx = -1; return; }\n        p.idx = b[1];\n        const l = L.lights[b[1]];\n        p.light.position.set(l.x, this.H - 0.35, l.z);\n      });\n    }\n    for (const p of this.pool) {\n      if (p.idx < 0) { p.light.intensity = 0; continue; }\n      const l = L.lights[p.idx];\n      p.light.intensity = this.vis.pointI * (l.flicker ? flickerValue(t, l.phase) : 1) * (1 - 0.96 * (this.dim || 0));\n    }\n\n    // 아이템 회전 / 물결\n    for (const o of this.items.values()) o.update(t);\n    for (const u of this.pulsers) { u.pulse.material.opacity = 0.55 + Math.sin(t * 3.2) * 0.3; u.btn.emissiveIntensity = 1.0 + Math.sin(t * 3.2) * 0.5; }\n    for (const s of this.stations.values()) if (s.state === 'todo') { s.mark.position.y = 2.15 + Math.sin(t * 3 + s.t.id) * 0.06; s.halo.material.opacity = 0.35 + Math.sin(t * 2.4 + s.t.id) * 0.12; }\n    if (this.waterTex) { this.waterTex.offset.set(t * 0.02, t * 0.013); }\n\n    // 퓨즈 램프 깜빡임\n    for (const o of this.fuseObjs) {\n      if (!o.done) {\n        const on = Math.sin(t * 6 + o.f.id) > 0;\n        o.lamp.material.color.set(on ? 0xff2a2a : 0x330606);\n        o.light.intensity = on ? 6 : 2.5;\n      } else o.light.intensity = 4;\n    }\n\n    // 비상구 문 열림 애니메이션\n    if (this.exitOpen && this.exitOpenT < 1) {\n      this.exitOpenT = Math.min(1, this.exitOpenT + dt / 1.4);\n      this.exitObj.pivot.rotation.y = -this.exitOpenT * 1.9;\n    }\n    if (this.exitOpen) this.exitObj.light.intensity = 10 + Math.sin(t * 5) * 3;\n  }\n\n  dispose() {\n    this.scene.remove(this.root);\n    this.root.traverse((o) => {\n      if (o.geometry) o.geometry.dispose();\n      if (o.material) { const ms = Array.isArray(o.material) ? o.material : [o.material]; ms.forEach((m) => { if (m.map) m.map.dispose(); m.dispose(); }); }\n    });\n    for (const d of this.disposables) if (d && d.dispose) d.dispose();\n  }\n}\n" };

// single/entry.js
var TYPES = { html: "text/html; charset=utf-8", js: "text/javascript; charset=utf-8" };
var entry_default = {
  async fetch(request, env) {
    const url = new URL(request.url);
    const m = url.pathname.match(/^\/ws\/([A-Za-z0-9]{3,8})$/);
    if (m) {
      if (request.headers.get("Upgrade") !== "websocket") return new Response("Expected WebSocket", { status: 426 });
      const origin = request.headers.get("Origin");
      if (origin) {
        let host = "";
        try {
          host = new URL(origin).host;
        } catch {
        }
        if (host !== url.host) return new Response("Forbidden", { status: 403 });
      }
      if (!env.ROOMS) return new Response("ROOMS binding is missing (Settings > Bindings 에서 Durable Object 연결이 필요해요)", { status: 500 });
      const code = m[1].toUpperCase();
      const stub = env.ROOMS.get(env.ROOMS.idFromName(code));
      const headers = new Headers(request.headers);
      headers.set("x-room-code", code);
      return stub.fetch(new Request(request, { headers }));
    }
    const path = url.pathname === "/" ? "/index.html" : url.pathname;
    const body = assets_generated_default[path];
    if (body === void 0) return new Response("Not found", { status: 404 });
    const ext = path.split(".").pop();
    return new Response(body, { headers: { "content-type": TYPES[ext] || "text/plain", "cache-control": "no-cache" } });
  }
};
export {
  Room,
  entry_default as default
};
