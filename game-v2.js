// src/room.js
import { DurableObject } from "cloudflare:workers";

// public/js/mapgen.js
var CS = 3.6;
var WALL_T = 0.28;
var DOOR_W = 1.9;
var FUSE_RANGE = 2.3;
var EXIT_RANGE = 1.9;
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
  const wantRooms = Math.round(N / 26);
  for (let tries = 0; tries < 400 && rooms.length < wantRooms; tries++) {
    const w = 2 + Math.floor(rnd() * 3);
    const h = 2 + Math.floor(rnd() * 3);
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
    const st = rnd() < 0.55 ? 2 : 0;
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
  for (const [x, y, dir] of leftover) if (rnd() < 0.07) openWall(x, y, dir);
  const open = (x, y, dx2, dy) => {
    const nx = x + dx2, ny = y + dy;
    if (nx < 0 || ny < 0 || nx >= W || ny >= H) return false;
    if (dx2 === 1) return wallE[idx(x, y)] !== 1;
    if (dx2 === -1) return wallE[idx(nx, ny)] !== 1;
    if (dy === 1) return wallS[idx(x, y)] !== 1;
    return wallS[idx(nx, ny)] !== 1;
  };
  let spawnRoom = null, best = 1e9;
  for (const r of rooms) {
    if (r.w * r.h < 6) continue;
    const d = Math.hypot(r.x + r.w / 2 - W / 2, r.y + r.h / 2 - H / 2);
    if (d < best) {
      best = d;
      spawnRoom = r;
    }
  }
  if (!spawnRoom) spawnRoom = rooms[0] || { id: -1, x: W >> 1, y: H >> 1, w: 1, h: 1 };
  const spawnCell = {
    cx: spawnRoom.x + (spawnRoom.w - 1 >> 1),
    cy: spawnRoom.y + (spawnRoom.h - 1 >> 1)
  };
  const sx = (spawnCell.cx + 0.5) * CS, sz = (spawnCell.cy + 0.5) * CS;
  const spawns = [];
  for (let i = 0; i < 8; i++) {
    const a = i / 8 * Math.PI * 2;
    spawns.push({ x: sx + Math.cos(a) * 1.1, z: sz + Math.sin(a) * 1.1 });
  }
  const pillars = [];
  for (const r of rooms) {
    if (r.id === spawnRoom.id || r.w < 3 || r.h < 3) continue;
    for (let i = 1; i < r.w; i++)
      for (let j = 1; j < r.h; j++)
        if (rnd() < 0.75) pillars.push({ x: (r.x + i) * CS, z: (r.y + j) * CS });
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
  const inSpawnRoom = (x, y) => roomId[idx(x, y)] === spawnRoom.id && spawnRoom.id !== -1;
  const pool = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const d = dist[idx(x, y)];
      if (d < maxD * 0.3 || d > maxD * 0.95) continue;
      if (inSpawnRoom(x, y)) continue;
      if (x === exitCell.cx && y === exitCell.cy) continue;
      pool.push({ cx: x, cy: y });
    }
  const chosen = [];
  const minSep = Math.max(6, Math.floor(Math.min(W, H) / 4));
  for (let k = 0; k < nFuses && pool.length; k++) {
    let bestC = null, bestS = -1;
    for (let t = 0; t < 40; t++) {
      const c = pool[Math.floor(rnd() * pool.length)];
      let s = Math.hypot(c.cx - spawnCell.cx, c.cy - spawnCell.cy);
      s = Math.min(s, Math.hypot(c.cx - exitCell.cx, c.cy - exitCell.cy));
      for (const o of chosen) s = Math.min(s, Math.hypot(c.cx - o.cx, c.cy - o.cy));
      if (s > bestS) {
        bestS = s;
        bestC = c;
      }
    }
    if (bestC && (chosen.length === 0 || bestS >= minSep * 0.6 || k === nFuses - 1)) chosen.push(bestC);
    else if (bestC) chosen.push(bestC);
  }
  const wallAt = (x, y, side2) => {
    if (side2 === "N") return y === 0 ? 1 : wallS[idx(x, y - 1)];
    if (side2 === "S") return y === H - 1 ? 1 : wallS[idx(x, y)];
    if (side2 === "W") return x === 0 ? 1 : wallE[idx(x - 1, y)];
    return x === W - 1 ? 1 : wallE[idx(x, y)];
  };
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
  const lights = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const inRoom = roomId[idx(x, y)] !== -1;
      const p = inRoom ? 0.75 : 0.42;
      if (rnd() < p) lights.push({ x: (x + 0.5) * CS, z: (y + 0.5) * CS, flicker: rnd() < 0.12, phase: rnd() * 100 });
    }
  const layout = {
    seed,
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
    lights,
    width: W * CS,
    depth: H * CS
  };
  layout.boxes = buildBoxes(layout);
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
  TF_DUR_MS: 25e3,
  // 변신 지속
  TF_CD_MS: 4e4,
  // 변신 끝난 뒤 재사용 대기
  ATTACK_RANGE: 2.7,
  ATTACK_CD_MS: 1100,
  MAX_SPEED: 11,
  // m/s, 이보다 빠르게 움직이면 순간이동으로 간주
  DISCONNECT_GRACE_MS: 2e4,
  POS_MIN_INTERVAL_MS: 40,
  FUSE_RANGE_TOL: 0.9,
  PING_EVERY_MS: 4e3
};
var COLORS = ["#e8c547", "#5ec8e5", "#e86f6f", "#7ddc7a", "#c58cf0", "#f5a25d", "#f2f2f2", "#6f8cff"];
var r2 = (n) => Math.round(n * 100) / 100;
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
    return { t: "lobby", code: this.code, host: this.hostId, phase: this.phase, players: [...this.players.values()].map((p) => this.publicPlayer(p)) };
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
      fuseWork: 0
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
    this.layout = generate(this.seed);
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
        fuseWork: 0
      });
    });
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
      role: p.role,
      me: id,
      phase: this.phase,
      remaining: Math.max(0, this.phaseEnd - now),
      cfg: { tfFirst: CFG.TF_FIRST_MS, tfDur: CFG.TF_DUR_MS, tfCd: CFG.TF_CD_MS, atkCd: CFG.ATTACK_CD_MS, hp: CFG.SURVIVOR_HP, repairS: CFG.REPAIR_S, need: Math.ceil(this.initialSurvivors / 2), survivors: this.initialSurvivors },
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
        tf: q.tfUntil > now ? q.tfUntil - now : 0
      })),
      tfReadyIn: p.role === "monster" ? Math.max(0, p.tfReadyAt - now) : 0
    };
  }
  // ───── 시간 흐름 ─────
  tick(now) {
    if (this.phase === "playing") {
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
      if (m) m.tfReadyAt = now + CFG.TF_FIRST_MS;
      for (const p of this.players.values()) p.lastPos = now;
      this.broadcast({ t: "go", remaining: CFG.GAME_MS });
    } else if (this.phase === "playing" && now >= this.phaseEnd) {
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
    if (this.phase === "countdown" || this.phase === "playing" || this.phase === "ended") min(this.phaseEnd);
    if (this.phase === "playing") {
      for (const p of this.players.values()) {
        if (p.role === "monster" && p.tfUntil) min(p.tfUntil);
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
    for (const p of [...this.players.values()]) {
      if (!p.connected || p.left) {
        this.players.delete(p.id);
        continue;
      }
      Object.assign(p, { role: "survivor", alive: true, escaped: false, hp: CFG.SURVIVOR_HP, tfUntil: 0, tfReadyAt: 0, kills: 0, fuseWork: 0 });
    }
    this.monsterId = null;
    this.fixHost();
    this.broadcast(this.lobbyMsg());
  }
  // ───── 위치 ─────
  onPos(id, m, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || this.isGhost(p)) return;
    const dtMs = now - p.lastPos;
    if (dtMs < CFG.POS_MIN_INTERVAL_MS) return;
    const x = num(m.x, p.x), z = num(m.z, p.z);
    const L = this.layout;
    const maxDist = CFG.MAX_SPEED * (Math.min(dtMs, 2e3) / 1e3) + 1.2;
    if (Math.hypot(x - p.x, z - p.z) > maxDist || x < -1 || z < -1 || x > L.width + 1 || z > L.depth + 1) {
      this.send(id, { t: "tp", x: r2(p.x), z: r2(p.z) });
      p.lastPos = now;
      return;
    }
    p.x = x;
    p.z = z;
    p.ry = num(m.r, p.ry);
    p.pt = Math.max(-1.5, Math.min(1.5, num(m.pt, 0)));
    p.a = m.a === 2 ? 2 : m.a === 1 ? 1 : 0;
    p.f = m.f ? 1 : 0;
    p.lastPos = now;
    this.broadcast({ t: "p", i: id, x: r2(x), z: r2(z), r: r2(p.ry), pt: r2(p.pt), a: p.a, f: p.f }, id);
  }
  // ───── 퓨즈 수리 ─────
  onRepair(id, fuseId, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || p.role !== "survivor" || this.isGhost(p)) return;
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
    }
  }
  // ───── 괴물 ─────
  onTransform(id, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || p.role !== "monster" || this.isGhost(p)) return;
    if (p.tfUntil > now || now < p.tfReadyAt) return;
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
    if (!p || this.phase !== "playing" || p.role !== "monster" || this.isGhost(p)) return;
    if (p.tfUntil <= now) return;
    if (now - p.lastAttack < CFG.ATTACK_CD_MS - 80) return;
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
    if (!target) return;
    target.hp -= 1;
    this.broadcast({ t: "hit", id: target.id, hp: Math.max(0, target.hp), by: id });
    if (target.hp <= 0) {
      target.alive = false;
      p.kills++;
      this.broadcast({ t: "dead", id: target.id, by: id, x: r2(target.x), z: r2(target.z), r: r2(target.ry) });
      this.checkEnd(now);
    }
  }
  // ───── 탈출 ─────
  onEscape(id, now) {
    const p = this.players.get(id);
    if (!p || this.phase !== "playing" || p.role !== "survivor" || this.isGhost(p) || !this.exitOpen) return;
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
    const msg = { t: "chat", id, name: p.name, text, ghost };
    this.broadcast(msg, null, ghost ? (q) => this.isGhost(q) : null);
  }
  // ───── 종료 판정 ─────
  checkEnd(now) {
    if (this.phase !== "playing") return;
    const m = this.players.get(this.monsterId);
    if (!m || m.left) return this.endGame("survivors", "monster_left", now);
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
        fuseSec: Math.round(p.fuseWork / 1e3)
      })),
      next: CFG.END_MS
    };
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
      result: data.result || null
    });
    for (const p of data.players || []) {
      p.connected = false;
      p.discAt = 0;
      g.players.set(p.id, p);
    }
    if (g.phase !== "lobby" && g.seed) g.layout = generate(g.seed);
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
var assets_generated_default = { "/index.html": '<!doctype html>\n<html lang="ko">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n<title>BACKROOMS: 탈출 — 협동 임포스터</title>\n<style>\n  :root { --y:#e8d36a; --y2:#b8a43c; --bg:#0c0a05; --ink:#f3ecc8; --red:#e0483a; --green:#59e08a; }\n  * { box-sizing:border-box; }\n  html,body { margin:0; height:100%; background:#000; color:var(--ink); font-family:"Malgun Gothic","Apple SD Gothic Neo","Noto Sans KR",system-ui,sans-serif; overflow:hidden; user-select:none; }\n  #view { position:fixed; inset:0; }\n  #view canvas { display:block; width:100%; height:100%; }\n  .layer { position:fixed; inset:0; pointer-events:none; }\n  #vignette { background:radial-gradient(ellipse at center, rgba(0,0,0,0) 45%, rgba(0,0,0,.72) 100%); }\n  #grain { opacity:.09; mix-blend-mode:overlay; background-size:160px 160px; animation:grain .5s steps(4) infinite; }\n  @keyframes grain { 0%{background-position:0 0} 25%{background-position:-40px 30px} 50%{background-position:30px -50px} 75%{background-position:-20px -20px} 100%{background-position:0 0} }\n  #hurt { background:radial-gradient(ellipse at center, rgba(180,0,0,0) 30%, rgba(190,10,10,.75) 100%); opacity:0; transition:opacity .5s; }\n  #ghostfx { background:rgba(120,140,160,.13); backdrop-filter:grayscale(.85) contrast(1.05); display:none; }\n  #flashfx { background:#fff; opacity:0; }\n\n  .screen { position:fixed; inset:0; display:none; align-items:center; justify-content:center; flex-direction:column; z-index:20; }\n  .screen.show { display:flex; }\n  #menu, #lobby, #result { background:radial-gradient(ellipse at center, #2c2508 0%, #0c0a05 75%); }\n  h1 { font-size:clamp(34px,6vw,68px); margin:0 0 4px; letter-spacing:.06em; color:var(--y); text-shadow:0 0 18px rgba(232,211,106,.35), 3px 0 rgba(255,0,60,.35), -3px 0 rgba(0,200,255,.3); font-weight:900; }\n  .sub { color:var(--y2); margin:0 0 28px; letter-spacing:.2em; font-size:14px; }\n  .card { background:rgba(20,17,6,.85); border:1px solid #4a4116; border-radius:14px; padding:22px 24px; width:min(92vw,460px); box-shadow:0 10px 40px rgba(0,0,0,.6); }\n  .card label { display:block; font-size:12px; color:var(--y2); margin:10px 0 5px; letter-spacing:.08em; }\n  input[type=text] { width:100%; padding:12px 14px; background:#120f05; color:var(--ink); border:1px solid #5a4f1c; border-radius:9px; font-size:17px; outline:none; user-select:text; }\n  input[type=text]:focus { border-color:var(--y); }\n  button { cursor:pointer; font:inherit; border:0; border-radius:10px; padding:12px 18px; font-weight:800; font-size:16px; background:var(--y); color:#201a02; transition:transform .08s, filter .15s; }\n  button:hover { filter:brightness(1.1); } button:active { transform:scale(.97); }\n  button.ghost { background:transparent; color:var(--y); border:1px solid #6a5c1e; }\n  button:disabled { opacity:.35; cursor:not-allowed; }\n  .row { display:flex; gap:10px; margin-top:14px; } .row > * { flex:1; }\n  .hint { font-size:12px; color:#9b9055; margin-top:12px; line-height:1.6; }\n  #err { color:var(--red); min-height:18px; font-size:13px; margin-top:8px; }\n  #plist { list-style:none; padding:0; margin:12px 0 0; }\n  #plist li { display:flex; align-items:center; gap:10px; padding:8px 10px; border-radius:8px; background:#16130a; margin-bottom:6px; }\n  .dot { width:14px; height:14px; border-radius:50%; flex:none; box-shadow:0 0 8px currentColor; }\n  .badge { font-size:11px; padding:2px 7px; border-radius:6px; background:#3a3210; color:var(--y); margin-left:auto; }\n  .code { font-size:44px; font-weight:900; letter-spacing:.3em; color:var(--y); text-align:center; margin:2px 0; text-shadow:0 0 14px rgba(232,211,106,.3); }\n  .clickable { cursor:pointer; }\n\n  #blocker { background:rgba(0,0,0,.72); cursor:pointer; text-align:center; z-index:15; }\n  #blocker b { font-size:26px; color:var(--y); } #blocker p { color:#cdc38a; line-height:1.9; font-size:14px; }\n  kbd { background:#2a2410; border:1px solid #5a4f1c; border-bottom-width:3px; border-radius:5px; padding:1px 7px; font-size:12px; color:var(--y); }\n\n  #role { background:rgba(0,0,0,.88); z-index:18; text-align:center; }\n  #role .big { font-size:clamp(34px,7vw,80px); font-weight:900; }\n  #role .big.mon { color:var(--red); text-shadow:0 0 26px rgba(224,72,58,.6); }\n  #role .big.sur { color:var(--green); text-shadow:0 0 26px rgba(89,224,138,.4); }\n  #role p { max-width:640px; line-height:1.8; color:#d6cc92; padding:0 20px; }\n  #cd { font-size:70px; font-weight:900; color:var(--y); margin-top:12px; }\n\n  #hud { position:fixed; inset:0; pointer-events:none; z-index:10; display:none; }\n  #hud.show { display:block; }\n  .hudbox { position:absolute; background:rgba(8,6,2,.55); border:1px solid rgba(232,211,106,.22); border-radius:10px; padding:9px 13px; font-size:15px; backdrop-filter:blur(2px); }\n  #objective { top:14px; left:14px; min-width:210px; line-height:1.7; }\n  #objective .t { color:var(--y); font-size:12px; letter-spacing:.12em; }\n  #timer { top:14px; right:14px; font-size:26px; font-weight:900; font-variant-numeric:tabular-nums; color:var(--y); }\n  #timer.low { color:var(--red); animation:blink 1s steps(2) infinite; } @keyframes blink { 50%{opacity:.35} }\n  #vitals { bottom:16px; left:14px; min-width:230px; }\n  .bar { height:9px; background:#1c180a; border-radius:6px; overflow:hidden; margin-top:6px; } .bar > i { display:block; height:100%; width:100%; background:linear-gradient(90deg,#c9a82a,#f0dc78); transition:width .1s; }\n  .bar.cd > i { background:linear-gradient(90deg,#8a1f16,#e0483a); }\n  #hearts { font-size:22px; letter-spacing:4px; }\n  #prompt { left:50%; top:62%; transform:translateX(-50%); font-size:18px; text-align:center; display:none; }\n  #prompt .bar { width:200px; margin:8px auto 0; height:10px; }\n  #cross { left:50%; top:50%; width:6px; height:6px; margin:-3px 0 0 -3px; border-radius:50%; background:rgba(255,255,255,.65); box-shadow:0 0 4px #000; position:absolute; padding:0; border:0; }\n  #feed { bottom:16px; left:50%; transform:translateX(-50%); display:flex; flex-direction:column; align-items:center; gap:5px; pointer-events:none; }\n  #feed .m { background:rgba(8,6,2,.7); border-left:3px solid var(--y); padding:6px 14px; border-radius:6px; font-size:15px; animation:fin .25s ease-out; }\n  #feed .m.bad { border-color:var(--red); } #feed .m.good { border-color:var(--green); }\n  @keyframes fin { from{opacity:0; transform:translateY(8px)} to{opacity:1; transform:none} }\n  #chat { left:14px; bottom:130px; width:min(46vw,380px); }\n  #chatlog { display:flex; flex-direction:column; gap:3px; font-size:14px; text-shadow:0 1px 3px #000; }\n  #chatlog .c { background:rgba(8,6,2,.5); padding:3px 8px; border-radius:5px; transition:opacity 1s; } #chatlog .c.old { opacity:0; }\n  #chatlog .c.ghost { color:#9fb3c8; font-style:italic; }\n  #chatinput { pointer-events:auto; display:none; margin-top:6px; }\n  #radar { right:14px; bottom:16px; width:150px; height:150px; border-radius:50%; padding:0; display:none; }\n  #ghostbar { top:64px; left:50%; transform:translateX(-50%); display:none; text-align:center; color:#b8c7d8; border-color:#6a7d90; }\n  #conn { background:rgba(0,0,0,.8); z-index:40; font-size:22px; color:var(--y); text-align:center; }\n  #toast { position:fixed; top:90px; left:50%; transform:translateX(-50%); z-index:50; background:#1a1608; border:1px solid var(--y); padding:10px 18px; border-radius:10px; display:none; }\n  #resultlist { width:100%; margin:14px 0 0; padding:0; list-style:none; }\n  #resultlist li { display:flex; gap:10px; align-items:center; padding:8px 10px; background:#16130a; border-radius:8px; margin-bottom:6px; font-size:15px; }\n  #resultlist .st { margin-left:auto; font-size:13px; color:#cdc38a; }\n  #winner { text-align:center; font-size:38px; font-weight:900; margin-bottom:2px; }\n  #chatlobby { margin-top:12px; } #lobbylog { max-height:110px; overflow:auto; font-size:13px; color:#d6cc92; user-select:text; }\n</style>\n</head>\n<body>\n<div id="view"></div>\n<div id="ghostfx" class="layer"></div>\n<div id="vignette" class="layer"></div>\n<div id="grain" class="layer"></div>\n<div id="hurt" class="layer"></div>\n<div id="flashfx" class="layer"></div>\n\n<!-- 메뉴 -->\n<div id="menu" class="screen show">\n  <h1>BACKROOMS</h1>\n  <p class="sub">협동 탈출 · 임포스터 — 4~8명</p>\n  <div class="card">\n    <label>이름</label>\n    <input id="name" type="text" maxlength="12" placeholder="닉네임 (최대 12자)" autocomplete="off">\n    <div class="row"><button id="btnCreate">새 방 만들기</button></div>\n    <label>또는 방 코드로 입장</label>\n    <div class="row"><input id="codeIn" type="text" maxlength="6" placeholder="예: K7PQ" autocomplete="off"><button id="btnJoin" class="ghost" style="flex:0 0 100px">입장</button></div>\n    <div id="err"></div>\n    <div class="hint">PC 브라우저(Chrome / Edge) 전용 · 마우스+키보드 · 헤드폰 권장<br>친구에게 방 코드(또는 주소)를 알려주면 같이 들어올 수 있어요.</div>\n  </div>\n</div>\n\n<!-- 로비 -->\n<div id="lobby" class="screen">\n  <h1 style="font-size:34px">대기실</h1>\n  <div class="card">\n    <div class="sub" style="margin:0; text-align:center">방 코드 (클릭해서 링크 복사)</div>\n    <div id="roomCode" class="code clickable">----</div>\n    <ul id="plist"></ul>\n    <div class="row"><button id="btnStart">게임 시작</button><button id="btnLeave" class="ghost">나가기</button></div>\n    <div class="hint" id="lobbyHint"></div>\n    <div id="chatlobby"><div id="lobbylog"></div><input id="lobbyChat" type="text" maxlength="80" placeholder="Enter 로 채팅"></div>\n  </div>\n</div>\n\n<!-- 역할 공개 + 카운트다운 -->\n<div id="role" class="screen">\n  <div id="roleBig" class="big"></div>\n  <p id="roleText"></p>\n  <div id="cd">8</div>\n</div>\n\n<!-- 마우스 고정 안내 -->\n<div id="blocker" class="screen">\n  <b>클릭해서 조작 시작</b>\n  <p><kbd>W A S D</kbd> 이동 · <kbd>Shift</kbd> 달리기 · <kbd>마우스</kbd> 시점 · <kbd>F</kbd> 손전등<br>\n  <kbd>E</kbd> 길게: 퓨즈 수리 · <kbd>Enter</kbd> 채팅 · <kbd>Esc</kbd> 마우스 해제<br>\n  괴물: <kbd>Q</kbd> 변신 · <kbd>좌클릭</kbd> 공격</p>\n</div>\n\n<!-- 결과 -->\n<div id="result" class="screen">\n  <div id="winner"></div>\n  <div class="sub" id="reason" style="margin-bottom:6px"></div>\n  <div class="card"><ul id="resultlist"></ul><div class="hint" id="nextHint"></div></div>\n</div>\n\n<div id="conn" class="screen"><div>연결 중…</div></div>\n<div id="toast"></div>\n\n<!-- HUD -->\n<div id="hud">\n  <div id="objective" class="hudbox"></div>\n  <div id="timer" class="hudbox">12:00</div>\n  <div id="ghostbar" class="hudbox">관전 중 — <kbd>WASD</kbd> 이동 · <kbd>Space</kbd>/<kbd>C</kbd> 위/아래</div>\n  <div id="chat" class="hudbox" style="background:none;border:0;padding:0;backdrop-filter:none"><div id="chatlog"></div><input id="chatinput" type="text" maxlength="80" placeholder="메시지 입력 후 Enter"></div>\n  <div id="cross"></div>\n  <div id="prompt" class="hudbox"></div>\n  <div id="feed"></div>\n  <div id="vitals" class="hudbox"></div>\n  <canvas id="radar" class="hudbox" width="150" height="150"></canvas>\n</div>\n\n<script type="importmap">\n{ "imports": { "three": "https://cdn.jsdelivr.net/npm/three@0.160.0/build/three.module.js" } }\n</script>\n<script type="module" src="/js/main.js"></script>\n</body>\n</html>\n', "/js/audio.js": "// 소리 파일 없이 WebAudio 로 직접 합성하는 효과음/분위기음.\nexport class Sound {\n  constructor() {\n    this.ctx = null; this.master = null; this.ready = false;\n    this.hbTimer = 0; this.hbRate = 0; this.hbVol = 0;\n    this.drone = null;\n  }\n\n  // 브라우저 정책상 사용자 클릭 뒤에 호출\n  init() {\n    if (this.ready) { if (this.ctx.state === 'suspended') this.ctx.resume(); return; }\n    const AC = window.AudioContext || window.webkitAudioContext;\n    if (!AC) return;\n    this.ctx = new AC();\n    this.master = this.ctx.createGain(); this.master.gain.value = 0.8;\n    const comp = this.ctx.createDynamicsCompressor();\n    this.master.connect(comp); comp.connect(this.ctx.destination);\n    this.noiseBuf = this.makeNoise(2);\n    this.startAmbient();\n    this.ready = true;\n  }\n\n  makeNoise(sec) {\n    const c = this.ctx, n = c.sampleRate * sec, b = c.createBuffer(1, n, c.sampleRate), d = b.getChannelData(0);\n    let last = 0;\n    for (let i = 0; i < n; i++) { const w = Math.random() * 2 - 1; last = (last + 0.02 * w) / 1.02; d[i] = last * 3.5; } // 갈색 잡음\n    return b;\n  }\n\n  noiseSrc(loop = true) {\n    const s = this.ctx.createBufferSource(); s.buffer = this.noiseBuf; s.loop = loop;\n    return s;\n  }\n\n  // 형광등 웅웅거림 + 환기구 바람 + 아주 낮은 불안한 드론\n  startAmbient() {\n    const c = this.ctx;\n    const hum = c.createGain(); hum.gain.value = 0.05; hum.connect(this.master);\n    for (const [f, g] of [[60, 1], [120, 0.55], [180, 0.25], [240, 0.12]]) {\n      const o = c.createOscillator(); o.type = 'sine'; o.frequency.value = f;\n      const gg = c.createGain(); gg.gain.value = g; o.connect(gg); gg.connect(hum); o.start();\n    }\n    const air = this.noiseSrc(); const lp = c.createBiquadFilter(); lp.type = 'lowpass'; lp.frequency.value = 380;\n    const ag = c.createGain(); ag.gain.value = 0.16; air.connect(lp); lp.connect(ag); ag.connect(this.master); air.start();\n\n    const d = c.createOscillator(); d.type = 'sawtooth'; d.frequency.value = 38;\n    const df = c.createBiquadFilter(); df.type = 'lowpass'; df.frequency.value = 90;\n    const dg = c.createGain(); dg.gain.value = 0;\n    d.connect(df); df.connect(dg); dg.connect(this.master); d.start();\n    this.drone = dg;\n  }\n\n  setDread(v) { // 0~1: 괴물이 가까울수록 낮은 드론이 커짐\n    if (!this.ready) return;\n    this.drone.gain.setTargetAtTime(Math.max(0, Math.min(1, v)) * 0.22, this.ctx.currentTime, 0.3);\n  }\n\n  tone({ type = 'sine', f0 = 440, f1 = null, dur = 0.2, vol = 0.2, attack = 0.005, pan = 0 }) {\n    if (!this.ready) return;\n    const c = this.ctx, t = c.currentTime;\n    const o = c.createOscillator(); o.type = type; o.frequency.setValueAtTime(f0, t);\n    if (f1) o.frequency.exponentialRampToValueAtTime(Math.max(1, f1), t + dur);\n    const g = c.createGain(); g.gain.setValueAtTime(0.0001, t);\n    g.gain.exponentialRampToValueAtTime(vol, t + attack); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);\n    let out = g;\n    o.connect(g);\n    if (c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = pan; g.connect(p); out = p; }\n    out.connect(this.master); o.start(t); o.stop(t + dur + 0.05);\n  }\n\n  burst({ dur = 0.12, f = 400, q = 0.7, vol = 0.2, type = 'lowpass', pan = 0 }) {\n    if (!this.ready) return;\n    const c = this.ctx, t = c.currentTime;\n    const s = this.noiseSrc(false);\n    const flt = c.createBiquadFilter(); flt.type = type; flt.frequency.value = f; flt.Q.value = q;\n    const g = c.createGain(); g.gain.setValueAtTime(vol, t); g.gain.exponentialRampToValueAtTime(0.0001, t + dur);\n    s.connect(flt); flt.connect(g);\n    let out = g;\n    if (c.createStereoPanner) { const p = c.createStereoPanner(); p.pan.value = pan; g.connect(p); out = p; }\n    out.connect(this.master); s.start(t, Math.random() * 1.5, dur + 0.05);\n  }\n\n  step(run) { this.burst({ dur: run ? 0.11 : 0.15, f: run ? 520 : 380, vol: run ? 0.26 : 0.17 }); }\n  otherStep(vol, pan) { this.burst({ dur: 0.12, f: 340, vol: Math.min(0.2, vol), pan }); }\n  click() { this.tone({ type: 'square', f0: 1200, f1: 700, dur: 0.05, vol: 0.05 }); }\n  flashlight() { this.tone({ type: 'square', f0: 900, f1: 500, dur: 0.06, vol: 0.07 }); }\n  fuseTick() { this.tone({ type: 'square', f0: 620 + Math.random() * 80, dur: 0.05, vol: 0.05 }); this.burst({ dur: 0.04, f: 2500, type: 'highpass', vol: 0.05 }); }\n  fuseDone() { [520, 660, 880].forEach((f, i) => setTimeout(() => this.tone({ type: 'triangle', f0: f, dur: 0.25, vol: 0.18 }), i * 110)); }\n  alarm() { for (let i = 0; i < 6; i++) setTimeout(() => this.tone({ type: 'sawtooth', f0: 420, f1: 760, dur: 0.38, vol: 0.14 }), i * 420); }\n  chat() { this.tone({ type: 'sine', f0: 880, dur: 0.07, vol: 0.05 }); }\n\n  transform() {\n    this.tone({ type: 'sawtooth', f0: 90, f1: 30, dur: 1.4, vol: 0.35 });\n    this.burst({ dur: 1.2, f: 200, q: 1.5, vol: 0.4 });\n    this.tone({ type: 'square', f0: 1400, f1: 80, dur: 0.9, vol: 0.08 });\n  }\n  growl(pan = 0, vol = 0.3) {\n    this.tone({ type: 'sawtooth', f0: 110, f1: 55, dur: 0.9, vol, pan });\n    this.burst({ dur: 0.8, f: 260, q: 2, vol: vol * 0.8, pan });\n  }\n  swing(pan = 0) { this.burst({ dur: 0.18, f: 900, q: 0.5, type: 'bandpass', vol: 0.2, pan }); }\n  hit() {\n    this.tone({ type: 'sine', f0: 120, f1: 40, dur: 0.35, vol: 0.5 });\n    this.burst({ dur: 0.25, f: 700, vol: 0.4 });\n  }\n  scream() { this.tone({ type: 'sawtooth', f0: 900, f1: 260, dur: 0.7, vol: 0.12 }); this.tone({ type: 'square', f0: 1300, f1: 400, dur: 0.6, vol: 0.05 }); }\n  ping() { this.tone({ type: 'sine', f0: 300, f1: 160, dur: 0.6, vol: 0.18 }); }\n  win() { [523, 659, 784, 1047].forEach((f, i) => setTimeout(() => this.tone({ type: 'triangle', f0: f, dur: 0.5, vol: 0.2 }), i * 160)); }\n  lose() { [330, 262, 196, 131].forEach((f, i) => setTimeout(() => this.tone({ type: 'sawtooth', f0: f, dur: 0.6, vol: 0.15 }), i * 260)); }\n\n  // 심장 박동: 괴물이 가까울수록 빨라지고 커짐 (rate 0 이면 정지)\n  setHeartbeat(rate, vol) { this.hbRate = rate; this.hbVol = vol; }\n  tickHeartbeat(dt) {\n    if (!this.ready || this.hbRate <= 0) return;\n    this.hbTimer -= dt;\n    if (this.hbTimer > 0) return;\n    this.hbTimer = 1 / this.hbRate;\n    const v = this.hbVol;\n    this.tone({ type: 'sine', f0: 62, f1: 38, dur: 0.16, vol: 0.55 * v });\n    setTimeout(() => this.tone({ type: 'sine', f0: 52, f1: 34, dur: 0.18, vol: 0.4 * v }), 170);\n  }\n}\n", "/js/avatars.js": "// 플레이어 모델 v2\n//  · 사람: 어깨-팔꿈치-손, 엉덩이-무릎-발 관절이 따로 꺾이는 뼈대 구조. 가방, 머리 모양, 손전등을 든 자세.\n//  · 괴물: 2.8m 의 길쭈한 변종. 팔이 무릎까지 늘어지고, 갈비뼈·등뼈 가시·빛나는 눈·이빨이 둘러진 입.\n// 모델은 -Z 방향(카메라 정면)을 보고 서 있고, 발바닥이 y=0 입니다.\nimport * as THREE from 'three';\nimport { makeNameSprite, makeMonsterFace, makeGlow } from './textures.js';\n\nconst SKINS = [0xf0c8a0, 0xd9a577, 0xb07b50, 0x8d5a3a, 0xf5d5b8];\nconst HAIRS = [0x1b1208, 0x3a2412, 0x0e0e0e, 0x5a3a1a, 0x8a6a3a];\nconst PANTS = [0x2a3140, 0x3b3b3b, 0x4a3b2a, 0x23303a];\nconst clamp = (v, a, b) => Math.max(a, Math.min(b, v));\n\nlet monsterFaceTex = null, glowTex = null;\n\nfunction mat(color, rough = 0.85, metal = 0) { return new THREE.MeshStandardMaterial({ color, roughness: rough, metalness: metal }); }\nfunction pivot(x, y, z) { const g = new THREE.Group(); g.position.set(x, y, z); return g; }\nfunction put(parent, mesh, x, y, z) { mesh.position.set(x, y, z); parent.add(mesh); return mesh; }\nfunction cap(r, len, m, shadow = true) { const k = new THREE.Mesh(new THREE.CapsuleGeometry(r, len, 4, 10), m); k.castShadow = shadow; return k; }\nfunction box(w, h, d, m) { return new THREE.Mesh(new THREE.BoxGeometry(w, h, d), m); }\nfunction ball(r, m, sx = 1, sy = 1, sz = 1) { const k = new THREE.Mesh(new THREE.SphereGeometry(r, 14, 10), m); k.scale.set(sx, sy, sz); return k; }\nfunction hash(str) { let h = 0; for (let i = 0; i < str.length; i++) h = (h * 31 + str.charCodeAt(i)) | 0; return Math.abs(h); }\n\nexport class Avatar {\n  constructor(id, name, color) {\n    this.id = id; this.name = name;\n    this.group = new THREE.Group();\n    this.yaw = 0; this.pitch = 0;\n    this.target = { x: 0, z: 0, r: 0, pt: 0 };\n    this.speed = 0; this.phase = 0; this.anim = 0; this.time = Math.random() * 50;\n    this.form = 'human'; this.state = 'alive'; this.flash = false;\n    this.swingT = 0; this.twitch = 0;\n    this.human = this.buildHuman(color, hash(id + name));\n    this.monster = this.buildMonster();\n    this.monster.root.visible = false;\n    this.group.add(this.human.root, this.monster.root);\n    this.tag = makeNameSprite(name, color);\n    this.tag.position.y = 2.05;\n    this.group.add(this.tag);\n    this.setFlash(false);\n  }\n\n  // ───────────────── 사람 ─────────────────\n  buildHuman(color, h) {\n    const skin = mat(SKINS[h % SKINS.length], 0.65);\n    const hairC = HAIRS[(h >> 3) % HAIRS.length];\n    const hairM = mat(hairC, 0.9);\n    const jacket = mat(new THREE.Color(color).multiplyScalar(0.85), 0.82);\n    const jacketDk = mat(new THREE.Color(color).multiplyScalar(0.45), 0.88);\n    const pants = mat(PANTS[(h >> 5) % PANTS.length], 0.9);\n    const shoe = mat(0x141414, 0.55);\n    const dark = mat(0x111111, 0.5, 0.3);\n\n    const root = new THREE.Group();\n    const hips = pivot(0, 0.95, 0); root.add(hips);\n    put(hips, box(0.32, 0.17, 0.2, pants), 0, 0, 0).castShadow = true;           // 골반\n    put(hips, box(0.34, 0.04, 0.22, dark), 0, 0.085, 0);                          // 벨트\n    const spine = pivot(0, 0.06, 0); hips.add(spine);\n    const torso = cap(0.16, 0.22, jacket); torso.scale.z = 0.72; put(spine, torso, 0, 0.27, 0);\n    for (const s of [-1, 1]) put(spine, ball(0.062, jacket), s * 0.215, 0.5, 0);  // 어깨\n    put(spine, box(0.27, 0.34, 0.13, jacketDk), 0, 0.3, 0.17).castShadow = true;  // 가방\n    put(spine, box(0.2, 0.12, 0.04, jacketDk), 0, 0.2, 0.25);                     // 가방 앞주머니\n    for (const s of [-1, 1]) put(spine, box(0.03, 0.3, 0.02, dark), s * 0.09, 0.32, -0.115); // 멜빵\n    const neck = new THREE.Mesh(new THREE.CylinderGeometry(0.045, 0.05, 0.1, 10), skin); put(spine, neck, 0, 0.57, 0);\n\n    const headG = pivot(0, 0.58, 0); spine.add(headG);\n    const head = ball(0.115, skin, 0.9, 1.08, 1); head.castShadow = true; put(headG, head, 0, 0.13, 0);\n    for (const s of [-1, 1]) {\n      put(headG, ball(0.022, skin), s * 0.103, 0.13, 0.005);                                              // 귀\n      put(headG, ball(0.02, mat(0xf4f4f0, 0.4)), s * 0.043, 0.15, -0.102);                                // 눈 흰자\n      put(headG, ball(0.0105, mat(0x111111, 0.3)), s * 0.043, 0.15, -0.119);                             // 눈동자\n      put(headG, box(0.045, 0.009, 0.01, hairM), s * 0.043, 0.188, -0.104);                               // 눈썹\n    }\n    const nose = new THREE.Mesh(new THREE.ConeGeometry(0.014, 0.04, 8), skin); nose.rotation.x = -Math.PI / 2; put(headG, nose, 0, 0.118, -0.117);\n    put(headG, box(0.05, 0.007, 0.006, mat(0x3a1a18, 0.6)), 0, 0.075, -0.108);                            // 입\n    const hairType = (h >> 7) % 3;\n    const hairCap = new THREE.Mesh(new THREE.SphereGeometry(0.123, 16, 12, 0, Math.PI * 2, 0, Math.PI * 0.58), hairType === 2 ? mat(new THREE.Color(color).multiplyScalar(0.6), 0.9) : hairM);\n    hairCap.rotation.x = -0.18; put(headG, hairCap, 0, 0.152, 0.004);\n    if (hairType === 1) put(headG, box(0.2, 0.26, 0.07, hairM), 0, 0.06, 0.1);                           // 긴 머리\n    if (hairType === 2) put(headG, ball(0.03, mat(0xeeeeee, 0.9)), 0, 0.275, 0);                          // 비니 방울\n    // 손전등 빛줄기(머리에 붙어 시선을 따라감)\n    const coneGeo = new THREE.ConeGeometry(1.3, 7, 24, 1, true); coneGeo.translate(0, -3.5, 0);\n    const cone = new THREE.Mesh(coneGeo, new THREE.MeshBasicMaterial({ color: 0xfff2b0, transparent: true, opacity: 0.055, blending: THREE.AdditiveBlending, depthWrite: false, side: THREE.DoubleSide }));\n    cone.rotation.x = Math.PI / 2; put(headG, cone, 0.1, -0.12, -0.2);\n\n    // 팔: 어깨 → 팔꿈치 → 손\n    const mkArm = (s) => {\n      const shoulder = pivot(s * 0.225, 0.5, 0); spine.add(shoulder);\n      put(shoulder, cap(0.05, 0.2, jacket), 0, -0.15, 0);\n      const elbow = pivot(0, -0.3, 0); shoulder.add(elbow);\n      put(elbow, cap(0.042, 0.2, jacket), 0, -0.14, 0);\n      put(elbow, ball(0.05, skin), 0, -0.31, 0);\n      return { shoulder, elbow };\n    };\n    const L = mkArm(-1), R = mkArm(1);\n    const torch = new THREE.Mesh(new THREE.CylinderGeometry(0.024, 0.03, 0.17, 10), dark); torch.rotation.x = Math.PI / 2; put(R.elbow, torch, 0, -0.31, -0.08);\n    this.torch = torch;\n\n    // 다리: 엉덩이 → 무릎 → 발\n    const mkLeg = (s) => {\n      const thigh = pivot(s * 0.1, 0, 0); hips.add(thigh);\n      put(thigh, cap(0.075, 0.28, pants), 0, -0.215, 0);\n      const knee = pivot(0, -0.43, 0); thigh.add(knee);\n      put(knee, cap(0.06, 0.31, pants), 0, -0.215, 0);\n      put(knee, box(0.12, 0.08, 0.27, shoe), 0, -0.47, -0.05).castShadow = true;\n      return { thigh, knee };\n    };\n    const LL = mkLeg(-1), RL = mkLeg(1);\n    root.scale.setScalar(0.96);\n    return {\n      root, hips, spine, headG, cone,\n      armL: L.shoulder, elbowL: L.elbow, armR: R.shoulder, elbowR: R.elbow,\n      thighL: LL.thigh, kneeL: LL.knee, thighR: RL.thigh, kneeR: RL.knee,\n    };\n  }\n\n  // ───────────────── 괴물 ─────────────────\n  buildMonster() {\n    if (!monsterFaceTex) monsterFaceTex = makeMonsterFace();\n    if (!glowTex) glowTex = makeGlow('255,50,25');\n    const body = mat(0x0b0b0c, 0.38, 0.25);          // 젖은 듯 윤기 도는 검은 몸\n    const bone = mat(0xcfc6ae, 0.7);\n    const pale = mat(0xd8d2c0, 0.6);\n    const mouthM = new THREE.MeshBasicMaterial({ color: 0x120405 });\n    const toothM = mat(0xeee6cf, 0.35);\n\n    const root = new THREE.Group();\n    const hips = pivot(0, 1.1, 0); root.add(hips);\n    put(hips, ball(0.12, body, 1.2, 0.7, 0.8), 0, 0, 0);\n    const spine = pivot(0, 0.1, 0); hips.add(spine);\n    const torso = cap(0.11, 0.65, body); torso.scale.z = 0.72; put(spine, torso, 0, 0.43, 0);\n    for (let i = 0; i < 6; i++) {                                           // 앞으로 드러난 갈비뼈\n      const rib = new THREE.Mesh(new THREE.TorusGeometry(0.108 - Math.abs(i - 2.5) * 0.004, 0.0075, 6, 16, Math.PI), bone);\n      rib.rotation.x = -Math.PI / 2; rib.scale.set(1, 0.75, 1); put(spine, rib, 0, 0.3 + i * 0.075, 0);\n    }\n    for (let i = 0; i < 7; i++) {                                           // 등뼈 가시\n      const sp = new THREE.Mesh(new THREE.ConeGeometry(0.018, 0.13 - i * 0.008, 6), bone);\n      sp.rotation.x = Math.PI / 2 + 0.45; put(spine, sp, 0, 0.12 + i * 0.1, 0.1);\n    }\n    const neck = new THREE.Mesh(new THREE.CylinderGeometry(0.03, 0.04, 0.26, 8), pale); put(spine, neck, 0, 0.99, 0);\n\n    // 머리: 길쭉한 두개골 + 번뜩이는 눈 + 이빨 두른 입\n    const headG = pivot(0, 1.12, 0); spine.add(headG);\n    const skull = ball(0.17, pale, 0.8, 1.45, 0.95); skull.castShadow = true; put(headG, skull, 0, 0.26, 0);\n    const face = new THREE.Mesh(new THREE.CircleGeometry(0.15, 24), new THREE.MeshBasicMaterial({ map: monsterFaceTex }));\n    face.scale.set(0.82, 1.45, 1); face.rotation.y = Math.PI; put(headG, face, 0, 0.26, -0.158);\n    const eyes = [];\n    for (const s of [-1, 1]) {\n      put(headG, ball(0.02, new THREE.MeshBasicMaterial({ color: 0xff3a1a })), s * 0.058, 0.33, -0.162);\n      const glow = new THREE.Sprite(new THREE.SpriteMaterial({ map: glowTex, transparent: true, blending: THREE.AdditiveBlending, depthWrite: false, opacity: 0.95 }));\n      glow.scale.set(0.2, 0.2, 1); put(headG, glow, s * 0.058, 0.33, -0.17); eyes.push(glow);\n    }\n    const mouthG = pivot(0, 0.12, -0.152); headG.add(mouthG);\n    const mouth = new THREE.Mesh(new THREE.CircleGeometry(1, 24), mouthM); mouth.scale.set(0.105, 0.045, 1); mouth.rotation.y = Math.PI; mouthG.add(mouth);\n    const TEETH = 18;\n    for (let i = 0; i < TEETH; i++) {                                       // 입 둘레의 뾰족한 이빨\n      const th = (i / TEETH) * Math.PI * 2, x = Math.cos(th) * 0.105, y = Math.sin(th) * 0.045;\n      const tooth = new THREE.Mesh(new THREE.ConeGeometry(0.0085, 0.05 + (i % 3) * 0.012, 5), toothM);\n      tooth.position.set(x, y, -0.004);\n      tooth.rotation.z = Math.atan2(x, -y); // 끝이 입 중심을 향함\n      mouthG.add(tooth);\n    }\n\n    // 팔: 무릎까지 늘어진 긴 팔 + 갈고리 손톱\n    const mkArm = (s) => {\n      const shoulder = pivot(s * 0.2, 0.78, 0); spine.add(shoulder);\n      put(shoulder, cap(0.032, 0.69, body), 0, -0.375, 0);\n      const elbow = pivot(0, -0.75, 0); shoulder.add(elbow);\n      put(elbow, cap(0.028, 0.79, body), 0, -0.425, 0);\n      const hand = pivot(0, -0.85, 0); elbow.add(hand);\n      put(hand, ball(0.04, pale, 1, 1.3, 0.8), 0, -0.03, 0);\n      const claws = [];\n      for (let i = 0; i < 5; i++) {\n        const c = new THREE.Mesh(new THREE.ConeGeometry(0.007, 0.24, 5), bone);\n        c.rotation.x = Math.PI; c.rotation.z = (i - 2) * 0.13; c.position.set((i - 2) * 0.017, -0.17, 0);\n        hand.add(c); claws.push(c);\n      }\n      return { shoulder, elbow, hand, claws };\n    };\n    const L = mkArm(-1), R = mkArm(1);\n\n    // 다리: 길고 가는 다리 + 발톱\n    const mkLeg = (s) => {\n      const thigh = pivot(s * 0.09, 0, 0); hips.add(thigh);\n      put(thigh, cap(0.045, 0.51, body), 0, -0.3, 0);\n      const knee = pivot(0, -0.6, 0); thigh.add(knee);\n      put(knee, cap(0.035, 0.45, body), 0, -0.26, 0);\n      for (let i = 0; i < 3; i++) {\n        const c = new THREE.Mesh(new THREE.ConeGeometry(0.01, 0.12, 5), bone);\n        c.rotation.x = -Math.PI / 2; put(knee, c, (i - 1) * 0.03, -0.53, -0.06);\n      }\n      return { thigh, knee };\n    };\n    const LL = mkLeg(-1), RL = mkLeg(1);\n    return {\n      root, hips, spine, headG, eyes, mouthG,\n      armL: L.shoulder, elbowL: L.elbow, handL: L.hand, clawsL: L.claws,\n      armR: R.shoulder, elbowR: R.elbow, handR: R.hand, clawsR: R.claws,\n      thighL: LL.thigh, kneeL: LL.knee, thighR: RL.thigh, kneeR: RL.knee,\n    };\n  }\n\n  // ───────────────── 상태 ─────────────────\n  setFlash(on) {\n    this.flash = !!on;\n    this.human.cone.visible = this.flash && this.form === 'human' && this.state === 'alive';\n  }\n\n  setMonsterForm(on) {\n    this.form = on ? 'monster' : 'human';\n    this.human.root.visible = !on;\n    this.monster.root.visible = on;\n    this.tag.visible = !on && this.state === 'alive';\n    this.setFlash(this.flash);\n  }\n\n  setState(s) {\n    this.state = s;\n    const alive = s === 'alive';\n    this.group.visible = s !== 'ghost';\n    this.tag.visible = alive && this.form === 'human';\n    const b = this.form === 'monster' ? this.monster : this.human;\n    if (s === 'dead') {\n      // 등을 대고 누운 자세 + 팔다리가 벌어지고 고개가 꺾임\n      b.root.rotation.x = Math.PI / 2; b.root.position.y = 0.2; b.root.position.z = -0.8;\n      if (b === this.human) {\n        const h = this.human;\n        h.armL.rotation.set(0.1, 0, -0.75); h.armR.rotation.set(0.1, 0, 0.75);\n        h.elbowL.rotation.x = 0.3; h.elbowR.rotation.x = 0.2;\n        h.thighL.rotation.set(0, 0, -0.16); h.thighR.rotation.set(0, 0, 0.12);\n        h.kneeL.rotation.x = -0.05; h.kneeR.rotation.x = -0.12;\n        h.headG.rotation.set(0.1, 0, 0.35);\n      }\n    } else {\n      b.root.rotation.x = 0; b.root.position.y = 0; b.root.position.z = 0;\n    }\n    this.setFlash(this.flash);\n  }\n\n  setTarget(x, z, r, pt, a, f) {\n    this.target.x = x; this.target.z = z; this.target.r = r; this.target.pt = pt || 0;\n    this.anim = a || 0;\n    this.setFlash(!!f);\n  }\n\n  teleport(x, z, r = 0) {\n    this.group.position.set(x, 0, z);\n    this.target.x = x; this.target.z = z; this.target.r = r; this.yaw = r;\n    this.group.rotation.y = r;\n  }\n\n  // ───────────────── 매 프레임 ─────────────────\n  update(dt, camPos) {\n    if (this.state === 'ghost') return;\n    const pos = this.group.position;\n    if (this.state === 'dead') { this.group.rotation.y = this.yaw; return; }\n    this.time += dt;\n    const k = 1 - Math.exp(-dt * 14);\n    const dx = this.target.x - pos.x, dz = this.target.z - pos.z;\n    const inst = Math.hypot(dx, dz) * k / Math.max(dt, 0.001);\n    this.speed += (inst - this.speed) * Math.min(1, dt * 8);\n    pos.x += dx * k; pos.z += dz * k;\n    let dr = this.target.r - this.yaw;\n    dr = Math.atan2(Math.sin(dr), Math.cos(dr));\n    this.yaw += dr * k;\n    this.group.rotation.y = this.yaw;\n    this.pitch += (this.target.pt - this.pitch) * k;\n\n    const moving = clamp(this.speed / 3.2, 0, 1);\n    const run = clamp((this.speed - 3.6) / 2.2, 0, 1);\n    this.phase += dt * (2.4 + this.speed * 1.55);\n    if (this.form === 'monster') this.animMonster(dt, moving, run); else this.animHuman(dt, moving, run);\n\n    if (camPos && this.tag.visible) {\n      const d = Math.hypot(camPos.x - pos.x, camPos.z - pos.z);\n      this.tag.material.opacity = d < 16 ? Math.min(1, (16 - d) / 5) : 0;\n    }\n  }\n\n  animHuman(dt, moving, run) {\n    const h = this.human, ph = this.phase, s = Math.sin(ph), c = Math.cos(ph), t = this.time;\n    const A = (0.5 + 0.38 * run) * moving;\n    h.thighL.rotation.x = s * A; h.thighR.rotation.x = -s * A;\n    const kb = 0.08 * moving, ks = (0.3 + 0.55 * run) * moving;\n    h.kneeL.rotation.x = -(kb + ks * Math.max(0, c));      // 다리를 앞으로 휘두를 때 무릎이 접힘\n    h.kneeR.rotation.x = -(kb + ks * Math.max(0, -c));\n    // 팔은 다리 반대로. 손전등을 켰으면 오른팔을 앞으로 들고 있음\n    h.armL.rotation.x = -s * A * 0.95; h.elbowL.rotation.x = 0.15 + 0.12 * moving + 0.6 * run * moving;\n    if (this.flash) { h.armR.rotation.x = 0.55 + s * 0.03 * moving; h.elbowR.rotation.x = 0.95; }\n    else { h.armR.rotation.x = s * A * 0.95; h.elbowR.rotation.x = 0.15 + 0.12 * moving + 0.6 * run * moving; }\n    h.armL.rotation.z = -0.05 - 0.04 * (1 - moving); h.armR.rotation.z = this.flash ? 0.02 : 0.05 + 0.04 * (1 - moving);\n    h.hips.position.y = 0.95 + Math.abs(c) * (0.025 + 0.03 * run) * moving - 0.01 * run;\n    h.hips.rotation.y = -s * 0.06 * moving;\n    h.spine.rotation.y = s * 0.08 * moving;\n    h.spine.rotation.x = -0.03 * moving - 0.2 * run * moving;               // 달릴 땐 상체가 숙여짐\n    h.spine.scale.y = 1 + Math.sin(t * 1.7) * 0.008;                        // 숨쉬기\n    h.headG.rotation.x = this.pitch * 0.7 - h.spine.rotation.x;\n    h.headG.rotation.y = Math.sin(t * 0.55) * 0.12 * (1 - moving);          // 서 있을 땐 두리번\n  }\n\n  animMonster(dt, moving, run) {\n    const m = this.monster, ph = this.phase * 0.8, s = Math.sin(ph), c = Math.cos(ph), t = this.time;\n    const lunge = Math.max(0, this.swingT) / 0.35;\n    const A = (0.42 + 0.35 * run) * moving;\n    m.thighL.rotation.x = s * A; m.thighR.rotation.x = -s * A;\n    const ks = (0.5 + 0.5 * run) * moving;\n    m.kneeL.rotation.x = -(0.1 + ks * Math.max(0, c)); m.kneeR.rotation.x = -(0.1 + ks * Math.max(0, -c));\n    m.hips.position.y = 1.1 + Math.abs(c) * 0.035 * moving - 0.04 * run;\n    m.hips.rotation.z = s * 0.06 * moving;                                  // 비틀거리는 걸음\n    m.hips.rotation.y = -s * 0.1 * moving;\n    m.spine.rotation.x = -0.1 * moving - 0.38 * run * moving + lunge * 0.0; // 달릴 땐 몸을 앞으로 던짐\n    m.spine.scale.y = 1 + Math.sin(t * 1.3) * 0.012;\n    if (lunge <= 0) {\n      // 길게 늘어진 팔이 걸음에 맞춰 흔들림 (달리면 뒤로 젖혀짐)\n      const back = run * 0.9;\n      m.armL.rotation.x = -s * A * 0.5 + back; m.armR.rotation.x = s * A * 0.5 + back;\n      m.armL.rotation.z = 0.12 + Math.sin(t * 0.9) * 0.04; m.armR.rotation.z = -0.12 - Math.sin(t * 0.9 + 1) * 0.04;\n      m.elbowL.rotation.x = 0.28 + Math.sin(ph * 0.5 + 1) * 0.12; m.elbowR.rotation.x = 0.28 + Math.sin(ph * 0.5 + 2) * 0.12;\n    }\n    // 손가락 꿈틀\n    for (const claws of [m.clawsL, m.clawsR]) claws.forEach((cl, i) => { cl.rotation.x = Math.PI + Math.sin(t * 6 + i * 1.7) * 0.18; });\n    // 머리: 느리게 기울며 고개를 돌리다가 가끔 뚝 꺾임\n    this.twitch = Math.max(0, this.twitch - dt * 6);\n    if (Math.random() < dt * 0.6) this.twitch = 1;\n    m.headG.rotation.z = Math.sin(t * 0.8) * 0.16 + (this.twitch > 0.3 ? (Math.random() - 0.5) * 0.5 * this.twitch : 0);\n    m.headG.rotation.y = Math.sin(t * 0.5) * 0.3 * (1 - moving);\n    m.headG.rotation.x = this.pitch * 0.6 - m.spine.rotation.x;\n    // 눈이 심장박동처럼 번뜩임\n    const pulse = 0.75 + Math.sin(t * 5) * 0.2 + (Math.random() < 0.02 ? 0.3 : 0);\n    m.eyes.forEach((e) => { e.material.opacity = clamp(pulse, 0.3, 1); e.scale.set(0.2 * pulse + 0.03, 0.2 * pulse + 0.03, 1); });\n    // 가끔 몸이 지직거리듯 순간 떨림\n    m.root.position.x = Math.random() < dt * 0.25 ? (Math.random() - 0.5) * 0.12 : m.root.position.x * 0.6;\n  }\n\n  // 공격: 두 팔을 번쩍 들어 내리치며 앞으로 덮침\n  swing() { this.swingT = 0.35; }\n  tickSwing(dt) {\n    if (!(this.swingT > 0)) { if (this.swingT !== 0 && this.form === 'monster') this.monster.root.position.z = 0; this.swingT = 0; return; }\n    this.swingT -= dt;\n    const p = 1 - Math.max(0, this.swingT) / 0.35;                         // 0 → 1\n    const a = Math.sin(p * Math.PI);\n    const m = this.monster;\n    m.armL.rotation.x = -a * 2.6; m.armR.rotation.x = -a * 2.6;\n    m.elbowL.rotation.x = 0.2 + a * 0.4; m.elbowR.rotation.x = 0.2 + a * 0.4;\n    m.armL.rotation.z = 0.12 + a * 0.2; m.armR.rotation.z = -0.12 - a * 0.2;\n    m.spine.rotation.x = -a * 0.45;\n    m.root.position.z = -a * 0.5;\n    if (this.swingT <= 0) { m.root.position.z = 0; this.swingT = 0; }\n  }\n\n  dispose() {\n    this.group.traverse((o) => {\n      if (o.geometry) o.geometry.dispose();\n      if (o.material) {\n        const ms = Array.isArray(o.material) ? o.material : [o.material];\n        ms.forEach((m) => { if (m.map && m.map !== monsterFaceTex && m.map !== glowTex) m.map.dispose(); m.dispose(); });\n      }\n    });\n  }\n}\n", "/js/main.js": "// 게임 본체: 화면 전환, 입력, 이동, 서버 메시지 처리, HUD\nimport * as THREE from 'three';\nimport { generate, FUSE_RANGE, EXIT_RANGE, WALL_H } from './mapgen.js';\nimport { World, TUNE } from './world.js';\nimport { Avatar } from './avatars.js';\nimport { Sound } from './audio.js';\nimport { Net } from './net.js';\n\nconst $ = (id) => document.getElementById(id);\nconst clamp = (v, a, b) => Math.max(a, Math.min(b, v));\nconst now = () => performance.now();\n\n// ───────────────────────── 렌더러 / 장면 ─────────────────────────\nconst renderer = new THREE.WebGLRenderer({ antialias: true, powerPreference: 'high-performance' });\nrenderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 1.75));\nrenderer.setSize(innerWidth, innerHeight);\nrenderer.toneMapping = THREE.ACESFilmicToneMapping;\nrenderer.toneMappingExposure = TUNE.exposure;\nrenderer.shadowMap.enabled = true;\nrenderer.shadowMap.type = THREE.PCFSoftShadowMap;\n$('view').appendChild(renderer.domElement);\n\nconst scene = new THREE.Scene();\nscene.background = new THREE.Color(0x0a0803);\nscene.fog = new THREE.FogExp2(TUNE.fogColor, TUNE.fogDensity);\nconst camera = new THREE.PerspectiveCamera(72, innerWidth / innerHeight, 0.05, 90);\nscene.add(camera);\nscene.add(new THREE.HemisphereLight(0xfff1b0, 0x6b5a22, TUNE.hemi));\n\n// 손전등\nconst flash = new THREE.SpotLight(0xfff4d0, TUNE.flash, 30, 0.52, 0.55, 1.6);\nflash.castShadow = true; flash.shadow.mapSize.set(1024, 1024); flash.shadow.bias = -0.0005;\nflash.shadow.camera.near = 0.2; flash.shadow.camera.far = 30;\nflash.position.set(0.18, -0.12, 0);\nflash.target.position.set(0, 0, -6);\ncamera.add(flash); camera.add(flash.target);\n// 괴물 시야(변신 중엔 손전등 대신 붉은 야간시야)\nconst nightVis = new THREE.PointLight(0xff5a3a, 0, 11, 2);\ncamera.add(nightVis);\n\n// 1인칭 괴물 팔\nconst viewArms = new THREE.Group();\n{\n  const m = new THREE.MeshStandardMaterial({ color: 0x0b0b0b, roughness: 0.9 });\n  for (const s of [-1, 1]) {\n    const arm = new THREE.Mesh(new THREE.CylinderGeometry(0.03, 0.06, 0.9, 8), m);\n    arm.position.set(s * 0.42, -0.5, -0.55); arm.rotation.x = Math.PI / 2.4; arm.rotation.z = -s * 0.15;\n    const claw = new THREE.Mesh(new THREE.ConeGeometry(0.05, 0.28, 6), m);\n    claw.position.set(s * 0.46, -0.38, -1.0); claw.rotation.x = -Math.PI / 2;\n    viewArms.add(arm, claw);\n  }\n  viewArms.visible = false;\n  camera.add(viewArms);\n}\n\n// 필름 그레인\n{\n  const c = document.createElement('canvas'); c.width = c.height = 160;\n  const g = c.getContext('2d'), img = g.createImageData(160, 160);\n  for (let i = 0; i < img.data.length; i += 4) { const v = Math.random() * 255; img.data[i] = img.data[i + 1] = img.data[i + 2] = v; img.data[i + 3] = 255; }\n  g.putImageData(img, 0, 0);\n  $('grain').style.backgroundImage = `url(${c.toDataURL()})`;\n}\n\n// ───────────────────────── 상태 ─────────────────────────\nconst sound = new Sound();\nlet net = null, world = null;\nconst G = {\n  phase: 'menu', me: null, host: null, code: '', name: '', role: 'survivor', cfg: null, joined: false,\n  players: new Map(),            // id -> {id,name,color,state,avatar}\n  lobbyPlayers: [], fuseDone: [], exitOpen: false,\n  endAt: 0, countdownEnd: 0, myForm: false, tfUntil: 0, tfReadyAt: 0,\n  chatOpen: false, pings: [], armsT: 0, shake: 0, hurtT: 0, over: false, lastSend: 0, lastSentState: '',\n};\nconst S = {\n  x: 0, z: 0, yaw: 0, pitch: 0, gy: 1.6, alive: true, ghost: false, escaped: false, hp: 2, stamina: 1, lock: 0,\n  flash: true, bob: 0, stepDist: 0, speed: 0, deadT: 0, moving: 0, sprint: false,\n};\nconst keys = {};\nlet locked = false, holdE = false, lastRepair = 0, lastEsc = 0, lastAtk = 0;\n\n// ───────────────────────── 화면 ─────────────────────────\nfunction setScreen(name) {\n  for (const id of ['menu', 'lobby', 'role', 'result']) $(id).classList.toggle('show', id === name);\n  $('hud').classList.toggle('show', name === 'game');\n  updateBlocker();\n}\nfunction updateBlocker() {\n  const need = G.phase === 'playing' && !locked && !G.chatOpen && !G.over && $('conn').classList.contains('show') === false;\n  $('blocker').classList.toggle('show', need);\n}\nfunction toast(msg, ms = 2800) {\n  const t = $('toast'); t.textContent = msg; t.style.display = 'block';\n  clearTimeout(toast.h); toast.h = setTimeout(() => (t.style.display = 'none'), ms);\n}\nfunction feed(text, cls = '') {\n  const f = $('feed'), d = document.createElement('div'); d.className = 'm ' + cls; d.textContent = text; f.appendChild(d);\n  while (f.children.length > 4) f.removeChild(f.firstChild);\n  setTimeout(() => d.remove(), 4800);\n}\nfunction addChat(box, name, text, ghost, color) {\n  const d = document.createElement('div'); d.className = 'c' + (ghost ? ' ghost' : '');\n  const b = document.createElement('b'); b.textContent = (ghost ? '👻 ' : '') + name + ': '; if (color) b.style.color = color;\n  d.appendChild(b); d.appendChild(document.createTextNode(text));\n  box.appendChild(d);\n  while (box.children.length > 7) box.removeChild(box.firstChild);\n  box.scrollTop = box.scrollHeight;\n  if (box.id === 'chatlog') { setTimeout(() => d.classList.add('old'), 9000); setTimeout(() => d.remove(), 10500); }\n}\nconst ERR = { inprogress: '이미 게임이 진행 중인 방이에요.', full: '방이 가득 찼어요 (최대 8명).', host_only: '방장만 시작할 수 있어요.', need_players: '최소 2명이 있어야 시작할 수 있어요.', busy: '지금은 시작할 수 없어요.' };\n\n// ───────────────────────── 메뉴 / 로비 ─────────────────────────\nconst CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';\nfunction randomCode() { let s = ''; for (let i = 0; i < 4; i++) s += CODE_CHARS[Math.floor(Math.random() * CODE_CHARS.length)]; return s; }\ntry { $('name').value = localStorage.getItem('br_name') || ''; } catch { /* noop */ }\n{\n  const q = new URLSearchParams(location.search).get('room');\n  if (q) $('codeIn').value = q.toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6);\n}\n\nfunction enter(code) {\n  const name = $('name').value.trim().slice(0, 12);\n  if (!name) { $('err').textContent = '이름을 먼저 입력해 주세요.'; $('name').focus(); return; }\n  try { localStorage.setItem('br_name', name); } catch { /* noop */ }\n  $('err').textContent = '';\n  sound.init();\n  G.name = name; G.joined = false;\n  if (net) net.close();\n  net = new Net({ onMessage, onStatus });\n  $('conn').querySelector('div').textContent = '연결 중…';\n  $('conn').classList.add('show');\n  net.connect(code, name);\n}\n$('btnCreate').onclick = () => enter(randomCode());\n$('btnJoin').onclick = () => {\n  const c = $('codeIn').value.trim().toUpperCase().replace(/[^A-Z0-9]/g, '');\n  if (c.length < 3) { $('err').textContent = '방 코드를 입력해 주세요.'; return; }\n  enter(c);\n};\n$('codeIn').addEventListener('keydown', (e) => { if (e.key === 'Enter') $('btnJoin').click(); });\n$('name').addEventListener('keydown', (e) => { if (e.key === 'Enter') $('btnCreate').click(); });\n$('btnLeave').onclick = leaveRoom;\n$('btnStart').onclick = () => { sound.init(); net && net.send({ t: 'start' }); };\n$('roomCode').onclick = () => {\n  const url = `${location.origin}/?room=${G.code}`;\n  (navigator.clipboard ? navigator.clipboard.writeText(url) : Promise.reject()).then(() => toast('초대 링크를 복사했어요!'), () => toast('링크: ' + url, 6000));\n};\n$('lobbyChat').addEventListener('keydown', (e) => {\n  e.stopPropagation();\n  if (e.key === 'Enter') { const v = e.target.value.trim(); if (v) net.send({ t: 'chat', text: v }); e.target.value = ''; }\n});\n\nfunction leaveRoom() {\n  if (net) { try { sessionStorage.removeItem('br_token_' + G.code); } catch { /* noop */ } net.close(); net = null; }\n  disposeGame(); G.phase = 'menu'; G.joined = false; G.over = false;\n  document.exitPointerLock && document.exitPointerLock();\n  $('conn').classList.remove('show');\n  setScreen('menu');\n}\n\nfunction renderLobby() {\n  $('roomCode').textContent = G.code;\n  const ul = $('plist'); ul.innerHTML = '';\n  for (const p of G.lobbyPlayers) {\n    const li = document.createElement('li');\n    const dot = document.createElement('span'); dot.className = 'dot'; dot.style.background = p.color; dot.style.color = p.color;\n    const nm = document.createElement('span'); nm.textContent = p.name + (p.id === G.me ? ' (나)' : '');\n    li.append(dot, nm);\n    if (p.id === G.host) { const b = document.createElement('span'); b.className = 'badge'; b.textContent = '방장'; li.appendChild(b); }\n    ul.appendChild(li);\n  }\n  const n = G.lobbyPlayers.length, isHost = G.me === G.host;\n  $('btnStart').disabled = !(isHost && n >= 2);\n  $('btnStart').style.display = isHost ? '' : 'none';\n  $('lobbyHint').textContent = `${n}/8명 · ` + (isHost ? (n >= 2 ? '준비되면 게임 시작을 눌러요.' : '친구가 더 들어와야 시작할 수 있어요 (최소 2명).') : '방장이 시작하길 기다리는 중…') + ' 4~8명일 때 가장 재밌어요. 한 명이 몰래 괴물이 됩니다.';\n}\n\nfunction onStatus(s) {\n  const c = $('conn');\n  if (s === 'open') { c.classList.remove('show'); updateBlocker(); }\n  else if (s === 'reconnecting') { c.querySelector('div').textContent = '연결이 끊겼어요. 다시 연결하는 중…'; c.classList.add('show'); document.exitPointerLock && document.exitPointerLock(); updateBlocker(); }\n  else if (s === 'failed' || s === 'error') {\n    c.querySelector('div').textContent = '연결에 실패했어요.';\n    setTimeout(() => { c.classList.remove('show'); leaveRoom(); $('err').textContent = '서버에 연결할 수 없어요. 잠시 뒤 다시 시도해 주세요.'; }, 1800);\n  }\n}\n\n// ───────────────────────── 게임 시작/종료 ─────────────────────────\nfunction disposeGame() {\n  for (const p of G.players.values()) if (p.avatar) { scene.remove(p.avatar.group); p.avatar.dispose(); }\n  G.players.clear();\n  if (world) { world.dispose(); world = null; }\n  G.pings = []; G.fuseDone = []; G.exitOpen = false; G.myForm = false; G.tfUntil = 0; G.tfReadyAt = 0;\n  viewArms.visible = false; nightVis.intensity = 0;\n  $('ghostfx').style.display = 'none'; $('ghostbar').style.display = 'none'; $('radar').style.display = 'none';\n  $('chatlog').innerHTML = ''; $('feed').innerHTML = '';\n  sound.setHeartbeat(0, 0); sound.setDread(0);\n}\n\nfunction onStart(m) {\n  disposeGame();\n  G.over = false; G.me = m.me; G.role = m.role; G.cfg = m.cfg; G.phase = m.phase;\n  const layout = generate(m.seed);\n  world = new World(scene, layout);\n  G.fuseDone = layout.fuses.map(() => false);\n  for (const f of m.fuses) { world.setFuse(f.id, f.p, f.done); G.fuseDone[f.id] = !!f.done; }\n  if (m.exit.open) { world.openExit(); G.exitOpen = true; world.exitOpenT = 1; world.exitObj.pivot.rotation.y = -1.9; }\n\n  for (const p of m.players) {\n    const st = p.left ? 'left' : p.escaped ? 'escaped' : !p.alive ? 'dead' : 'alive';\n    const rec = { id: p.id, name: p.name, color: p.color, state: st, avatar: null };\n    G.players.set(p.id, rec);\n    if (p.id === m.me) {\n      Object.assign(S, { x: p.x, z: p.z, yaw: p.r || 0, pitch: 0, gy: 1.6, alive: st === 'alive', escaped: st === 'escaped', ghost: st !== 'alive', hp: p.hp, stamina: 1, deadT: 0, speed: 0 });\n      if (p.tf > 0) { G.myForm = true; G.tfUntil = now() + p.tf; }\n      continue;\n    }\n    const av = new Avatar(p.id, p.name, p.color);\n    av.teleport(p.x, p.z, p.r || 0);\n    if (p.tf > 0) av.setMonsterForm(true);\n    if (st === 'dead') av.setState('dead'); else if (st !== 'alive') av.setState('ghost');\n    scene.add(av.group); rec.avatar = av;\n  }\n  if (G.role === 'monster') G.tfReadyAt = now() + (m.tfReadyIn || 0);\n  setGhostUI();\n\n  if (m.phase === 'countdown') {\n    G.countdownEnd = now() + m.remaining;\n    $('roleBig').className = 'big ' + (G.role === 'monster' ? 'mon' : 'sur');\n    $('roleBig').textContent = G.role === 'monster' ? '당신은 괴물입니다' : '당신은 생존자입니다';\n    $('roleText').innerHTML = G.role === 'monster'\n      ? `사람인 척 섞여 있다가 <kbd>Q</kbd> 로 정체를 드러내 <b>좌클릭</b> 으로 생존자를 사냥하세요.<br>생존자가 퓨즈를 고치면 소음이 나서 위치 힌트가 레이더에 떠요. 첫 변신은 시작 ${Math.round(m.cfg.tfFirst / 1000)}초 뒤부터 가능해요.`\n      : `이 중 한 명은 몰래 괴물입니다. 퓨즈 3개를 <b>E 길게</b> 눌러 고치고 출구로 탈출하세요 (<b>${m.cfg.need}명 이상</b> 탈출하면 승리).<br>괴물이 변신하면 심장 소리가 커져요. 누굴 믿어야 할까요?`;\n    setScreen('role');\n  } else if (m.phase === 'playing') {\n    G.endAt = now() + m.remaining; setScreen('game');\n  } else { setScreen('game'); }\n  $('radar').style.display = 'block';\n  updateObjective();\n  resize();\n}\n\nfunction onGo(m) {\n  G.phase = 'playing'; G.endAt = now() + m.remaining;\n  if (G.role === 'monster') G.tfReadyAt = now() + G.cfg.tfFirst;\n  setScreen('game');\n  feed(G.role === 'monster' ? '사냥 시작. 아직은 사람인 척하세요.' : '퓨즈 3개를 찾아 고치세요!', '');\n}\n\nfunction onEnd(m) {\n  G.phase = 'ended'; G.over = true;\n  holdE = false; sound.setHeartbeat(0, 0);\n  const meMon = G.role === 'monster';\n  const won = (m.winner === 'survivors') !== meMon;\n  setTimeout(() => {\n    if (G.phase !== 'ended') return;\n    document.exitPointerLock && document.exitPointerLock();\n    $('winner').textContent = m.winner === 'survivors' ? '생존자 승리!' : '괴물 승리!';\n    $('winner').style.color = m.winner === 'survivors' ? 'var(--green)' : 'var(--red)';\n    const why = { escaped: '충분한 인원이 탈출했습니다.', caught: '탈출할 수 있는 생존자가 모자랍니다.', timeout: '시간이 다 됐습니다.', monster_left: '괴물이 도망쳤습니다.' };\n    $('reason').textContent = (why[m.reason] || '') + (m.monster ? `  괴물은 \"${m.monster.name}\" 였어요.` : '');\n    const ul = $('resultlist'); ul.innerHTML = '';\n    const lab = { monster: '👹 괴물', escaped: '🚪 탈출 성공', trapped: '⛓ 갇힘', dead: '💀 사망' };\n    for (const p of m.players) {\n      const li = document.createElement('li');\n      const dot = document.createElement('span'); dot.className = 'dot'; dot.style.background = p.color; dot.style.color = p.color;\n      const nm = document.createElement('span'); nm.textContent = p.name + (p.id === G.me ? ' (나)' : '');\n      const st = document.createElement('span'); st.className = 'st';\n      st.textContent = (lab[p.state] || '') + (p.role === 'monster' ? ` · 사냥 ${p.kills}명` : p.fuseSec ? ` · 수리 ${p.fuseSec}초` : '');\n      li.append(dot, nm, st); ul.appendChild(li);\n    }\n    let left = Math.round((m.next - 2200) / 1000);\n    $('nextHint').textContent = `${left}초 뒤 대기실로 돌아갑니다…`;\n    clearInterval(onEnd.h);\n    onEnd.h = setInterval(() => { left--; if (left <= 0 || G.phase !== 'ended') { clearInterval(onEnd.h); return; } $('nextHint').textContent = `${left}초 뒤 대기실로 돌아갑니다…`; }, 1000);\n    setScreen('result');\n    won ? sound.win() : sound.lose();\n  }, 2200);\n}\n\n// ───────────────────────── 서버 메시지 ─────────────────────────\nfunction avatarOf(id) { const p = G.players.get(id); return p && p.avatar; }\nfunction nameOf(id) { const p = G.players.get(id); return p ? p.name : '누군가'; }\nfunction panTo(x, z) {\n  const dx = x - S.x, dz = z - S.z, d = Math.hypot(dx, dz) || 1;\n  const rx = Math.cos(S.yaw), rz = -Math.sin(S.yaw);\n  return { d, pan: clamp((dx * rx + dz * rz) / d, -1, 1) };\n}\n\nfunction onMessage(m) {\n  switch (m.t) {\n    case 'welcome': G.me = m.id; G.host = m.host; G.code = m.code; G.joined = true; $('conn').classList.remove('show'); break;\n    case 'lobby':\n      if (G.phase !== 'menu' && G.phase !== 'lobby') { disposeGame(); G.over = false; document.exitPointerLock && document.exitPointerLock(); }\n      G.phase = 'lobby'; G.host = m.host; G.code = m.code; G.lobbyPlayers = m.players;\n      setScreen('lobby'); renderLobby(); break;\n    case 'start': onStart(m); break;\n    case 'go': onGo(m); break;\n    case 'p': { const a = avatarOf(m.i); if (a) a.setTarget(m.x, m.z, m.r, m.pt, m.a, m.f); break; }\n    case 'tp': S.x = m.x; S.z = m.z; break;\n    case 'fuse': {\n      if (!world) break;\n      world.setFuse(m.id, m.p, m.done);\n      if (m.done) {\n        G.fuseDone[m.id] = true; sound.fuseDone();\n        const n = G.fuseDone.filter(Boolean).length;\n        feed(`퓨즈 수리 완료 (${n}/${G.fuseDone.length})`, 'good'); updateObjective();\n      }\n      break;\n    }\n    case 'exit': if (world) { world.openExit(); G.exitOpen = true; feed('출구가 열렸다! 탈출하라!', 'good'); sound.alarm(); updateObjective(); } break;\n    case 'tf': {\n      if (m.id === G.me) {\n        G.myForm = m.on;\n        if (m.on) { G.tfUntil = now() + m.dur; sound.transform(); feed('정체를 드러냈다! 좌클릭으로 공격', 'bad'); }\n        else { G.tfUntil = 0; if (G.role === 'monster' && !m.noCd) G.tfReadyAt = Math.max(G.tfReadyAt, now() + (G.cfg ? G.cfg.tfCd : 40000)); feed('다시 사람으로 위장했다', ''); }\n        break;\n      }\n      const a = avatarOf(m.id); if (!a) break;\n      a.setMonsterForm(m.on);\n      if (m.on) {\n        const { d, pan } = panTo(a.group.position.x, a.group.position.z);\n        sound.growl(pan, clamp(1.2 - d / 25, 0.15, 0.8));\n        feed('괴물이 정체를 드러냈다!! 도망쳐!', 'bad'); flashFx();\n      } else feed('괴물이 다시 사람으로 위장했다…', '');\n      break;\n    }\n    case 'tfcd': G.tfReadyAt = now() + m.ms; break;\n    case 'atk': {\n      if (m.id === G.me) { G.armsT = 0.3; sound.swing(0); break; }\n      const a = avatarOf(m.id); if (!a) break;\n      a.swing(); const { pan, d } = panTo(a.group.position.x, a.group.position.z);\n      sound.swing(pan); if (d < 10) sound.growl(pan, 0.25);\n      break;\n    }\n    case 'hit': {\n      if (m.id === G.me) { S.hp = m.hp; sound.hit(); G.hurtT = 1; G.shake = 0.5; feed('공격당했다!', 'bad'); }\n      else { const a = avatarOf(m.id); if (a) { const { pan, d } = panTo(a.group.position.x, a.group.position.z); if (d < 20) sound.hit(); } }\n      break;\n    }\n    case 'dead': {\n      const rec = G.players.get(m.id); if (rec) rec.state = 'dead';\n      if (m.id === G.me) { S.alive = false; S.ghost = true; S.deadT = 0; S.gy = 1.6; S.hp = 0; sound.scream(); G.hurtT = 1.4; feed('당신은 괴물에게 잡혔습니다…', 'bad'); setGhostUI(); holdE = false; }\n      else { const a = avatarOf(m.id); if (a) { a.teleport(m.x, m.z, m.r); a.setState('dead'); } feed(`${nameOf(m.id)} 님이 잡혔다!`, 'bad'); sound.scream(); }\n      updateObjective(); break;\n    }\n    case 'esc': {\n      const rec = G.players.get(m.id); if (rec) rec.state = 'escaped';\n      if (m.id === G.me) { S.escaped = true; S.ghost = true; sound.win(); feed('탈출 성공!!', 'good'); setGhostUI(); holdE = false; }\n      else { const a = avatarOf(m.id); if (a) a.setState('ghost'); feed(`${nameOf(m.id)} 님이 탈출했다!`, 'good'); }\n      updateObjective(); break;\n    }\n    case 'left': {\n      const rec = G.players.get(m.id); if (rec) rec.state = 'left';\n      const a = avatarOf(m.id); if (a) a.setState('ghost');\n      feed(`${nameOf(m.id)} 님이 나갔다`, ''); updateObjective(); break;\n    }\n    case 'chat': {\n      const rec = G.players.get(m.id) || G.lobbyPlayers.find((p) => p.id === m.id);\n      addChat(G.phase === 'lobby' ? $('lobbylog') : $('chatlog'), m.name, m.text, m.ghost, rec && rec.color);\n      sound.chat(); break;\n    }\n    case 'ping': G.pings.push({ x: m.x, z: m.z, t: now() }); sound.ping(); feed('어딘가에서 수리 소음이 들린다', ''); break;\n    case 'end': onEnd(m); break;\n    case 'error':\n      if (!G.joined) { net && net.close(); net = null; $('conn').classList.remove('show'); setScreen('menu'); $('err').textContent = ERR[m.reason] || '입장할 수 없어요.'; }\n      else toast(ERR[m.reason] || '오류가 발생했어요.');\n      break;\n    default: break;\n  }\n}\n\nfunction flashFx() { const f = $('flashfx'); f.style.transition = 'none'; f.style.opacity = '0.55'; requestAnimationFrame(() => { f.style.transition = 'opacity .5s'; f.style.opacity = '0'; }); }\n\nfunction setGhostUI() {\n  const g = S.ghost && G.phase !== 'lobby';\n  $('ghostfx').style.display = g ? 'block' : 'none';\n  $('ghostbar').style.display = g ? 'block' : 'none';\n  $('ghostbar').firstChild && ($('ghostbar').innerHTML = (S.escaped ? '탈출 성공! 관전 중' : '관전 중') + ' — <kbd>WASD</kbd> 이동 · <kbd>Space</kbd>/<kbd>C</kbd> 위/아래 · <kbd>Shift</kbd> 빠르게');\n  if (g) { flash.intensity = 0; }\n}\n\n// ───────────────────────── 입력 ─────────────────────────\nfunction requestLock() {\n  if (G.phase !== 'playing' && G.phase !== 'countdown') return;\n  if (locked) return;\n  try { const p = renderer.domElement.requestPointerLock(); if (p && p.catch) p.catch(() => {}); } catch { /* noop */ }\n}\n$('blocker').addEventListener('click', () => { sound.init(); requestLock(); });\n$('role').addEventListener('click', () => { sound.init(); requestLock(); });\ndocument.addEventListener('pointerlockchange', () => { locked = document.pointerLockElement === renderer.domElement; updateBlocker(); if (!locked) { holdE = false; } });\n\ndocument.addEventListener('mousemove', (e) => {\n  if (!locked || G.chatOpen) return;\n  S.yaw -= (e.movementX || 0) * 0.0022;\n  S.pitch = clamp(S.pitch - (e.movementY || 0) * 0.0022, -1.45, 1.45);\n});\ndocument.addEventListener('mousedown', (e) => {\n  if (!locked || e.button !== 0) return;\n  tryAttack();\n});\nfunction tryAttack() {\n  if (G.phase !== 'playing' || G.role !== 'monster' || !G.myForm || !S.alive) return;\n  const t = now();\n  if (t - lastAtk < (G.cfg ? G.cfg.atkCd : 1100) - 50) return;\n  lastAtk = t; net.send({ t: 'atk' });\n}\n\nfunction toggleChat(open) {\n  const inp = $('chatinput');\n  if (open) {\n    if (G.phase !== 'playing' && G.phase !== 'countdown') return;\n    G.chatOpen = true; inp.style.display = 'block'; inp.value = '';\n    document.exitPointerLock && document.exitPointerLock();\n    setTimeout(() => inp.focus(), 30);\n  } else {\n    G.chatOpen = false; inp.style.display = 'none'; inp.blur();\n    setTimeout(requestLock, 30);\n  }\n  updateBlocker();\n}\n$('chatinput').addEventListener('keydown', (e) => {\n  e.stopPropagation();\n  if (e.key === 'Enter') { const v = e.target.value.trim(); if (v && net) net.send({ t: 'chat', text: v }); toggleChat(false); }\n  else if (e.key === 'Escape') { G.chatOpen = false; e.target.style.display = 'none'; e.target.blur(); updateBlocker(); }\n});\n\naddEventListener('keydown', (e) => {\n  if (e.target && e.target.tagName === 'INPUT') return;\n  if (e.code === 'Enter' && (G.phase === 'playing' || G.phase === 'countdown')) { e.preventDefault(); toggleChat(true); return; }\n  if (e.repeat) return;\n  keys[e.code] = true;\n  if (['Space', 'ArrowUp', 'ArrowDown', 'Tab'].includes(e.code)) e.preventDefault();\n  if (G.phase !== 'playing') return;\n  if (e.code === 'KeyE') holdE = true;\n  if (e.code === 'KeyF' && S.alive) { S.flash = !S.flash; sound.flashlight(); }\n  if (e.code === 'KeyQ' && G.role === 'monster' && S.alive && locked) {\n    if (!G.myForm) { if (now() >= G.tfReadyAt) net.send({ t: 'tf' }); else feed('아직 변신할 수 없다', ''); }\n    else net.send({ t: 'untf' });\n  }\n});\naddEventListener('keyup', (e) => { keys[e.code] = false; if (e.code === 'KeyE') holdE = false; });\naddEventListener('blur', () => { for (const k in keys) keys[k] = false; holdE = false; });\n\nfunction resize() { renderer.setSize(innerWidth, innerHeight); camera.aspect = innerWidth / innerHeight; camera.updateProjectionMatrix(); }\naddEventListener('resize', resize);\n\n// ───────────────────────── 매 프레임 ─────────────────────────\nfunction walkSpeed() {\n  if (G.role === 'monster' && G.myForm) return 5.3;\n  return S.sprint ? 5.4 : 3.5;\n}\n\nfunction updateMe(dt) {\n  const can = G.phase === 'playing' && locked && !G.chatOpen;\n  let mx = 0, mz = 0;\n  if (can) {\n    if (keys.KeyW || keys.ArrowUp) mz -= 1;\n    if (keys.KeyS || keys.ArrowDown) mz += 1;\n    if (keys.KeyA || keys.ArrowLeft) mx -= 1;\n    if (keys.KeyD || keys.ArrowRight) mx += 1;\n  }\n  const len = Math.hypot(mx, mz); if (len > 0) { mx /= len; mz /= len; }\n  const sy = Math.sin(S.yaw), cy = Math.cos(S.yaw);\n  const dx = cy * mx + sy * mz, dz = -sy * mx + cy * mz;\n  const shift = !!(keys.ShiftLeft || keys.ShiftRight);\n\n  if (S.ghost) {\n    // 유령: 벽을 통과하며 자유 비행\n    const sp = shift ? 13 : 7;\n    S.x = clamp(S.x + dx * sp * dt, 0.3, (world ? world.L.width : 80) - 0.3);\n    S.z = clamp(S.z + dz * sp * dt, 0.3, (world ? world.L.depth : 80) - 0.3);\n    S.deadT += dt;\n    if (!S.alive && !S.escaped && S.deadT < 1.4) S.gy += (0.35 - S.gy) * Math.min(1, dt * 4);\n    else {\n      let vy = 0; if (can && keys.Space) vy += 1; if (can && (keys.KeyC || keys.ControlLeft)) vy -= 1;\n      S.gy = clamp(S.gy + vy * 5 * dt, 0.3, WALL_H - 0.2);\n    }\n    S.speed = 0; S.moving = 0;\n    return;\n  }\n\n  // 스태미나\n  const wantRun = shift && len > 0 && can;\n  if (wantRun && S.stamina > 0 && !S.lock) S.sprint = true; else S.sprint = false;\n  if (S.sprint) { S.stamina -= dt * 0.26; if (S.stamina <= 0) { S.stamina = 0; S.lock = 1; } }\n  else { S.stamina = Math.min(1, S.stamina + dt * 0.16); if (S.lock && S.stamina > 0.3) S.lock = 0; }\n\n  const sp = walkSpeed();\n  let nx = S.x + dx * sp * dt, nz = S.z + dz * sp * dt;\n  if (world) { const r = world.collide(nx, nz); nx = r.x; nz = r.z; }\n  const moved = Math.hypot(nx - S.x, nz - S.z);\n  S.x = nx; S.z = nz;\n  S.speed = moved / Math.max(dt, 0.001);\n  S.moving = clamp(S.speed / 3.2, 0, 1);\n\n  // 발소리 / 머리 흔들림\n  S.bob += moved * 2.6;\n  S.stepDist += moved;\n  const stride = S.sprint || G.myForm ? 1.35 : 1.75;\n  if (S.stepDist > stride) { S.stepDist = 0; if (len > 0) sound.step(S.sprint); }\n}\n\nfunction sendPos(t) {\n  if (!net || !net.connected || G.phase !== 'playing' || !S.alive) return;\n  const a = S.speed > 0.4 ? (S.sprint || G.myForm ? 2 : 1) : 0;\n  const state = `${S.x.toFixed(1)},${S.z.toFixed(1)},${S.yaw.toFixed(1)},${S.pitch.toFixed(1)},${a},${S.flash && !G.myForm ? 1 : 0}`;\n  const gap = state === G.lastSentState ? 700 : 100;\n  if (t - G.lastSend < gap) return;\n  G.lastSend = t; G.lastSentState = state;\n  net.send({ t: 'p', x: +S.x.toFixed(2), z: +S.z.toFixed(2), r: +S.yaw.toFixed(2), pt: +S.pitch.toFixed(2), a, f: S.flash && !G.myForm ? 1 : 0 });\n}\n\nfunction interactions(t) {\n  const prompt = $('prompt');\n  let show = null;\n  if (G.phase === 'playing' && S.alive && G.role === 'survivor' && world) {\n    // 퓨즈\n    for (const o of world.fuseObjs) {\n      if (o.done) continue;\n      const d = Math.hypot(S.x - o.f.x, S.z - o.f.z);\n      if (d > FUSE_RANGE - 0.35) continue;\n      show = { type: 'fuse', o };\n      if (holdE && locked && t - lastRepair >= 400) { lastRepair = t; net.send({ t: 'repair', f: o.f.id }); sound.fuseTick(); }\n      break;\n    }\n    // 출구\n    if (G.exitOpen) {\n      const e = world.L.exit, d = Math.hypot(S.x - e.x, S.z - e.z);\n      if (d < EXIT_RANGE + 0.2) { show = { type: 'exit' }; if (t - lastEsc > 500) { lastEsc = t; net.send({ t: 'esc' }); } }\n    }\n  }\n  if (!show) { prompt.style.display = 'none'; return; }\n  prompt.style.display = 'block';\n  if (show.type === 'fuse') {\n    const p = show.o.progress;\n    prompt.innerHTML = (holdE ? '수리 중…' : '<kbd>E</kbd> 길게 눌러 퓨즈 수리') + `<div class=\"bar\"><i style=\"width:${(p * 100).toFixed(0)}%\"></i></div>`;\n  } else prompt.textContent = '탈출 중…';\n}\n\nfunction updateObjective() {\n  if (!G.cfg) return;\n  const total = G.fuseDone.length, done = G.fuseDone.filter(Boolean).length;\n  let alive = 0;\n  for (const p of G.players.values()) if (p.state === 'alive') alive++;\n  alive = Math.max(0, alive - 1); // 괴물 제외\n  let escaped = 0;\n  for (const p of G.players.values()) if (p.state === 'escaped') escaped++;\n  if (G.role === 'monster') {\n    $('objective').innerHTML = `<div class=\"t\">목표 — 사냥</div>남은 생존자 <b>${alive}</b>명<br>퓨즈 ${done}/${total} 수리됨` + (G.exitOpen ? '<br><b style=\"color:var(--green)\">출구 열림!</b>' : '');\n  } else {\n    $('objective').innerHTML = `<div class=\"t\">목표 — 탈출</div>퓨즈 <b>${done}/${total}</b> 수리<br>출구: ${G.exitOpen ? '<b style=\"color:var(--green)\">열림!</b>' : '잠김'}<br>탈출 <b>${escaped}</b> / 필요 ${G.cfg.need}명`;\n  }\n}\n\nfunction updateVitals(t) {\n  const v = $('vitals');\n  if (G.role === 'monster') {\n    let status, pct, cd = true;\n    if (G.myForm) { const left = Math.max(0, G.tfUntil - t); status = `변신 중 ${Math.ceil(left / 1000)}초 — <kbd>Q</kbd> 해제 · 좌클릭 공격`; pct = left / (G.cfg ? G.cfg.tfDur : 25000); cd = false; }\n    else {\n      const wait = Math.max(0, G.tfReadyAt - t);\n      status = wait > 0 ? `변신 재사용까지 ${Math.ceil(wait / 1000)}초` : '<b style=\"color:var(--red)\"><kbd>Q</kbd> 변신 가능!</b>';\n      pct = wait > 0 ? 1 - wait / (G.cfg ? G.cfg.tfCd : 40000) : 1;\n    }\n    v.innerHTML = `${status}<div class=\"bar ${cd ? 'cd' : ''}\"><i style=\"width:${clamp(pct, 0, 1) * 100}%\"></i></div>`;\n  } else {\n    const max = G.cfg ? G.cfg.hp : 2;\n    const hearts = '❤'.repeat(Math.max(0, S.hp)) + '<span style=\"opacity:.25\">' + '❤'.repeat(Math.max(0, max - S.hp)) + '</span>';\n    v.innerHTML = `<div id=\"hearts\">${hearts}</div>스태미나<div class=\"bar\"><i style=\"width:${S.stamina * 100}%;${S.lock ? 'filter:saturate(.3)' : ''}\"></i></div>`;\n  }\n  const rem = Math.max(0, G.endAt - t), mm = Math.floor(rem / 60000), ss = Math.floor((rem % 60000) / 1000);\n  const el = $('timer'); el.textContent = `${mm}:${String(ss).padStart(2, '0')}`; el.classList.toggle('low', rem < 60000 && G.phase === 'playing');\n}\n\n// 레이더: 생존자 = 남은 퓨즈/열린 출구 방향, 괴물 = 수리 소음 위치\nconst radar = $('radar'), rg = radar.getContext('2d');\nfunction drawRadar(t) {\n  if (!world) return;\n  const R = 75, W = 150;\n  rg.clearRect(0, 0, W, W);\n  rg.save(); rg.beginPath(); rg.arc(R, R, R - 1, 0, Math.PI * 2); rg.clip();\n  rg.fillStyle = 'rgba(8,6,2,.62)'; rg.fillRect(0, 0, W, W);\n  rg.strokeStyle = 'rgba(232,211,106,.16)'; rg.lineWidth = 1;\n  for (const r of [25, 50]) { rg.beginPath(); rg.arc(R, R, r, 0, Math.PI * 2); rg.stroke(); }\n  rg.beginPath(); rg.moveTo(R, 0); rg.lineTo(R, W); rg.moveTo(0, R); rg.lineTo(W, R); rg.stroke();\n  const RANGE = 42, sc = (R - 8) / RANGE;\n  const rx = Math.cos(S.yaw), rz = -Math.sin(S.yaw), fx = -Math.sin(S.yaw), fz = -Math.cos(S.yaw);\n  const plot = (x, z, color, size, edge = true, alpha = 1) => {\n    const dx = x - S.x, dz = z - S.z;\n    let sx = (dx * rx + dz * rz) * sc, sy = -(dx * fx + dz * fz) * sc;\n    const d = Math.hypot(sx, sy), lim = R - 8;\n    if (d > lim) { if (!edge) return; sx *= lim / d; sy *= lim / d; }\n    rg.globalAlpha = alpha; rg.fillStyle = color; rg.beginPath(); rg.arc(R + sx, R + sy, size, 0, Math.PI * 2); rg.fill(); rg.globalAlpha = 1;\n  };\n  if (G.role === 'survivor') {\n    for (const o of world.fuseObjs) if (!o.done) plot(o.f.x, o.f.z, '#ff9a2a', 4);\n    if (G.exitOpen) plot(world.L.exit.x, world.L.exit.z, '#4dff82', 5 + Math.sin(t / 150) * 1.2);\n  } else {\n    for (const o of world.fuseObjs) if (!o.done) plot(o.f.x, o.f.z, '#ff9a2a', 3, true, 0.45);\n    G.pings = G.pings.filter((p) => t - p.t < 7000);\n    for (const p of G.pings) { const age = (t - p.t) / 7000; plot(p.x, p.z, '#ff3a2a', 4 + age * 6, true, 1 - age); }\n  }\n  rg.restore();\n  rg.fillStyle = '#e8d36a'; rg.beginPath(); rg.moveTo(R, R - 6); rg.lineTo(R - 4, R + 4); rg.lineTo(R + 4, R + 4); rg.closePath(); rg.fill();\n  rg.strokeStyle = 'rgba(232,211,106,.5)'; rg.lineWidth = 2; rg.beginPath(); rg.arc(R, R, R - 1, 0, Math.PI * 2); rg.stroke();\n}\n\n// 다른 사람 발소리 + 괴물 근접 공포 연출\nconst stepTimers = new Map();\nfunction ambientAudio(dt) {\n  let nearest = 99;\n  for (const p of G.players.values()) {\n    const a = p.avatar; if (!a || a.state !== 'alive') continue;\n    const d = Math.hypot(a.group.position.x - S.x, a.group.position.z - S.z);\n    if (a.form === 'monster') nearest = Math.min(nearest, d);\n    if (a.speed > 1.5 && d < 15) {\n      let tm = (stepTimers.get(p.id) || 0) - dt;\n      if (tm <= 0) { tm = a.speed > 4 ? 0.3 : 0.48; const { pan } = panTo(a.group.position.x, a.group.position.z); sound.otherStep(0.2 * (1 - d / 15), pan); }\n      stepTimers.set(p.id, tm);\n    }\n  }\n  const dread = G.role === 'survivor' && S.alive ? clamp(1 - nearest / 20, 0, 1) : 0;\n  sound.setDread(dread);\n  sound.setHeartbeat(dread > 0.04 ? 1 + dread * 2.2 : 0, dread * 0.9);\n  sound.tickHeartbeat(dt);\n  document.getElementById('vignette').style.opacity = String(0.85 + dread * 0.15);\n}\n\nlet last = now(), uiTimer = 0, errored = false;\nfunction frame() {\n  requestAnimationFrame(frame);\n  const t = now();\n  const dt = Math.min(0.05, (t - last) / 1000); last = t;\n  if (!world || (G.phase !== 'playing' && G.phase !== 'countdown' && G.phase !== 'ended')) { return; }\n  try {\n    if (G.phase === 'countdown') {\n      $('cd').textContent = String(Math.max(0, Math.ceil((G.countdownEnd - t) / 1000)));\n    }\n    updateMe(dt);\n    // 카메라\n    const bobY = S.ghost ? 0 : Math.sin(S.bob) * 0.035 * S.moving;\n    const eye = S.ghost ? S.gy : (G.myForm ? 2.15 : 1.6) + bobY;\n    camera.position.set(S.x, eye, S.z);\n    let sh = 0; if (G.shake > 0) { G.shake = Math.max(0, G.shake - dt * 1.6); sh = G.shake; }\n    camera.rotation.set(S.pitch + (Math.random() - 0.5) * 0.06 * sh, S.yaw + (Math.random() - 0.5) * 0.06 * sh, Math.sin(S.bob * 0.5) * 0.004 * S.moving, 'YXZ');\n\n    // 손전등 / 야간시야 / 팔\n    const monForm = G.role === 'monster' && G.myForm;\n    flash.intensity = S.alive && S.flash && !monForm ? TUNE.flash * (0.96 + Math.random() * 0.04) : 0;\n    nightVis.intensity = monForm && S.alive ? 4 : 0;\n    viewArms.visible = monForm && S.alive;\n    if (G.armsT > 0) { G.armsT -= dt; const a = Math.sin((1 - Math.max(0, G.armsT) / 0.3) * Math.PI); viewArms.rotation.x = -a * 0.7; viewArms.position.z = -a * 0.35; }\n    else { viewArms.rotation.x = 0; viewArms.position.z = 0; }\n\n    world.update(dt, S.x, S.z);\n    for (const p of G.players.values()) if (p.avatar) { p.avatar.update(dt, camera.position); p.avatar.tickSwing(dt); }\n\n    if (G.phase === 'playing') {\n      sendPos(t); interactions(t); ambientAudio(dt);\n      uiTimer -= dt;\n      if (uiTimer <= 0) { uiTimer = 0.1; updateVitals(t); drawRadar(t); }\n    }\n    // 피격 화면 효과\n    if (G.hurtT > 0) { G.hurtT = Math.max(0, G.hurtT - dt * 1.2); $('hurt').style.opacity = String(Math.min(1, G.hurtT)); }\n    else if (S.hp === 1 && S.alive && G.role === 'survivor') $('hurt').style.opacity = String(0.25 + Math.sin(t / 380) * 0.1);\n    else $('hurt').style.opacity = '0';\n    renderer.render(scene, camera);\n  } catch (err) {\n    if (!errored) { errored = true; console.error('frame error', err); toast('화면 오류: ' + err.message, 6000); }\n  }\n}\nrequestAnimationFrame(frame);\n\nwindow.__game = { G, S, get world() { return world; }, get net() { return net; }, scene, camera };\n", "/js/mapgen.js": `// 백룸 맵 생성기 — 서버(Durable Object)와 브라우저가 "같은 파일"을 공유합니다.
// 같은 seed 이면 항상 똑같은 맵이 나오므로, 서버는 맵 전체를 전송하지 않고 seed 만 보냅니다.

export const CS = 3.6;        // 칸(셀) 한 변 길이(m)
export const WALL_H = 3.1;    // 벽/천장 높이(m)
export const WALL_T = 0.28;   // 벽 두께(m)
export const DOOR_W = 1.9;    // 문 틈 폭(m)
export const PLAYER_R = 0.36; // 플레이어 반지름(m)
export const FUSE_RANGE = 2.3;
export const EXIT_RANGE = 1.9;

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

  // 1) 방(넓은 공간) 배치
  const wantRooms = Math.round(N / 26);
  for (let tries = 0; tries < 400 && rooms.length < wantRooms; tries++) {
    const w = 2 + Math.floor(rnd() * 3);
    const h = 2 + Math.floor(rnd() * 3);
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
    const st = rnd() < 0.55 ? 2 : 0;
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
  for (const [x, y, dir] of leftover) if (rnd() < 0.07) openWall(x, y, dir);

  const open = (x, y, dx, dy) => {
    const nx = x + dx, ny = y + dy;
    if (nx < 0 || ny < 0 || nx >= W || ny >= H) return false;
    if (dx === 1) return wallE[idx(x, y)] !== 1;
    if (dx === -1) return wallE[idx(nx, ny)] !== 1;
    if (dy === 1) return wallS[idx(x, y)] !== 1;
    return wallS[idx(nx, ny)] !== 1;
  };

  // 3) 스폰 방: 맵 중앙에 가장 가까운 넓은 방
  let spawnRoom = null, best = 1e9;
  for (const r of rooms) {
    if (r.w * r.h < 6) continue;
    const d = Math.hypot(r.x + r.w / 2 - W / 2, r.y + r.h / 2 - H / 2);
    if (d < best) { best = d; spawnRoom = r; }
  }
  if (!spawnRoom) spawnRoom = rooms[0] || { id: -1, x: W >> 1, y: H >> 1, w: 1, h: 1 };
  const spawnCell = {
    cx: spawnRoom.x + ((spawnRoom.w - 1) >> 1),
    cy: spawnRoom.y + ((spawnRoom.h - 1) >> 1),
  };
  const sx = (spawnCell.cx + 0.5) * CS, sz = (spawnCell.cy + 0.5) * CS;
  const spawns = [];
  for (let i = 0; i < 8; i++) {
    const a = (i / 8) * Math.PI * 2;
    spawns.push({ x: sx + Math.cos(a) * 1.1, z: sz + Math.sin(a) * 1.1 });
  }

  // 4) 기둥 (스폰 방 제외, 3x3 이상 방의 안쪽 꼭짓점)
  const pillars = [];
  for (const r of rooms) {
    if (r.id === spawnRoom.id || r.w < 3 || r.h < 3) continue;
    for (let i = 1; i < r.w; i++)
      for (let j = 1; j < r.h; j++)
        if (rnd() < 0.75) pillars.push({ x: (r.x + i) * CS, z: (r.y + j) * CS });
  }

  // 5) BFS 거리 (스폰 칸 기준)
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

  // 6) 출구: 바깥 벽에 붙은 칸 중 가장 먼 곳
  let exitCell = null, exitD = -1;
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      if (!(x === 0 || y === 0 || x === W - 1 || y === H - 1)) continue;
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

  // 7) 퓨즈 박스: 서로, 그리고 스폰/출구에서 멀리
  const inSpawnRoom = (x, y) => roomId[idx(x, y)] === spawnRoom.id && spawnRoom.id !== -1;
  const pool = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const d = dist[idx(x, y)];
      if (d < maxD * 0.3 || d > maxD * 0.95) continue;
      if (inSpawnRoom(x, y)) continue;
      if (x === exitCell.cx && y === exitCell.cy) continue;
      pool.push({ cx: x, cy: y });
    }
  const chosen = [];
  const minSep = Math.max(6, Math.floor(Math.min(W, H) / 4));
  for (let k = 0; k < nFuses && pool.length; k++) {
    let bestC = null, bestS = -1;
    for (let t = 0; t < 40; t++) {
      const c = pool[Math.floor(rnd() * pool.length)];
      let s = Math.hypot(c.cx - spawnCell.cx, c.cy - spawnCell.cy);
      s = Math.min(s, Math.hypot(c.cx - exitCell.cx, c.cy - exitCell.cy));
      for (const o of chosen) s = Math.min(s, Math.hypot(c.cx - o.cx, c.cy - o.cy));
      if (s > bestS) { bestS = s; bestC = c; }
    }
    if (bestC && (chosen.length === 0 || bestS >= minSep * 0.6 || k === nFuses - 1)) chosen.push(bestC);
    else if (bestC) chosen.push(bestC);
  }
  const wallAt = (x, y, side2) => {
    if (side2 === 'N') return y === 0 ? 1 : wallS[idx(x, y - 1)];
    if (side2 === 'S') return y === H - 1 ? 1 : wallS[idx(x, y)];
    if (side2 === 'W') return x === 0 ? 1 : wallE[idx(x - 1, y)];
    return x === W - 1 ? 1 : wallE[idx(x, y)];
  };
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

  // 8) 천장 조명 (칸 중앙, 일부는 깜빡임)
  const lights = [];
  for (let y = 0; y < H; y++)
    for (let x = 0; x < W; x++) {
      const inRoom = roomId[idx(x, y)] !== -1;
      const p = inRoom ? 0.75 : 0.42;
      if (rnd() < p) lights.push({ x: (x + 0.5) * CS, z: (y + 0.5) * CS, flicker: rnd() < 0.12, phase: rnd() * 100 });
    }

  const layout = {
    seed, W, H, CS, wallE, wallS, roomId, rooms, spawnRoom: spawnRoom.id, spawnCell, spawns,
    pillars, dist, maxD, exit, fuses, lights,
    width: W * CS, depth: H * CS,
  };
  layout.boxes = buildBoxes(layout);
  return layout;
}

// 충돌용 상자 목록 {x0,z0,x1,z1}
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

// 충돌 격자: 상자를 칸 단위로 색인
export function buildGrid(L) {
  const cells = new Array(L.W * L.H);
  for (let i = 0; i < cells.length; i++) cells[i] = [];
  for (const b of L.boxes) {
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

export function cellOf(L, x, z) {
  return { cx: Math.min(L.W - 1, Math.max(0, Math.floor(x / L.CS))), cy: Math.min(L.H - 1, Math.max(0, Math.floor(z / L.CS))) };
}
`, "/js/net.js": "// WebSocket 접속 + 자동 재접속. 토큰을 sessionStorage 에 저장해서 새로고침해도 같은 자리로 복귀합니다.\nexport class Net {\n  constructor({ onMessage, onStatus }) {\n    this.onMessage = onMessage; this.onStatus = onStatus;\n    this.ws = null; this.code = ''; this.name = ''; this.closedByUs = false;\n    this.tries = 0; this.pingTimer = 0; this.connected = false;\n  }\n\n  connect(code, name) {\n    this.code = code.toUpperCase(); this.name = name; this.closedByUs = false; this.tries = 0;\n    this.open();\n  }\n\n  open() {\n    const proto = location.protocol === 'https:' ? 'wss' : 'ws';\n    let ws;\n    try { ws = new WebSocket(`${proto}://${location.host}/ws/${this.code}`); }\n    catch { this.onStatus('error'); return; }\n    this.ws = ws;\n    ws.onopen = () => {\n      this.tries = 0; this.connected = true; this.onStatus('open');\n      let token = '';\n      try { token = sessionStorage.getItem('br_token_' + this.code) || ''; } catch { /* noop */ }\n      this.send({ t: 'hello', name: this.name, token });\n      clearInterval(this.pingTimer);\n      this.pingTimer = setInterval(() => { if (ws.readyState === 1) ws.send('ping'); }, 20000);\n    };\n    ws.onmessage = (ev) => {\n      if (ev.data === 'pong') return;\n      let m; try { m = JSON.parse(ev.data); } catch { return; }\n      if (m.t === 'welcome' && m.token) { try { sessionStorage.setItem('br_token_' + this.code, m.token); } catch { /* noop */ } }\n      this.onMessage(m);\n    };\n    ws.onclose = () => {\n      clearInterval(this.pingTimer);\n      this.connected = false;\n      if (this.closedByUs || ws !== this.ws) return;\n      if (this.tries >= 6) { this.onStatus('failed'); return; }\n      this.onStatus('reconnecting');\n      const wait = Math.min(5000, 800 * 2 ** this.tries++);\n      setTimeout(() => { if (!this.closedByUs) this.open(); }, wait);\n    };\n    ws.onerror = () => { /* onclose 에서 처리 */ };\n  }\n\n  send(obj) { if (this.ws && this.ws.readyState === 1) this.ws.send(JSON.stringify(obj)); }\n\n  close() {\n    this.closedByUs = true; clearInterval(this.pingTimer);\n    if (this.ws) { try { this.ws.close(); } catch { /* noop */ } }\n    this.connected = false;\n  }\n}\n", "/js/textures.js": "// 이미지 파일 없이 캔버스로 직접 그리는 백룸 질감들 (벽지/카펫/천장). 외부 에셋이 필요 없습니다.\nimport * as THREE from 'three';\n\nfunction canvas(size) {\n  const c = document.createElement('canvas');\n  c.width = c.height = size;\n  return c;\n}\n\nfunction noiseLayer(ctx, size, amount, bias = 0) {\n  const img = ctx.getImageData(0, 0, size, size);\n  const d = img.data;\n  for (let i = 0; i < d.length; i += 4) {\n    const n = (Math.random() - 0.5) * amount + bias;\n    d[i] += n; d[i + 1] += n; d[i + 2] += n * 0.8;\n  }\n  ctx.putImageData(img, 0, 0);\n}\n\nfunction toTexture(c, srgb = true) {\n  const t = new THREE.CanvasTexture(c);\n  t.wrapS = t.wrapT = THREE.RepeatWrapping;\n  t.anisotropy = 8;\n  if (srgb) t.colorSpace = THREE.SRGBColorSpace;\n  return t;\n}\n\n// 누런 벽지: 세로 줄무늬 + 얼룩 + 물 번짐\nexport function makeWallpaper() {\n  const S = 512, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#c9b552'; g.fillRect(0, 0, S, S);\n  for (let x = 0; x < S; x += 32) {          // 세로 무늬\n    g.fillStyle = 'rgba(120,98,30,0.16)'; g.fillRect(x, 0, 6, S);\n    g.fillStyle = 'rgba(255,240,170,0.10)'; g.fillRect(x + 14, 0, 3, S);\n  }\n  for (let y = 0; y < S; y += 64) {          // 은은한 마름모 문양\n    for (let x = 0; x < S; x += 64) {\n      g.fillStyle = 'rgba(110,88,25,0.10)';\n      g.beginPath(); g.moveTo(x + 32, y + 12); g.lineTo(x + 44, y + 32); g.lineTo(x + 32, y + 52); g.lineTo(x + 20, y + 32); g.closePath(); g.fill();\n    }\n  }\n  for (let i = 0; i < 26; i++) {              // 습기 얼룩\n    const x = Math.random() * S, y = Math.random() * S, r = 20 + Math.random() * 70;\n    const gr = g.createRadialGradient(x, y, 0, x, y, r);\n    gr.addColorStop(0, 'rgba(90,70,15,0.16)'); gr.addColorStop(1, 'rgba(90,70,15,0)');\n    g.fillStyle = gr; g.fillRect(x - r, y - r, r * 2, r * 2);\n  }\n  for (let i = 0; i < 14; i++) {              // 위에서 흘러내린 물자국\n    const x = Math.random() * S, w = 2 + Math.random() * 5, h = 80 + Math.random() * 300;\n    const gr = g.createLinearGradient(0, 0, 0, h);\n    gr.addColorStop(0, 'rgba(80,60,10,0.22)'); gr.addColorStop(1, 'rgba(80,60,10,0)');\n    g.fillStyle = gr; g.fillRect(x, 0, w, h);\n  }\n  noiseLayer(g, S, 16);\n  return toTexture(g.canvas);\n}\n\n// 눅눅한 카펫 + 울퉁불퉁 범프\nexport function makeCarpet() {\n  const S = 512, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#8d7d3c'; g.fillRect(0, 0, S, S);\n  for (let i = 0; i < 9000; i++) {\n    const x = Math.random() * S, y = Math.random() * S;\n    g.fillStyle = Math.random() < 0.5 ? 'rgba(60,48,12,0.22)' : 'rgba(190,170,90,0.18)';\n    g.fillRect(x, y, 2, 2);\n  }\n  for (let i = 0; i < 18; i++) {               // 곰팡이/물 얼룩\n    const x = Math.random() * S, y = Math.random() * S, r = 30 + Math.random() * 90;\n    const gr = g.createRadialGradient(x, y, 0, x, y, r);\n    gr.addColorStop(0, 'rgba(50,40,8,0.28)'); gr.addColorStop(1, 'rgba(50,40,8,0)');\n    g.fillStyle = gr; g.fillRect(x - r, y - r, r * 2, r * 2);\n  }\n  noiseLayer(g, S, 26);\n  return toTexture(g.canvas);\n}\n\nexport function makeCarpetBump() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#808080'; g.fillRect(0, 0, S, S);\n  for (let i = 0; i < 7000; i++) {\n    const v = 90 + Math.random() * 100 | 0;\n    g.fillStyle = `rgb(${v},${v},${v})`;\n    g.fillRect(Math.random() * S, Math.random() * S, 2, 2);\n  }\n  return toTexture(g.canvas, false);\n}\n\n// 흡음 천장 타일 (2x2 격자)\nexport function makeCeiling() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  g.fillStyle = '#cfc59a'; g.fillRect(0, 0, S, S);\n  for (let i = 0; i < 1800; i++) {\n    g.fillStyle = Math.random() < 0.5 ? 'rgba(90,80,40,0.35)' : 'rgba(255,250,210,0.3)';\n    g.fillRect(Math.random() * S, Math.random() * S, 2, 2);\n  }\n  g.strokeStyle = 'rgba(60,52,22,0.9)'; g.lineWidth = 4;\n  g.strokeRect(0, 0, S, S); g.beginPath(); g.moveTo(S / 2, 0); g.lineTo(S / 2, S); g.moveTo(0, S / 2); g.lineTo(S, S / 2); g.stroke();\n  noiseLayer(g, S, 14);\n  return toTexture(g.canvas);\n}\n\n// 비상구 표지판\nexport function makeExitSign() {\n  const c = document.createElement('canvas'); c.width = 256; c.height = 96;\n  const g = c.getContext('2d');\n  g.fillStyle = '#0b2'; g.fillRect(0, 0, 256, 96);\n  g.fillStyle = '#eaffea'; g.font = 'bold 58px Arial, sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle';\n  g.fillText('EXIT', 128, 52);\n  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; return t;\n}\n\n// 괴물 얼굴: 창백하게 말라붙은 피부 + 핏줄 + 움푹 꺼진 검은 눈구멍 (입은 3D 로 따로 만듦)\nexport function makeMonsterFace() {\n  const S = 256, c = canvas(S), g = c.getContext('2d');\n  const sk = g.createRadialGradient(128, 110, 20, 128, 128, 140);\n  sk.addColorStop(0, '#e2ddcd'); sk.addColorStop(1, '#8f8a78');\n  g.fillStyle = sk; g.fillRect(0, 0, S, S);\n  noiseLayer(g, S, 34);\n  g.strokeStyle = 'rgba(70,20,20,0.35)'; g.lineWidth = 1.4;               // 핏줄\n  for (let i = 0; i < 26; i++) {\n    let x = Math.random() * S, y = Math.random() * S; g.beginPath(); g.moveTo(x, y);\n    for (let k = 0; k < 6; k++) { x += (Math.random() - 0.5) * 34; y += (Math.random() - 0.5) * 34; g.lineTo(x, y); }\n    g.stroke();\n  }\n  for (const sx of [-1, 1]) {                                              // 눈구멍\n    const ex = 128 + sx * 46, ey = 96;\n    const gr = g.createRadialGradient(ex, ey, 4, ex, ey, 40);\n    gr.addColorStop(0, '#000'); gr.addColorStop(0.7, 'rgba(10,0,0,0.95)'); gr.addColorStop(1, 'rgba(10,0,0,0)');\n    g.fillStyle = gr; g.beginPath(); g.ellipse(ex, ey, 34, 44, sx * 0.25, 0, Math.PI * 2); g.fill();\n  }\n  g.fillStyle = 'rgba(30,10,10,0.55)';                                      // 코 구멍\n  g.beginPath(); g.ellipse(120, 150, 3, 7, 0, 0, Math.PI * 2); g.fill(); g.beginPath(); g.ellipse(136, 150, 3, 7, 0, 0, Math.PI * 2); g.fill();\n  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; return t;\n}\n\n// 눈에서 번지는 붉은 빛(가산 합성 스프라이트용)\nexport function makeGlow(rgb = '255,50,25') {\n  const c = canvas(64), g = c.getContext('2d');\n  const gr = g.createRadialGradient(32, 32, 0, 32, 32, 32);\n  gr.addColorStop(0, `rgba(${rgb},1)`); gr.addColorStop(0.35, `rgba(${rgb},0.45)`); gr.addColorStop(1, `rgba(${rgb},0)`);\n  g.fillStyle = gr; g.fillRect(0, 0, 64, 64);\n  return new THREE.CanvasTexture(c);\n}\n\nexport function makeNameSprite(text, color = '#ffffff') {\n  const c = document.createElement('canvas'); c.width = 256; c.height = 64;\n  const g = c.getContext('2d');\n  g.font = 'bold 34px \"Malgun Gothic\", Arial, sans-serif'; g.textAlign = 'center'; g.textBaseline = 'middle';\n  g.lineWidth = 7; g.strokeStyle = 'rgba(0,0,0,0.85)'; g.strokeText(text, 128, 34);\n  g.fillStyle = color; g.fillText(text, 128, 34);\n  const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace;\n  const m = new THREE.SpriteMaterial({ map: t, transparent: true, depthWrite: false });\n  const s = new THREE.Sprite(m); s.scale.set(1.3, 0.325, 1);\n  return s;\n}\n", "/js/world.js": "// 맵 데이터(layout) → 실제 3D 장면. 밝기/안개 같은 분위기 값은 TUNE 에서 바로 조절할 수 있어요.\nimport * as THREE from 'three';\nimport { CS, WALL_H, buildGrid, resolveCollision } from './mapgen.js';\nimport { makeWallpaper, makeCarpet, makeCarpetBump, makeCeiling, makeExitSign } from './textures.js';\n\nexport const TUNE = {\n  hemi: 1.05,          // 전체 기본 밝기 (올리면 밝아짐)\n  panelLight: 34,      // 천장 조명 한 개의 세기\n  poolSize: 7,         // 실제 빛을 내는 조명 개수 (가까운 순서대로 배정)\n  flash: 130,          // 손전등 세기\n  fogColor: 0x4a3f19,\n  fogDensity: 0.034,\n  exposure: 0.95,\n};\n\n// 벽 상자들을 하나의 메시로 합침 (세로 면만, UV 는 월드 좌표 기반이라 늘어나지 않음)\nfunction buildWallGeometry(boxes, H, tile = 3.0, inflate = 0) {\n  const pos = [], nor = [], uv = [], idx = [];\n  let v = 0;\n  const quad = (p, n, uvs) => {\n    for (const q of p) pos.push(q[0], q[1], q[2]);\n    for (let i = 0; i < 4; i++) nor.push(n[0], n[1], n[2]);\n    for (const u of uvs) uv.push(u[0], u[1]);\n    idx.push(v, v + 1, v + 2, v, v + 2, v + 3);\n    v += 4;\n  };\n  for (const b of boxes) {\n    const x0 = b.x0 - inflate, x1 = b.x1 + inflate, z0 = b.z0 - inflate, z1 = b.z1 + inflate, h = H, t = tile;\n    quad([[x1, 0, z1], [x1, 0, z0], [x1, h, z0], [x1, h, z1]], [1, 0, 0], [[-z1 / t, 0], [-z0 / t, 0], [-z0 / t, h / t], [-z1 / t, h / t]]);\n    quad([[x0, 0, z0], [x0, 0, z1], [x0, h, z1], [x0, h, z0]], [-1, 0, 0], [[z0 / t, 0], [z1 / t, 0], [z1 / t, h / t], [z0 / t, h / t]]);\n    quad([[x0, 0, z1], [x1, 0, z1], [x1, h, z1], [x0, h, z1]], [0, 0, 1], [[x0 / t, 0], [x1 / t, 0], [x1 / t, h / t], [x0 / t, h / t]]);\n    quad([[x1, 0, z0], [x0, 0, z0], [x0, h, z0], [x1, h, z0]], [0, 0, -1], [[-x1 / t, 0], [-x0 / t, 0], [-x0 / t, h / t], [-x1 / t, h / t]]);\n  }\n  const g = new THREE.BufferGeometry();\n  g.setAttribute('position', new THREE.Float32BufferAttribute(pos, 3));\n  g.setAttribute('normal', new THREE.Float32BufferAttribute(nor, 3));\n  g.setAttribute('uv', new THREE.Float32BufferAttribute(uv, 2));\n  g.setIndex(idx);\n  return g;\n}\n\nfunction flickerValue(t, phase) {\n  // 대부분 켜져 있다가 가끔 툭툭 꺼지는 형광등\n  const a = Math.sin(t * 1.3 + phase) * Math.sin(t * 7.1 + phase * 2.3);\n  const burst = Math.sin(t * 23 + phase * 5.7) > 0.2 ? 1 : 0.12;\n  return a > 0.55 ? burst : 1;\n}\n\nexport class World {\n  constructor(scene, layout) {\n    this.scene = scene;\n    this.L = layout;\n    this.grid = buildGrid(layout);\n    this.root = new THREE.Group();\n    scene.add(this.root);\n    this.time = 0;\n    this.fuseObjs = [];\n    this.exitObj = null;\n    this.exitOpenT = 0;\n    this.exitOpen = false;\n    this.poolTimer = 0;\n    this.build();\n  }\n\n  build() {\n    const L = this.L, W = L.width, D = L.depth;\n    const disposables = (this.disposables = []);\n\n    // 벽\n    const wallTex = makeWallpaper(); wallTex.repeat.set(1, 1);\n    const wallMat = new THREE.MeshStandardMaterial({ map: wallTex, roughness: 0.93, metalness: 0 });\n    const walls = new THREE.Mesh(buildWallGeometry(L.boxes, WALL_H), wallMat);\n    walls.castShadow = true; walls.receiveShadow = true;\n    this.root.add(walls);\n    const baseMat = new THREE.MeshStandardMaterial({ color: 0x4b3a1c, roughness: 0.8 });\n    const base = new THREE.Mesh(buildWallGeometry(L.boxes, 0.13, 3, 0.012), baseMat);\n    base.receiveShadow = true;\n    this.root.add(base);\n    disposables.push(wallTex, wallMat, baseMat, walls.geometry, base.geometry);\n\n    // 바닥 (카펫 + 범프)\n    const carpet = makeCarpet(), bump = makeCarpetBump();\n    for (const t of [carpet, bump]) t.repeat.set((W + 12) / 2.6, (D + 12) / 2.6);\n    const floorMat = new THREE.MeshStandardMaterial({ map: carpet, bumpMap: bump, bumpScale: 1.6, roughness: 1, metalness: 0 });\n    const floor = new THREE.Mesh(new THREE.PlaneGeometry(W + 12, D + 12), floorMat);\n    floor.rotation.x = -Math.PI / 2; floor.position.set(W / 2, 0, D / 2); floor.receiveShadow = true;\n    this.root.add(floor);\n    disposables.push(carpet, bump, floorMat, floor.geometry);\n\n    // 천장\n    const ceilTex = makeCeiling(); ceilTex.repeat.set((W + 12) / 2.4, (D + 12) / 2.4);\n    const ceilMat = new THREE.MeshStandardMaterial({ map: ceilTex, roughness: 0.95 });\n    const ceil = new THREE.Mesh(new THREE.PlaneGeometry(W + 12, D + 12), ceilMat);\n    ceil.rotation.x = Math.PI / 2; ceil.position.set(W / 2, WALL_H, D / 2); ceil.receiveShadow = true;\n    this.root.add(ceil);\n    disposables.push(ceilTex, ceilMat, ceil.geometry);\n\n    // 천장 조명 패널\n    const n = L.lights.length;\n    const panelGeo = new THREE.BoxGeometry(1.25, 0.05, 0.65);\n    const panelMat = new THREE.MeshBasicMaterial({ color: 0xffffff });\n    const panels = new THREE.InstancedMesh(panelGeo, panelMat, n);\n    const frameGeo = new THREE.BoxGeometry(1.4, 0.04, 0.8);\n    const frameMat = new THREE.MeshStandardMaterial({ color: 0x777058, roughness: 0.6 });\n    const frames = new THREE.InstancedMesh(frameGeo, frameMat, n);\n    const m4 = new THREE.Matrix4(), white = new THREE.Color(1, 0.97, 0.82);\n    L.lights.forEach((l, i) => {\n      m4.makeTranslation(l.x, WALL_H - 0.03, l.z); panels.setMatrixAt(i, m4);\n      m4.makeTranslation(l.x, WALL_H - 0.01, l.z); frames.setMatrixAt(i, m4);\n      panels.setColorAt(i, white);\n    });\n    panels.instanceMatrix.needsUpdate = true; frames.instanceMatrix.needsUpdate = true;\n    this.root.add(frames, panels);\n    this.panels = panels; this.panelColor = white;\n    disposables.push(panelGeo, panelMat, frameGeo, frameMat);\n\n    // 실제 빛을 내는 조명 풀 (가까운 패널에 배정)\n    this.pool = [];\n    for (let i = 0; i < TUNE.poolSize; i++) {\n      const pl = new THREE.PointLight(0xfff0c0, TUNE.panelLight, 13, 2);\n      pl.position.set(-999, WALL_H - 0.3, -999);\n      this.root.add(pl);\n      this.pool.push({ light: pl, idx: -1 });\n    }\n    this.flickerIdx = [];\n    L.lights.forEach((l, i) => { if (l.flicker) this.flickerIdx.push(i); });\n\n    // 퓨즈 박스\n    for (const f of L.fuses) this.fuseObjs.push(this.makeFuseBox(f));\n    // 비상구\n    this.exitObj = this.makeExit(L.exit);\n  }\n\n  makeFuseBox(f) {\n    const g = new THREE.Group();\n    const body = new THREE.Mesh(new THREE.BoxGeometry(0.85, 1.05, 0.28), new THREE.MeshStandardMaterial({ color: 0x3f4f43, roughness: 0.55, metalness: 0.5 }));\n    const door = new THREE.Mesh(new THREE.BoxGeometry(0.75, 0.95, 0.04), new THREE.MeshStandardMaterial({ color: 0x52645a, roughness: 0.5, metalness: 0.6 }));\n    door.position.z = 0.15;\n    const hazard = new THREE.Mesh(new THREE.PlaneGeometry(0.5, 0.12), new THREE.MeshBasicMaterial({ color: 0xe6c200 }));\n    hazard.position.set(0, 0.36, 0.175);\n    const back = new THREE.Mesh(new THREE.BoxGeometry(0.62, 0.11, 0.02), new THREE.MeshBasicMaterial({ color: 0x111111 }));\n    back.position.set(0, 0.05, 0.18);\n    const fillGeo = new THREE.BoxGeometry(1, 1, 1); fillGeo.translate(0.5, 0, 0);\n    const fill = new THREE.Mesh(fillGeo, new THREE.MeshBasicMaterial({ color: 0xff8a1e }));\n    fill.position.set(-0.28, 0.05, 0.195); fill.scale.set(0.0001, 0.07, 0.02);\n    const lamp = new THREE.Mesh(new THREE.SphereGeometry(0.045, 12, 8), new THREE.MeshBasicMaterial({ color: 0xff2a2a }));\n    lamp.position.set(0.3, -0.28, 0.2);\n    const light = new THREE.PointLight(0xff5a2a, 5, 5, 2);\n    light.position.set(0, 0.2, 0.7);\n    g.add(body, door, hazard, back, fill, lamp, light);\n    g.position.set(f.x - f.nx * 0.2, 1.35, f.z - f.nz * 0.2);\n    g.rotation.y = Math.atan2(f.nx, f.nz);\n    this.root.add(g);\n    return { f, group: g, fill, lamp, light, progress: 0, done: false };\n  }\n\n  makeExit(e) {\n    const g = new THREE.Group();\n    const dark = new THREE.MeshStandardMaterial({ color: 0x2b2b2b, roughness: 0.5, metalness: 0.6 });\n    const post1 = new THREE.Mesh(new THREE.BoxGeometry(0.12, 2.45, 0.2), dark); post1.position.set(-0.82, 1.22, 0);\n    const post2 = post1.clone(); post2.position.x = 0.82;\n    const top = new THREE.Mesh(new THREE.BoxGeometry(1.76, 0.12, 0.2), dark); top.position.set(0, 2.45, 0);\n    const glow = new THREE.Mesh(new THREE.PlaneGeometry(1.52, 2.4), new THREE.MeshBasicMaterial({ color: 0xffffff }));\n    glow.position.set(0, 1.2, 0.005);\n    const pivot = new THREE.Group(); pivot.position.set(-0.76, 0, 0.03);\n    const panel = new THREE.Mesh(new THREE.BoxGeometry(1.52, 2.4, 0.07), new THREE.MeshStandardMaterial({ color: 0x6a1d1d, roughness: 0.5, metalness: 0.4 }));\n    panel.position.set(0.76, 1.2, 0);\n    const bar = new THREE.Mesh(new THREE.BoxGeometry(0.9, 0.06, 0.05), new THREE.MeshStandardMaterial({ color: 0xb0b0b0, metalness: 0.9, roughness: 0.3 }));\n    bar.position.set(0.76, 1.05, 0.06);\n    pivot.add(panel, bar);\n    const sign = new THREE.Mesh(new THREE.PlaneGeometry(1.0, 0.375), new THREE.MeshBasicMaterial({ map: makeExitSign() }));\n    sign.position.set(0, 2.8, 0.11);\n    const light = new THREE.PointLight(0xff3030, 10, 8, 2);\n    light.position.set(0, 2.3, 1.2);\n    g.add(post1, post2, top, glow, pivot, sign, light);\n    g.position.set(e.doorX + e.nx * 0.15, 0, e.doorZ + e.nz * 0.15);\n    g.rotation.y = Math.atan2(e.nx, e.nz);\n    this.root.add(g);\n    return { group: g, pivot, panel, light, glow };\n  }\n\n  setFuse(id, p, done) {\n    const o = this.fuseObjs[id]; if (!o) return;\n    o.progress = p; o.done = !!done;\n    o.fill.scale.x = Math.max(0.0001, 0.56 * p);\n    if (done) {\n      o.fill.material.color.set(0x3dff6a); o.lamp.material.color.set(0x3dff6a); o.light.color.set(0x3dff6a);\n    }\n  }\n\n  openExit() {\n    if (this.exitOpen) return;\n    this.exitOpen = true;\n    this.exitObj.light.color.set(0x40ff70);\n    this.exitObj.panel.material.color.set(0x1f5a2c);\n  }\n\n  // 충돌 보정\n  collide(x, z) { return resolveCollision(this.L, this.grid, x, z); }\n\n  update(dt, camX, camZ) {\n    this.time += dt;\n    const t = this.time, L = this.L;\n\n    // 깜빡이는 형광등\n    if (this.flickerIdx.length) {\n      const c = this.panelColor.clone();\n      for (const i of this.flickerIdx) {\n        const l = L.lights[i], v = flickerValue(t, l.phase);\n        c.setRGB(1 * v + 0.04, 0.97 * v + 0.04, 0.82 * v + 0.03);\n        this.panels.setColorAt(i, c);\n      }\n      this.panels.instanceColor.needsUpdate = true;\n    }\n\n    // 가까운 조명 배정 (0.2초마다)\n    this.poolTimer -= dt;\n    if (this.poolTimer <= 0) {\n      this.poolTimer = 0.2;\n      const best = [];\n      for (let i = 0; i < L.lights.length; i++) {\n        const l = L.lights[i], d = (l.x - camX) ** 2 + (l.z - camZ) ** 2;\n        if (best.length < this.pool.length) { best.push([d, i]); best.sort((a, b) => a[0] - b[0]); }\n        else if (d < best[best.length - 1][0]) { best[best.length - 1] = [d, i]; best.sort((a, b) => a[0] - b[0]); }\n      }\n      this.pool.forEach((p, k) => {\n        const b = best[k];\n        if (!b) { p.idx = -1; return; }\n        p.idx = b[1];\n        const l = L.lights[b[1]];\n        p.light.position.set(l.x, WALL_H - 0.35, l.z);\n      });\n    }\n    for (const p of this.pool) {\n      if (p.idx < 0) { p.light.intensity = 0; continue; }\n      const l = L.lights[p.idx];\n      p.light.intensity = TUNE.panelLight * (l.flicker ? flickerValue(t, l.phase) : 1);\n    }\n\n    // 퓨즈 램프 깜빡임\n    for (const o of this.fuseObjs) {\n      if (!o.done) {\n        const on = Math.sin(t * 6 + o.f.id) > 0;\n        o.lamp.material.color.set(on ? 0xff2a2a : 0x330606);\n        o.light.intensity = on ? 6 : 2.5;\n      } else o.light.intensity = 4;\n    }\n\n    // 비상구 문 열림 애니메이션\n    if (this.exitOpen && this.exitOpenT < 1) {\n      this.exitOpenT = Math.min(1, this.exitOpenT + dt / 1.4);\n      this.exitObj.pivot.rotation.y = -this.exitOpenT * 1.9;\n    }\n    if (this.exitOpen) this.exitObj.light.intensity = 10 + Math.sin(t * 5) * 3;\n  }\n\n  dispose() {\n    this.scene.remove(this.root);\n    this.root.traverse((o) => {\n      if (o.geometry) o.geometry.dispose();\n      if (o.material) { const ms = Array.isArray(o.material) ? o.material : [o.material]; ms.forEach((m) => { if (m.map) m.map.dispose(); m.dispose(); }); }\n    });\n    for (const d of this.disposables) if (d && d.dispose) d.dispose();\n  }\n}\n" };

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
    return new Response(body, { headers: { "content-type": TYPES[ext] || "text/plain", "cache-control": "public, max-age=300" } });
  }
};
export {
  Room,
  entry_default as default
};
