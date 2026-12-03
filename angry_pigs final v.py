"""
ЗЛЫЕ СВИНКИ - Python Edition  (tkinter, без внешних библиотек)

Запуск:  python angry_pigs.py   (или зелёная кнопка Run в PyCharm)

Играете за свиней: запускайте их из рогатки и разоряйте крепости птиц!

Сборка exe (чтобы запускать без Python и PyCharm), в терминале PyCharm:
  python angry_pigs.py --build-exe
Готовый ZlyeSvinki.exe появится рядом с игрой.

Управление:
  мышь          - оттяните свинку назад и отпустите
  клик / ПРОБЕЛ - способность свинки в полёте
  P / Esc - пауза     R - рестарт     N - дальше
  M - музыка вкл/выкл     S - звуки вкл/выкл
  F11 (или F) - полный экран
Громкость музыки и звуков регулируется двумя ползунками в "Настройках"
(кнопка-шестерёнка в меню и во время игры).

Про графику: в tkinter нет GPU-шейдеров, поэтому здесь "программные шейдеры":
все спрайты и фоны рисуются попиксельно (освещение по нормалям, блики,
подповерхностное рассеяние, ambient occlusion, шумовые текстуры, мягкие тени,
виньетка) и сохраняются в PNG-кэш. Первый запуск создаёт графику (несколько
секунд), дальше всё грузится мгновенно.
"""
import array
import base64
import json
import math
import os
import random
import struct
import sys
import tempfile
import time
import traceback
import wave
import zlib
import tkinter as tk
from itertools import groupby

try:
    import winsound
except ImportError:          # не Windows
    winsound = None

# ======================================================================
#  КОНСТАНТЫ И ДАННЫЕ
# ======================================================================
W, H = 1200, 640
GROUND = 548
GRAVITY = 0.38
SLING_X, SLING_Y = 200, 430
MAX_PULL = 115
MIN_PULL = 14
POWER = 0.185
FPS_MS = 16.7
DMG_K = 3.6
MAX_SPEED = 22
GFX_VER = "v4"
ROT_FRAMES = 12

# --- свинки (снаряды) ---
PIGS = {
    "pig":   dict(r=15, mass=2.0, dmg=1.0, name="Хрюша",     vs={}, ability=None),
    "dash":  dict(r=14, mass=1.6, dmg=1.0, name="Ускоритель", vs={"straw": 1.8, "wood": 1.7}, ability="dash"),
    "split": dict(r=11, mass=0.9, dmg=0.8, name="Тройняшка",  vs={"ice": 2.4}, ability="split"),
    "bomb":  dict(r=17, mass=3.0, dmg=1.1, name="Бомбардир",  vs={}, ability="bomb"),
    "boar":  dict(r=22, mass=6.0, dmg=1.7, name="Кабан",      vs={"stone": 1.3, "metal": 1.6}, ability="slam"),
}
PIG_PAL = {
    "pig":   dict(skin=(255, 168, 188), ear=(240, 132, 160), snout=(255, 198, 212)),
    "dash":  dict(skin=(255, 182, 172), ear=(240, 144, 140), snout=(255, 204, 198)),
    "split": dict(skin=(255, 176, 202), ear=(238, 136, 170), snout=(255, 200, 218)),
    "bomb":  dict(skin=(84, 86, 106),   ear=(62, 64, 84),    snout=(255, 160, 180)),
    "boar":  dict(skin=(214, 138, 130), ear=(176, 106, 104), snout=(240, 176, 166)),
}

# --- враги-птицы ---
FOES = {
    "sparrow": dict(hp=40,  size=34, score=5000,  mass=1.0, name="Воробей"),
    "jay":     dict(hp=28,  size=32, score=4500,  mass=0.9, name="Сойка"),
    "canary":  dict(hp=48,  size=34, score=5500,  mass=1.0, name="Канарейка"),
    "crow":    dict(hp=85,  size=40, score=8000,  mass=1.5, name="Ворон"),
    "eagle":   dict(hp=130, size=60, score=15000, mass=2.6, name="Король-орёл"),
}
FOE_PAL = {
    "sparrow": dict(body=(214, 52, 44),  belly=(250, 228, 198), wing=(156, 30, 30),  beak=(252, 176, 40)),
    "jay":     dict(body=(74, 142, 230), belly=(238, 244, 252), wing=(38, 96, 190),  beak=(70, 70, 82)),
    "canary":  dict(body=(255, 208, 50), belly=(255, 242, 176), wing=(228, 164, 20), beak=(255, 140, 40)),
    "crow":    dict(body=(54, 54, 70),   belly=(96, 96, 116),   wing=(30, 30, 44),   beak=(170, 170, 182)),
    "eagle":   dict(body=(114, 74, 44),  belly=(156, 108, 68),  wing=(78, 48, 28),   beak=(255, 196, 48)),
}

MAT = {
    "straw": dict(hp=24,  dens=0.55, score=200),
    "wood":  dict(hp=45,  dens=1.0,  score=500),
    "stone": dict(hp=120, dens=2.2,  score=800),
    "ice":   dict(hp=22,  dens=0.8,  score=300),
    "metal": dict(hp=210, dens=3.0,  score=1500),
    "tnt":   dict(hp=14,  dens=1.0,  score=1000),
}

DEBRIS = {
    "straw": [(228, 196, 96), (200, 164, 60), (246, 220, 130)],
    "wood":  [(181, 121, 60), (140, 92, 44), (217, 160, 92)],
    "stone": [(150, 150, 158), (110, 110, 118), (190, 190, 196)],
    "ice":   [(190, 235, 250), (230, 250, 255), (150, 205, 235)],
    "metal": [(170, 176, 190), (120, 126, 140), (220, 226, 236)],
    "tnt":   [(220, 60, 40), (250, 200, 60), (70, 60, 60)],
}

# --- темы (миры) ---
THEMES = [
    dict(name="Ферма", sky=((74, 156, 238), (146, 204, 250), (255, 238, 206)),
         body=(1010, 118, 62, (255, 248, 220), "sun"),
         lay=(((142, 166, 210), (186, 204, 232)), ((112, 172, 152), (158, 200, 176)), ((84, 164, 76), (116, 194, 92))),
         fog=(0.55, 0.30, 0.08), dirt=((126, 88, 52), (82, 54, 32)), grass=((92, 172, 62), (150, 220, 98)),
         vig=0.5, stars=False, snow=False, ambient="pollen"),
    dict(name="Закат", sky=((60, 50, 120), (226, 110, 104), (255, 190, 110)),
         body=(870, 400, 70, (255, 222, 150), "sun"),
         lay=(((120, 84, 140), (190, 120, 130)), ((92, 64, 110), (150, 96, 110)), ((62, 96, 62), (96, 124, 72))),
         fog=(0.55, 0.32, 0.10), dirt=((112, 70, 52), (66, 40, 30)), grass=((88, 140, 52), (150, 190, 80)),
         vig=0.62, stars=False, snow=False, ambient="pollen"),
    dict(name="Зима", sky=((140, 176, 222), (200, 222, 244), (240, 246, 255)),
         body=(260, 130, 48, (255, 255, 240), "sun"),
         lay=(((196, 214, 238), (226, 236, 250)), ((176, 198, 226), (214, 228, 246)), ((226, 236, 248), (246, 250, 255))),
         fog=(0.50, 0.28, 0.06), dirt=((176, 190, 212), (120, 134, 160)), grass=((226, 236, 248), (250, 253, 255)),
         vig=0.45, stars=False, snow=True, ambient="snow"),
    dict(name="Ночь", sky=((10, 14, 42), (36, 40, 92), (86, 76, 130)),
         body=(960, 110, 46, (236, 240, 255), "moon"),
         lay=(((40, 48, 96), (70, 76, 128)), ((30, 38, 76), (52, 62, 104)), ((22, 48, 52), (34, 70, 66))),
         fog=(0.50, 0.30, 0.10), dirt=((70, 50, 44), (36, 26, 28)), grass=((40, 92, 70), (72, 140, 100)),
         vig=0.7, stars=True, snow=False, ambient="fireflies"),
]

LAYERS = [(GROUND - 165, 95, 0.0042, 0.8), (GROUND - 82, 55, 0.0065, 2.2), (GROUND - 28, 24, 0.0100, 4.1)]


# ======================================================================
#  ЦВЕТ, ШУМ, PNG
# ======================================================================
def clamp(v, a=0.0, b=1.0):
    return a if v < a else (b if v > b else v)


def smooth(a, b, x):
    t = clamp((x - a) / (b - a))
    return t * t * (3.0 - 2.0 * t)


def mix(a, b, t):
    t = clamp(t)
    return (a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t)


def hexc(c):
    """Цвет (r, g, b) -> строка '#rrggbb' для tkinter."""
    if isinstance(c, str):
        return c
    return "#%02x%02x%02x" % tuple(max(0, min(255, int(v))) for v in c[:3])


def shade_c(c, f):
    return (c[0] * f, c[1] * f, c[2] * f)


def hash01(ix, iy, seed=0):
    n = (ix * 374761393 + iy * 668265263 + seed * 1442695041) & 0xFFFFFFFF
    n = ((n ^ (n >> 13)) * 1274126177) & 0xFFFFFFFF
    n ^= n >> 16
    return n / 4294967295.0


def vnoise(x, y, seed=0):
    ix = math.floor(x)
    iy = math.floor(y)
    fx = x - ix
    fy = y - iy
    fx = fx * fx * (3.0 - 2.0 * fx)
    fy = fy * fy * (3.0 - 2.0 * fy)
    ix, iy = int(ix), int(iy)
    a = hash01(ix, iy, seed)
    b = hash01(ix + 1, iy, seed)
    c = hash01(ix, iy + 1, seed)
    d = hash01(ix + 1, iy + 1, seed)
    return a + (b - a) * fx + (c - a) * fy + (a - b - c + d) * fx * fy


def _png_chunk(t, d):
    c = struct.pack(">I", len(d)) + t + d
    return c + struct.pack(">I", zlib.crc32(t + d) & 0xFFFFFFFF)


def png_encode(w, h, raw, color_type):
    """raw - bytes строк (уже с байтом фильтра 0 перед каждой строкой)."""
    return (b"\x89PNG\r\n\x1a\n" + _png_chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, color_type, 0, 0, 0))
            + _png_chunk(b"IDAT", zlib.compress(raw, 4)) + _png_chunk(b"IEND", b""))


# ======================================================================
#  ИЗОБРАЖЕНИЕ С ПРОГРАММНЫМИ ШЕЙДЕРАМИ
# ======================================================================
_ln = math.sqrt(0.42 ** 2 + 0.62 ** 2 + 0.66 ** 2)
LX, LY, LZ = -0.42 / _ln, -0.62 / _ln, 0.66 / _ln          # свет: сверху-слева-спереди
_hx, _hy, _hz = LX, LY, LZ + 1.0
_hn = math.sqrt(_hx * _hx + _hy * _hy + _hz * _hz)
HX, HY, HZ = _hx / _hn, _hy / _hn, _hz / _hn


def lit(base, spec=0.35, shin=30.0, rim=0.30, rimcol=(255, 226, 214), bounce=(255, 140, 150),
        bk=0.16, tint=(26, 16, 56), sss=0.0, ssscol=(255, 84, 100), ao=0.26):
    """Шейдер сферы/цилиндра: тёплый свет, холодная тень, блик, контровой свет,
    отражённый свет, подповерхностное рассеяние и затенение снизу."""
    br, bg, bb = base
    s0, s1, s2 = br * 0.46 + tint[0], bg * 0.40 + tint[1], bb * 0.50 + tint[2]
    h0, h1, h2 = br * 1.10 + 10, bg * 1.08 + 8, bb * 1.05 + 4

    def f(nx, ny, nz, u, v):
        d = nx * LX + ny * LY + nz * LZ
        w = (d + 0.32) * 0.7576
        w = 0.0 if w < 0 else (1.0 if w > 1 else w)
        w = w * w * (3.0 - 2.0 * w)
        r = s0 + (h0 - s0) * w
        g = s1 + (h1 - s1) * w
        b = s2 + (h2 - s2) * w
        if sss:
            k = sss * 4.0 * w * (1.0 - w) * 0.35
            r += ssscol[0] * k
            g += ssscol[1] * k
            b += ssscol[2] * k
        bo = nx * 0.62 + ny * 0.5 + nz * 0.2
        if bo > 0:
            bo = bo * bo * bk * 0.4
            r += bounce[0] * bo
            g += bounce[1] * bo
            b += bounce[2] * bo
        if ao and ny > 0:
            a = 1.0 - ao * (ny ** 1.5)
            r *= a
            g *= a
            b *= a
        hh = nx * HX + ny * HY + nz * HZ
        if spec and hh > 0:
            s = spec * (hh ** shin) * 255.0
            r += s
            g += s
            b += s
        if rim:
            rm = 1.0 - nz
            rm = rm * rm * rm * rim * max(0.0, 0.25 + nx * 0.7 + ny * 0.45)
            r += rimcol[0] * rm
            g += rimcol[1] * rm
            b += rimcol[2] * rm
        return (r, g, b)
    return f


def vgrad(c1, c2):
    return lambda u, v: mix(c1, c2, v)


def circle_clip(cx, cy, r):
    def f(x, y):
        c = 0.5 - (math.hypot(x - cx, y - cy) - r)
        return 0.0 if c < 0 else (1.0 if c > 1 else c)
    return f


class Img:
    """RGBA-холст с премультиплицированным альфа-композитингом."""

    def __init__(self, w, h):
        self.w, self.h = w, h
        n = w * h
        self.R = [0.0] * n
        self.G = [0.0] * n
        self.B = [0.0] * n
        self.A = [0.0] * n

    def ellipse(self, cx, cy, rx, ry, shader, rot=0.0, alpha=1.0, clip=None):
        w, h = self.w, self.h
        rx, ry = max(rx, 0.4), max(ry, 0.4)
        ext = max(rx, ry) + 2.0
        x0, x1 = max(0, int(cx - ext)), min(w, int(cx + ext) + 1)
        y0, y1 = max(0, int(cy - ext)), min(h, int(cy + ext) + 1)
        cr, sr = math.cos(rot), math.sin(rot)
        m = min(rx, ry)
        irx, iry = 1.0 / rx, 1.0 / ry
        const = shader if isinstance(shader, tuple) else None
        R, G, B, A = self.R, self.G, self.B, self.A
        for py in range(y0, y1):
            dy = py + 0.5 - cy
            base = py * w
            for px in range(x0, x1):
                dx = px + 0.5 - cx
                lx = dx * cr + dy * sr
                ly = -dx * sr + dy * cr
                u, v = lx * irx, ly * iry
                q = u * u + v * v
                if q > 1.4:
                    continue
                cov = 0.5 - (math.sqrt(q) - 1.0) * m
                if cov <= 0.0:
                    continue
                if cov > 1.0:
                    cov = 1.0
                if clip is not None:
                    cov *= clip(px + 0.5, py + 0.5)
                    if cov <= 0.0:
                        continue
                if const is not None:
                    c = const
                else:
                    nz = math.sqrt(1.0 - q) if q < 1.0 else 0.0
                    c = shader(u * cr - v * sr, u * sr + v * cr, nz, u, v)
                a = cov * alpha
                ia = 1.0 - a
                i = base + px
                R[i] = c[0] * a + R[i] * ia
                G[i] = c[1] * a + G[i] * ia
                B[i] = c[2] * a + B[i] * ia
                A[i] = a + A[i] * ia

    def capsule(self, x1, y1, x2, y2, r, shader, alpha=1.0):
        w, h = self.w, self.h
        dxs, dys = x2 - x1, y2 - y1
        L2 = dxs * dxs + dys * dys
        L = math.sqrt(L2) if L2 > 0 else 1.0
        perx, pery = -dys / L, dxs / L
        ext = r + 2.0
        xa, xb = max(0, int(min(x1, x2) - ext)), min(w, int(max(x1, x2) + ext) + 1)
        ya, yb = max(0, int(min(y1, y2) - ext)), min(h, int(max(y1, y2) + ext) + 1)
        const = shader if isinstance(shader, tuple) else None
        R, G, B, A = self.R, self.G, self.B, self.A
        for py in range(ya, yb):
            qy0 = py + 0.5 - y1
            for px in range(xa, xb):
                qx0 = px + 0.5 - x1
                t = (qx0 * dxs + qy0 * dys) / L2 if L2 > 0 else 0.0
                t = 0.0 if t < 0 else (1.0 if t > 1 else t)
                qx, qy = qx0 - t * dxs, qy0 - t * dys
                d = math.sqrt(qx * qx + qy * qy)
                cov = 0.5 - (d - r)
                if cov <= 0.0:
                    continue
                if cov > 1.0:
                    cov = 1.0
                if const is not None:
                    c = const
                else:
                    s = (qx * perx + qy * pery) / r
                    s = -1.0 if s < -1 else (1.0 if s > 1 else s)
                    nz = math.sqrt(1.0 - s * s)
                    c = shader(perx * s, pery * s, nz, s, t)
                a = cov * alpha
                ia = 1.0 - a
                i = py * w + px
                R[i] = c[0] * a + R[i] * ia
                G[i] = c[1] * a + G[i] * ia
                B[i] = c[2] * a + B[i] * ia
                A[i] = a + A[i] * ia

    def chain(self, pts, r, shader, alpha=1.0):
        for k in range(len(pts) - 1):
            self.capsule(pts[k][0], pts[k][1], pts[k + 1][0], pts[k + 1][1], r, shader, alpha)

    def poly(self, pts, shader, alpha=1.0):
        w, h = self.w, self.h
        n = len(pts)
        xs = [p[0] for p in pts]
        ys = [p[1] for p in pts]
        minx, maxx, miny, maxy = min(xs), max(xs), min(ys), max(ys)
        wd, ht = max(1e-6, maxx - minx), max(1e-6, maxy - miny)
        gx, gy = sum(xs) / n, sum(ys) / n
        edges = []
        for i in range(n):
            x1, y1 = pts[i]
            x2, y2 = pts[(i + 1) % n]
            ex, ey = x2 - x1, y2 - y1
            L = math.hypot(ex, ey)
            if L < 1e-6:
                continue
            nx, ny = -ey / L, ex / L
            if (gx - x1) * nx + (gy - y1) * ny < 0:
                nx, ny = -nx, -ny
            edges.append((x1, y1, nx, ny))
        const = shader if isinstance(shader, tuple) else None
        R, G, B, A = self.R, self.G, self.B, self.A
        for py in range(max(0, int(miny) - 1), min(h, int(maxy) + 2)):
            Y = py + 0.5
            for px in range(max(0, int(minx) - 1), min(w, int(maxx) + 2)):
                X = px + 0.5
                dmin = 1e9
                for (x1, y1, nx, ny) in edges:
                    d = (X - x1) * nx + (Y - y1) * ny
                    if d < dmin:
                        dmin = d
                        if d < -1.0:
                            break
                cov = 0.5 + dmin
                if cov <= 0.0:
                    continue
                if cov > 1.0:
                    cov = 1.0
                c = const if const is not None else shader((X - minx) / wd, (Y - miny) / ht)
                a = cov * alpha
                ia = 1.0 - a
                i = py * w + px
                R[i] = c[0] * a + R[i] * ia
                G[i] = c[1] * a + G[i] * ia
                B[i] = c[2] * a + B[i] * ia
                A[i] = a + A[i] * ia

    def scaled(self, s):
        """Билинейное масштабирование (для облаков, декораций, рогатки)."""
        if abs(s - 1.0) < 1e-6:
            return self
        nw, nh = max(1, int(round(self.w * s))), max(1, int(round(self.h * s)))
        out = Img(nw, nh)
        sw, sh = self.w, self.h
        R, G, B, A = self.R, self.G, self.B, self.A
        for y in range(nh):
            fy = (y + 0.5) / s - 0.5
            y0 = int(math.floor(fy))
            ty = fy - y0
            y1 = min(sh - 1, max(0, y0 + 1))
            y0 = min(sh - 1, max(0, y0))
            r0, r1 = y0 * sw, y1 * sw
            base = y * nw
            for x in range(nw):
                fx = (x + 0.5) / s - 0.5
                x0 = int(math.floor(fx))
                tx = fx - x0
                x1 = min(sw - 1, max(0, x0 + 1))
                x0 = min(sw - 1, max(0, x0))
                a, b, c, d = r0 + x0, r0 + x1, r1 + x0, r1 + x1
                w00, w10 = (1 - tx) * (1 - ty), tx * (1 - ty)
                w01, w11 = (1 - tx) * ty, tx * ty
                j = base + x
                out.A[j] = A[a] * w00 + A[b] * w10 + A[c] * w01 + A[d] * w11
                if out.A[j] > 0.0:
                    out.R[j] = R[a] * w00 + R[b] * w10 + R[c] * w01 + R[d] * w11
                    out.G[j] = G[a] * w00 + G[b] * w10 + G[c] * w01 + G[d] * w11
                    out.B[j] = B[a] * w00 + B[b] * w10 + B[c] * w01 + B[d] * w11
        return out

    def crop(self, x0, y0, w, h):
        out = Img(w, h)
        for y in range(h):
            sy = y + y0
            if sy < 0 or sy >= self.h:
                continue
            for x in range(w):
                sx = x + x0
                if 0 <= sx < self.w:
                    i, j = sy * self.w + sx, y * w + x
                    out.R[j], out.G[j], out.B[j], out.A[j] = self.R[i], self.G[i], self.B[i], self.A[i]
        return out

    def paste(self, o, x0, y0):
        for y in range(o.h):
            for x in range(o.w):
                i = y * o.w + x
                a = o.A[i]
                if a <= 0.0:
                    continue
                dx, dy = x + x0, y + y0
                if 0 <= dx < self.w and 0 <= dy < self.h:
                    j = dy * self.w + dx
                    ia = 1.0 - a
                    self.R[j] = o.R[i] + self.R[j] * ia
                    self.G[j] = o.G[i] + self.G[j] * ia
                    self.B[j] = o.B[i] + self.B[j] * ia
                    self.A[j] = a + self.A[j] * ia

    def png(self, tint=None):
        w, h = self.w, self.h
        R, G, B, A = self.R, self.G, self.B, self.A
        tr, tg, tb = tint if tint else (1.0, 1.0, 1.0)
        raw = bytearray()
        for y in range(h):
            raw.append(0)
            for i in range(y * w, y * w + w):
                a = A[i]
                if a < 0.004:
                    raw.extend(b"\x00\x00\x00\x00")
                else:
                    k = 1.0 / a
                    r, g, b = R[i] * k * tr, G[i] * k * tg, B[i] * k * tb
                    raw.append(0 if r < 0 else (255 if r > 255 else int(r)))
                    raw.append(0 if g < 0 else (255 if g > 255 else int(g)))
                    raw.append(0 if b < 0 else (255 if b > 255 else int(b)))
                    raw.append(255 if a >= 1 else int(a * 255 + 0.5))
        return png_encode(w, h, bytes(raw), 6)


# ======================================================================
#  СПРАЙТЫ: СВИНКИ
# ======================================================================
def build_pig(kind, expr="calm", ang=0.0, scale=1.0):
    info = PIGS[kind]
    pal = PIG_PAL[kind]
    R = info["r"] * scale
    S = int(R * 3.7) + 2
    im = Img(S, S)
    cx, cy = S / 2.0, S / 2.0 + R * 0.12
    ca, sa = math.cos(ang), math.sin(ang)

    def P(x, y):
        return (cx + (x * ca - y * sa) * R, cy + (x * sa + y * ca) * R)

    skin, earc, snoutc = pal["skin"], pal["ear"], pal["snout"]
    fly = expr == "fly"
    boar, bomb = kind == "boar", kind == "bomb"
    head_clip = circle_clip(cx, cy, R * 0.985)

    # ирокез кабана (за головой)
    if boar:
        for k in range(5):
            a = -math.pi / 2 + (k - 2) * 0.30
            base_r, tip_r = 0.88, 1.5 - 0.06 * abs(k - 2)
            p1 = P(math.cos(a - 0.12) * base_r, math.sin(a - 0.12) * base_r)
            p2 = P(math.cos(a + 0.12) * base_r, math.sin(a + 0.12) * base_r)
            p3 = P(math.cos(a) * tip_r, math.sin(a) * tip_r)
            im.poly([p1, p2, p3], lambda u, v: mix((98, 60, 48), (44, 26, 24), v))
    # уши
    ers = 0.78 if boar else 1.0
    for sx in (-1, 1):
        ex, ey = P(sx * 0.66, -0.80)
        im.ellipse(ex, ey, R * 0.31 * ers, R * 0.43 * ers, lit(earc, spec=0.2, rim=0.25, sss=0.3), rot=ang + sx * 0.55)
        ix, iy = P(sx * 0.65, -0.78)
        im.ellipse(ix, iy, R * 0.15 * ers, R * 0.25 * ers, lit(shade_c(snoutc, 0.96), spec=0.1, rim=0.1),
                   rot=ang + sx * 0.55)
    # голова
    if bomb:
        head = lit(skin, spec=0.85, shin=70, rim=0.5, rimcol=(150, 170, 255), bounce=(120, 140, 220), tint=(10, 12, 40))
    else:
        head = lit(skin, spec=0.42, shin=34, sss=0.40)
    im.ellipse(cx, cy, R, R * 0.98, head)
    if bomb:   # блик металла
        sx_, sy_ = P(-0.42, -0.52)
        im.ellipse(sx_, sy_, R * 0.12, R * 0.34, (255, 255, 255), rot=ang + 0.55, alpha=0.22, clip=head_clip)
    # румянец
    for sx in (-1, 1):
        px_, py_ = P(sx * 0.60, 0.22)
        im.ellipse(px_, py_, R * 0.21, R * 0.15, (255, 96, 130), rot=ang, alpha=0.32, clip=head_clip)
    # глаза
    ey_ = -0.06
    for sx in (-1, 1):
        ex, ey = P(sx * 0.37, ey_)
        rx, ry = (0.25, 0.31) if fly else (0.21, 0.26)
        im.ellipse(ex, ey, R * rx, R * ry, lit((252, 252, 255), spec=0.35, rim=0.05, tint=(18, 18, 40), ao=0.2),
                   rot=ang, clip=head_clip)
        qx, qy = P(sx * 0.37 + 0.07, ey_ + 0.03)
        pr = 0.09 if fly else 0.12
        im.ellipse(qx, qy, R * pr, R * pr * 1.15, (34, 22, 28), rot=ang)
        hx, hy = P(sx * 0.37 + 0.03, ey_ - 0.07)
        im.ellipse(hx, hy, R * 0.045, R * 0.045, (255, 255, 255))
        # брови
        if fly:
            a1, a2 = P(sx * 0.68, -0.50), P(sx * 0.14, -0.58)
        else:
            a1, a2 = P(sx * 0.70, -0.50), P(sx * 0.12, -0.28)
        im.capsule(a1[0], a1[1], a2[0], a2[1], R * (0.10 if boar else 0.075), (96, 44, 56))
    # пятачок
    sxp, syp = P(0, 0.30)
    im.ellipse(sxp, syp, R * 0.47, R * 0.34, lit(snoutc, spec=0.5, shin=26, rim=0.25, sss=0.35), rot=ang)
    for sx in (-1, 1):
        nx_, ny_ = P(sx * 0.17, 0.30)
        im.ellipse(nx_, ny_, R * 0.07, R * 0.12, (126, 52, 74), rot=ang)
    # рот
    if fly:
        mx, my = P(0, 0.72)
        im.ellipse(mx, my, R * 0.27, R * 0.17, (90, 24, 42), rot=ang, clip=head_clip)
        tx, ty = P(0, 0.78)
        im.ellipse(tx, ty, R * 0.14, R * 0.07, (246, 112, 132), rot=ang, clip=head_clip)
    else:
        pts = [P(-0.33, 0.64), P(-0.17, 0.74), P(0, 0.77), P(0.17, 0.74), P(0.33, 0.64)]
        im.chain(pts, R * 0.035, (112, 48, 62))
    # аксессуары
    if kind == "pig":
        pts = [P(0.0, -0.97), P(0.10, -1.12), P(0.24, -1.12), P(0.28, -1.0)]
        im.chain(pts, R * 0.05, shade_c(skin, 0.7))
    elif kind == "dash":
        dx, dy = P(0, -0.74)
        im.ellipse(dx, dy, R * 0.94, R * 0.50, lit((255, 208, 40), spec=0.6, shin=40, rim=0.3, tint=(70, 36, 10)),
                   rot=ang)
        for sx in (-1, 1):
            lx, ly = P(sx * 0.34, -0.40)
            im.ellipse(lx, ly, R * 0.21, R * 0.21, lit((70, 72, 86), spec=0.5, rim=0.2))
            im.ellipse(lx, ly, R * 0.15, R * 0.15, lit((130, 206, 244), spec=0.9, shin=50, rim=0.1, tint=(10, 40, 90)))
            hx, hy = P(sx * 0.34 - 0.05, -0.45)
            im.ellipse(hx, hy, R * 0.04, R * 0.04, (255, 255, 255))
    elif kind == "split":
        cxp, cyp = P(0, -0.86)
        im.ellipse(cxp, cyp, R * 1.02, R * 0.62, lit((60, 140, 226), spec=0.4, shin=30), rot=ang, clip=head_clip)
        for (px_, py_) in ((-0.42, -0.74), (0.05, -0.93), (0.46, -0.70)):
            qx, qy = P(px_, py_)
            im.ellipse(qx, qy, R * 0.07, R * 0.07, (255, 255, 255), alpha=0.9)
        kx, ky = P(0.92, -0.46)
        im.ellipse(kx, ky, R * 0.18, R * 0.13, lit((60, 140, 226)), rot=ang)
        im.poly([P(0.92, -0.46), P(1.38, -0.22), P(1.18, -0.56)], lit_poly((60, 140, 226)))
        im.poly([P(0.92, -0.46), P(1.34, -0.62), P(1.12, -0.30)], lit_poly((44, 110, 196)))
    elif bomb:
        rx_, ry_ = P(0.05, -0.97)
        im.ellipse(rx_, ry_, R * 0.24, R * 0.11, lit((124, 124, 140), spec=0.9, shin=40), rot=ang)
        im.chain([P(0.12, -1.0), P(0.2, -1.2), P(0.36, -1.34), P(0.5, -1.36)], R * 0.06, (122, 86, 50))
    elif boar:
        for sx in (-1, 1):
            pts = [P(sx * 0.40, 0.62), P(sx * 0.52, 0.52), P(sx * 0.60, 0.36), P(sx * 0.58, 0.22)]
            for k in range(3):
                im.capsule(pts[k][0], pts[k][1], pts[k + 1][0], pts[k + 1][1], R * 0.075,
                           lit((250, 244, 226), spec=0.5, rim=0.1, tint=(40, 30, 40)))
    return im


def lit_poly(c):
    return lambda u, v: mix(shade_c(c, 1.18), shade_c(c, 0.72), v)


# ======================================================================
#  СПРАЙТЫ: ПТИЦЫ-ВРАГИ
# ======================================================================
def build_foe(kind, hurt=False, R=None):
    pal = FOE_PAL[kind]
    info = FOES[kind]
    R = R or info["size"] / 2.0
    S = int(R * 3.7) + 2
    im = Img(S, S)
    cx, cy = S / 2.0, S / 2.0 + R * 0.10

    def P(x, y):                       # птицы смотрят влево (на рогатку)
        return (cx - x * R, cy + y * R)

    body, belly, wing, beak = pal["body"], pal["belly"], pal["wing"], pal["beak"]
    body_clip = circle_clip(cx, cy, R * 0.985)
    # хвост
    for k in (-1, 0, 1):
        im.poly([P(-0.75, k * 0.26), P(-1.62, k * 0.58 - 0.06), P(-0.85, k * 0.26 + 0.24)],
                lambda u, v, w_=wing: mix(shade_c(w_, 1.2), shade_c(w_, 0.65), u))
    # хохолок
    if kind == "sparrow":
        for dx, hh in ((-0.30, 0.55), (0.0, 0.75), (0.30, 0.55)):
            im.poly([P(dx - 0.15, -0.82), P(dx + 0.15, -0.82), P(dx + 0.05, -0.82 - hh)], lit_poly(wing))
    elif kind == "jay":
        im.poly([P(-0.2, -0.9), P(0.35, -0.9), P(-0.75, -1.55)], lit_poly(wing))
    elif kind == "canary":
        im.poly([P(-0.15, -0.9), P(0.3, -0.9), P(0.0, -1.6)], lit_poly(wing))
    elif kind == "crow":
        im.poly([P(0.0, -0.95), P(0.4, -0.9), P(0.1, -1.22)], lit_poly(wing))
    # туловище
    im.ellipse(cx, cy, R, R * 0.98, lit(body, spec=0.55, shin=40, rim=0.35, rimcol=shade_c(body, 1.7),
                                        bounce=shade_c(body, 1.2), tint=(24, 14, 48)))
    if kind == "eagle":      # белая голова
        hx, hy = P(0.12, -0.52)
        im.ellipse(hx, hy, R * 0.66, R * 0.58, lit((246, 246, 250), spec=0.45, rim=0.3, tint=(40, 40, 70)),
                   clip=body_clip)
    # крыло
    wx, wy = P(-0.22, 0.22)
    im.ellipse(wx, wy, R * 0.52, R * 0.36, lit(wing, spec=0.3, rim=0.3), rot=-0.4)
    # брюшко
    bx, by = P(0.12, 0.46)
    im.ellipse(bx, by, R * 0.55, R * 0.42, lit(belly, spec=0.2, rim=0.1, tint=(40, 30, 50)), clip=body_clip)
    # глаза
    for (ex_, ey_, rx, ry) in ((0.22, -0.12, 0.26, 0.32), (0.64, -0.10, 0.24, 0.30)):
        ex, ey = P(ex_, ey_)
        if hurt and ex_ == 0.22:
            im.chain([P(0.0, -0.16), P(0.22, -0.08), P(0.46, -0.16)], R * 0.06, (30, 20, 24))
            continue
        im.ellipse(ex, ey, R * rx, R * ry, lit((252, 252, 255), spec=0.35, rim=0.05, tint=(18, 18, 40), ao=0.2),
                   clip=body_clip)
        pr = 0.07 if hurt else 0.11
        qx, qy = P(ex_ + 0.07, ey_ + 0.02)
        im.ellipse(qx, qy, R * pr, R * pr * 1.2, (16, 12, 14))
        hx, hy = P(ex_ + 0.03, ey_ - 0.07)
        im.ellipse(hx, hy, R * 0.04, R * 0.04, (255, 255, 255))
    # брови
    a1, a2 = P(-0.02, -0.52), P(0.98, -0.26)
    im.capsule(a1[0], a1[1], a2[0], a2[1], R * 0.10, (22, 16, 20))
    if hurt:   # синяк
        bx_, by_ = P(0.44, -0.36)
        im.ellipse(bx_, by_, R * 0.30, R * 0.20, (96, 40, 120), alpha=0.5, clip=body_clip)
    # клюв
    big = 1.25 if kind in ("eagle", "crow") else 1.0
    open_ = 0.22 if hurt else 0.0
    dark = shade_c(beak, 0.62)
    im.poly([P(0.74, -0.08), P(0.74 + 0.74 * big, 0.10), P(0.74, 0.14)], lambda u, v, b_=beak: mix(shade_c(b_, 1.15), b_, u))
    im.poly([P(0.74, 0.14), P(0.74 + 0.60 * big, 0.12 + open_), P(0.74, 0.36 + open_ * 0.5)],
            lambda u, v, d_=dark: mix(shade_c(d_, 1.25), d_, v))
    return im


# ======================================================================
#  СПРАЙТЫ: БЛОКИ
# ======================================================================
def _corner(x, y, w, h, r=2.2, s=1.0):
    cx_ = min(x + 0.5, w - x - 0.5)
    cy_ = min(y + 0.5, h - y - 0.5)
    if cx_ < r and cy_ < r:
        return clamp(0.5 - (math.hypot(r - cx_, r - cy_) - r) * s)
    return 1.0


def _px_wood(x, y, w, h, c):
    horiz = w >= h
    a, t = (x, y) if horiz else (y, x)
    s = c["seed"]
    n = vnoise(a * 0.05, t * 0.6, s)
    m = vnoise(a * 0.16, t * 1.9, s + 11)
    ring = 0.5 + 0.5 * math.sin((t * 0.62 + n * 4.5) * 2.6)
    k = 0.74 + 0.34 * n + 0.16 * m + 0.12 * ring
    kx, ky, kr = c["knot"]
    dk = math.hypot(x - kx, y - ky)
    if dk < kr:
        k *= 0.7 + 0.25 * (0.5 + 0.5 * math.sin(dk * 1.8))
    if m > 0.8:
        k *= 0.82
    if c["crate"]:
        de = min(x + 0.5, y + 0.5, w - x - 0.5, h - y - 0.5)
        if de < 5.5:
            k *= 1.10
            if abs(de - 5.5) < 0.9:
                k *= 0.62
        else:
            d1 = abs(x - y) / 1.414
            d2 = abs((w - 1 - x) - y) / 1.414
            dd = min(d1, d2)
            if dd < 2.6:
                k *= 1.12
                if abs(dd - 2.6) < 0.9:
                    k *= 0.65
            else:
                k *= 0.86
    return (186 * k, 126 * k, 66 * k, 1.0)


def _px_stone(x, y, w, h, c):
    s = c["seed"]
    n = vnoise(x * 0.28, y * 0.28, s) * 0.5 + vnoise(x * 0.7, y * 0.7, s + 3) * 0.3 + vnoise(x * 1.6, y * 1.6, s + 5) * 0.2
    k = 0.76 + 0.52 * n
    q = hash01(int(x), int(y), s)
    if q > 0.965:
        k *= 1.28
    elif q < 0.03:
        k *= 0.7
    col = (152 * k, 154 * k, 164 * k)
    if y < 5 and vnoise(x * 0.2, 0.3, s + 9) > 0.56:
        mo = clamp((5 - y) / 5.0)
        col = mix(col, (88 * k, 148 * k, 70 * k), 0.75 * mo)
    return (col[0], col[1], col[2], 1.0)


def _px_ice(x, y, w, h, c):
    s = c["seed"]
    n = vnoise(x * 0.12, y * 0.12, s)
    streak = 0.5 + 0.5 * math.sin((x + y * 0.8) * 0.22 + n * 3.0)
    g = 1.0 - 0.18 * (x / w * 0.5 + y / h * 0.5)
    col = (186 * g, 232 * g, 252 * g)
    if streak > 0.86:
        col = mix(col, (255, 255, 255), 0.62)
    if hash01(int(x), int(y), s) > 0.985:
        col = (255, 255, 255)
    return (col[0], col[1], col[2], 0.90)


def _px_straw(x, y, w, h, c):
    horiz = w >= h
    s = c["seed"]
    if horiz or (w >= 34 and h >= 34):
        st = vnoise(x * 0.07, y * 1.3, s)
    else:
        st = vnoise(x * 1.3, y * 0.07, s)
    k = 0.72 + 0.5 * st + 0.12 * vnoise(x * 0.4, y * 0.4, s + 2)
    col = (228 * k, 194 * k, 94 * k)
    if w >= 34 and h >= 34:
        for tx in (w * 0.28, w * 0.72):
            if abs(x - tx) < 1.6:
                col = (136 * k, 74 * k, 52 * k)
    return (col[0], col[1], col[2], 1.0)


def _px_metal(x, y, w, h, c):
    horiz = w >= h
    a, t = (x, y) if horiz else (y, x)
    short = min(w, h)
    s = c["seed"]
    p = (t / short) * 2 - 1
    k = 0.80 + 0.30 * (1 - p * p) + 0.10 * vnoise(a * 0.03, t * 2.4, s)
    k += 0.38 * math.exp(-((p + 0.45) / 0.2) ** 2)
    return (176 * k, 182 * k, 198 * k, 1.0)


def _px_tnt(x, y, w, h, c):
    k = 0.92 + 0.08 * math.sin(x * 1.3)
    k *= 0.8 + 0.25 * vnoise(x * 0.4, y * 0.4, c["seed"])
    col = (208 * k, 50 * k, 40 * k)
    if abs(x - w * 0.25) < 1.5 or abs(x - w * 0.75) < 1.5:
        col = (140 * k, 30 * k, 26 * k)
    if 4 <= x <= w - 5 and h * 0.34 <= y <= h * 0.66:
        col = (242 * (0.9 + 0.1 * (1 - y / h)), 228 * 0.95, 192 * 0.9)
    return (col[0], col[1], col[2], 1.0)


BLOCK_FN = {"wood": _px_wood, "stone": _px_stone, "ice": _px_ice, "straw": _px_straw,
            "metal": _px_metal, "tnt": _px_tnt}
CRACK_COL = {"wood": (58, 32, 12), "stone": (40, 42, 50), "ice": (255, 255, 255), "metal": (50, 54, 64),
             "straw": (120, 86, 30), "tnt": (60, 20, 16)}


def make_block(kind, w, h, state=0, seed=7, s=1.0):
    """Спрайт блока. w, h - размеры в игровых единицах, s - масштаб экрана."""
    pw, ph = max(2, int(round(w * s))), max(2, int(round(h * s)))
    im = Img(pw, ph)
    rng = random.Random(seed * 997 + w * 31 + h)
    ctx = dict(seed=seed + w + h, crate=(kind == "wood" and w >= 34 and h >= 34),
               knot=(w * (0.2 + 0.6 * rng.random()), h * (0.3 + 0.4 * rng.random()), min(w, h) * 0.28 + 1))
    fn = BLOCK_FN[kind]
    R, G, B, A = im.R, im.G, im.B, im.A
    for y in range(ph):
        ly = y / s
        for x in range(pw):
            lx = x / s
            cov = _corner(lx, ly, w, h, 2.2, s)
            if cov <= 0:
                continue
            r, g, b, a = fn(lx, ly, w, h, ctx)
            dl, dr, dt, db = lx + 0.5, w - lx - 0.5, ly + 0.5, h - ly - 0.5
            de = min(dl, dr, dt, db)
            if de < 3.0:
                kk = 1.0 - de / 3.0
                f = 1.0 + 0.34 * kk if (de == dt or de == dl) else 1.0 - 0.30 * kk
                r, g, b = r * f, g * f, b * f
            if de < 1.1:
                o = 0.55 + 0.45 * (de / 1.1)
                r, g, b = r * o, g * o, b * o
            ao = 1.0 - 0.14 * (ly / h)
            a *= cov
            i = y * pw + x
            R[i], G[i], B[i], A[i] = r * ao * a, g * ao * a, b * ao * a, a
    metal_c = lit((170, 176, 190), spec=0.8, shin=40, rim=0.2, tint=(20, 20, 40))
    if kind == "wood" and not ctx["crate"]:
        horiz = w >= h
        pts = [(6, h / 2), (w - 6, h / 2)] if horiz else [(w / 2, 6), (w / 2, h - 6)]
        for (nx, ny) in pts:
            im.ellipse(nx * s, ny * s, 2.4 * s, 2.4 * s, metal_c)
    if kind == "metal":
        if w >= h:
            n = max(2, int(w // 36) + 1)
            pts = [(6 + (w - 12) * i / (n - 1), h / 2) for i in range(n)]
        else:
            n = max(2, int(h // 36) + 1)
            pts = [(w / 2, 6 + (h - 12) * i / (n - 1)) for i in range(n)]
        for (nx, ny) in pts:
            im.ellipse(nx * s, ny * s, 2.6 * s, 2.6 * s, lit((120, 126, 142), spec=0.9, shin=50, rim=0.2))
    if kind == "tnt":
        x0, y0 = w * 0.5 - 12, h * 0.5
        col = (40, 24, 20)
        lw = 1.1 * s
        for (xa, ya, xb, yb) in ((0, -4.5, 6, -4.5), (3, -4.5, 3, 4.5), (9, 4.5, 9, -4.5), (9, -4.5, 15, 4.5),
                                 (15, 4.5, 15, -4.5), (18, -4.5, 24, -4.5), (21, -4.5, 21, 4.5)):
            im.capsule((x0 + xa) * s, (y0 + ya) * s, (x0 + xb) * s, (y0 + yb) * s, lw, col)
    if state > 0:
        rc = random.Random(seed * 31 + state + w)
        col = CRACK_COL[kind]
        for i in range(state):
            x, y = rc.uniform(0.2, 0.8) * w, rc.uniform(0.2, 0.8) * h
            pts = [(x, y)]
            for k in range(3 + state):
                x = min(max(x + rc.uniform(-0.28, 0.28) * w, 2), w - 2)
                y = min(max(y + rc.uniform(-0.2, 0.35) * h, 2), h - 2)
                pts.append((x, y))
            if kind == "ice":
                im.chain([((px_ + 0.8) * s, (py_ + 0.8) * s) for (px_, py_) in pts], 0.9 * s, (120, 170, 210), 0.7)
            im.chain([(px_ * s, py_ * s) for (px_, py_) in pts], 0.9 * s, col, 0.92)
    return im


def make_shadow(width, s=1.0):
    w, h = int((width + 34) * s), max(4, int(22 * s))
    im = Img(w, h)
    for y in range(h):
        for x in range(w):
            u = (x + 0.5 - w / 2) / (w / 2)
            v = (y + 0.5 - h / 2) / (h / 2)
            q = u * u + v * v
            if q < 1:
                a = 0.40 * (1 - q) ** 1.6
                i = y * w + x
                im.R[i], im.G[i], im.B[i], im.A[i] = 18 * a, 12 * a, 28 * a, a
    return im


# ======================================================================
#  ОБЛАКА, РОГАТКА, ДЕКОРАЦИИ
# ======================================================================
def build_cloud(seed, w=300, h=120):
    rng = random.Random(seed)
    n = 10
    blobs = []
    for i in range(n):
        bx = w * (0.14 + 0.72 * i / (n - 1)) + rng.uniform(-6, 6)
        mid = 1.0 - abs(i - (n - 1) / 2) / n * 1.0
        r = rng.uniform(24, 34) * mid + 6
        blobs.append((bx, h * 0.62 - rng.uniform(0, 14) - r * 0.25, r))
    im = Img(w, h)
    for y in range(h):
        tf = y / h
        base = mix((255, 255, 255), (206, 220, 244), clamp((tf - 0.38) * 1.7))
        for x in range(w):
            d = 0.0
            for (bx, by, r) in blobs:
                dd = ((x - bx) ** 2 + (y - by) ** 2) / (r * r)
                if dd < 2.6:
                    d += math.exp(-dd * 1.25)
            a = smooth(0.26, 0.8, d) * 0.97
            a *= clamp((h * 0.84 - y) / 9.0)
            if a <= 0.003:
                continue
            i = y * w + x
            im.R[i], im.G[i], im.B[i], im.A[i] = base[0] * a, base[1] * a, base[2] * a, a
    return im


def build_sling(front):
    ox, oy = SLING_X - 40, SLING_Y - 30
    im = Img(80, GROUND - oy + 2)

    def T(x, y):
        return (x - ox, y - oy)

    def grain(c):
        wood = lit(c, spec=0.25, rim=0.2, tint=(30, 14, 8), ao=0.2)

        def f(nx, ny, nz, s, t):
            col = wood(nx, ny, nz, s, t)
            k = 0.85 + 0.3 * vnoise(t * 14, s * 3 + 5, 4)
            return (col[0] * k, col[1] * k, col[2] * k)
        return f

    if not front:
        pts = [T(SLING_X - 12, GROUND), T(SLING_X + 12, GROUND), T(SLING_X + 7, SLING_Y + 58), T(SLING_X - 7, SLING_Y + 58)]
        im.poly(pts, lambda u, v: mix(mix((120, 76, 38), (84, 52, 26), u), (70, 44, 22), v * 0.3))
        a, b = T(SLING_X - 5, SLING_Y + 58), T(SLING_X - 20, SLING_Y - 8)
        im.capsule(a[0], a[1], b[0], b[1], 6.2, grain((112, 70, 34)))
        c1 = T(SLING_X - 4, GROUND - 4)
        im.capsule(c1[0], c1[1], c1[0] + 1, c1[1] - 84, 1.2, (170, 118, 66), 0.6)
    else:
        a, b = T(SLING_X + 5, SLING_Y + 58), T(SLING_X + 19, SLING_Y - 5)
        im.capsule(a[0], a[1], b[0], b[1], 6.8, grain((150, 98, 50)))
        sx, sy = T(SLING_X + 14, SLING_Y + 4)
        im.ellipse(sx, sy, 7.5, 5.5, lit((96, 66, 44), spec=0.3, rim=0.2), rot=-0.3)
    return im


def _tree_leaf(variant, snow):
    im = Img(100, 130)
    sx = 1 if variant % 2 == 0 else -1
    tr = lit((112, 76, 46), spec=0.15, rim=0.2, tint=(30, 16, 10))
    im.capsule(50, 128, 50 + sx * 2, 66, 5.5, tr)
    leaf = lit((70, 160, 72), spec=0.25, rim=0.4, rimcol=(190, 240, 150), bounce=(130, 200, 100), tint=(10, 30, 40))
    for (x, y, rx, ry) in ((50, 54 - variant * 2, 30, 27), (28, 70, 22, 19), (72, 70, 22, 19), (50, 82, 27, 17),
                           (36, 50, 18, 16), (66, 48, 18, 16)):
        im.ellipse(x, y, rx, ry, leaf)
    return im


def _tree_pine():
    im = Img(100, 130)
    im.capsule(50, 128, 50, 100, 4.5, lit((100, 70, 44), spec=0.1, tint=(30, 16, 10)))
    for k, (cy, hw) in enumerate(((98, 36), (74, 30), (50, 23), (28, 15))):
        im.poly([(50 - hw, cy), (50 + hw, cy), (50, cy - 30)], lambda u, v: mix((70, 130, 100), (34, 84, 70), v))
        im.poly([(50 - hw * 0.55, cy - 14), (50 + hw * 0.55, cy - 14), (50, cy - 30)], (240, 248, 255), 0.95)
    return im


def _bush():
    im = Img(76, 44)
    leaf = lit((64, 150, 66), spec=0.2, rim=0.4, rimcol=(190, 240, 150), bounce=(130, 200, 100))
    for (x, y, rx, ry) in ((22, 28, 18, 14), (42, 22, 20, 17), (58, 29, 16, 12)):
        im.ellipse(x, y, rx, ry, leaf)
    return im


def _haystack(snow):
    im = Img(86, 60)
    hay = lit((228, 190, 90), spec=0.15, rim=0.3, tint=(40, 24, 10), ao=0.3)
    im.ellipse(43, 38, 38, 22, hay)
    im.poly([(6, 38), (80, 38), (74, 58), (12, 58)], lambda u, v: mix((214, 176, 80), (150, 112, 50), v))
    for i in range(7):
        x = 14 + i * 10
        im.chain([(x, 20 + (i % 3) * 4), (x + 3, 36)], 0.8, (170, 130, 50), 0.6)
    if snow:
        im.ellipse(43, 24, 30, 12, (246, 250, 255), alpha=0.92)
    return im


def _barn(snow):
    im = Img(220, 182)
    im.ellipse(110, 176, 104, 7, (0, 0, 0), alpha=0.25)
    im.poly([(14, 86), (206, 86), (206, 176), (14, 176)], lambda u, v: mix(mix((184, 60, 50), (132, 36, 34), u * 0.6), (96, 26, 26), v * 0.5))
    for k in range(16):
        x = 20 + k * 12
        im.capsule(x, 90, x, 174, 0.5, (80, 18, 18), 0.35)
    im.poly([(2, 92), (110, 16), (218, 92)], lambda u, v: mix((116, 106, 118), (66, 60, 76), v))
    im.capsule(2, 92, 110, 16, 1.6, (180, 172, 188), 0.55)
    im.capsule(218, 92, 110, 16, 1.6, (40, 36, 48), 0.5)
    if snow:
        im.capsule(6, 88, 110, 22, 5.0, (244, 249, 255), 0.96)
        im.capsule(214, 88, 110, 22, 5.0, (232, 240, 252), 0.96)
    im.poly([(82, 118), (142, 118), (142, 176), (82, 176)], lambda u, v: mix((158, 46, 40), (108, 28, 28), v))
    for (a, b) in (((82, 118), (142, 118)), ((82, 176), (142, 176)), ((82, 118), (82, 176)), ((142, 118), (142, 176)),
                   ((82, 118), (142, 176)), ((142, 118), (82, 176))):
        im.capsule(a[0], a[1], b[0], b[1], 2.2, (246, 240, 230))
    im.poly([(96, 98), (124, 98), (124, 114), (96, 114)], lambda u, v: mix((60, 34, 28), (26, 16, 16), v))
    for (a, b) in (((96, 98), (124, 98)), ((96, 114), (124, 114)), ((96, 98), (96, 114)), ((124, 98), (124, 114)),
                   ((110, 98), (110, 114))):
        im.capsule(a[0], a[1], b[0], b[1], 1.6, (246, 240, 230))
    for x in (14, 206):
        im.capsule(x, 88, x, 176, 2.4, (246, 240, 230))
    return im


def _windmill(snow):
    im = Img(120, 206)
    im.poly([(34, 200), (86, 200), (72, 76), (48, 76)], lambda u, v: mix(mix((240, 234, 220), (186, 180, 170), u), (150, 144, 140), v * 0.4))
    im.poly([(42, 80), (78, 80), (60, 44)], lambda u, v: mix((176, 54, 46), (116, 30, 30), v))
    if snow:
        im.poly([(48, 66), (72, 66), (60, 44)], (246, 250, 255), 0.95)
    im.poly([(52, 150), (68, 150), (68, 200), (52, 200)], (110, 70, 44))
    hub = (60, 58)
    for k in range(4):
        a = math.radians(24 + 90 * k)
        ux, uy = math.cos(a), math.sin(a)
        nx, ny = -uy, ux
        L, wd = 54, 6
        pts = [(hub[0] + nx * wd, hub[1] + ny * wd), (hub[0] + ux * L + nx * wd, hub[1] + uy * L + ny * wd),
               (hub[0] + ux * L - nx * wd, hub[1] + uy * L - ny * wd), (hub[0] - nx * wd, hub[1] - ny * wd)]
        im.poly(pts, lambda u, v: mix((236, 226, 206), (176, 160, 130), v))
        im.capsule(hub[0], hub[1], hub[0] + ux * L, hub[1] + uy * L, 1.4, (120, 86, 56))
    im.ellipse(hub[0], hub[1], 6.5, 6.5, lit((150, 100, 60), spec=0.5))
    return im


def _fence():
    im = Img(176, 46)
    for x in (6, 50, 94, 138, 168):
        im.poly([(x - 4, 44), (x + 4, 44), (x + 4, 8), (x, 2), (x - 4, 8)], lambda u, v: mix(mix((200, 160, 112), (150, 112, 70), u), (110, 78, 46), v * 0.4))
    for y in (16, 32):
        im.poly([(0, y - 3), (176, y - 3), (176, y + 3), (0, y + 3)], lambda u, v: mix((216, 176, 126), (150, 112, 70), v))
    return im


PROP_TINT = [(1.0, 1.0, 1.0), (1.0, 0.84, 0.80), (1.0, 1.0, 1.02), (0.40, 0.48, 0.80)]
# (имя, x центра, y основания)
PROP_LAYOUT = [
    [("barn", 520, GROUND - 24), ("windmill", 400, GROUND - 30), ("tree0", 70, GROUND - 14), ("tree1", 330, GROUND - 22),
     ("tree0", 640, GROUND - 20), ("tree1", 1130, GROUND - 12), ("hay", 120, GROUND - 6), ("bush", 590, GROUND - 6),
     ("bush", 40, GROUND - 4), ("fence", 380, GROUND + 2), ("fence", 550, GROUND + 2)],
    [("barn", 470, GROUND - 24), ("tree1", 60, GROUND - 14), ("tree0", 300, GROUND - 22), ("tree1", 620, GROUND - 18),
     ("tree0", 1140, GROUND - 12), ("hay", 120, GROUND - 6), ("hay", 600, GROUND - 6), ("fence", 300, GROUND + 2)],
    [("barn", 520, GROUND - 24), ("tree0", 80, GROUND - 14), ("tree1", 330, GROUND - 22), ("tree0", 650, GROUND - 20),
     ("tree1", 1130, GROUND - 12), ("hay", 140, GROUND - 6), ("fence", 380, GROUND + 2)],
    [("windmill", 500, GROUND - 30), ("tree0", 90, GROUND - 14), ("tree1", 330, GROUND - 22), ("tree0", 640, GROUND - 20),
     ("tree1", 1130, GROUND - 12), ("bush", 40, GROUND - 4), ("bush", 580, GROUND - 6), ("fence", 220, GROUND + 2)],
]


def build_prop(name, ti):
    snow = THEMES[ti]["snow"]
    if name == "barn":
        im = _barn(snow)
    elif name == "windmill":
        im = _windmill(snow)
    elif name in ("tree0", "tree1"):
        im = _tree_pine() if snow else _tree_leaf(int(name[-1]), snow)
    elif name == "bush":
        im = _bush()
    elif name == "hay":
        im = _haystack(snow)
    else:
        im = _fence()
    return im


# ======================================================================
#  ФОН (построчная генерация, "шейдер" неба, гор, земли и виньетки)
# ======================================================================
def _vig_table(f, cache):
    key = int(f * 400)
    t = cache.get(key)
    if t is None:
        ff = key / 400.0
        t = bytes(int(i * ff + 0.5) for i in range(256))
        cache[key] = t
    return t


def make_background(ti, s=1.0):
    """Фон мира. s - масштаб экрана (в полном экране фон строится в родном разрешении)."""
    th = THEMES[ti]
    Wd, Hd, Gd = int(round(W * s)), int(round(H * s)), int(round(GROUND * s))
    sky_top, sky_mid, sky_hor = th["sky"]
    rows = []
    for y in range(Gd):
        t = y / (Gd - 1)
        c = mix(sky_top, sky_mid, t / 0.7) if t < 0.7 else mix(sky_mid, sky_hor, (t - 0.7) / 0.3)
        rows.append(bytearray(bytes((int(c[0]), int(c[1]), int(c[2]))) * Wd))
    # звёзды
    if th["stars"]:
        rng = random.Random(5)
        for _ in range(int(300 * s * s)):
            x, y = rng.randrange(1, Wd - 2), rng.randrange(1, int(Gd * 0.62))
            b = rng.randint(150, 255)
            big = rng.random() < 0.15
            for (dx, dy) in ((0, 0), (1, 0), (0, 1), (1, 1)) if big else ((0, 0),):
                for ch in range(3):
                    rows[y + dy][(x + dx) * 3 + ch] = max(rows[y + dy][(x + dx) * 3 + ch], b)
    # солнце / луна со свечением и лучами
    cx0, cy0, cr0, ccol, kind = th["body"]
    cx, cy, cr = cx0 * s, cy0 * s, cr0 * s
    gr = cr * 3.4
    for y in range(max(0, int(cy - gr)), min(Gd, int(cy + gr))):
        row = rows[y]
        dy = y - cy
        for x in range(max(0, int(cx - gr)), min(Wd, int(cx + gr))):
            dx = x - cx
            d2 = dx * dx + dy * dy
            if d2 > gr * gr:
                continue
            d = math.sqrt(d2)
            gl = math.exp(-(d / (cr * 1.7)) ** 2) * 0.62 + math.exp(-d / (cr * 2.6)) * 0.12
            if kind == "sun" and d > cr:
                gl *= 0.84 + 0.16 * math.sin(math.atan2(dy, dx) * 11 + 1.3)
            gl *= smooth(gr, gr * 0.45, d)
            col = ccol
            if d < cr:
                if kind == "moon":
                    n = vnoise(x / s * 0.07, y / s * 0.07, 3)
                    k = 0.84 + 0.16 * n
                    if n > 0.62:
                        k *= 0.9
                    col = (ccol[0] * k, ccol[1] * k, ccol[2] * k)
                gl = max(gl, smooth(cr, cr - 2.5 * s, d))
                gl = max(gl, 0.0)
            i = x * 3
            row[i] = int(row[i] + (col[0] - row[i]) * gl)
            row[i + 1] = int(row[i + 1] + (col[1] - row[i + 1]) * gl)
            row[i + 2] = int(row[i + 2] + (col[2] - row[i + 2]) * gl)
    # горные слои
    for li in range(3):
        base, amp, freq, phase = LAYERS[li]
        ctop, cbot = th["lay"][li]
        fog = th["fog"][li]
        top = []
        for x in range(Wd):
            xl = x / s
            yy = base - amp * (0.5 + 0.5 * math.sin(xl * freq + phase)) - amp * 0.3 * math.sin(xl * freq * 2.3 + phase * 1.7)
            if li == 0:
                yy -= amp * 0.12 * abs(math.sin(xl * 0.011 + 1.0))
            top.append(int(yy * s))
        y_start = min(top)
        for y in range(max(0, y_start), Gd):
            t = clamp((y - y_start) / float(Gd - y_start))
            c = mix(ctop, cbot, t)
            c = mix(c, sky_hor, fog * t)
            pix = bytes((int(c[0]), int(c[1]), int(c[2])))
            row = rows[y]
            x = 0
            for val, grp in groupby([tp <= y for tp in top]):
                n = len(list(grp))
                if val:
                    row[x * 3:(x + n) * 3] = pix * n
                x += n
    # трава (рваный верхний край) поверх нижней части холмов
    g_dark, g_light = th["grass"]
    gtop = []
    for x in range(Wd):
        xl = x / s
        gtop.append(Gd - s * (6 * vnoise(xl * 0.05, 0.5, 3) + 5 * hash01(int(xl), 7, 2) * (0.5 + vnoise(xl * 0.2, 1.5, 4))))
    for y in range(Gd - int(12 * s), Gd):
        row = rows[y]
        for x in range(Wd):
            if y >= gtop[x]:
                dep = clamp((y - gtop[x]) / (14.0 * s))
                c = mix(g_light, g_dark, dep)
                i = x * 3
                row[i], row[i + 1], row[i + 2] = int(c[0]), int(c[1]), int(c[2])
    # земля
    d_top, d_bot = th["dirt"]
    for y in range(Gd, Hd):
        row = bytearray(Wd * 3)
        dep = (y - Gd) / s
        yl = y / s
        for x in range(Wd):
            xl = x / s
            if dep < 20:
                c = mix(g_light, g_dark, dep / 20.0)
                n = 0.94 + 0.12 * vnoise(xl * 0.3, yl * 0.5, 6)
            else:
                t = clamp((dep - 20) / float(H - GROUND - 20))
                c = mix(d_top, d_bot, t)
                n = 0.86 + 0.26 * vnoise(xl * 0.06, yl * 0.09, 1) + 0.10 * vnoise(xl * 0.22, yl * 0.22, 2)
                q = vnoise(xl * 0.45, yl * 0.45, 9)
                if q > 0.80:
                    n *= 1.12
                elif q < 0.18:
                    n *= 0.88
            i = x * 3
            row[i] = int(clamp(c[0] * n, 0, 255))
            row[i + 1] = int(clamp(c[1] * n, 0, 255))
            row[i + 2] = int(clamp(c[2] * n, 0, 255))
        rows.append(row)
    # виньетка (через translate на уровне C)
    vig = th["vig"]
    nseg = 150
    cache = {}
    for y, row in enumerate(rows):
        dyv = abs((y - Hd / 2) / (Hd / 2))
        vy = max(0.0, dyv - 0.45) / 0.55
        fy = 1.0 - vig * 0.55 * vy * vy
        for sg in range(nseg):
            xc = abs((sg + 0.5) / nseg * 2 - 1)
            vx = max(0.0, xc - 0.45) / 0.55
            f = (1.0 - vig * 0.55 * vx * vx) * fy
            if f < 0.995:
                a, b = sg * Wd // nseg * 3, (sg + 1) * Wd // nseg * 3
                row[a:b] = row[a:b].translate(_vig_table(f, cache))
    raw = b"".join(b"\x00" + bytes(r) for r in rows)
    return png_encode(Wd, Hd, raw, 2)


# ======================================================================
#  КЭШ ГРАФИКИ (PNG на диске -> tk.PhotoImage)
# ======================================================================
class Gfx:
    def __init__(self):
        self.dir = os.path.join(tempfile.gettempdir(), "angry_pigs_gfx_" + GFX_VER)
        try:
            os.makedirs(self.dir, exist_ok=True)
        except OSError:
            self.dir = None
        self.images = {}

    def get(self, key, builder):
        img = self.images.get(key)
        if img is not None:
            return img
        path = os.path.join(self.dir, key + ".png") if self.dir else None
        data = None
        if not (path and os.path.exists(path)):
            data = builder()
            if path:
                try:
                    with open(path, "wb") as f:
                        f.write(data)
                    data = None
                except OSError:
                    path = None
        if path and data is None:
            img = tk.PhotoImage(file=path)
        else:
            img = tk.PhotoImage(data=base64.b64encode(data))
        self.images[key] = img
        return img


# ======================================================================
#  ПРОГРЕСС
# ======================================================================
SAVE_PATH = os.path.join(os.path.expanduser("~"), ".angry_pigs_py.json")
NUM_LEVELS = 20


def _read_save():
    try:
        with open(SAVE_PATH, "r", encoding="utf-8") as f:
            d = json.load(f)
            return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def _write_save(d):
    try:
        with open(SAVE_PATH, "w", encoding="utf-8") as f:
            json.dump(d, f)
    except Exception:
        pass


def load_progress():
    stars = [0] * NUM_LEVELS
    try:
        for i, s in enumerate(_read_save().get("stars", [])[:NUM_LEVELS]):
            stars[i] = int(s)
    except Exception:
        pass
    return stars


def save_progress(stars):
    d = _read_save()
    d["stars"] = stars
    _write_save(d)


def _vol(v, default):
    try:
        return max(0, min(100, int(round(float(v) / 10.0)) * 10))
    except Exception:
        return default


def load_settings():
    d = _read_save()
    return {"music": bool(d.get("music", True)), "sfx": bool(d.get("sfx", True)),
            "mvol": _vol(d.get("mvol", 70), 70), "svol": _vol(d.get("svol", 100), 100)}


def save_settings(music, sfx, mvol=70, svol=100):
    d = _read_save()
    d["music"], d["sfx"] = bool(music), bool(sfx)
    d["mvol"], d["svol"] = int(mvol), int(svol)
    _write_save(d)


# ======================================================================
#  ЗВУК: синтез эффектов и 8-bit музыки (чистый Python, без файлов-ресурсов)
# ======================================================================
RATE = 22050
MRATE = 16000
AUDIO_VER = "a3"
TAU = 2.0 * math.pi


# ---------- примитивы синтеза ----------
def _osc(kind, f0, f1, dur, vol=1.0, a=0.003, d=3.0, duty=0.5, vib=0.0, vibf=0.0, curve=1.0, rate=RATE):
    n = max(1, int(rate * dur))
    out = [0.0] * n
    ph = 0.0
    an = max(1, int(a * rate))
    for i in range(n):
        t = i / n
        f = f0 + (f1 - f0) * (t ** curve)
        if vib:
            f *= 1.0 + vib * math.sin(TAU * vibf * i / rate)
        ph += f / rate
        ph -= int(ph)
        if kind == "sine":
            s = math.sin(TAU * ph)
        elif kind == "square":
            s = 1.0 if ph < duty else -1.0
        elif kind == "saw":
            s = 2.0 * ph - 1.0
        else:
            s = 4.0 * abs(ph - 0.5) - 1.0
        e = math.exp(-d * t)
        if i < an:
            e *= i / an
        out[i] = s * e * vol
    return out


def _src(kind, fn, dur, vib=0.0, vibf=0.0, duty=0.5, rate=RATE):
    """Источник с произвольной кривой высоты fn(t) -> Гц."""
    n = max(1, int(rate * dur))
    out = [0.0] * n
    ph = 0.0
    for i in range(n):
        f = fn(i / n)
        if vib:
            f *= 1.0 + vib * math.sin(TAU * vibf * i / rate)
        ph += f / rate
        ph -= int(ph)
        if kind == "saw":
            out[i] = 2.0 * ph - 1.0
        elif kind == "square":
            out[i] = 1.0 if ph < duty else -1.0
        else:
            out[i] = math.sin(TAU * ph)
    return out


def _amp(x, fn):
    n = len(x)
    return [v * fn(i / n) for i, v in enumerate(x)]


def _noise(dur, vol=1.0, d=3.0, k=1.0, a=0.002, rate=RATE):
    n = max(1, int(rate * dur))
    out = [0.0] * n
    y = 0.0
    an = max(1, int(a * rate))
    rnd = random.random
    for i in range(n):
        x = rnd() * 2.0 - 1.0
        y += k * (x - y)
        e = math.exp(-d * i / n)
        if i < an:
            e *= i / an
        out[i] = y * e * vol
    return out


def _lp(x, k):
    y = 0.0
    out = []
    for v in x:
        y += k * (v - y)
        out.append(y)
    return out


def _hp(x, k):
    y = 0.0
    out = []
    for v in x:
        y += k * (v - y)
        out.append(v - y)
    return out


def _res(x, f, q, rate=RATE):
    w0 = TAU * f / rate
    al = math.sin(w0) / (2.0 * q)
    a0 = 1.0 + al
    b0, b2 = al / a0, -al / a0
    a1, a2 = -2.0 * math.cos(w0) / a0, (1.0 - al) / a0
    y = [0.0] * len(x)
    x1 = x2 = y1 = y2 = 0.0
    for i, xi in enumerate(x):
        yi = b0 * xi + b2 * x2 - a1 * y1 - a2 * y2
        x2, x1 = x1, xi
        y2, y1 = y1, yi
        y[i] = yi
    return y


def _forms(x, forms, rate=RATE):
    outs = [_res(x, f, q, rate) for (f, q, g) in forms]
    return [sum(o[i] * forms[j][2] for j, o in enumerate(outs)) for i in range(len(x))]


def _mix(parts):
    total = 0
    for (s, off, g) in parts:
        total = max(total, int(off * RATE) + len(s))
    out = [0.0] * total
    for (s, off, g) in parts:
        o = int(off * RATE)
        for i, v in enumerate(s):
            out[o + i] += v * g
    return out


def _seq(items, rate=RATE):
    """items: [(samples, пауза_после_сек)]"""
    out = []
    for (s, gap) in items:
        out += s
        out += [0.0] * int(gap * rate)
    return out


def _echo(x, delay, fb, rate=RATE):
    dl = int(delay * rate)
    out = list(x) + [0.0] * (dl * 4)
    for i in range(dl, len(out)):
        out[i] += out[i - dl] * fb
    return out


def _norm(x, peak=0.9, fade_ms=4.0, rate=RATE):
    if not x:
        return [0.0]
    m = max(max(x), -min(x))
    k = peak / m if m > 1e-9 else 0.0
    out = [v * k for v in x]
    fn = min(len(out), int(rate * fade_ms / 1000.0))
    for i in range(fn):
        out[len(out) - 1 - i] *= i / fn
    return out


def _pv(k, spread=0.07):
    """Вариация высоты для варианта звука k."""
    return 1.0 + spread * ((k % 3) - 1)


# ---------- голоса свиней ----------
def b_oink(k=0, dur=0.26, low=1.0):
    base = (150, 178, 128)[k % 3] * low
    x = _src("saw", lambda t: base * (0.84 + 0.5 * math.sin(math.pi * t) - 0.22 * t), dur, 0.025, 21)
    nz = _noise(dur, 0.12, 1.5)
    x = [a + b for a, b in zip(x, nz)]
    x = _forms(x, [(620, 5, 1.0), (1150, 7, 0.9), (2400, 9, 0.35)])
    return _amp(x, lambda t: min(1.0, t * 14) * (math.sin(math.pi * min(1.0, t * 0.95 + 0.02)) ** 0.5))


def b_pick(k=0):
    return b_oink(k, 0.14, 1.25)


def b_pig_hit(k=0):
    base = (190, 160, 215)[k % 3]
    x = _src("saw", lambda t: base * (1.2 - 0.5 * t), 0.14, 0.03, 30)
    x = [a + b for a, b in zip(x, _noise(0.14, 0.25, 3))]
    x = _forms(x, [(700, 5, 1.0), (1300, 7, 0.7)])
    return _amp(x, lambda t: (1 - t) ** 0.7)


def _squeal(f0, f1, dur, forms, vibd=0.035, vibf=26):
    x = _src("saw", lambda t: f0 + (f1 - f0) * (t ** 0.8), dur, vibd, vibf)
    x = [a + b for a, b in zip(x, _noise(dur, 0.08, 2))]
    x = _forms(x, forms)
    return _amp(x, lambda t: min(1.0, t * 25) * (1 - t ** 3))


def b_launch_pig(k=0):
    p = _pv(k, 0.08)
    return _squeal(620 * p, 1500 * p, 0.38, [(1000, 5, 1.0), (2800, 8, 0.5)])


def b_launch_dash(k=0):
    p = _pv(k, 0.08)
    a = _squeal(900 * p, 2300 * p, 0.26, [(1300, 5, 1.0), (3200, 8, 0.6)], 0.03, 34)
    z = _osc("saw", 400, 2600, 0.24, 0.25, d=2)
    return _mix([(a, 0, 1.0), (z, 0.02, 0.6)])


def b_launch_split(k=0):
    p = _pv(k, 0.08)
    parts = []
    for i, f in enumerate((1250, 1550, 1900)):
        s = _squeal(f * p, f * p * 1.25, 0.08, [(1700, 6, 1.0), (3400, 8, 0.5)], 0.02, 40)
        parts.append((s, i * 0.085, 1.0))
    return _mix(parts)


def b_launch_bomb(k=0):
    a = b_oink(k, 0.3, 0.62)
    t = _osc("square", 1800, 1800, 0.015, 0.4, d=6)
    return _mix([(a, 0, 1.0), (t, 0.2, 0.5), (t, 0.27, 0.5)])


def b_launch_boar(k=0):
    p = _pv(k, 0.06)
    x = _src("saw", lambda t: (112 - 40 * t) * p, 0.5, 0.05, 17)
    x = [a + b for a, b in zip(x, _noise(0.5, 0.35, 1.5))]
    x = _forms(x, [(420, 4, 1.0), (950, 6, 0.8), (1700, 8, 0.3)])
    return _amp(x, lambda t: min(1.0, t * 12) * (1 - t) ** 0.6)


# ---------- рогатка и воздух ----------
def b_twang(k=0):
    n = int(RATE * 0.55)
    dl = int(RATE / (200 + 40 * k))
    buf = [random.random() * 2 - 1 for _ in range(dl)]
    out = []
    for i in range(n):
        j = i % dl
        v = buf[j]
        buf[j] = 0.5 * (v + buf[(j + 1) % dl]) * 0.996
        out.append(v)
    thump = _osc("sine", 110, 55, 0.09, 1.0, d=8)
    return _mix([(out, 0, 0.8), (thump, 0, 0.7)])


def b_whoosh(k=0):
    n = int(RATE * 0.32)
    out = []
    y = 0.0
    for i in range(n):
        t = i / n
        kk = 0.04 + 0.5 * t
        y += kk * ((random.random() * 2 - 1) - y)
        out.append(y * math.sin(math.pi * t) ** 1.2)
    return out


def b_stretch(level):
    f = 70 + level * 28
    x = _osc("saw", f, f * 1.06, 0.09, 1.0, d=2)
    g = [1.0 if random.random() > 0.35 else 0.25 for _ in x]
    x = [v * q for v, q in zip(x, g)]
    return _forms(x, [(380 + level * 140, 4, 1.0), (900, 6, 0.5)])


# ---------- материалы ----------
def b_hit_wood(k=0):
    p = _pv(k, 0.12)
    th = _osc("sine", 210 * p, 80, 0.1, 1.0, d=7)
    ck = _res(_noise(0.04, 1.0, 20), 1800 * p, 3)
    return _mix([(th, 0, 1.0), (ck, 0, 1.4)])


def b_hit_stone(k=0):
    p = _pv(k, 0.12)
    th = _osc("sine", 700 * p, 280, 0.08, 1.0, d=9)
    ck = _res(_noise(0.04, 1.0, 22), 3000 * p, 4)
    return _mix([(th, 0, 0.8), (ck, 0, 1.5)])


def b_hit_ice(k=0):
    p = _pv(k, 0.1)
    parts = []
    for f, g in ((2400, 1.0), (3700, 0.7), (5100, 0.5)):
        parts.append((_osc("sine", f * p, f * p, 0.22, 1.0, d=12), 0, g))
    return _mix(parts)


def b_hit_metal(k=0):
    p = _pv(k, 0.05)
    parts = []
    for f, g in ((523, 1.0), (1319, 0.7), (2183, 0.55), (3217, 0.35)):
        parts.append((_osc("sine", f * p, f * p, 0.4, 1.0, d=6), 0, g))
    return _mix(parts)


def b_hit_straw(k=0):
    return _hp(_noise(0.12, 1.0, 6, 0.6), 0.25)


def _crackle(dur, n, lo, hi, d=18.0):
    parts = []
    for _ in range(n):
        t0 = random.random() * dur
        f = random.uniform(lo, hi)
        parts.append((_res(_noise(0.04, 1.0, d), f, 3), t0, random.uniform(0.5, 1.0)))
    return _mix(parts)


def b_break_wood(k=0):
    c = _crackle(0.26, 7, 700, 2600)
    th = _osc("sine", 130, 50, 0.2, 1.0, d=6)
    return _mix([(c, 0, 1.0), (th, 0.01, 0.9)])


def b_break_stone(k=0):
    rum = _lp(_noise(0.45, 1.0, 3.5, 0.5), 0.15)
    c = _crackle(0.3, 6, 1500, 4000)
    return _mix([(rum, 0, 1.2), (c, 0, 0.8)])


def b_break_ice(k=0):
    parts = []
    for _ in range(16):
        f = random.uniform(2500, 7500)
        parts.append((_osc("sine", f, f * 0.98, random.uniform(0.1, 0.25), 1.0, d=10), random.random() * 0.15,
                      random.uniform(0.3, 1.0)))
    parts.append((_hp(_noise(0.25, 1.0, 8), 0.3), 0, 0.5))
    return _mix(parts)


def b_break_metal(k=0):
    return _mix([(b_hit_metal(k), 0, 1.0), (b_break_wood(k), 0, 0.6)])


def b_break_straw(k=0):
    return _hp(_noise(0.22, 1.0, 5, 0.7), 0.2)


def b_fuse(k=0):
    x = _hp(_noise(0.5, 0.7, 1.2, 0.8, 0.05), 0.3)
    c = _crackle(0.5, 10, 3000, 6000, 40)
    return _mix([(x, 0, 1.0), (c, 0, 0.7)])


def b_boom(k=0):
    crack = _noise(0.06, 1.0, 6, 1.0)
    rum = _lp(_noise(1.0, 1.0, 3.0, 1.0), 0.06)
    sub = _osc("sine", 80 - 10 * k, 24, 1.0, 1.0, d=3.0)
    tail = _echo(_lp(_noise(0.3, 0.5, 4, 1.0), 0.05), 0.11, 0.45)
    return _mix([(crack, 0, 0.9), (rum, 0, 1.3), (sub, 0, 1.4), (tail, 0.1, 0.5)])


def b_thud(k=0):
    th = _osc("sine", 105 - 14 * k, 44, 0.14, 1.0, d=9)
    return _mix([(th, 0, 1.0), (_lp(_noise(0.08, 1.0, 10), 0.2), 0, 0.5)])


def b_puff(k=0):
    return _osc("sine", 760, 240, 0.08, 1.0, d=7)


# ---------- голоса птиц ----------
def _chirp(f0, f1, dur, fmd=0.03, fmf=30, vol=1.0):
    a = _osc("sine", f0, f1, dur, vol, d=2.5, vib=fmd, vibf=fmf)
    b = _osc("sine", f0 * 2, f1 * 2, dur, vol * 0.25, d=3, vib=fmd, vibf=fmf)
    return [x + y for x, y in zip(a, b)]


def _caw(base, dur, k):
    p = _pv(k, 0.08)
    x = _src("saw", lambda t: base * p * (1.0 - 0.35 * t), dur)
    x = [v * (0.55 + 0.45 * math.sin(TAU * 75 * i / RATE)) for i, v in enumerate(x)]
    x = [a + b for a, b in zip(x, _noise(dur, 0.2, 1))]
    x = _forms(x, [(800, 5, 1.0), (1500, 7, 0.7)])
    return _amp(x, lambda t: min(1.0, t * 30) * (1 - t) ** 0.5)


def _jay(k, dur, d=1.0):
    p = _pv(k, 0.08)
    x = _src("saw", lambda t: p * (1800 - 1100 * t), dur, 0.03, 40)
    x = [v * (0.6 + 0.4 * math.sin(TAU * 90 * i / RATE)) for i, v in enumerate(x)]
    x = [a + b for a, b in zip(x, _noise(dur, 0.15, 1))]
    x = _forms(x, [(1500, 6, 1.0), (2800, 8, 0.5)])
    return _amp(x, lambda t: min(1.0, t * 30) * (1 - t) ** d)


def _trill(f, dur, k, drop=0.35):
    p = _pv(k, 0.08)
    x = _osc("sine", f * p, f * p * (1 - drop), dur, 1.0, d=1.2, vib=0.18, vibf=26)
    return x


def _screech(dur, k, vol=1.0):
    p = _pv(k, 0.06)
    x = _src("saw", lambda t: p * (2200 - 700 * t), dur, 0.05, 40)
    x = [a + b for a, b in zip(x, _noise(dur, 0.2, 1))]
    x = _forms(x, [(2000, 6, 1.0), (3500, 8, 0.6)])
    return _amp(x, lambda t: min(1.0, t * 20) * (1 - t ** 2) * vol)


def _bird_catalog():
    cat = {}
    cat["sparrow"] = dict(
        die=lambda k: _seq([(_chirp(3600 * _pv(k), 2400, 0.09), 0.03), (_chirp(3300 * _pv(k), 2000, 0.1), 0.03),
                            (_chirp(3000 * _pv(k), 1500, 0.2), 0)]),
        hurt=lambda k: _seq([(_chirp(3400 * _pv(k), 2800, 0.07), 0.02), (_chirp(3000 * _pv(k), 2600, 0.06), 0)]),
        idle=lambda k: _seq([(_chirp(3000 * _pv(k), 3800, 0.07), 0.05), (_chirp(3200 * _pv(k), 4000, 0.07), 0)]))
    cat["jay"] = dict(
        die=lambda k: _seq([(_jay(k, 0.34), 0.04), (_jay(k + 1, 0.2), 0)]),
        hurt=lambda k: _jay(k, 0.13, 0.7),
        idle=lambda k: _jay(k, 0.16, 0.6))
    cat["canary"] = dict(
        die=lambda k: _trill(3400, 0.42, k),
        hurt=lambda k: _trill(3600, 0.16, k, 0.15),
        idle=lambda k: _seq([(_trill(3200, 0.22, k, -0.1), 0.05), (_trill(3500, 0.18, k, -0.1), 0)]))
    cat["crow"] = dict(
        die=lambda k: _seq([(_caw(330, 0.28, k), 0.08), (_caw(270, 0.32, k + 1), 0)]),
        hurt=lambda k: _caw(310, 0.15, k),
        idle=lambda k: _caw(300, 0.22, k))
    cat["eagle"] = dict(
        die=lambda k: _screech(0.75, k),
        hurt=lambda k: _screech(0.3, k),
        idle=lambda k: _screech(0.5, k))
    return cat


# ---------- способности, интерфейс ----------
def b_ab_dash(k=0):
    return _mix([(_osc("saw", 500, 2400, 0.22, 0.6, d=2), 0, 1.0), (_hp(_noise(0.2, 0.6, 3), 0.3), 0, 0.5)])


def b_ab_split(k=0):
    parts = []
    for i, f in enumerate((400, 520, 640)):
        parts.append((_osc("sine", f, f * 2.2, 0.08, 1.0, d=5), i * 0.055, 1.0))
    return _mix(parts)


def b_ab_bomb(k=0):
    c = _osc("square", 1600, 1600, 0.02, 0.6, d=5)
    return _mix([(c, 0, 1), (c, 0.07, 1), (c, 0.14, 1), (_osc("sine", 200, 90, 0.2, 0.7, d=5), 0.15, 0.8)])


def b_ab_slam(k=0):
    return _mix([(_osc("saw", 600, 70, 0.28, 0.5, d=2.5), 0, 0.7), (_osc("sine", 100, 38, 0.3, 1.0, d=5), 0.18, 1.2),
                 (_lp(_noise(0.16, 1.0, 6), 0.2), 0.18, 0.6)])


def b_click(k=0):
    return _osc("square", 900, 1250, 0.045, 0.5, d=4)


def b_pause(k=0):
    return _seq([(_osc("square", 700, 700, 0.06, 0.4, d=2), 0.01), (_osc("square", 520, 520, 0.08, 0.4, d=3), 0)])


def _bell(f, dur=0.5):
    a = _osc("sine", f, f, dur, 1.0, d=4)
    b = _osc("sine", f * 2.76, f * 2.76, dur * 0.6, 0.35, d=6)
    c = _osc("square", f, f, dur * 0.3, 0.12, d=6)
    return _mix([(a, 0, 1.0), (b, 0, 1.0), (c, 0, 1.0)])


def b_star1(k=0):
    return _bell(880)


def b_star2(k=0):
    return _bell(1109)


def b_star3(k=0):
    return _bell(1319, 0.7)


def _chip(notes, kind="square", duty=0.5, vol=0.5, bass=True):
    out = []
    t = 0.0
    parts = []
    for (midi, dur) in notes:
        if midi:
            f = 440.0 * 2 ** ((midi - 69) / 12.0)
            parts.append((_osc(kind, f, f, dur * 0.95, vol, 0.004, 1.5, duty), t, 1.0))
            if bass:
                fb = f / 2
                parts.append((_osc("tri", fb, fb, dur * 0.9, vol * 0.7, 0.004, 1.0), t, 1.0))
        t += dur
    return _mix(parts)


def b_win(k=0):
    n = [(72, .11), (76, .11), (79, .11), (84, .3), (79, .11), (84, .11), (88, .5), (0, .05),
         (84, .12), (88, .12), (91, .12), (96, .7)]
    return _chip(n, "square", 0.25, 0.5)


def b_lose(k=0):
    n = [(67, .22), (66, .22), (65, .22), (64, .6), (0, .1), (60, .25), (59, .8)]
    return _chip(n, "square", 0.5, 0.4, False)


def b_start(k=0):
    n = [(67, .09), (72, .09), (76, .18)]
    return _chip(n, "square", 0.25, 0.4, False)


# ---------- каталог звуков: (имя, вариантов, громкость, функция) ----------
def sfx_catalog():
    cat = [
        ("pick", 2, 0.55, b_pick), ("pig_hit", 3, 0.6, b_pig_hit),
        ("launch_pig", 3, 0.85, b_launch_pig), ("launch_dash", 2, 0.85, b_launch_dash),
        ("launch_split", 2, 0.8, b_launch_split), ("launch_bomb", 2, 0.9, b_launch_bomb),
        ("launch_boar", 2, 0.95, b_launch_boar),
        ("twang", 2, 0.75, b_twang), ("whoosh", 2, 0.45, b_whoosh),
        ("hit_wood", 3, 0.8, b_hit_wood), ("hit_stone", 3, 0.8, b_hit_stone), ("hit_ice", 3, 0.6, b_hit_ice),
        ("hit_metal", 3, 0.7, b_hit_metal), ("hit_straw", 2, 0.5, b_hit_straw),
        ("break_wood", 3, 0.9, b_break_wood), ("break_stone", 2, 0.9, b_break_stone),
        ("break_ice", 3, 0.75, b_break_ice), ("break_metal", 2, 0.85, b_break_metal),
        ("break_straw", 2, 0.55, b_break_straw),
        ("fuse", 1, 0.5, b_fuse), ("boom", 2, 1.0, b_boom), ("thud", 3, 0.7, b_thud), ("puff", 1, 0.5, b_puff),
        ("ability_dash", 1, 0.8, b_ab_dash), ("ability_split", 1, 0.8, b_ab_split),
        ("ability_bomb", 1, 0.8, b_ab_bomb), ("ability_slam", 1, 0.9, b_ab_slam),
        ("click", 1, 0.5, b_click), ("pause", 1, 0.5, b_pause),
        ("star1", 1, 0.7, b_star1), ("star2", 1, 0.7, b_star2), ("star3", 1, 0.8, b_star3),
        ("win", 1, 0.8, b_win), ("lose", 1, 0.8, b_lose), ("start", 1, 0.6, b_start),
    ]
    for lv in range(4):
        cat.append(("stretch%d" % lv, 1, 0.35, (lambda k, lv=lv: b_stretch(lv))))
    bc = _bird_catalog()
    for kind, d in bc.items():
        cat.append(("die_" + kind, 2, 0.9, d["die"]))
        cat.append(("hurt_" + kind, 2, 0.65, d["hurt"]))
        cat.append(("idle_" + kind, 2, 0.32, d["idle"]))
    return cat


# ======================================================================
#  8-BIT МУЗЫКА (5 треков: 4 мира + меню)
# ======================================================================
SCALES = {"major": [0, 2, 4, 5, 7, 9, 11], "minor": [0, 2, 3, 5, 7, 8, 10], "dorian": [0, 2, 3, 5, 7, 9, 10]}
TRACKS = [
    dict(name="Ферма", seed=11, bpm=136, root=60, scale="major", duty=0.5, drums=1,
         prog=[0, 4, 5, 3, 0, 4, 3, 4, 5, 3, 0, 4, 5, 3, 4, 0]),
    dict(name="Закат", seed=23, bpm=108, root=57, scale="minor", duty=0.25, drums=1,
         prog=[0, 5, 2, 6, 0, 5, 6, 4, 3, 5, 2, 6, 3, 6, 4, 0]),
    dict(name="Зима", seed=37, bpm=120, root=67, scale="major", duty=0.125, drums=1,
         prog=[0, 5, 3, 4, 0, 5, 3, 4, 1, 4, 0, 5, 3, 4, 4, 0]),
    dict(name="Ночь", seed=41, bpm=124, root=52, scale="dorian", duty=0.5, drums=2,
         prog=[0, 0, 6, 6, 5, 5, 6, 4, 0, 0, 3, 3, 5, 6, 4, 0]),
    dict(name="Меню", seed=53, bpm=144, root=65, scale="major", duty=0.5, drums=1,
         prog=[0, 3, 4, 0, 0, 3, 4, 4, 5, 3, 4, 0, 5, 3, 4, 0]),
]
_RHY = [
    [(0, 2), (2, 1), (3, 1), (4, 2), (6, 2)],
    [(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (6, 1), (7, 1)],
    [(0, 3), (3, 1), (4, 1), (5, 1), (6, 2)],
    [(0, 2), (2, 2), (4, 1), (5, 1), (6, 2)],
    [(0, 1), (1, 2), (3, 1), (4, 2), (6, 1), (7, 1)],
]


def _voice(kind, midi, dur, vol, duty=0.5, decay=0.5):
    f = 440.0 * 2 ** ((midi - 69) / 12.0)
    n = max(2, int(dur * MRATE))
    inc = f / MRATE
    ia = 1.0 / max(1, int(0.004 * MRATE))
    ir = 1.0 / max(1, int(0.015 * MRATE))
    if kind == "square":
        return [(1.0 if (i * inc) % 1.0 < duty else -1.0) * vol * min(1.0, i * ia, (n - i) * ir) * (1.0 - decay * i / n)
                for i in range(n)]
    return [(4.0 * abs((i * inc) % 1.0 - 0.5) - 1.0) * vol * min(1.0, i * ia, (n - i) * ir) * (1.0 - decay * i / n)
            for i in range(n)]


def _drum_kick():
    n = int(0.13 * MRATE)
    out = []
    ph = 0.0
    for i in range(n):
        t = i / n
        ph += (170 - 125 * t) / MRATE
        out.append(math.sin(TAU * ph) * math.exp(-5 * t))
    return out


def _drum_snare():
    n = int(0.12 * MRATE)
    return [(random.random() * 2 - 1) * math.exp(-6 * i / n) * 0.8 + math.sin(TAU * 190 * i / MRATE) * math.exp(-9 * i / n) * 0.4
            for i in range(n)]


def _drum_hat():
    n = int(0.04 * MRATE)
    return [(random.random() * 2 - 1) * math.exp(-5 * i / n) for i in range(n)]


def render_music(idx):
    sp = TRACKS[idx]
    rng = random.Random(sp["seed"])
    random.seed(sp["seed"] + 1)
    sc = SCALES[sp["scale"]]
    root = sp["root"]
    prog = sp["prog"]
    bars = len(prog)
    spb = 60.0 / sp["bpm"]
    eighth, sixt = spb / 2, spb / 4
    total = int(bars * 4 * spb * MRATE)
    buf = [0.0] * total

    def dm(d):
        o, i = divmod(d, 7)
        return root + 12 * o + sc[i]

    def put(samples, t0):
        s0 = int(t0 * MRATE)
        if s0 >= total:
            return
        n = min(len(samples), total - s0)
        buf[s0:s0 + n] = [a + b for a, b in zip(buf[s0:s0 + n], samples[:n])]

    def chord_tones(c):
        return [d for d in range(5, 16) if (d - c) % 7 in (0, 2, 4)]

    phrases = {}

    def make_phrase(key, bar0):
        r = random.Random(sp["seed"] * 100 + key)
        tpl = [r.choice(_RHY), r.choice(_RHY)]
        deg = r.choice(chord_tones(prog[bar0]))
        notes = []
        for b in range(2):
            c = prog[bar0 + b]
            for (slot, ln) in tpl[b]:
                if slot in (0, 4):
                    deg = min(chord_tones(c), key=lambda d: abs(d - deg) + r.random() * 0.8)
                else:
                    deg += r.choice([-2, -1, -1, 1, 1, 2])
                    deg = max(6, min(14, deg))
                notes.append((b, slot, ln, deg))
        return notes

    for bar in range(bars):
        t_bar = bar * 4 * spb
        c = prog[bar]
        # мелодия: фразы по 2 такта, повторяются (A A' B A'')
        sec = bar // 8
        ph = (bar % 8) // 2
        key = {0: 0, 1: 1, 2: 2, 3: 1}[ph] + sec * 10
        if key not in phrases:
            phrases[key] = make_phrase(key, bar - (bar % 2))
        for (b, slot, ln, deg) in phrases[key]:
            if b != bar % 2:
                continue
            d = deg
            if slot in (0, 4):
                d = min(chord_tones(c), key=lambda x: abs(x - deg))
            if bar % 4 == 3 and slot == max(s for (bb, s, l, dg) in phrases[key] if bb == 1) and bar % 2 == 1:
                d = 7 if bar % 8 == 7 else d
            put(_voice("square", dm(d), ln * eighth * 0.92, 0.22, sp["duty"], 0.35), t_bar + slot * eighth)
        # бас
        pat = [0, 0, 0, 4] if bar % 2 == 0 else [0, 4, 0, 4]
        for i, off in enumerate(pat):
            put(_voice("tri", dm(c + off - 7), eighth * 1.8, 0.30, 0.5, 0.5), t_bar + i * 2 * eighth)
        # арпеджио
        for i in range(16):
            dd = c + (0, 2, 4, 2)[i % 4] + 7
            put(_voice("square", dm(dd), sixt * 0.8, 0.055, 0.125, 0.7), t_bar + i * sixt)
        # ударные
        kick, snare, hat = _KICK, _SNARE, _HAT
        for st in (0, 8) + ((10,) if sp["drums"] == 2 else ()):
            put([v * 0.55 for v in kick], t_bar + st * sixt)
        for st in (4, 12):
            put([v * 0.30 for v in snare], t_bar + st * sixt)
        if bar % 4 == 3:
            for st in (13, 14, 15):
                put([v * 0.22 for v in snare], t_bar + st * sixt)
        for st in ((2, 6, 10, 14) if sp["drums"] == 1 else (0, 2, 4, 6, 8, 10, 12, 14)):
            put([v * 0.10 for v in hat], t_bar + st * sixt)
    return _norm(buf, 0.60, 8, MRATE)


_KICK = _SNARE = _HAT = None


def _init_drums():
    global _KICK, _SNARE, _HAT
    random.seed(5)
    _KICK, _SNARE, _HAT = _drum_kick(), _drum_snare(), _drum_hat()


def write_wav(path, samples, rate):
    a = array.array("h", [int(max(-1.0, min(1.0, v)) * 32000) for v in samples])
    if sys.byteorder == "big":
        a.byteswap()
    tmp = path + ".tmp"
    with wave.open(tmp, "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(rate)
        w.writeframes(a.tobytes())
    os.replace(tmp, path)


# приоритеты для отбора звуков внутри одного кадра
def sfx_priority(name):
    for pre, pr in (("boom", 9), ("win", 9), ("lose", 9), ("die_", 8), ("launch_", 7), ("ability_", 7),
                    ("break_", 6), ("star", 6), ("twang", 5), ("hurt_", 4), ("pig_hit", 4), ("hit_", 3)):
        if name.startswith(pre):
            return pr
    return 1


MIN_GAP = {"stretch0": 0.12, "stretch1": 0.12, "stretch2": 0.12, "stretch3": 0.12, "hit_wood": 0.07,
           "hit_stone": 0.07, "hit_ice": 0.05, "hit_metal": 0.07, "hit_straw": 0.07, "thud": 0.1, "pig_hit": 0.25,
           "hurt_sparrow": 0.15, "hurt_jay": 0.15, "hurt_canary": 0.15, "hurt_crow": 0.15, "hurt_eagle": 0.15,
           "break_wood": 0.06, "break_stone": 0.06, "break_ice": 0.05, "boom": 0.15}


# ======================================================================
#  ДВИЖОК ВОСПРОИЗВЕДЕНИЯ
# ======================================================================
class WinMCI:
    """Тонкая обёртка над winmm.mciSendStringW (Windows)."""

    def __init__(self):
        import ctypes
        self.fn = ctypes.windll.winmm.mciSendStringW
        self.buf = ctypes.create_unicode_buffer(256)

    def cmd(self, s, want=False):
        err = self.fn(s, self.buf if want else None, 256 if want else 0, 0)
        return err, (self.buf.value if want else "")


def vol_amp(v):
    """Ползунок 0..100 -> множитель амплитуды (громкость на слух растёт плавно)."""
    return (max(0, min(100, v)) / 100.0) ** 1.6


def _lvl(v):
    return max(0, min(10, int(round(v / 10.0))))


class Sound:
    """Музыка и эффекты с раздельной громкостью. Через MCI можно играть несколько
    звуков одновременно: музыка идёт отдельным каналом, а эффекты не прерывают друг друга.
    Громкость делается масштабированием самих wav-файлов (работает везде одинаково)."""
    POOL = 2
    MAX_DEV = 90

    def __init__(self, mci=None, sound_dir=None):
        st = load_settings()
        self.music_on = st["music"]
        self.sfx_on = st["sfx"]
        self.music_vol = st["mvol"]
        self.sfx_vol = st["svol"]
        self.dir = sound_dir or os.path.join(tempfile.gettempdir(), "angry_pigs_audio_" + AUDIO_VER)
        self.sets = {}
        self.last = {}
        self.lastvar = {}
        self.backend = None
        self.mci = mci
        self.pool = {}
        self.lru = []
        self.ndev = 0
        self.alias_n = 1000
        self.want = 0
        self.cur = None
        self.cur_lvl = None
        self.music_t0 = 0.0
        self.frame = 0
        self.music_files = {}
        self.music_len = {}
        self.scaled = set()

    @property
    def ok(self):
        return self.backend is not None

    def _save(self):
        save_settings(self.music_on, self.sfx_on, self.music_vol, self.sfx_vol)

    # ---------- подготовка ----------
    def prepare(self, progress=None):
        try:
            os.makedirs(self.dir, exist_ok=True)
        except OSError:
            return
        cat = sfx_catalog()
        total = len(cat) + len(TRACKS)
        done = 0
        for (name, nvar, gain, fn) in cat:
            files = []
            for k in range(nvar):
                fname = "%s_%d" % (name, k)
                path = os.path.join(self.dir, fname + ".wav")
                if not os.path.exists(path):
                    random.seed(hash(fname) & 0xFFFF)
                    write_wav(path, [v * gain for v in _norm(fn(k), 1.0)], RATE)
                files.append(fname)
            self.sets[name] = files
            done += 1
            if progress and done % 4 == 0:
                progress("Создаю звуки...", done / float(total))
        _init_drums()
        for i in range(len(TRACKS)):
            path = os.path.join(self.dir, "music_%d.wav" % i)
            if not os.path.exists(path):
                if progress:
                    progress("Сочиняю музыку: %s..." % TRACKS[i]["name"], (len(cat) + i) / float(total))
                write_wav(path, render_music(i), MRATE)
            self.music_files[i] = path
            try:
                with wave.open(path) as w:
                    self.music_len[i] = w.getnframes() / float(w.getframerate())
            except Exception:
                self.music_len[i] = 0.0
        random.seed()      # после синтеза возвращаем обычную случайность для игры
        self._init_backend()

    def _init_backend(self):
        if self.mci is None and sys.platform == "win32":
            try:
                self.mci = WinMCI()
            except Exception:
                self.mci = None
        if self.mci is not None:
            self.backend = "mci"
        elif winsound is not None:
            self.backend = "winsound"

    # ---------- масштабированные копии wav (громкость) ----------
    def _scaled_path(self, base, lvl):
        """base - имя файла без .wav. Возвращает путь к копии с громкостью lvl/10."""
        name = "%s_v%d" % (base, lvl)
        path = os.path.join(self.dir, name + ".wav")
        if name not in self.scaled:
            if not os.path.exists(path):
                with wave.open(os.path.join(self.dir, base + ".wav")) as w:
                    rate = w.getframerate()
                    a = array.array("h")
                    a.frombytes(w.readframes(w.getnframes()))
                if sys.byteorder == "big":
                    a.byteswap()
                k = vol_amp(lvl * 10)
                out = array.array("h", [int(v * k) for v in a])
                if sys.byteorder == "big":
                    out.byteswap()
                tmp = path + ".tmp"
                with wave.open(tmp, "wb") as w:
                    w.setnchannels(1)
                    w.setsampwidth(2)
                    w.setframerate(rate)
                    w.writeframes(out.tobytes())
                os.replace(tmp, path)
            self.scaled.add(name)
        return name, path

    # ---------- эффекты ----------
    def play(self, name):
        if not (self.backend and self.sfx_on) or self.sfx_vol <= 0:
            return
        files = self.sets.get(name)
        if not files:
            return
        now = time.time()
        if now - self.last.get(name, 0.0) < MIN_GAP.get(name, 0.04):
            return
        self.last[name] = now
        k = random.randrange(len(files))
        if len(files) > 1 and k == self.lastvar.get(name):
            k = (k + 1) % len(files)
        self.lastvar[name] = k
        f = files[k]
        try:
            lv = _lvl(self.sfx_vol)
            if lv < 10:
                f, path = self._scaled_path(f, lv)
            else:
                path = os.path.join(self.dir, f + ".wav")
            if self.backend == "mci":
                self._mci_play(f, path)
            else:
                winsound.PlaySound(path, winsound.SND_FILENAME | winsound.SND_ASYNC)
        except Exception:
            pass

    def preview(self):
        """Короткий звук для проверки громкости при движении ползунка."""
        self.last.pop("pig_hit", None)
        self.play("pig_hit")

    def _mci_play(self, f, path):
        pl = self.pool.get(f)
        if pl is None:
            if self.ndev >= self.MAX_DEV and self.lru:
                old = self.lru.pop(0)
                for al in self.pool.pop(old)["al"]:
                    self.mci.cmd("close %s" % al)
                    self.ndev -= 1
            al = []
            for _ in range(self.POOL):
                alias = "ap%d" % self.alias_n
                self.alias_n += 1
                err, _m = self.mci.cmd('open "%s" type waveaudio alias %s' % (path, alias))
                if err:
                    if not al:
                        self.backend = "winsound" if winsound is not None else None
                        return
                    break
                al.append(alias)
                self.ndev += 1
            pl = {"al": al, "i": 0}
            self.pool[f] = pl
        if f in self.lru:
            self.lru.remove(f)
        self.lru.append(f)
        alias = pl["al"][pl["i"] % len(pl["al"])]
        pl["i"] += 1
        self.mci.cmd("play %s from 0" % alias)

    # ---------- музыка ----------
    def _music_pos(self):
        L = self.music_len.get(self.cur, 0.0)
        return ((time.time() - self.music_t0) % L) if L > 0 else 0.0

    def _music_start(self, idx, pos=0.0):
        self._music_stop()
        lv = _lvl(self.music_vol)
        base = os.path.splitext(os.path.basename(self.music_files[idx]))[0]
        path = self.music_files[idx]
        if lv < 10:
            _n, path = self._scaled_path(base, lv)
        err, _m = self.mci.cmd('open "%s" type waveaudio alias bgm' % path)
        if err:
            return
        self.mci.cmd("play bgm from %d" % int(max(0.0, pos) * 1000))
        self.cur, self.cur_lvl = idx, lv
        self.music_t0 = time.time() - pos

    def music(self, idx):
        self.want = idx
        if not self.music_on or self.music_vol <= 0 or self.backend != "mci":
            if self.cur is not None:
                self._music_stop()
            return
        if idx not in self.music_files:
            return
        if self.cur == idx and self.cur_lvl == _lvl(self.music_vol):
            return
        pos = self._music_pos() if self.cur == idx else 0.0
        try:
            self._music_start(idx, pos)
        except Exception:
            self.cur = None

    def _music_stop(self):
        if self.cur is not None or self.backend == "mci":
            try:
                self.mci.cmd("stop bgm")
                self.mci.cmd("close bgm")
            except Exception:
                pass
        self.cur = None
        self.cur_lvl = None

    def tick(self):
        """Каждый кадр: зацикливание музыки (по таймеру и по статусу) и смена треков."""
        self.frame += 1
        if self.backend != "mci":
            return
        if not (self.music_on and self.music_vol > 0):
            if self.cur is not None:
                self._music_stop()
            return
        if self.cur != self.want or self.cur_lvl != _lvl(self.music_vol):
            self.music(self.want)
            return
        try:
            now = time.time()
            L = self.music_len.get(self.cur, 0.0)
            if L > 0 and now - self.music_t0 >= L - 0.02:
                self.mci.cmd("play bgm from 0")
                self.music_t0 = now
            elif self.frame % 30 == 0:
                err, mode = self.mci.cmd("status bgm mode", True)
                if err == 0 and mode.strip().lower() == "stopped":
                    self.mci.cmd("play bgm from 0")
                    self.music_t0 = now
        except Exception:
            pass

    # ---------- переключатели и громкость ----------
    def set_music(self, on):
        self.music_on = on
        self.music(self.want)
        self._save()

    def set_sfx(self, on):
        self.sfx_on = on
        self._save()

    def set_music_volume(self, v):
        self.music_vol = _lvl(v) * 10
        self.music(self.want)
        self._save()

    def set_sfx_volume(self, v):
        self.sfx_vol = _lvl(v) * 10
        self._save()

    def shutdown(self):
        self._music_stop()


# ======================================================================
#  УРОВНИ: (название, свинки, подсказка, мир)
# ======================================================================
WORLDS = ["Ферма", "Закат", "Зима", "Ночь"]
LEVELS = [
    # --- мир 1: Ферма ---
    ("Первая хрюшка",      ["pig", "pig", "pig"], "Оттяните свинку и отпустите. Чем сильнее натяжение, тем дальше полёт.", 0),
    ("Соломенный домик",   ["pig", "pig", "pig", "pig"], "Солома рассыпается от любого удара.", 0),
    ("Два амбара",         ["pig", "dash", "pig", "pig"], "Ускоритель: клик или ПРОБЕЛ в полёте даёт рывок.", 0),
    ("Курятник",           ["pig", "dash", "pig", "pig", "pig"], "Валите башни: падающие блоки тоже наносят урон.", 0),
    ("Вожак стаи",         ["pig", "dash", "split", "pig", "pig"], "Тройняшка делится на трёх по клику. Ворон прочнее воробьёв.", 0),
    # --- мир 2: Закат ---
    ("Каменный забор",     ["pig", "split", "pig", "dash", "pig", "pig"], "Камень крепкий. Бейте по опорам, чтобы всё рухнуло.", 1),
    ("Тяжёлая артиллерия", ["boar", "pig", "pig", "dash", "pig"], "Кабан весит как танк. Клик в полёте - удар сверху.", 1),
    ("Бомбардир",          ["bomb", "pig", "dash", "pig", "pig"], "Бомбардир взрывается по клику или через секунду после удара.", 1),
    ("Мост",               ["pig", "boar", "dash", "bomb", "pig"], "Сломайте мост, и всё упадёт на тех, кто под ним.", 1),
    ("Крепость вожака",    ["pig", "dash", "split", "boar", "bomb", "pig"], "Два ворона. Цельтесь в основания башен.", 1),
    # --- мир 3: Зима ---
    ("Ледяной дворец",     ["split", "pig", "split", "dash", "pig"], "Лёд хрупкий, а тройняшки бьют его вдвое сильнее.", 2),
    ("Динамит!",           ["pig", "dash", "bomb", "pig", "split"], "Красные ящики - динамит. Подорвите их рядом с птицами.", 2),
    ("Снежная крепость",   ["boar", "pig", "split", "bomb", "dash", "pig"], "Динамит под вороном - лучший друг свинки.", 2),
    ("Ледник",             ["pig", "dash", "bomb", "pig", "split", "pig"], "Цепная реакция: один взрыв может сделать почти всё.", 2),
    ("Ледяной вожак",      ["pig", "dash", "split", "boar", "bomb", "pig"], "Не тратьте бомбы зря: берегите их для ворона.", 2),
    # --- мир 4: Ночь ---
    ("Стальные балки",     ["pig", "dash", "boar", "bomb", "pig"], "Металл почти не бьётся. Бейте то, что под ним.", 3),
    ("Ночная смена",       ["pig", "split", "dash", "bomb", "boar", "pig"], "Взрывайте динамит у основания башен.", 3),
    ("Цитадель",           ["pig", "dash", "split", "boar", "bomb", "boar", "pig", "pig"], "Много птиц. Ищите самое слабое место.", 3),
    ("Гнездо",             ["pig", "dash", "split", "bomb", "boar", "pig", "pig"], "Две башни и динамит между ними.", 3),
    ("Король-орёл",        ["pig", "dash", "split", "boar", "bomb", "boar", "pig", "bomb"], "Финал! Орёл прячется за металлической стеной.", 3),
]


# ======================================================================
#  ОБЪЕКТЫ ИГРЫ
# ======================================================================
_rng = random.Random(2024)


class Body:
    """Блок, динамит или птица-враг (физически - прямоугольник)."""

    def __init__(self, kind, x, y, w, h):
        self.kind = kind
        self.foe = kind in FOES
        if self.foe:
            self.max_hp = FOES[kind]["hp"]
            dens = FOES[kind]["mass"]
        else:
            self.max_hp = MAT[kind]["hp"]
            dens = MAT[kind]["dens"]
        self.x, self.y, self.w, self.h = x, y, w, h
        self.vx = self.vy = 0.0
        self.hp = self.max_hp
        self.mass = max(0.6, w * h / 1000.0 * dens)
        self.dead = False
        self.flash = 0
        self.variant = 0 if _rng.random() < 0.5 else 1
        self.phase = _rng.random() * 6.28

    @property
    def cx(self):
        return self.x + self.w / 2

    @property
    def cy(self):
        return self.y + self.h / 2


class Flyer:
    """Запущенная свинка."""

    def __init__(self, kind, x, y, vx, vy):
        self.kind = kind
        self.r = PIGS[kind]["r"]
        self.x, self.y, self.vx, self.vy = x, y, vx, vy
        self.frames = 0
        self.rest = 0
        self.used = False
        self.done = False
        self.fade = 0
        self.fuse = None
        self.trail = []
        self.ang = 0.0
        self.spin = 0.16
        self.sup = False       # опирается на блок/птицу (не только на землю)
        self.slow = 0          # сколько кадров подряд почти не двигается


class Particle:
    __slots__ = ("x", "y", "vx", "vy", "life", "max", "color", "size", "kind", "grav")

    def __init__(self, x, y, vx, vy, life, color, size, kind, grav=0.25):
        self.x, self.y, self.vx, self.vy = x, y, vx, vy
        self.life = self.max = life
        self.color, self.size, self.kind, self.grav = color, size, kind, grav


# ======================================================================
#  ИГРОВАЯ ЛОГИКА (без рисования)
# ======================================================================
class GameLogic:
    def __init__(self):
        self.progress = load_progress()
        self.state = "menu"          # menu / play / pause / win / lose
        self.level = 0
        self.score = 0
        self.t = 0
        self.state_t = 0
        self.bodies, self.flyers = [], []
        self.particles, self.popups, self.explosions, self.sfx = [], [], [], []
        self.queue, self.ready_kind = [], None
        self.bx, self.by = SLING_X, SLING_Y
        self.dragging = False
        self.snap = None
        self.shake = 0.0
        self.wait_timer = 0
        self.win_timer = 0
        self.lose_wait = 0
        self.stars = 0
        self.bonus = 0
        self.total_pigs = 0
        self._stretch = -1

    # ---------- построение уровней ----------
    def add(self, kind, x, y, w=None, h=None):
        if kind in FOES:
            w = h = FOES[kind]["size"]
        b = Body(kind, x, y, w, h)
        self.bodies.append(b)
        return b

    def foe(self, kind, x, yb):
        return self.add(kind, x, yb - FOES[kind]["size"])

    def on_top(self, kind, cx, ytop):
        s = FOES[kind]["size"]
        return self.add(kind, cx - s / 2, ytop - s)

    def crate(self, kind, x, yb, s=40):
        return self.add(kind, x, yb - s, s, s)

    def tnt(self, x, yb):
        return self.add("tnt", x, yb - 36, 36, 36)

    def house(self, x, yb, width, height, pk, bk, foe=None):
        """Два столба + перекрытие. Возвращает y верхней грани перекрытия."""
        self.add(pk, x, yb - height, 20, height)
        self.add(pk, x + width - 20, yb - height, 20, height)
        top = yb - height - 20
        self.add(bk, x - 10, top, width + 20, 20)
        if foe:
            s = FOES[foe]["size"]
            self.foe(foe, x + width / 2 - s / 2, yb)
        return top

    def tower(self, x, yb, width, floors, fh, pk, bk, foes=()):
        for i in range(floors):
            f = foes[i] if i < len(foes) else None
            yb = self.house(x + 10 * i, yb, width - 20 * i, fh, pk, bk, f)
        return yb

    def build_level(self, i):
        G = GROUND
        getattr(self, "_lv%d" % (i + 1))(G)

    def _lv1(self, G):
        top = self.house(850, G, 100, 80, "wood", "wood", "sparrow")
        self.on_top("sparrow", 900, top)

    def _lv2(self, G):
        self.tower(800, G, 100, 2, 70, "straw", "straw", ["sparrow", "sparrow"])
        self.crate("straw", 950, G)
        self.crate("straw", 950, G - 40)
        self.crate("wood", 1000, G)

    def _lv3(self, G):
        self.house(760, G, 100, 90, "wood", "wood", "sparrow")
        top = self.house(960, G, 100, 80, "straw", "wood", "jay")
        self.on_top("canary", 1010, top)

    def _lv4(self, G):
        self.tower(720, G, 100, 2, 70, "wood", "wood", ["sparrow", "canary"])
        t = self.tower(900, G, 120, 2, 80, "straw", "wood", ["jay", "sparrow"])
        self.on_top("jay", 960, t)

    def _lv5(self, G):
        t = self.tower(740, G, 120, 2, 70, "wood", "wood", ["sparrow", "jay"])
        self.on_top("crow", 800, t)
        self.house(980, G, 100, 80, "wood", "straw", "canary")

    def _lv6(self, G):
        self.house(720, G, 100, 80, "stone", "wood", "sparrow")
        self.house(880, G, 100, 80, "stone", "stone", "jay")
        self.house(1040, G, 100, 80, "wood", "wood", "canary")

    def _lv7(self, G):
        t = self.tower(780, G, 110, 2, 80, "stone", "stone", ["sparrow", "jay"])
        self.on_top("crow", 835, t)
        self.house(980, G, 100, 80, "wood", "stone", "canary")

    def _lv8(self, G):
        self.house(700, G, 120, 90, "stone", "stone", "crow")
        self.crate("stone", 880, G)
        self.crate("stone", 880, G - 40)
        self.on_top("sparrow", 900, G - 80)
        self.tower(980, G, 100, 2, 70, "wood", "wood", ["jay", "sparrow"])

    def _lv9(self, G):
        self.add("stone", 720, G - 120, 20, 120)
        self.add("stone", 1040, G - 120, 20, 120)
        self.add("wood", 700, G - 140, 380, 20)
        self.on_top("sparrow", 800, G - 140)
        self.on_top("canary", 960, G - 140)
        self.foe("jay", 880, G)

    def _lv10(self, G):
        t = self.tower(760, G, 140, 3, 70, "stone", "wood", ["sparrow", "jay", "sparrow"])
        self.on_top("crow", 830, t)
        self.house(1010, G, 110, 90, "stone", "stone", "crow")

    def _lv11(self, G):
        self.tower(720, G, 120, 3, 70, "ice", "ice", ["sparrow", "jay", "canary"])
        self.house(950, G, 100, 70, "ice", "wood", "sparrow")
        self.crate("ice", 1090, G)

    def _lv12(self, G):
        top = self.house(740, G, 140, 80, "wood", "wood")
        self.foe("sparrow", 766, G)
        self.tnt(812, G)
        self.tnt(792, top)
        top2 = self.house(960, G, 120, 90, "ice", "wood")
        self.foe("jay", 984, G)
        self.tnt(1022, G)
        self.on_top("canary", 1020, top2)

    def _lv13(self, G):
        self.tower(700, G, 120, 2, 80, "stone", "ice", ["jay", "sparrow"])
        self.crate("stone", 880, G)
        self.tnt(882, G - 40)
        self.on_top("crow", 900, G - 76)
        top = self.house(980, G, 110, 90, "ice", "stone", "canary")
        self.on_top("sparrow", 1035, top)

    def _lv14(self, G):
        self.house(700, G, 100, 80, "ice", "ice", "sparrow")
        self.tnt(836, G)
        self.house(880, G, 100, 80, "wood", "wood", "jay")
        self.tnt(1000, G)
        self.house(1050, G, 100, 80, "ice", "wood", "canary")

    def _lv15(self, G):
        t = self.tower(720, G, 140, 3, 70, "ice", "stone", ["sparrow", "jay", "sparrow"])
        self.on_top("crow", 790, t)
        self.tnt(890, G)
        top = self.house(1000, G, 110, 90, "stone", "ice", "crow")
        self.on_top("canary", 1055, top)

    def _lv16(self, G):
        top = self.house(730, G, 100, 80, "stone", "metal", "sparrow")
        self.on_top("jay", 780, top)
        top2 = self.house(930, G, 100, 80, "wood", "metal", "crow")
        self.on_top("canary", 980, top2)

    def _lv17(self, G):
        t = self.tower(700, G, 120, 3, 70, "stone", "wood", ["jay", "sparrow", "canary"])
        self.on_top("sparrow", 770, t)
        self.tnt(870, G)
        self.tnt(870, G - 36)
        self.house(940, G, 110, 90, "metal", "stone", "crow")

    def _lv18(self, G):
        t = self.tower(720, G, 140, 3, 70, "stone", "metal", ["sparrow", "jay", "sparrow"])
        self.on_top("crow", 790, t)
        self.crate("metal", 900, G)
        self.crate("stone", 900, G - 40)
        self.on_top("canary", 920, G - 80)
        self.tower(990, G, 110, 2, 80, "stone", "stone", ["jay", "sparrow"])

    def _lv19(self, G):
        self.tower(700, G, 120, 3, 70, "wood", "stone", ["sparrow", "jay", "canary"])
        self.tnt(860, G)
        self.tnt(860, G - 36)
        t2 = self.tower(940, G, 120, 3, 70, "stone", "metal", ["jay", "sparrow", "jay"])
        self.on_top("crow", 1000, t2)

    def _lv20(self, G):
        self.add("metal", 700, G - 120, 20, 120)
        t = self.tower(760, G, 160, 3, 80, "stone", "metal", ["crow", "sparrow", "jay"])
        self.on_top("eagle", 840, t)
        top = self.house(1040, G, 100, 90, "stone", "wood", "crow")
        self.on_top("canary", 1090, top)
        self.tnt(960, G)

    def start_level(self, i):
        self.level = i
        self.bodies, self.flyers = [], []
        self.particles, self.popups, self.explosions, self.sfx = [], [], [], []
        self.score = 0
        self.stars = self.bonus = 0
        self.dragging = False
        self.snap = None
        self.shake = 0.0
        self.win_timer = 0
        self.lose_wait = 0
        self.state_t = 0
        self.build_level(i)
        self.queue = list(LEVELS[i][1])
        self.total_pigs = len(self.queue)
        self.ready_kind = self.queue.pop(0)
        self.bx, self.by = SLING_X, SLING_Y
        self.wait_timer = 0
        self.state = "play"
        self.sfx.append("start")

    # ---------- вспомогательное ----------
    def count_foes(self):
        return sum(1 for b in self.bodies if b.foe and not b.dead)

    def moving(self):
        return any(not b.dead and (abs(b.vx) > 0.3 or abs(b.vy) > 0.6) for b in self.bodies)

    def active_flyers(self):
        return [b for b in self.flyers if not b.done]

    def pigs_left(self):
        return len(self.queue) + (1 if self.ready_kind else 0)

    @staticmethod
    def snd_mat(b):
        return "straw" if b.foe else ("wood" if b.kind == "tnt" else b.kind)

    # ---------- основной шаг ----------
    def update(self):
        self.t += 1
        self.state_t += 1
        if self.state in ("menu", "pause"):
            return
        self.step_bodies()
        self.step_explosions()
        for bd in list(self.flyers):
            self.update_flyer(bd)
        self.flyers = [b for b in self.flyers if not (b.done and b.fade <= 0)]
        self.step_particles()
        self.shake *= 0.88
        if self.snap:
            dx, dy, t = self.snap
            self.snap = (dx, dy, t + 1) if t < 28 else None
        if self.state == "play":
            self.update_flow()

    def update_flow(self):
        if self.win_timer > 0:
            self.win_timer -= 1
            if self.win_timer == 0:
                self.finish_win()
            return
        if self.count_foes() == 0:
            self.win_timer = 100
            return
        if self.dragging:
            return
        if self.active_flyers():
            self.wait_timer = 45
            self.lose_wait = 0
            return
        if self.ready_kind is not None:
            return
        self.wait_timer -= 1
        if self.wait_timer > 0:
            return
        if self.queue:
            self.ready_kind = self.queue.pop(0)
            self.bx, self.by = SLING_X, SLING_Y
        else:
            if self.moving() and self.lose_wait < 400:
                self.lose_wait += 1
                return
            self.state = "lose"
            self.state_t = 0
            self.sfx.append("lose")

    def finish_win(self):
        left = self.pigs_left()
        self.bonus = left * 10000
        self.score += self.bonus
        self.stars = 1 + min(2, left)
        if self.stars > self.progress[self.level]:
            self.progress[self.level] = self.stars
            save_progress(self.progress)
        self.state = "win"
        self.state_t = 0
        self.sfx.append("win")

    # ---------- физика блоков ----------
    def step_bodies(self):
        for b in self.bodies:
            if b.dead:
                continue
            b.vy += GRAVITY
            b.x += b.vx
            b.y += b.vy
            b.vx *= 0.995
            if b.flash > 0:
                b.flash -= 1
            if b.y + b.h > GROUND:
                b.y = GROUND - b.h
                if b.vy > 6:
                    self.sfx.append("thud")
                if b.vy > 9:
                    self.damage(b, (b.vy - 9) * 5)
                b.vy = 0
                b.vx *= 0.85
            if abs(b.vx) < 0.03:
                b.vx = 0
            if b.x < -200 or b.x > W + 200:
                b.dead = True

        bs = [b for b in self.bodies if not b.dead]
        n = len(bs)
        for _ in range(4):
            hit = False
            for i in range(n):
                a = bs[i]
                ax2, ay2 = a.x + a.w, a.y + a.h
                for j in range(i + 1, n):
                    b = bs[j]
                    if a.x >= b.x + b.w or b.x >= ax2 or a.y >= b.y + b.h or b.y >= ay2:
                        continue
                    self.collide(a, b)
                    hit = True
            for b in bs:
                if b.y + b.h > GROUND:
                    b.y = GROUND - b.h
                    if b.vy > 0:
                        b.vy = 0
            if not hit:
                break
        self.bodies = [b for b in self.bodies if not b.dead]

    def collide(self, a, b):
        if a.dead or b.dead:
            return
        ox = min(a.x + a.w, b.x + b.w) - max(a.x, b.x)
        oy = min(a.y + a.h, b.y + b.h) - max(a.y, b.y)
        if ox <= 0 or oy <= 0:
            return
        if oy < ox:                      # вертикальный контакт
            top, bot = (a, b) if a.y < b.y else (b, a)
            top.y -= oy / 2
            bot.y += oy / 2
            imp = top.vy - bot.vy
            tm = top.mass + bot.mass
            if imp > 3.5:
                self.sfx.append("hit_" + self.snd_mat(top if top.mass > bot.mass else bot))
            if imp > 5:
                self.damage(top, (imp - 5) * 6 * bot.mass / tm * 2)
                self.damage(bot, (imp - 5) * 6 * top.mass / tm * 2)
            v = (top.vy * top.mass + bot.vy * bot.mass) / tm * 0.2
            top.vy = bot.vy = v
            dv = (top.vx - bot.vx) * 0.08          # трение
            top.vx -= dv * bot.mass / tm
            bot.vx += dv * top.mass / tm
            top.vx *= 0.97
        else:                            # горизонтальный контакт
            l, r = (a, b) if a.x < b.x else (b, a)
            l.x -= ox / 2
            r.x += ox / 2
            imp = l.vx - r.vx
            if imp > 0:
                j = 1.1 * imp / (1 / l.mass + 1 / r.mass)
                l.vx -= j / l.mass
                r.vx += j / r.mass
                if imp > 3.5:
                    self.sfx.append("hit_" + self.snd_mat(l if l.mass > r.mass else r))
                if imp > 5:
                    tm = l.mass + r.mass
                    self.damage(l, (imp - 5) * 6 * r.mass / tm * 2)
                    self.damage(r, (imp - 5) * 6 * l.mass / tm * 2)

    # ---------- урон и разрушение ----------
    def damage(self, b, d):
        if b.dead or d < 1:
            return
        b.hp -= d
        b.flash = 5
        if b.hp <= 0:
            self.kill(b)
        elif b.foe and d >= 4 and random.random() < 0.7:
            self.sfx.append("hurt_" + b.kind)

    def kill(self, b):
        b.dead = True
        pts = FOES[b.kind]["score"] if b.foe else MAT[b.kind]["score"]
        self.score += pts
        self.popups.append([b.cx, b.y, str(pts), 55, (255, 226, 90)])
        self.burst(b)
        if b.kind == "tnt":
            self.explosions.append([b.cx, b.cy, 135, 3])
        elif b.foe:
            self.sfx.append("die_" + b.kind)
        else:
            self.sfx.append("break_" + b.kind)

    def step_explosions(self):
        cur, self.explosions = self.explosions, []
        for e in cur:
            e[3] -= 1
            if e[3] <= 0:
                self.explode(e[0], e[1], e[2])
            else:
                self.explosions.append(e)

    def explode(self, x, y, radius=135, power=150):
        self.shake = max(self.shake, 14)
        self.sfx.append("boom")
        self.fire_burst(x, y, radius)
        for b in list(self.bodies):
            if b.dead:
                continue
            dx, dy = b.cx - x, b.cy - y
            d = math.hypot(dx, dy)
            reach = radius + max(b.w, b.h) / 2
            if d >= reach:
                continue
            f = 1 - d / reach
            self.damage(b, power * f * 1.3)
            if not b.dead:
                nx, ny = (dx / d, dy / d) if d > 1 else (0.0, -1.0)
                s = 16 * f / (0.6 + b.mass * 0.25)
                b.vx += nx * s
                b.vy += ny * s - 3 * f

    # ---------- свинки в полёте ----------
    def update_flyer(self, bd):
        bd.frames += 1
        if bd.done:
            bd.fade -= 1
            return
        if bd.frames % 2 == 0:
            bd.trail.append((bd.x, bd.y))
            del bd.trail[:-18]
        steps = 4
        on_ground = False
        bd.sup = False
        for _ in range(steps):
            bd.vy += GRAVITY / steps
            bd.x += bd.vx / steps
            bd.y += bd.vy / steps
            if bd.y + bd.r > GROUND:
                bd.y = GROUND - bd.r
                if bd.vy > 0:
                    bd.vy = -bd.vy * 0.35 if bd.vy > 1.6 else 0.0
                bd.vx *= 0.985
                on_ground = True
            for b in self.bodies:
                if not b.dead:
                    self.flyer_hit(bd, b)
        sp = math.hypot(bd.vx, bd.vy)
        if sp > MAX_SPEED:
            bd.vx *= MAX_SPEED / sp
            bd.vy *= MAX_SPEED / sp
        supported = on_ground or bd.sup
        if supported:                      # катится по земле или по блоку: вращение = скорость / радиус
            bd.spin = bd.vx / (bd.r * 2.0)
        elif bd.vx >= 0:
            bd.spin *= 0.995
        bd.ang += bd.spin
        if bd.kind == "dash" and bd.used and bd.frames % 2 == 0:
            self.particles.append(Particle(bd.x - bd.vx * 0.5, bd.y, random.uniform(-0.5, 0.5), random.uniform(-0.5, 0.5),
                                           16, (255, 200, 80), random.uniform(4, 7), "fire", 0))
        if bd.fuse is not None:
            bd.fuse -= 1
            if bd.fuse <= 0:
                self.explode_flyer(bd)
                return
        bd.rest = bd.rest + 1 if (supported and sp < 0.6) else 0
        bd.slow = bd.slow + 1 if sp < 0.35 else 0
        if bd.rest > 30 or bd.slow > 60 or bd.frames > 420:
            self.finish_flyer(bd)
        elif bd.x > W + 120 or bd.x < -120:
            bd.done, bd.fade = True, 0

    def finish_flyer(self, bd):
        if bd.kind == "bomb":
            self.explode_flyer(bd)
            return
        bd.done, bd.fade = True, 45
        self.sfx.append("puff")
        self.puff(bd.x, bd.y, PIG_PAL[bd.kind]["skin"])

    def explode_flyer(self, bd):
        bd.done, bd.fade = True, 0
        self.explode(bd.x, bd.y, 150, 175)

    def flyer_hit(self, bd, b):
        r = bd.r
        if b.foe:
            rad = b.w / 2 * 0.92
            dx, dy = bd.x - b.cx, bd.y - b.cy
            d = math.hypot(dx, dy)
            if d >= r + rad:
                return
            pen = r + rad - d
            nx, ny = (dx / d, dy / d) if d > 1e-6 else (0.0, -1.0)
        else:
            cx = max(b.x, min(bd.x, b.x + b.w))
            cy = max(b.y, min(bd.y, b.y + b.h))
            dx, dy = bd.x - cx, bd.y - cy
            d = math.hypot(dx, dy)
            if d >= r:
                return
            if d < 1e-6:           # центр внутри блока
                l, rr = bd.x - b.x, b.x + b.w - bd.x
                t, bt = bd.y - b.y, b.y + b.h - bd.y
                m = min(l, rr, t, bt)
                if m == l:
                    nx, ny, pen = -1.0, 0.0, r + l
                elif m == rr:
                    nx, ny, pen = 1.0, 0.0, r + rr
                elif m == t:
                    nx, ny, pen = 0.0, -1.0, r + t
                else:
                    nx, ny, pen = 0.0, 1.0, r + bt
            else:
                nx, ny, pen = dx / d, dy / d, r - d
        bd.x += nx * pen
        bd.y += ny * pen
        if ny < -0.5:
            bd.sup = True
        rvx, rvy = bd.vx - b.vx, bd.vy - b.vy
        un = -(rvx * nx + rvy * ny)
        if un <= 0:
            return
        info = PIGS[bd.kind]
        speed = math.hypot(rvx, rvy)
        eff = 0.75 * un + 0.25 * speed
        if bd.kind == "bomb" and bd.fuse is None:
            bd.fuse = 70
            self.sfx.append("fuse")
        if eff > 2.5:
            dmg = eff * DMG_K * info["dmg"] * info["vs"].get(b.kind, 1.0)
            self.damage(b, dmg)
            if eff > 4:
                self.sfx.append("hit_" + self.snd_mat(b))
                if random.random() < 0.5:
                    self.sfx.append("pig_hit")
            if b.dead:
                bd.vx *= 0.9
                bd.vy *= 0.9
                return
        j = 1.3 * un / (1 / info["mass"] + 1 / b.mass)
        bd.vx += j / info["mass"] * nx
        bd.vy += j / info["mass"] * ny
        b.vx -= j / b.mass * nx
        b.vy -= j / b.mass * ny
        sp = math.hypot(b.vx, b.vy)
        if sp > MAX_SPEED:
            b.vx *= MAX_SPEED / sp
            b.vy *= MAX_SPEED / sp

    def activate(self):
        for bd in self.flyers:
            if not bd.done and not bd.used and PIGS[bd.kind]["ability"]:
                self.use_ability(bd)
                return

    def use_ability(self, bd):
        bd.used = True
        ab = PIGS[bd.kind]["ability"]
        if ab == "dash":
            sp = math.hypot(bd.vx, bd.vy)
            if sp > 0.1:
                k = min(MAX_SPEED, sp * 1.9) / sp
                bd.vx *= k
                bd.vy *= k
            self.sfx.append("ability_dash")
        elif ab == "split":
            self.sfx.append("ability_split")
            for ang in (-0.22, 0.22):
                c, s = math.cos(ang), math.sin(ang)
                nb = Flyer("split", bd.x, bd.y, bd.vx * c - bd.vy * s, bd.vx * s + bd.vy * c)
                nb.used = True
                nb.frames = bd.frames
                nb.ang = bd.ang + ang * 3
                self.flyers.append(nb)
        elif ab == "bomb":
            self.sfx.append("ability_bomb")
            self.explode_flyer(bd)
        elif ab == "slam":
            self.sfx.append("ability_slam")
            bd.vx *= 0.35
            bd.vy = max(bd.vy, 0.0) + 15.0
            self.shake = max(self.shake, 4)

    # ---------- эффекты ----------
    def burst(self, b):
        if b.foe:
            pal = FOE_PAL[b.kind]
            cols = [pal["body"], pal["belly"], pal["wing"]]
            for _ in range(8):
                self.particles.append(Particle(b.cx, b.cy, random.uniform(-2.5, 2.5), random.uniform(-3, 0.5),
                                               34, (245, 245, 245), random.uniform(9, 16), "smoke", -0.02))
            for _ in range(14):
                a = random.uniform(0, math.tau)
                s = random.uniform(1.5, 6)
                self.particles.append(Particle(b.cx, b.cy, math.cos(a) * s, math.sin(a) * s - 2,
                                               random.randint(40, 80), random.choice(cols),
                                               random.uniform(2.5, 5), "feather", 0.07))
            return
        cols = DEBRIS[b.kind]
        n = min(26, 10 + int(b.w * b.h / 200))
        for _ in range(n):
            a = random.uniform(0, math.tau)
            s = random.uniform(1.5, 7)
            self.particles.append(Particle(b.cx, b.cy, math.cos(a) * s, math.sin(a) * s - 2,
                                           random.randint(30, 60), random.choice(cols),
                                           random.uniform(2, 5), "rect"))

    def puff(self, x, y, color):
        for _ in range(4):
            self.particles.append(Particle(x, y, random.uniform(-1.5, 1.5), random.uniform(-2, 0),
                                           26, (240, 240, 240), random.uniform(7, 12), "smoke", -0.02))
        for _ in range(7):
            self.particles.append(Particle(x, y, random.uniform(-3, 3), random.uniform(-4, 0),
                                           45, color, random.uniform(2, 4), "chip", 0.12))

    def fire_burst(self, x, y, radius):
        for _ in range(26):
            a = random.uniform(0, math.tau)
            s = random.uniform(0.5, radius / 11.0)
            self.particles.append(Particle(x, y, math.cos(a) * s, math.sin(a) * s,
                                           random.randint(18, 34), (255, 200, 80),
                                           random.uniform(9, 20), "fire", 0))
        for _ in range(10):
            a = random.uniform(0, math.tau)
            s = random.uniform(0.3, 3)
            self.particles.append(Particle(x, y, math.cos(a) * s, math.sin(a) * s - 1,
                                           random.randint(40, 70), (90, 90, 96),
                                           random.uniform(12, 22), "smoke", -0.03))
        for _ in range(18):
            a = random.uniform(0, math.tau)
            s = random.uniform(3, 11)
            self.particles.append(Particle(x, y, math.cos(a) * s, math.sin(a) * s - 2,
                                           random.randint(20, 40), (255, 220, 90),
                                           random.uniform(2, 4), "chip"))

    def step_particles(self):
        for p in self.particles:
            p.x += p.vx
            p.y += p.vy
            p.vy += p.grav
            p.vx *= 0.98
            p.life -= 1
            if p.kind in ("rect", "chip") and p.y > GROUND - 2 and p.grav > 0:
                p.y = GROUND - 2
                p.vy *= -0.4
                p.vx *= 0.7
        self.particles = [p for p in self.particles if p.life > 0][-320:]
        for pp in self.popups:
            pp[3] -= 1
        self.popups = [pp for pp in self.popups if pp[3] > 0]

    # ---------- ввод ----------
    def press(self, x, y):
        if self.state != "play":
            return
        if self.ready_kind and not self.dragging and math.hypot(x - self.bx, y - self.by) < 55:
            self.dragging = True
            self._stretch = -1
            self.sfx.append("pick")
        else:
            self.activate()

    def drag(self, x, y):
        if not self.dragging:
            return
        dx, dy = x - SLING_X, y - SLING_Y
        d = math.hypot(dx, dy)
        if d > MAX_PULL:
            dx, dy = dx / d * MAX_PULL, dy / d * MAX_PULL
        r = PIGS[self.ready_kind]["r"]
        self.bx = max(30.0, SLING_X + dx)
        self.by = min(SLING_Y + dy, GROUND - r)
        lvl = int(math.hypot(SLING_X - self.bx, SLING_Y - self.by) / MAX_PULL * 3.99)
        if lvl != self._stretch:
            self._stretch = lvl
            self.sfx.append("stretch%d" % lvl)

    def release(self):
        if not self.dragging:
            return
        self.dragging = False
        pull = math.hypot(SLING_X - self.bx, SLING_Y - self.by)
        if pull < MIN_PULL:
            self.bx, self.by = SLING_X, SLING_Y
            return
        vx = (SLING_X - self.bx) * POWER
        vy = (SLING_Y - self.by) * POWER
        kind = self.ready_kind
        self.flyers.append(Flyer(kind, self.bx, self.by, vx, vy))
        self.snap = (self.bx - SLING_X, self.by - SLING_Y, 0)
        self.ready_kind = None
        self.bx, self.by = SLING_X, SLING_Y
        self.wait_timer = 45
        self.lose_wait = 0
        self.sfx.extend(["twang", "launch_" + kind, "whoosh"])


# ======================================================================
#  ОКНО И ОТРИСОВКА
# ======================================================================
UI_PANEL = (78, 40, 52)
UI_BORDER = (255, 150, 176)
UI_TEXT = (255, 238, 226)
UI_GOLD = (255, 214, 90)
LOG_PATH = os.path.join(tempfile.gettempdir(), "angry_pigs_error.log")
CLOUD_TINT = [(1, 1, 1), (1.0, 0.82, 0.78), (1, 1, 1.02), (0.34, 0.40, 0.66)]


class App(GameLogic):
    def __init__(self, root):
        super().__init__()
        self.root = root
        root.title("Злые Свинки - Python Edition")
        root.resizable(False, False)
        self.fs = False                 # полный экран
        self.S, self.sk = 1.0, 100      # масштаб рисования (игровые единицы -> пиксели)
        self.cw, self.ch = W, H         # размер холста
        self.ox = self.oy = 0.0         # смещение игрового поля (чёрные полосы по краям)
        self.win_pos = (0, 0)
        try:
            sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
            self.win_pos = (max(0, (sw - W) // 2), max(0, (sh - H) // 2 - 20))
            root.geometry("%dx%d+%d+%d" % (W, H, self.win_pos[0], self.win_pos[1]))
        except Exception:
            pass
        self.cv = tk.Canvas(root, width=W, height=H, highlightthickness=0, bg="#2a1820")
        self.cv.pack()
        self.gfx = Gfx()
        self.sound = Sound()
        self.idle_t = 300
        self.errors = 0
        self.buttons = []
        self.sliders = []
        self.show_settings = False
        self.slider_drag = None
        self.slider_val = {}
        self.slider_t = 0.0
        self.mx = self.my = -1
        self.cursor = ""
        self.theme = -1
        self.ambient = []
        self.clouds = [(i * 230, 50 + (i * 53) % 140, i % 3, 0.18 + 0.07 * (i % 3)) for i in range(5)]

        self.cv.bind("<ButtonPress-1>", self.on_press)
        self.cv.bind("<B1-Motion>", self.on_drag)
        self.cv.bind("<ButtonRelease-1>", self.on_release)
        self.cv.bind("<Motion>", self.on_motion)
        root.bind("<Key>", self.on_key)
        try:
            root.protocol("WM_DELETE_WINDOW", self.on_close)
        except Exception:
            pass

        self.prepare_common()
        self.sound.prepare(lambda m, f: self.loading(m, f))
        self.cv.delete("load")
        try:
            self._icon = self.gfx.get("icon64", lambda: build_icon(64).png())
            root.iconphoto(True, self._icon)
        except Exception:
            pass
        self.set_theme(0)
        root.after(int(FPS_MS), self.loop)

    # ---------- загрузка графики ----------
    def loading(self, msg, frac=None):
        cv, cw, ch = self.cv, self.cw, self.ch
        cv.delete("load")
        cv.create_rectangle(0, 0, cw, ch, fill="#2a1820", outline="", tags="load")
        cv.create_text(cw / 2, ch / 2 - 20, text="ЗЛЫЕ СВИНКИ", fill="#ff96b0", font=("Arial", 40, "bold"), tags="load")
        cv.create_text(cw / 2, ch / 2 + 34, text=msg, fill="#ffeee2", font=("Arial", 16, "bold"), tags="load")
        if frac is not None:
            cv.create_rectangle(cw / 2 - 200, ch / 2 + 70, cw / 2 + 200, ch / 2 + 84, fill="#4a2834", outline="#ff96b0", tags="load")
            cv.create_rectangle(cw / 2 - 198, ch / 2 + 72, cw / 2 - 198 + 396 * frac, ch / 2 + 82, fill="#ffd25a", outline="", tags="load")
        try:
            self.root.update()
        except Exception:
            pass

    def pig_img(self, kind, expr, k=0, scale=1.0):
        S, sk = self.S, self.sk
        if expr == "fly":
            return self.gfx.get("pig_%s_fly_%d_%d" % (kind, k, sk),
                                lambda: build_pig(kind, "fly", k * 2 * math.pi / ROT_FRAMES, S).png())
        sc = int(round(scale * 10))
        return self.gfx.get("pig_%s_calm_%d_%d" % (kind, sc, sk), lambda: build_pig(kind, "calm", 0, scale * S).png())

    def foe_img(self, kind, hurt, R=None):
        S, sk = self.S, self.sk
        Rw = R or FOES[kind]["size"] / 2.0
        return self.gfx.get("foe_%s_%d_%d_%d" % (kind, 1 if hurt else 0, int(Rw), sk),
                            lambda: build_foe(kind, hurt, Rw * S).png())

    def block_img(self, kind, w, h, state, variant):
        S, sk = self.S, self.sk
        return self.gfx.get("blk_%s_%d_%d_%d_%d_%d" % (kind, w, h, state, variant, sk),
                            lambda: make_block(kind, w, h, state, 7 + variant * 12, S).png())

    def shadow_img(self, width):
        S, sk = self.S, self.sk
        sw = int(width // 20) * 20 + 20
        return self.gfx.get("shadow_%d_%d" % (sw, sk), lambda: make_shadow(sw, S).png())

    def sling_img(self, front):
        S, sk = self.S, self.sk
        return self.gfx.get("sling_%d_%d" % (1 if front else 0, sk), lambda: build_sling(front).scaled(S).png())

    def cloud_img(self, i, ti):
        S, sk = self.S, self.sk
        return self.gfx.get("cloud_%d_%d_%d" % (i, ti, sk),
                            lambda: build_cloud(11 + i * 7).scaled(S).png(tint=CLOUD_TINT[ti]))

    def prepare_common(self):
        tasks = []
        for kind in PIGS:
            tasks.append(lambda k=kind: self.pig_img(k, "calm"))
            tasks.append(lambda k=kind: self.pig_img(k, "calm", 0, 2.0))
            for f in range(ROT_FRAMES):
                tasks.append(lambda k=kind, f=f: self.pig_img(k, "fly", f))
        for kind in FOES:
            tasks.append(lambda k=kind: self.foe_img(k, False))
            tasks.append(lambda k=kind: self.foe_img(k, True))
        tasks.append(lambda: self.foe_img("sparrow", False, 9))
        tasks.append(lambda: self.sling_img(False))
        tasks.append(lambda: self.sling_img(True))
        for wd in range(40, 300, 20):
            tasks.append(lambda wd=wd: self.shadow_img(wd))
        n = len(tasks)
        msg = "Создаю графику (только при первом запуске)..." if self.S == 1.0 else \
            "Готовлю графику для полного экрана (один раз)..."
        for i, t in enumerate(tasks):
            if i % 6 == 0:
                self.loading(msg, i / float(n))
            t()

    def set_theme(self, ti):
        if ti == self.theme:
            return
        self.theme = ti
        cv, S = self.cv, self.S
        cv.delete("bg")
        bg = self.gfx.get("bg_%d_%d" % (ti, self.sk), lambda: make_background(ti, S))
        self.image(0, 0, bg, "nw", "bg")
        for (name, x, yb) in PROP_LAYOUT[ti]:
            img = self.gfx.get("prop_%s_%d_%d" % (name, ti, self.sk),
                               lambda n=name: build_prop(n, ti).scaled(S).png(tint=PROP_TINT[ti]))
            self.image(x, yb, img, "s", "bg")
        for i in range(3):
            self.cloud_img(i, ti)
        cv.tag_lower("bg")
        self.init_ambient()

    def ensure_blocks(self):
        for b in self.bodies:
            if not b.foe:
                for st in range(4):
                    self.block_img(b.kind, int(b.w), int(b.h), st, b.variant)

    def prepare_level(self, i):
        self.loading("Уровень %d: %s" % (i + 1, LEVELS[i][0]))
        self.set_theme(LEVELS[i][3])
        self.ensure_blocks()
        self.cv.delete("load")

    def start_level(self, i):
        super().start_level(i)
        self.prepare_level(i)
        self.state_t = 0

    # ---------- полный экран ----------
    @staticmethod
    def snap_scale(sw, sh):
        v = min(sw / float(W), sh / float(H))
        return max(1.0, math.floor(v * 100) / 100.0)

    def toggle_fullscreen(self):
        self.set_fullscreen(not self.fs)

    def set_fullscreen(self, on):
        if on == self.fs:
            return
        root = self.root
        try:
            if on:
                sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
                new_s = self.snap_scale(sw, sh)
                self.fs = True
                root.attributes("-fullscreen", True)
                self.cw, self.ch = sw, sh
                self.cv.config(width=sw, height=sh, bg="#000000")
            else:
                self.fs = False
                root.attributes("-fullscreen", False)
                self.cw, self.ch = W, H
                new_s = 1.0
                self.cv.config(width=W, height=H, bg="#2a1820")
                root.geometry("%dx%d+%d+%d" % (W, H, self.win_pos[0], self.win_pos[1]))
            root.update_idletasks()
        except Exception:
            self.log_error()
            self.fs = False
            return
        self.ox = (self.cw - W * new_s) / 2.0
        self.oy = (self.ch - H * new_s) / 2.0
        if abs(new_s - self.S) > 1e-6:
            self.apply_scale(new_s)
        else:
            self.reload_world()

    def apply_scale(self, new_s):
        self.S, self.sk = new_s, int(round(new_s * 100))
        self.gfx.images.clear()          # картинки старого масштаба не нужны (файлы остаются в кэше)
        self.cv.delete("bg")
        self.loading("Готовлю графику...", 0.0)
        self.prepare_common()
        self.reload_world()

    def reload_world(self):
        ti = 0 if self.state == "menu" else LEVELS[self.level][3]
        self.theme = -1
        self.loading("Загрузка...")
        self.set_theme(ti)
        self.ensure_blocks()
        self.cv.delete("load")

    # ---------- фоновые частицы (снег, светлячки, пыльца) ----------
    def init_ambient(self):
        mode = THEMES[self.theme]["ambient"]
        n = {"snow": 90, "fireflies": 26, "pollen": 18}[mode]
        self.ambient = [[random.uniform(0, W), random.uniform(0, GROUND), random.uniform(-0.4, 0.4),
                         random.uniform(0.3, 1.1), random.uniform(1.2, 3.0), random.uniform(0, 6.28)] for _ in range(n)]

    def step_ambient(self):
        mode = THEMES[self.theme]["ambient"]
        for a in self.ambient:
            a[5] += 0.03
            if mode == "snow":
                a[0] += math.sin(a[5]) * 0.4 + 0.3
                a[1] += a[3] * 1.2
                if a[1] > GROUND:
                    a[1] = -4
                    a[0] = random.uniform(0, W)
            elif mode == "fireflies":
                a[0] += math.sin(a[5] * 1.3) * 0.5
                a[1] += math.cos(a[5]) * 0.35
            else:
                a[0] += 0.4 + math.sin(a[5]) * 0.3
                a[1] += math.cos(a[5] * 0.8) * 0.25 - 0.05
                if a[0] > W + 5:
                    a[0] = -5

    # ---------- цикл ----------
    def on_close(self):
        try:
            self.sound.shutdown()
        except Exception:
            pass
        self.root.destroy()

    def log_error(self):
        self.errors += 1
        if self.errors <= 5:
            try:
                with open(LOG_PATH, "a", encoding="utf-8") as f:
                    f.write(time.strftime("%Y-%m-%d %H:%M:%S") + "\n" + traceback.format_exc() + "\n")
            except Exception:
                pass

    def loop(self):
        t0 = time.perf_counter()
        try:
            self.tick()
        except Exception:
            self.log_error()
        dt = (time.perf_counter() - t0) * 1000
        self.root.after(max(1, int(FPS_MS - dt)), self.loop)

    def tick(self):
        self.update()
        self.step_ambient()
        self.audio_frame()
        self.draw()

    def audio_frame(self):
        snd = self.sound
        if self.sfx:
            for n in sorted(set(self.sfx), key=lambda n: -sfx_priority(n))[:6]:
                snd.play(n)
            self.sfx = []
        snd.want = 4 if self.state == "menu" else LEVELS[self.level][3]
        snd.tick()
        if self.state == "win":
            for i in range(self.stars):
                if self.state_t == 14 * i + 9:
                    snd.play("star%d" % (i + 1))
        if self.state == "play" and self.state_t > 120:
            self.idle_t -= 1
            if self.idle_t <= 0:
                self.idle_t = random.randint(420, 900)
                foes = [b for b in self.bodies if b.foe]
                if foes:
                    snd.play("idle_" + random.choice(foes).kind)

    # ---------- события (мышь переводится в игровые координаты) ----------
    def to_world(self, ex, ey):
        return (ex - self.ox) / self.S, (ey - self.oy) / self.S

    def on_motion(self, e):
        self.mx, self.my = self.to_world(e.x, e.y)

    def on_drag(self, e):
        self.mx, self.my = self.to_world(e.x, e.y)
        if self.slider_drag:
            self.slider_move(self.mx)
        elif not self.show_settings:
            self.drag(self.mx, self.my)

    def on_release(self, e):
        if self.slider_drag:
            self.slider_end()
        elif not self.show_settings:
            self.release()

    def on_press(self, e):
        self.mx, self.my = self.to_world(e.x, e.y)
        for (x1, y1, x2, y2, action) in reversed(self.buttons):
            if x1 <= self.mx <= x2 and y1 <= self.my <= y2:
                self.do_action(action)
                return
        if self.show_settings:
            for (x1, y1, x2, y2, name) in self.sliders:
                if x1 <= self.mx <= x2 and y1 <= self.my <= y2:
                    self.slider_drag = (name, x1 + 14, x2 - 14)
                    self.slider_move(self.mx)
                    return
            return
        self.press(self.mx, self.my)

    # ---------- ползунки громкости ----------
    def slider_move(self, wx):
        name, a, b = self.slider_drag
        v = int(round(clamp((wx - a) / float(b - a)) * 10)) * 10
        if v != self.slider_val.get(name):
            self.slider_val[name] = v
            now = time.time()
            if name == "sfx":
                self.sound.set_sfx_volume(v)
                if now - self.slider_t > 0.12:
                    self.slider_t = now
                    self.sound.preview()
            elif now - self.slider_t > 0.25:
                self.slider_t = now
                self.sound.set_music_volume(v)

    def slider_end(self):
        name, a, b = self.slider_drag
        self.slider_drag = None
        v = self.slider_val.get(name, 0)
        if name == "sfx":
            self.sound.set_sfx_volume(v)
            self.sound.preview()
        else:
            self.sound.set_music_volume(v)

    def on_key(self, e):
        ch = (e.char or "").lower()
        ks = e.keysym
        if ks == "F11" or (ch in ("f", "а") and not self.show_settings):
            self.do_action("fullscreen")
        elif ks == "Escape":
            if self.show_settings:
                self.do_action("settings_back")
            elif self.state == "play":
                self.do_action("pause")
            elif self.state == "pause":
                self.do_action("resume")
            elif self.state in ("win", "lose"):
                self.do_action("menu")
        elif ch in ("m", "ь"):
            self.do_action("music")
        elif ch in ("s", "ы"):
            self.do_action("sfx")
        elif self.show_settings:
            return
        elif ks == "space":
            if self.state == "play":
                self.activate()
        elif ch in ("r", "к"):
            self.do_action("restart")
        elif ch in ("n", "т"):
            self.do_action("next")
        elif ch in ("p", "з"):
            self.do_action("resume" if self.state == "pause" else "pause")

    def do_action(self, a):
        if a in ("pause", "resume"):
            self.sound.play("pause")
        elif a not in ("music", "sfx"):
            self.sound.play("click")
        if a == "pause" and self.state == "play":
            self.state = "pause"
            self.state_t = 0
        elif a == "resume" and self.state == "pause":
            self.state = "play"
        elif a == "restart" and self.state in ("play", "pause", "win", "lose"):
            self.start_level(self.level)
        elif a == "menu":
            self.state = "menu"
            self.state_t = 0
            self.dragging = False
        elif a == "next" and self.state == "win":
            if self.level + 1 < len(LEVELS):
                self.start_level(self.level + 1)
            else:
                self.do_action("menu")
        elif a == "music":
            self.sound.set_music(not self.sound.music_on)
        elif a == "sfx":
            self.sound.set_sfx(not self.sound.sfx_on)
        elif a == "fullscreen":
            self.toggle_fullscreen()
        elif a == "settings":
            self.show_settings = True
            self.slider_val = {"music": self.sound.music_vol, "sfx": self.sound.sfx_vol}
        elif a == "settings_back":
            self.show_settings = False
            self.slider_drag = None
        elif a.startswith("level:"):
            i = int(a.split(":")[1])
            if self.is_unlocked(i):
                self.start_level(i)

    def is_unlocked(self, i):
        return i == 0 or self.progress[i - 1] > 0

    # ---------- примитивы интерфейса (всё в игровых координатах, масштаб применяется здесь) ----------
    def oval(self, x, y, rx, ry, fill="", outline="", width=1, tag="dyn", stipple=None):
        S, ox, oy = self.S, self.ox, self.oy
        kw = dict(fill=hexc(fill) if fill != "" else "", outline=hexc(outline) if outline != "" else "",
                  width=max(1.0, width * S), tags=tag)
        if stipple:
            kw["stipple"] = stipple
        return self.cv.create_oval(ox + (x - rx) * S, oy + (y - ry) * S, ox + (x + rx) * S, oy + (y + ry) * S, **kw)

    def rect(self, x1, y1, x2, y2, fill="", outline="", width=1, tag="dyn", stipple=None):
        S, ox, oy = self.S, self.ox, self.oy
        kw = dict(fill=hexc(fill) if fill != "" else "", outline=hexc(outline) if outline != "" else "",
                  width=max(1.0, width * S), tags=tag)
        if stipple:
            kw["stipple"] = stipple
        return self.cv.create_rectangle(ox + x1 * S, oy + y1 * S, ox + x2 * S, oy + y2 * S, **kw)

    def poly(self, pts, fill="", outline="", width=1, tag="dyn", smooth=False):
        S, ox, oy = self.S, self.ox, self.oy
        sp = [(ox + v * S) if i % 2 == 0 else (oy + v * S) for i, v in enumerate(pts)]
        return self.cv.create_polygon(sp, fill=hexc(fill) if fill != "" else "",
                                      outline=hexc(outline) if outline != "" else "",
                                      width=max(1.0, width * S), smooth=smooth, tags=tag)

    def line(self, pts, fill, width=1, tag="dyn", cap="round"):
        S, ox, oy = self.S, self.ox, self.oy
        sp = [(ox + v * S) if i % 2 == 0 else (oy + v * S) for i, v in enumerate(pts)]
        return self.cv.create_line(*sp, fill=hexc(fill), width=max(1.0, width * S), capstyle=cap,
                                   joinstyle="round", tags=tag)

    def arc(self, x1, y1, x2, y2, start, extent, outline, width, tag="hud"):
        S, ox, oy = self.S, self.ox, self.oy
        return self.cv.create_arc(ox + x1 * S, oy + y1 * S, ox + x2 * S, oy + y2 * S, start=start, extent=extent,
                                  style="arc", outline=hexc(outline), width=max(1.0, width * S), tags=tag)

    def rrect(self, x1, y1, x2, y2, r, fill, outline="", width=1, tag="hud"):
        pts = [x1 + r, y1, x1 + r, y1, x2 - r, y1, x2 - r, y1, x2, y1, x2, y1 + r, x2, y1 + r,
               x2, y2 - r, x2, y2 - r, x2, y2, x2 - r, y2, x2 - r, y2, x1 + r, y2, x1 + r, y2,
               x1, y2, x1, y2 - r, x1, y2 - r, x1, y1 + r, x1, y1 + r, x1, y1]
        return self.poly(pts, fill, outline, width, tag, smooth=True)

    def text(self, x, y, s, size, fill, anchor="center", shadow=True, tag="hud", outline=None):
        S = self.S
        font = ("Arial", max(6, int(round(size * S))), "bold")
        X, Y = self.ox + x * S, self.oy + y * S
        if outline:
            for dx, dy in ((-2, -2), (2, -2), (-2, 2), (2, 2), (0, 3), (0, -3), (3, 0), (-3, 0)):
                self.cv.create_text(X + dx * S, Y + dy * S, text=s, fill=hexc(outline), font=font, anchor=anchor, tags=tag)
        elif shadow:
            self.cv.create_text(X + 2 * S, Y + 2 * S, text=s, fill="#2a1420", font=font, anchor=anchor, tags=tag)
        return self.cv.create_text(X, Y, text=s, fill=hexc(fill), font=font, anchor=anchor, tags=tag)

    def star(self, cx, cy, R, fill, outline, tag="hud"):
        pts = []
        for i in range(10):
            a = -math.pi / 2 + i * math.pi / 5
            rr = R if i % 2 == 0 else R * 0.45
            pts += [cx + rr * math.cos(a), cy + rr * math.sin(a)]
        self.poly(pts, fill, outline, 2, tag)

    def image(self, x, y, img, anchor="center", tag="dyn"):
        return self.cv.create_image(self.ox + x * self.S, self.oy + y * self.S, image=img, anchor=anchor, tags=tag)

    # ---------- спрайты ----------
    def draw_pig(self, x, y, kind, expr="calm", ang=0.0, scale=1.0):
        R = PIGS[kind]["r"] * scale
        if expr == "fly":
            k = int((ang % (2 * math.pi)) / (2 * math.pi) * ROT_FRAMES) % ROT_FRAMES
            img = self.pig_img(kind, "fly", k)
            ca, sa = math.cos(ang), math.sin(ang)
        else:
            img = self.pig_img(kind, "calm", 0, scale)
            ca, sa = 1.0, 0.0
        self.image(x, y - R * 0.12, img)
        if kind == "bomb":     # искра на фитиле
            fx, fy = 0.5, -1.36
            px = x + (fx * ca - fy * sa) * R
            py = y + (fx * sa + fy * ca) * R
            sp = 2 + (self.t // 3) % 3
            self.oval(px, py, sp + 2, sp + 2, (255, 150, 40), "", 1, "dyn", "gray50")
            self.oval(px, py, sp, sp, (255, 226, 90), "")

    def draw_foe(self, b):
        hurt = b.hp / b.max_hp < 0.55
        R = b.w / 2.0
        self.image(b.cx, b.cy - R * 0.10 + math.sin(self.t * 0.07 + b.phase) * 0.6, self.foe_img(b.kind, hurt))
        if b.flash > 0:
            self.oval(b.cx, b.cy, R, R, "#ffffff", "", 1, "dyn", "gray50")

    def draw_block(self, b):
        k = b.hp / b.max_hp
        st = 0 if k > 0.75 else (1 if k > 0.5 else (2 if k > 0.25 else 3))
        self.image(b.x, b.y, self.block_img(b.kind, int(b.w), int(b.h), st, b.variant), anchor="nw")
        if b.kind == "tnt":
            self.line([b.cx, b.y, b.cx + 3, b.y - 6, b.cx + 8, b.y - 8], (90, 70, 50), 2)
            sp = 2 + (self.t // 3) % 3
            self.oval(b.cx + 8, b.y - 9, sp, sp, (255, 214, 70), "")
        if b.flash > 0:
            self.rect(b.x, b.y, b.x + b.w, b.y + b.h, "#ffffff", "", 1, "dyn", "gray50")

    # ---------- рендер ----------
    def draw(self):
        cv = self.cv
        cv.delete("dyn")
        cv.delete("hud")
        self.buttons = []
        self.sliders = []
        self.draw_clouds()
        self.draw_ambient()
        if self.state == "menu":
            self.draw_menu()
        else:
            self.draw_game()
        if self.show_settings:
            self.draw_settings()
        self.draw_letterbox()
        self.update_cursor()

    def draw_letterbox(self):
        """Чёрные полосы вокруг игрового поля в полном экране (закрывают всё, что вылезло за край)."""
        if not self.fs:
            return
        S, cw, ch = self.S, self.cw, self.ch
        l, t = self.ox, self.oy
        r, b = l + W * S, t + H * S
        for (x1, y1, x2, y2) in ((0, 0, cw, t), (0, b, cw, ch), (0, 0, l, ch), (r, 0, cw, ch)):
            if x2 - x1 > 0.5 and y2 - y1 > 0.5:
                self.cv.create_rectangle(x1, y1, x2, y2, fill="#000000", outline="", tags="hud")

    def draw_clouds(self):
        for i, (x0, y, k, sp) in enumerate(self.clouds):
            x = (x0 + self.t * sp) % (W + 340) - 170
            self.image(x, y, self.cloud_img(k, self.theme))

    def draw_ambient(self):
        mode = THEMES[self.theme]["ambient"]
        for (x, y, vx, vy, s, ph) in self.ambient:
            if mode == "snow":
                self.oval(x, y, s * 0.7, s * 0.7, (255, 255, 255), "")
            elif mode == "fireflies":
                glow = 0.5 + 0.5 * math.sin(ph * 2)
                self.oval(x, y, 5 + 4 * glow, 5 + 4 * glow, (200, 230, 90), "", 1, "dyn", "gray25")
                self.oval(x, y, 1.6, 1.6, (255, 250, 170), "")
            else:
                self.oval(x, y, s * 0.55, s * 0.55, (255, 252, 226), "", 1, "dyn", "gray50")

    def update_cursor(self):
        over = any(x1 <= self.mx <= x2 and y1 <= self.my <= y2 for (x1, y1, x2, y2, _) in self.buttons + self.sliders)
        cur = "hand2" if over else ""
        if cur != self.cursor:
            self.cursor = cur
            try:
                self.cv.config(cursor=cur)
            except Exception:
                pass

    def pouch_pos(self):
        if self.snap:
            dx, dy, t = self.snap
            k = (0.86 ** t) * math.cos(t * 0.75)
            return SLING_X + dx * k, SLING_Y + dy * k
        return self.bx, self.by

    def draw_bands(self, px, py, front):
        a = (SLING_X + 18, SLING_Y - 6) if front else (SLING_X - 20, SLING_Y - 6)
        self.line([a[0], a[1], px, py], (62, 30, 22), 8)
        self.line([a[0], a[1], px, py], (126, 64, 48), 4)
        self.line([a[0], a[1] - 1, px, py - 1], (176, 108, 84), 1)

    def draw_game(self):
        sx0, sy0 = SLING_X - 40, SLING_Y - 30
        self.image(sx0, sy0, self.sling_img(False), anchor="nw")
        # ожидающие свинки (при длинной очереди они стоят "кучкой")
        q = self.queue
        if q:
            radii = [PIGS[k]["r"] for k in q]
            gaps = [radii[i] + radii[i + 1] for i in range(len(q) - 1)]
            x_first = SLING_X - 50
            need = sum(gaps) * 0.95
            f = min(0.95, (x_first - 24) / need) if need > 0 else 0.95
            xs = [x_first]
            for gp in gaps:
                xs.append(xs[-1] - gp * f)
            for i in reversed(range(len(q))):
                hop = abs(math.sin(self.t * 0.07 + i * 1.7)) * 4
                r = radii[i]
                self.image(xs[i], GROUND + 4, self.shadow_img(r * 2), "center")
                self.draw_pig(xs[i], GROUND - r - hop, q[i])
        # тени и блоки
        for b in self.bodies:
            if b.y + b.h >= GROUND - 2:
                self.image(b.cx, GROUND + 3, self.shadow_img(b.w))
        for b in sorted(self.bodies, key=lambda q: q.foe):
            if b.foe:
                self.draw_foe(b)
            else:
                self.draw_block(b)
        # траектория и следы
        if self.dragging:
            self.draw_trajectory()
        for bd in self.flyers:
            for i, (tx, ty) in enumerate(bd.trail):
                s = 1 + 2.2 * i / max(1, len(bd.trail))
                self.oval(tx, ty, s, s, (255, 255, 255), "")
        # свинка на рогатке
        if self.ready_kind or self.snap:
            px, py = self.pouch_pos()
            self.draw_bands(px, py, False)
            if self.ready_kind:
                r = PIGS[self.ready_kind]["r"]
                self.oval(px - 4, py + 1, r + 4, r * 0.85, (120, 76, 40), (60, 36, 18), 2)
                self.draw_pig(px, py, self.ready_kind, "fly" if self.dragging else "calm", 0.0)
            else:
                self.oval(px, py, 11, 8, (120, 76, 40), (60, 36, 18), 2)
            self.draw_bands(px, py, True)
        self.image(sx0, sy0, self.sling_img(True), anchor="nw")
        # летящие свинки
        for bd in self.flyers:
            if bd.done and bd.fade <= 0:
                continue
            self.draw_pig(bd.x, bd.y, bd.kind, "fly", bd.ang)
            if bd.fuse is not None and (bd.fuse // 4) % 2 == 0:
                self.oval(bd.x, bd.y, bd.r + 4, bd.r + 4, "", (255, 90, 40), 3)
        self.draw_particles()
        for (x, y, s, life, col) in self.popups:
            yy = y - (55 - life) * 0.7
            self.text(x, yy, s, 15, col, "center", True, "dyn")
        if self.shake > 0.6:
            sh = self.shake * 0.5 * self.S
            self.cv.move("dyn", random.uniform(-1, 1) * sh, random.uniform(-1, 1) * sh)
        self.draw_hud()
        if self.state == "play" and self.state_t < 200:
            self.draw_banner()
        elif self.state == "pause":
            self.draw_pause()
        elif self.state == "win":
            self.draw_win()
        elif self.state == "lose":
            self.draw_lose()

    def draw_trajectory(self):
        px, py = self.bx, self.by
        vx, vy = (SLING_X - self.bx) * POWER, (SLING_Y - self.by) * POWER
        for i in range(1, 40):
            for _ in range(4):               # те же 4 подшага, что и у настоящей свинки
                vy += GRAVITY / 4
                px += vx / 4
                py += vy / 4
            if py > GROUND - 4:
                break
            if i % 2 == 0:
                s = max(1.5, 4.6 - i * 0.08)
                self.oval(px, py, s + 1.2, s + 1.2, (120, 60, 80), "", 1, "dyn", "gray50")
                self.oval(px, py, s, s, mix((255, 240, 244), (255, 170, 196), i / 40), "")

    def draw_particles(self):
        for p in self.particles:
            f = p.life / p.max
            if p.kind == "smoke":
                s = p.size * (1 + (1 - f) * 1.6)
                self.oval(p.x, p.y, s, s, mix(p.color, (205, 212, 224), 1 - f), "")
            elif p.kind == "fire":
                s = p.size * (0.5 + (1 - f))
                col = mix((255, 236, 140), (255, 120, 24), (1 - f) * 1.6) if f > 0.4 else \
                    mix((255, 120, 24), (80, 70, 70), (0.4 - f) / 0.4)
                self.oval(p.x, p.y, s, s, col, "")
            elif p.kind == "rect":
                s = p.size
                self.rect(p.x - s, p.y - s * 0.6, p.x + s, p.y + s * 0.6, p.color, "")
            elif p.kind == "feather":
                s = p.size
                self.oval(p.x, p.y, s * 1.5, s * 0.6, p.color, "")
            else:
                s = p.size * (0.5 + 0.5 * f)
                self.oval(p.x, p.y, s, s, p.color, "")

    # ---------- интерфейс ----------
    def button(self, x1, y1, x2, y2, label, action, style="pink", size=18):
        hover = x1 <= self.mx <= x2 and y1 <= self.my <= y2
        cols = {"green": ((86, 184, 78), (118, 220, 104), (38, 104, 34)),
                "pink": ((236, 104, 146), (255, 138, 176), (130, 40, 70)),
                "brown": ((140, 92, 70), (176, 120, 92), (70, 40, 30)),
                "gray": ((116, 110, 130), (146, 140, 160), (60, 54, 70))}[style]
        base = cols[1] if hover else cols[0]
        self.rrect(x1, y1 + 4, x2, y2 + 4, 10, cols[2], "")
        self.rrect(x1, y1, x2, y2, 10, base, shade_c(cols[2], 0.8), 2)
        self.rrect(x1 + 4, y1 + 3, x2 - 4, y1 + (y2 - y1) * 0.45, 7, mix(base, (255, 255, 255), 0.22), "")
        if label:
            self.text((x1 + x2) / 2, (y1 + y2) / 2 + 1, label, size, (255, 255, 255))
        self.buttons.append((x1, y1, x2, y2, action))

    def panel(self, x1, y1, x2, y2, r=12):
        self.rrect(x1 + 4, y1 + 6, x2 + 4, y2 + 6, r, (30, 14, 22))
        self.rrect(x1, y1, x2, y2, r, UI_PANEL, UI_BORDER, 2)

    def icon_gear(self, cx, cy):
        for k in range(8):
            a = k * math.pi / 4
            self.line([cx + 7 * math.cos(a), cy + 7 * math.sin(a), cx + 11 * math.cos(a), cy + 11 * math.sin(a)],
                      (255, 255, 255), 3.5, "hud", "butt")
        self.oval(cx, cy, 7.5, 7.5, "", (255, 255, 255), 3, "hud")
        self.oval(cx, cy, 2.5, 2.5, (255, 255, 255), "", 1, "hud")

    def icon_fullscreen(self, cx, cy):
        for sx in (-1, 1):
            for sy in (-1, 1):
                self.line([cx + sx * 4, cy + sy * 10, cx + sx * 10, cy + sy * 10, cx + sx * 10, cy + sy * 4],
                          (255, 255, 255), 2.6, "hud", "butt")

    def top_buttons(self, x_right, y1=12, y2=54):
        """Ряд кнопок справа: [пауза] [R] [музыка] [звуки] [настройки] [полный экран]."""
        w, gap = 38, 6
        xs = [x_right - (6 - i) * w - (5 - i) * gap for i in range(6)]
        self.button(xs[0], y1, xs[0] + w, y2, "", "pause", "pink")
        cy = (y1 + y2) / 2.0
        self.rect(xs[0] + 12, cy - 9, xs[0] + 17, cy + 9, (255, 255, 255), "", 1, "hud")
        self.rect(xs[0] + 22, cy - 9, xs[0] + 27, cy + 9, (255, 255, 255), "", 1, "hud")
        self.button(xs[1], y1, xs[1] + w, y2, "R", "restart", "pink", 17)
        self.audio_buttons(xs[2], xs[3], y1, y2, w)
        self.button(xs[4], y1, xs[4] + w, y2, "", "settings", "pink")
        self.icon_gear(xs[4] + w / 2.0, cy)
        self.button(xs[5], y1, xs[5] + w, y2, "", "fullscreen", "pink")
        self.icon_fullscreen(xs[5] + w / 2.0, cy)

    def audio_buttons(self, xm, xs, y1=12, y2=54, w=38):
        self.button(xm, y1, xm + w, y2, "♫", "music", "pink", 17)
        self.button(xs, y1, xs + w, y2, "♪", "sfx", "pink", 17)
        if not (self.sound.music_on and self.sound.music_vol > 0 and self.sound.backend == "mci"):
            self.line([xm + 8, y2 - 6, xm + w - 8, y1 + 6], (255, 240, 120), 3, "hud")
        if not (self.sound.sfx_on and self.sound.sfx_vol > 0 and self.sound.ok):
            self.line([xs + 8, y2 - 6, xs + w - 8, y1 + 6], (255, 240, 120), 3, "hud")

    def draw_hud(self):
        self.panel(14, 12, 290, 74)
        self.text(28, 30, "УРОВЕНЬ %d  ·  %s" % (self.level + 1, WORLDS[LEVELS[self.level][3]].upper()), 10, (255, 170, 192), "w", False)
        self.text(28, 54, LEVELS[self.level][0], 15, UI_TEXT, "w", False)
        self.panel(W / 2 - 120, 12, W / 2 + 120, 66)
        self.text(W / 2, 28, "ОЧКИ", 10, (255, 170, 192), "center", False)
        self.text(W / 2, 49, "{:,}".format(self.score).replace(",", " "), 20, UI_GOLD)
        self.panel(W - 470, 12, W - 290, 58)
        self.image(W - 440, 36, self.foe_img("sparrow", False, 9), "center", "hud")
        self.text(W - 410, 35, "× %d" % self.count_foes(), 18, UI_TEXT, "w")
        self.top_buttons(W - 12)

    def draw_banner(self):
        t = self.state_t
        a = min(1.0, t / 20.0) * min(1.0, (200 - t) / 30.0)
        if a <= 0:
            return
        yoff = (1 - min(1.0, t / 20.0)) * -30
        name, tip, ti = LEVELS[self.level][0], LEVELS[self.level][2], LEVELS[self.level][3]
        first = self.level % 5 == 0
        bg = mix((200, 225, 250), UI_PANEL, a)
        self.rrect(W / 2 - 340, 96 + yoff, W / 2 + 340, 196 + yoff, 16, bg, mix((200, 225, 250), UI_BORDER, a), 2)
        head = "Мир %d: %s" % (ti + 1, WORLDS[ti]) if first else "Уровень %d" % (self.level + 1)
        self.text(W / 2, 118 + yoff, head, 13, mix((230, 235, 250), (255, 170, 192), a), shadow=False)
        self.text(W / 2, 146 + yoff, name, 26, mix((230, 235, 250), UI_GOLD, a), shadow=False)
        self.text(W / 2, 178 + yoff, tip, 12, mix((230, 235, 250), UI_TEXT, a), shadow=False)

    def dim(self):
        self.cv.create_rectangle(0, 0, self.cw, self.ch, fill="#000000", outline="", stipple="gray50", tags="hud")

    def draw_panel_title(self, w, h, title, col):
        x1, y1 = W / 2 - w / 2, H / 2 - h / 2
        self.rrect(x1 + 6, y1 + 8, x1 + w + 6, y1 + h + 8, 20, (24, 10, 16))
        self.rrect(x1, y1, x1 + w, y1 + h, 20, UI_PANEL, UI_BORDER, 3)
        self.rrect(x1 + 8, y1 + 8, x1 + w - 8, y1 + 70, 14, (108, 56, 72))
        self.text(W / 2, y1 + 40, title, 28, col)
        return x1, y1

    def draw_pause(self):
        self.dim()
        x1, y1 = self.draw_panel_title(360, 380, "ПАУЗА", UI_TEXT)
        self.button(W / 2 - 130, y1 + 100, W / 2 + 130, y1 + 152, "Продолжить", "resume", "green", 20)
        self.button(W / 2 - 130, y1 + 166, W / 2 + 130, y1 + 218, "Заново", "restart", "pink", 20)
        self.button(W / 2 - 130, y1 + 232, W / 2 + 130, y1 + 284, "Настройки", "settings", "brown", 20)
        self.button(W / 2 - 130, y1 + 298, W / 2 + 130, y1 + 350, "В меню", "menu", "gray", 20)

    # ---------- настройки: громкость и полный экран ----------
    def draw_slider(self, name, label, cy, x1, w, value, on, icon):
        tx1, tx2 = x1 + 98, x1 + w - 96
        self.text(x1 + 36, cy - 34, label, 15, UI_TEXT, "w")
        self.button(x1 + 36, cy - 17, x1 + 74, cy + 21, icon, name, "pink", 17)
        if not on:
            self.line([x1 + 44, cy + 15, x1 + 66, cy - 11], (255, 240, 120), 3, "hud")
        self.rrect(tx1, cy - 7, tx2, cy + 7, 7, (34, 18, 26), (130, 80, 100), 2)
        fx = tx1 + (tx2 - tx1) * value / 100.0
        if value > 0:
            self.rrect(tx1 + 1, cy - 6, max(tx1 + 12, fx), cy + 6, 6, (236, 104, 146) if on else (110, 90, 100), "")
        for k in range(11):
            tx = tx1 + (tx2 - tx1) * k / 10.0
            self.line([tx, cy + 12, tx, cy + 17], (170, 130, 146), 2, "hud", "butt")
        self.oval(fx, cy, 14, 14, (255, 238, 226), (130, 40, 70), 3, "hud")
        self.oval(fx - 3, cy - 3, 5, 5, (255, 255, 255), "", 1, "hud")
        self.text(x1 + w - 48, cy, "%d%%" % value, 18, UI_GOLD if on else (150, 130, 140), "center")
        self.sliders.append((tx1 - 14, cy - 22, tx2 + 14, cy + 22, name))

    def draw_settings(self):
        self.buttons = []
        self.sliders = []
        self.dim()
        w, h = 580, 440
        x1, y1 = self.draw_panel_title(w, h, "НАСТРОЙКИ", UI_TEXT)
        snd = self.sound
        mv = self.slider_val.get("music", snd.music_vol)
        sv = self.slider_val.get("sfx", snd.sfx_vol)
        self.draw_slider("music", "Музыка", y1 + 128, x1, w, mv, snd.music_on, "♫")
        self.draw_slider("sfx", "Звуки (голоса, эффекты)", y1 + 214, x1, w, sv, snd.sfx_on, "♪")
        if not snd.ok:
            self.text(W / 2, y1 + 252, "Звук доступен только в Windows", 12, (255, 200, 150), "center", False)
        self.button(x1 + 36, y1 + 276, x1 + w - 36, y1 + 328,
                    "Полный экран: " + ("ВКЛ" if self.fs else "ВЫКЛ") + "   (F11)", "fullscreen", "brown", 18)
        self.button(x1 + 36, y1 + 350, x1 + w - 36, y1 + 408, "Назад", "settings_back", "green", 22)

    def draw_win(self):
        self.dim()
        x1, y1 = self.draw_panel_title(540, 410, "ХРЮ-ХРЮ! ПОБЕДА!", UI_GOLD)
        for i in range(3):
            cx = W / 2 + (i - 1) * 92
            cy = y1 + 128 - (12 if i == 1 else 0)
            R = 40 if i == 1 else 34
            if i < self.stars and self.state_t > 14 * i + 8:
                grow = min(1.0, (self.state_t - 14 * i - 8) / 10.0)
                self.star(cx, cy, R * (0.6 + 0.4 * grow), (255, 212, 40), (150, 100, 10))
            else:
                self.star(cx, cy, R, (84, 52, 66), (44, 24, 34))
        self.text(W / 2, y1 + 198, "Очки: {:,}".format(self.score).replace(",", " "), 24, UI_TEXT)
        if self.bonus:
            self.text(W / 2, y1 + 230, "Бонус за оставшихся свинок: +{:,}".format(self.bonus).replace(",", " "),
                      15, (170, 235, 150))
        last = self.level + 1 >= len(LEVELS)
        self.button(W / 2 - 160, y1 + 270, W / 2 + 160, y1 + 326,
                    "В меню" if last else "Дальше  ►", "menu" if last else "next", "green", 22)
        self.button(W / 2 - 160, y1 + 340, W / 2 - 8, y1 + 388, "Заново", "restart", "pink", 17)
        self.button(W / 2 + 8, y1 + 340, W / 2 + 160, y1 + 388, "Меню", "menu", "gray", 17)

    def draw_lose(self):
        self.dim()
        x1, y1 = self.draw_panel_title(480, 300, "ПТИЦЫ ОТБИЛИСЬ...", (255, 150, 130))
        self.text(W / 2, y1 + 110, "Свинки закончились. Попробуйте ещё раз!", 14, UI_TEXT, shadow=False)
        self.button(W / 2 - 130, y1 + 150, W / 2 + 130, y1 + 206, "Заново", "restart", "green", 22)
        self.button(W / 2 - 130, y1 + 218, W / 2 + 130, y1 + 270, "В меню", "menu", "gray", 18)

    def draw_menu(self):
        t = self.t
        kinds = list(PIGS.keys())
        for i, k in enumerate(kinds):
            hop = abs(math.sin(t * 0.05 + i)) * 12
            self.draw_pig(W / 2 - 220 + i * 110, 172 - hop, k, "calm", 0.0, 2.0)
        # кнопки справа сверху: полный экран, настройки, музыка, звуки
        by1, by2, bw = 14, 56, 38
        self.button(W - 238, by1, W - 238 + bw, by2, "", "fullscreen", "pink")
        self.icon_fullscreen(W - 238 + bw / 2.0, 35)
        self.button(W - 192, by1, W - 192 + bw, by2, "", "settings", "pink")
        self.icon_gear(W - 192 + bw / 2.0, 35)
        self.audio_buttons(W - 146, W - 100, by1, by2, bw)
        self.text(W / 2, 62, "ЗЛЫЕ СВИНКИ", 62, (255, 150, 176), outline=(78, 20, 40))
        self.text(W / 2, 112, "Python Edition  ·  20 уровней", 18, (255, 226, 150), outline=(70, 36, 10))
        cw, ch, gap = 196, 62, 16
        x0 = (W - (5 * cw + 4 * gap)) / 2
        for wi in range(4):
            y0 = 246 + wi * 96
            self.text(x0, y0 - 14, "МИР %d · %s" % (wi + 1, WORLDS[wi].upper()), 12, (255, 226, 200), "w")
            for k in range(5):
                i = wi * 5 + k
                x1 = x0 + k * (cw + gap)
                y1 = y0
                unlocked = self.is_unlocked(i)
                hover = unlocked and x1 <= self.mx <= x1 + cw and y1 <= self.my <= y1 + ch
                fill = (118, 62, 80) if unlocked else (64, 52, 60)
                if hover:
                    fill = (160, 84, 110)
                self.rrect(x1 + 3, y1 + 5, x1 + cw + 3, y1 + ch + 5, 12, (24, 10, 16))
                self.rrect(x1, y1, x1 + cw, y1 + ch, 12, fill, UI_BORDER if unlocked else (96, 84, 92), 2)
                if unlocked:
                    self.text(x1 + 28, y1 + 24, str(i + 1), 24, UI_TEXT)
                    self.text(x1 + 52, y1 + 22, LEVELS[i][0], 11, UI_TEXT, "w", False)
                    for s in range(3):
                        got = s < self.progress[i]
                        self.star(x1 + 62 + s * 26, y1 + 46, 9,
                                  (255, 212, 40) if got else (60, 36, 46), (150, 100, 10) if got else (36, 20, 28))
                    self.buttons.append((x1, y1, x1 + cw, y1 + ch, "level:%d" % i))
                else:
                    self.rrect(x1 + cw / 2 - 12, y1 + 26, x1 + cw / 2 + 12, y1 + 48, 5, (170, 158, 168), (96, 84, 92), 2)
                    self.arc(x1 + cw / 2 - 8, y1 + 10, x1 + cw / 2 + 8, y1 + 38, 0, 180, (170, 158, 168), 4)
        self.text(W / 2, H - 16,
                  "Мышь - оттянуть и отпустить  |  Клик/ПРОБЕЛ - способность  |  P - пауза  |  M - музыка  |  S - звуки  |  F11 - полный экран",
                  11, (255, 238, 226))


def build_icon(size):
    """Иконка: мордочка свинки на голубом круге (для окна и .ico)."""
    R = size / 2.55
    pig = build_pig("pig", "calm", 0, R / PIGS["pig"]["r"])
    cx, cy = pig.w / 2.0, pig.w / 2.0 + R * 0.12
    crop = pig.crop(int(round(cx - size / 2.0)), int(round(cy - size / 2.0 - R * 0.06)), size, size)
    im = Img(size, size)
    im.ellipse(size / 2.0, size / 2.0, size * 0.49, size * 0.49,
               lit((110, 190, 250), spec=0.3, rim=0.3, tint=(10, 20, 60)))
    im.paste(crop, 0, 0)
    return im


def make_ico(path, sizes=(16, 24, 32, 48, 64, 128, 256)):
    pngs = [(s, build_icon(s).png()) for s in sizes]
    head = struct.pack("<HHH", 0, 1, len(pngs))
    off = 6 + 16 * len(pngs)
    ents, data = b"", b""
    for s, png in pngs:
        wh = 0 if s >= 256 else s
        ents += struct.pack("<BBBBHHII", wh, wh, 0, 0, 1, 32, len(png), off + len(data))
        data += png
    with open(path, "wb") as f:
        f.write(head + ents + data)


def build_exe():
    """Сборка ZlyeSvinki.exe одной командой:  python angry_pigs.py --build-exe"""
    import subprocess
    here = os.path.dirname(os.path.abspath(__file__))
    script = os.path.abspath(__file__)
    ico = os.path.join(here, "pig.ico")
    print("1/3  Создаю иконку-свинку...")
    if not os.path.exists(ico):
        make_ico(ico)
    print("2/3  Устанавливаю PyInstaller (нужен интернет, один раз)...")
    subprocess.check_call([sys.executable, "-m", "pip", "install", "--upgrade", "pyinstaller"])
    print("3/3  Собираю exe, это займёт 1-3 минуты, подождите...")
    subprocess.check_call([sys.executable, "-m", "PyInstaller", "--noconfirm", "--clean", "--onefile", "--windowed",
                           "--name", "ZlyeSvinki", "--icon", ico, "--distpath", here,
                           "--workpath", os.path.join(here, "build"), "--specpath", os.path.join(here, "build"),
                           script])
    print("\nГОТОВО!  Игра: " + os.path.join(here, "ZlyeSvinki.exe"))
    print("Папку build и файл pig.ico после сборки можно удалить.")


def main():
    if "--build-exe" in sys.argv:
        try:
            build_exe()
        except Exception as e:
            print("\nНе удалось собрать exe: %r" % (e,))
            print("Проверьте интернет и повторите команду. Подробности выше.")
        return
    if "--make-icon" in sys.argv:
        make_ico(os.path.join(os.path.dirname(os.path.abspath(__file__)), "pig.ico"))
        print("pig.ico создан")
        return
    try:
        root = tk.Tk()
        App(root)
        root.mainloop()
    except Exception:
        msg = traceback.format_exc()
        try:
            with open(LOG_PATH, "a", encoding="utf-8") as f:
                f.write(time.strftime("%Y-%m-%d %H:%M:%S") + "\n" + msg + "\n")
        except Exception:
            pass
        try:
            from tkinter import messagebox
            messagebox.showerror("Злые Свинки", "Ошибка запуска:\n\n" + msg[-1200:] + "\n\nЛог: " + LOG_PATH)
        except Exception:
            print(msg)


if __name__ == "__main__":
    main()
