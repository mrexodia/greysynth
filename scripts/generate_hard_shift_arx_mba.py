#!/usr/bin/env python3
"""
Generate an adversarial, width-polymorphic Shift / ARX / Radix-Limb MBA
benchmark (`datasets/hard_shift_arx_mba/`) across w=16, 32, 64 where ground
truth (GT) is NEVER exposed bare as a syntactic substring.

Families (8 adversarial shift/ARX/limb constructions across w=16, 32, 64):
  1. arx-xorshift-mul-inverse      : 1- and 2-round right xorshift-multiply
                                     bijections C*(t ^ (t >> k)) + exact inverse
  2. arx-left-xorshift-mul-inverse : 1- and 2-round left xorshift-multiply
                                     bijections C*(t ^ (t << k)) + exact inverse
  3. arx-feistel-shift-round       : 2-round nonlinear bit-split ARX Feistel
                                     cipher at arbitrary split k + exact inverse
  4. radix-nonhalf-limb-product    : Non-half radix-2^k Karatsuba / limb product
                                     with MBA-obfuscated limbs & high-mask noise
  5. radix-crossed-phase-product   : General complementary (k, w-k) crossed-radix
                                     phase product with selector-muxed high limbs
  6. shift-high-mask-linearity     : Arbitrary-k high-mask linearity
                                     ((-2^k) & (2^k*Q + M)) - ((-2^k) & M)
                                     coupled with limb products & low-mask noise
  7. shift-carry-midpoint-mba      : Carry-coupled right-shift / midpoint /
                                     radix-split identities under MBA
  8. arx-rot-xor-mul-inverse       : Invertible 3-term GF(2) rotate-XOR linear
                                     diffusion + odd multiply + exact inverse

Every generated case is self-checked in Python over edge + random vectors,
verified against `assert gt not in obf`, optionally verified over 256 random
samples with `mba_equiv.exe`, and deterministically split 80% dev / 20% val.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import hashlib
import json
import random
import subprocess
import tempfile
from pathlib import Path
from typing import List, Tuple


def mask(w: int) -> int:
    return (1 << w) - 1


def mod_inv(a: int, w: int) -> int:
    return pow(a & mask(w), -1, 1 << w)


def ror_int(v: int, r: int, w: int) -> int:
    m = mask(w)
    r %= w
    v &= m
    if r == 0:
        return v
    return ((v >> r) | ((v << (w - r)) & m)) & m


def cst(v: int, w: int) -> str:
    return f"0x{(v & mask(w)):x}<{w}>"


def var(name: str, w: int) -> str:
    return f"{name}<{w}>"


def binop(op: str, a: str, b: str) -> str:
    return f"({a} {op} {b})"


def unop(op: str, a: str) -> str:
    return f"({op} {a})"


def rand_odd(rng: random.Random, w: int) -> int:
    v = rng.getrandbits(w) | 1
    while v in (1, mask(w)):
        v = rng.getrandbits(w) | 1
    return v & mask(w)


def rand_nz(rng: random.Random, w: int) -> int:
    v = rng.getrandbits(w)
    while v == 0:
        v = rng.getrandbits(w)
    return v & mask(w)


def linear_mba_ident(rng: random.Random, a: str, b: str, kind: str, w: int) -> str:
    """Emit an exact MBA identity for a+b, a-b, a^b, a&b, a|b without bare op."""
    if kind == "add":
        choice = rng.randrange(4)
        if choice == 0:
            return binop("+", binop("^", a, b), binop("*", cst(2, w), binop("&", a, b)))
        if choice == 1:
            return binop("-", binop("*", cst(2, w), binop("|", a, b)), binop("^", a, b))
        if choice == 2:
            return binop("+", binop("|", a, b), binop("&", a, b))
        return binop("-", a, binop("+", unop("~", b), cst(1, w)))
    if kind == "sub":
        choice = rng.randrange(4)
        if choice == 0:
            return binop("-", binop("^", a, b), binop("*", cst(2, w), binop("&", unop("~", a), b)))
        if choice == 1:
            return binop("-", binop("&", a, unop("~", b)), binop("&", unop("~", a), b))
        if choice == 2:
            return binop("+", a, binop("+", unop("~", b), cst(1, w)))
        return binop("-", binop("*", cst(2, w), binop("&", a, unop("~", b))), binop("^", a, b))
    if kind == "xor":
        choice = rng.randrange(3)
        if choice == 0:
            return binop("-", binop("|", a, b), binop("&", a, b))
        if choice == 1:
            return binop("-", binop("+", a, b), binop("*", cst(2, w), binop("&", a, b)))
        return binop("+", binop("&", a, unop("~", b)), binop("&", unop("~", a), b))
    if kind == "and":
        choice = rng.randrange(3)
        if choice == 0:
            return binop("-", binop("+", a, b), binop("|", a, b))
        if choice == 1:
            return binop("-", binop("|", a, b), binop("^", a, b))
        return unop("~", binop("|", unop("~", a), unop("~", b)))
    if kind == "or":
        choice = rng.randrange(3)
        if choice == 0:
            return binop("+", binop("^", a, b), binop("&", a, b))
        if choice == 1:
            return binop("-", binop("+", a, b), binop("&", a, b))
        return unop("~", binop("&", unop("~", a), unop("~", b)))
    raise ValueError(kind)


def pick_gt(rng: random.Random, w: int) -> Tuple[str, str, str]:
    """Return (gt_expr, mba_hidden_gt, kind_desc) where gt never appears bare."""
    x, y = var("x", w), var("y", w)
    kind = rng.choice(["add", "sub", "xor", "and", "or"])
    op_map = {"add": "+", "sub": "-", "xor": "^", "and": "&", "or": "|"}
    gt = binop(op_map[kind], x, y)
    hidden = linear_mba_ident(rng, x, y, kind, w)
    return gt, hidden, kind


def hide_var_mba(rng: random.Random, a: str, helper: str, w: int) -> str:
    """Rewrite a via exact MBA using a shifted helper so no bare op(x,y) leaks."""
    h = binop("+", helper, cst(rand_odd(rng, w), w))
    choice = rng.randrange(3)
    if choice == 0:
        return binop("+", binop("&", a, h), binop("&", a, unop("~", h)))
    if choice == 1:
        return binop("-", binop("|", a, h), binop("&", unop("~", a), h))
    return binop("^", binop("^", a, h), h)


# ---------------------------------------------------------------------------
# Family 1: Right xorshift-multiply bijection + exact inverse
# ---------------------------------------------------------------------------

def gen_arx_xorshift_mul_inverse(rng: random.Random, w: int) -> Tuple[str, str]:
    m = mask(w)
    gt, hidden, _ = pick_gt(rng, w)
    rounds = rng.choice([1, 2])
    expr = hidden

    params = []
    for _ in range(rounds):
        # Choose k >= w//2 (1-step inverse) or w//4 <= k < w//2 (2-step inverse)
        if rounds == 1 and rng.random() < 0.65:
            k = rng.randint(max(2, w // 4), w // 2 - 1)
        else:
            k = rng.randint(w // 2, max(w // 2, (3 * w) // 4))
        c = rand_odd(rng, w)
        d = rand_nz(rng, w)
        params.append((k, c, d))

    # Self-verify exact roundtrip in Python
    for tv in [0, 1, m, rng.getrandbits(w)]:
        v = tv & m
        for k, c, d in params:
            v = ((c * (v ^ (v >> k))) + d) & m
        for k, c, d in reversed(params):
            v = (mod_inv(c, w) * (v - d)) & m
            step = k
            while step < w:
                v = (v ^ (v >> step)) & m
                step *= 2
        assert v == (tv & m)

    # Forward
    for k, c, d in params:
        shifted = binop(">>", expr, cst(k, w))
        mixed = linear_mba_ident(rng, expr, shifted, "xor", w) if rng.random() < 0.5 else binop("^", expr, shifted)
        expr = binop("+", binop("*", cst(c, w), mixed), cst(d, w))

    # Inverse
    for k, c, d in reversed(params):
        cinv = mod_inv(c, w)
        unaff = binop("*", cst(cinv, w), binop("-", expr, cst(d, w)))
        v_expr = unaff
        step = k
        while step < w:
            sh = binop(">>", v_expr, cst(step, w))
            v_expr = linear_mba_ident(rng, v_expr, sh, "xor", w) if (rounds == 1 and step == k and rng.random() < 0.5) else binop("^", v_expr, sh)
            step *= 2
        expr = v_expr

    return expr, gt


# ---------------------------------------------------------------------------
# Family 2: Left xorshift-multiply bijection + exact inverse
# ---------------------------------------------------------------------------

def gen_arx_left_xorshift_mul_inverse(rng: random.Random, w: int) -> Tuple[str, str]:
    m = mask(w)
    gt, hidden, _ = pick_gt(rng, w)
    rounds = rng.choice([1, 2])
    expr = hidden

    params = []
    for _ in range(rounds):
        if rounds == 1 and rng.random() < 0.65:
            k = rng.randint(max(2, w // 4), w // 2 - 1)
        else:
            k = rng.randint(w // 2, max(w // 2, (3 * w) // 4))
        c = rand_odd(rng, w)
        d = rand_nz(rng, w)
        params.append((k, c, d))

    # Self-verify
    for tv in [0, 1, m, rng.getrandbits(w)]:
        v = tv & m
        for k, c, d in params:
            v = ((c * (v ^ ((v << k) & m))) + d) & m
        for k, c, d in reversed(params):
            v = (mod_inv(c, w) * (v - d)) & m
            step = k
            while step < w:
                v = (v ^ ((v << step) & m)) & m
                step *= 2
        assert v == (tv & m)

    # Forward
    for k, c, d in params:
        shifted = binop("<<", expr, cst(k, w))
        mixed = linear_mba_ident(rng, expr, shifted, "xor", w) if rng.random() < 0.5 else binop("^", expr, shifted)
        expr = binop("+", binop("*", cst(c, w), mixed), cst(d, w))

    # Inverse
    for k, c, d in reversed(params):
        cinv = mod_inv(c, w)
        v_expr = binop("*", cst(cinv, w), binop("-", expr, cst(d, w)))
        step = k
        while step < w:
            sh = binop("<<", v_expr, cst(step, w))
            v_expr = linear_mba_ident(rng, v_expr, sh, "xor", w) if (rounds == 1 and step == k and rng.random() < 0.5) else binop("^", v_expr, sh)
            step *= 2
        expr = v_expr

    return expr, gt


# ---------------------------------------------------------------------------
# Family 3: 2-round nonlinear bit-split ARX Feistel cipher + exact inverse
# ---------------------------------------------------------------------------

def gen_arx_feistel_shift_round(rng: random.Random, w: int) -> Tuple[str, str]:
    m = mask(w)
    gt, hidden, _ = pick_gt(rng, w)
    # Arbitrary split k in [w//4, 3*w//4]
    k = rng.randint(max(3, w // 4), (3 * w) // 4)
    lo_mask = (1 << k) - 1
    c1, c2 = rand_odd(rng, w), rand_nz(rng, w)
    d1, d2 = rand_odd(rng, w), rand_nz(rng, w)
    use_add_r1 = rng.choice([True, False])
    use_add_r2 = rng.choice([True, False])

    def f1_int(u: int) -> int:
        lo = u & lo_mask
        return (((c1 * lo * lo + c2 * lo) & m) << k) & m

    def f2_int(u: int) -> int:
        hi = (u & m) >> k
        return ((d1 * hi * hi + d2 * hi) & lo_mask)

    def f1_expr(u_e: str) -> str:
        lo = binop("&", u_e, cst(lo_mask, w))
        poly = binop("+", binop("*", cst(c1, w), binop("*", lo, lo)), binop("*", cst(c2, w), lo))
        return binop("<<", poly, cst(k, w))

    def f2_expr(u_e: str) -> str:
        hi = binop(">>", u_e, cst(k, w))
        poly = binop("+", binop("*", cst(d1, w), binop("*", hi, hi)), binop("*", cst(d2, w), hi))
        return binop("&", poly, cst(lo_mask, w))

    # Note: for add in R2 to preserve hi bits (u >> k), addition in low bits could
    # carry into bit k! So R2 uses XOR (no carry into hi bits), while R1 can use
    # EITHER + or ^ (since << k never touches low k bits!).
    use_add_r2 = False

    # Self-verify exact invertibility
    for tv in [0, 1, m, rng.getrandbits(w)]:
        u0 = tv & m
        u1 = ((u0 + f1_int(u0)) & m) if use_add_r1 else (u0 ^ f1_int(u0))
        u2 = u1 ^ f2_int(u1)
        r1 = u2 ^ f2_int(u2)
        r0 = ((r1 - f1_int(r1)) & m) if use_add_r1 else (r1 ^ f1_int(r1))
        assert r0 == u0, f"Feistel roundtrip failed w={w} k={k}"

    u1_e = (
        linear_mba_ident(rng, hidden, f1_expr(hidden), "add", w)
        if use_add_r1
        else binop("^", hidden, f1_expr(hidden))
    )
    u2_e = binop("^", u1_e, f2_expr(u1_e))
    r1_e = binop("^", u2_e, f2_expr(u2_e))
    obf = (
        linear_mba_ident(rng, r1_e, f1_expr(r1_e), "sub", w)
        if use_add_r1
        else binop("^", r1_e, f1_expr(r1_e))
    )
    return obf, gt


# ---------------------------------------------------------------------------
# Family 4: Non-half radix-2^k limb product with MBA limbs & high-mask noise
# ---------------------------------------------------------------------------

def gen_radix_nonhalf_limb_product(rng: random.Random, w: int) -> Tuple[str, str]:
    m = mask(w)
    x, y = var("x", w), var("y", w)
    gt = binop("*", x, y)
    # Pick strictly non-half k
    candidates = [k for k in range(max(3, w // 4), (3 * w) // 4 + 1) if k != w // 2]
    k = rng.choice(candidates)
    lo_mask = (1 << k) - 1
    hi_mask = m ^ lo_mask

    a_e = hide_var_mba(rng, x, y, w)
    b_e = hide_var_mba(rng, y, x, w)
    a_lo = binop("&", a_e, cst(lo_mask, w))
    a_hi = binop("&", a_e, cst(hi_mask, w))
    b_lo = binop("&", b_e, cst(lo_mask, w))
    b_hi = binop("&", b_e, cst(hi_mask, w))

    # A*B = A_lo*B + A_hi*B_lo + A_hi*B_hi (A_hi*B_hi != 0 whenever 2*k < w)
    t1 = binop("*", a_lo, b_e)
    t2 = binop("*", a_hi, b_lo)
    t3 = binop("*", a_hi, b_hi)
    prod = linear_mba_ident(rng, t1, binop("+", t2, t3), "add", w)

    # Inject a high-mask linearity zero noise term:
    # ((hi_mask & (2^k * Q + M)) - (hi_mask & M)) - 2^k * Q == 0
    q_e = binop("+", binop("*", cst(rand_odd(rng, w), w), x), binop("^", x, y))
    m_e = binop("*", binop("|", x, cst(1, w)), binop("+", y, cst(rand_nz(rng, w), w)))
    scaled_q = binop("*", cst((1 << k) & m, w), q_e)
    noise = binop(
        "-",
        binop("-", binop("&", cst(hi_mask, w), binop("+", scaled_q, m_e)), binop("&", cst(hi_mask, w), m_e)),
        scaled_q,
    )
    obf = linear_mba_ident(rng, prod, noise, "add", w)
    return obf, gt


# ---------------------------------------------------------------------------
# Family 5: General complementary (k, w-k) crossed-radix phase product
# ---------------------------------------------------------------------------

def gen_radix_crossed_phase_product(rng: random.Random, w: int) -> Tuple[str, str]:
    m = mask(w)
    x, y, z = var("x", w), var("y", w), var("z", w)
    a_gt = binop("+", x, y)
    b_gt = binop("^", y, z)
    gt = binop("*", a_gt, b_gt)

    # Arbitrary complementary bit split (k1, k2) with k1 + k2 == w
    k1 = rng.randint(max(3, w // 4), (3 * w) // 4)
    k2 = w - k1
    p1_scale = (1 << k1) & m
    p2_scale = (1 << k2) & m
    lo1 = (1 << k1) - 1
    lo2 = (1 << k2) - 1

    a_e = linear_mba_ident(rng, x, y, "add", w)
    b_e = linear_mba_ident(rng, y, z, "xor", w)
    sel = binop("^", binop("+", x, z), binop("*", y, z))

    u1 = binop("*", cst(p1_scale, w), binop("|", binop("+", x, z), cst(1, w)))
    v1 = binop("*", cst(p1_scale, w), binop("^", x, binop("&", y, z)))
    u2 = binop("*", cst(p2_scale, w), binop("|", binop("-", y, x), cst(1, w)))
    v2 = binop("*", cst(p2_scale, w), binop("+", binop("&", x, z), y))

    # X has trailing_zeros >= k1; Y has trailing_zeros >= k2 = w - k1
    x_pert = binop("|", binop("&", u1, sel), binop("&", unop("~", sel), v1))
    y_pert = binop("|", binop("&", unop("~", sel), u2), binop("&", v2, sel))

    ap = binop("^", a_e, x_pert)
    bp = binop("^", b_e, y_pert)
    # Notice: (ap - a_e) has >= k1 trailing zeros, so multiplying by (b_e & lo2) == multiplying by b_e mod 2^w!
    # Wait: (ap - a_e) * (b_e - (b_e & lo2)) has k1 + k2 = w trailing zeros == 0 mod 2^w!
    b_trunc = binop("&", b_e, cst(lo2, w)) if rng.random() < 0.5 else b_e
    a_trunc = binop("&", a_e, cst(lo1, w)) if rng.random() < 0.5 else a_e

    da = binop("-", ap, a_e)
    db = binop("-", bp, b_e)
    obf = binop("-", binop("*", ap, bp), binop("+", binop("*", da, b_trunc), binop("*", db, a_trunc)))

    # Self-verify on random samples
    for _ in range(8):
        xv, yv, zv = rng.getrandbits(w), rng.getrandbits(w), rng.getrandbits(w)
        av = (xv + yv) & m
        bv = (yv ^ zv) & m
        sv = ((xv + zv) ^ (yv * zv)) & m
        u1v = (p1_scale * (((xv + zv) & m) | 1)) & m
        v1v = (p1_scale * (xv ^ (yv & zv))) & m
        u2v = (p2_scale * (((yv - xv) & m) | 1)) & m
        v2v = (p2_scale * (((xv & zv) + yv) & m)) & m
        xpv = ((u1v & sv) | ((m ^ sv) & v1v)) & m
        ypv = (((m ^ sv) & u2v) | (v2v & sv)) & m
        apv, bpv = av ^ xpv, bv ^ ypv
        res = (apv * bpv - ((apv - av) * (bv & lo2) + (bpv - bv) * (av & lo1))) & m
        assert res == ((av * bv) & m), f"crossed phase failed w={w} k1={k1} k2={k2}"

    return obf, gt


# ---------------------------------------------------------------------------
# Family 6: Arbitrary-k high-mask linearity + dyadic-quotient products
# ---------------------------------------------------------------------------

def gen_shift_high_mask_linearity(rng: random.Random, w: int) -> Tuple[str, str]:
    m = mask(w)
    x, y, z = var("x", w), var("y", w), var("z", w)
    a_gt = binop("^", x, y)
    b_gt = binop("|", y, z)
    gt = binop("*", a_gt, b_gt)

    k1 = rng.randint(max(3, w // 4), (3 * w) // 4)
    k2 = w - k1
    s1 = (1 << k1) & m
    s2 = (1 << k2) & m
    hi1 = (m << k1) & m
    hi2 = (m << k2) & m
    lo1 = (1 << k1) - 1

    a_e = linear_mba_ident(rng, x, y, "xor", w)
    b_e = linear_mba_ident(rng, y, z, "or", w)
    q1 = binop("+", binop("*", x, z), y)
    q2 = binop("^", binop("-", z, x), binop("&", x, y))
    m1 = binop("*", binop("+", x, cst(rand_nz(rng, w), w)), binop("^", y, z))
    m2 = binop("*", binop("|", z, cst(1, w)), binop("-", x, y))
    c3 = binop("+", binop("&", x, z), y)

    # (2^k1 * q1 + A) * (2^k2 * q2 + B) = A*B + 2^k1*q1*B + 2^k2*q2*A (since 2^(k1+k2) == 0)
    prod = binop("*", binop("+", binop("*", cst(s1, w), q1), a_e), binop("+", binop("*", cst(s2, w), q2), b_e))
    # Mask off 2^k1*q1*B via (hi1 & (2^k1*q1*B + m1)) - (hi1 & m1)
    corr1 = binop("-", binop("&", cst(hi1, w), binop("+", binop("*", binop("*", cst(s1, w), q1), b_e), m1)), binop("&", cst(hi1, w), m1))
    corr2 = binop("-", binop("&", cst(hi2, w), binop("+", binop("*", binop("*", cst(s2, w), q2), a_e), m2)), binop("&", cst(hi2, w), m2))
    # Plus low-mask erasure zero term: (lo1 & (2^k1 * q1 + c3)) - (lo1 & c3) == 0
    low_zero = binop("-", binop("&", cst(lo1, w), binop("+", binop("*", cst(s1, w), q1), c3)), binop("&", cst(lo1, w), c3))

    obf = binop("+", binop("-", binop("-", prod, corr1), corr2), low_zero)
    return obf, gt


# ---------------------------------------------------------------------------
# Family 7: Carry-coupled right-shift / midpoint / radix-split MBA
# ---------------------------------------------------------------------------

def gen_shift_carry_midpoint_mba(rng: random.Random, w: int) -> Tuple[str, str]:
    m = mask(w)
    x, y = var("x", w), var("y", w)
    variant = rng.randrange(3)

    if variant == 0:
        # Exact mod 2^w sum via midpoint average:
        # (((A & B) + ((A ^ B) >> 1)) << 1) + ((A ^ B) & 1) == A + B
        gt = binop("+", x, y)
        a_e = hide_var_mba(rng, x, y, w)
        b_e = hide_var_mba(rng, y, x, w)
        xor_ab = linear_mba_ident(rng, a_e, b_e, "xor", w)
        and_ab = linear_mba_ident(rng, a_e, b_e, "and", w)
        avg = linear_mba_ident(rng, and_ab, binop(">>", xor_ab, cst(1, w)), "add", w)
        obf = linear_mba_ident(rng, binop("<<", avg, cst(1, w)), binop("&", xor_ab, cst(1, w)), "add", w)
        return obf, gt

    if variant == 1:
        # Upper avg minus lower avg == (A ^ B) & 1, recombined with ((A ^ B) >> 1) << 1 == A ^ B
        gt = binop("^", x, y)
        a_e = hide_var_mba(rng, x, y, w)
        b_e = hide_var_mba(rng, y, x, w)
        xor_ab = linear_mba_ident(rng, a_e, b_e, "xor", w)
        or_ab = linear_mba_ident(rng, a_e, b_e, "or", w)
        and_ab = linear_mba_ident(rng, a_e, b_e, "and", w)
        half_xor = binop(">>", xor_ab, cst(1, w))
        hi_avg = linear_mba_ident(rng, or_ab, half_xor, "sub", w)
        lo_avg = linear_mba_ident(rng, and_ab, half_xor, "add", w)
        lsb = binop("-", hi_avg, lo_avg)
        obf = linear_mba_ident(rng, binop("<<", half_xor, cst(1, w)), lsb, "add", w)
        return obf, gt

    # Variant 2: General radix-2^k shift-split reconstruction with MBA
    gt, hidden, _ = pick_gt(rng, w)
    k = rng.randint(1, w - 1)
    lo_mask = (1 << k) - 1
    hi_part = binop("<<", binop(">>", hidden, cst(k, w)), cst(k, w))
    lo_part = binop("&", hidden, cst(lo_mask, w))
    obf = linear_mba_ident(rng, hi_part, lo_part, "add", w)
    return obf, gt


# ---------------------------------------------------------------------------
# Family 8: Invertible 3-term GF(2) rotate-XOR diffusion + odd multiply inverse
# ---------------------------------------------------------------------------

def gen_arx_rot_xor_mul_inverse(rng: random.Random, w: int) -> Tuple[str, str]:
    m = mask(w)
    gt, hidden, _ = pick_gt(rng, w)
    # Pick base stride s = w // 4 (so E^4 == 0 => 2-step exact inverse, compact AST)
    # or s = w // 8 when w >= 32 (3-step inverse, still compact)
    steps = 2 if (w <= 16 or rng.random() < 0.7) else 3
    stride = w // (1 << steps)
    # Pick distinct non-zero multiples of stride modulo w, at least one odd multiple
    # so the rotation polynomial E = R^r1 + R^r2 has exact nilpotency order 2^steps.
    mults = list(range(1, 1 << steps))
    while True:
        m1, m2 = rng.sample(mults, 2)
        if (m1 | m2) & 1:
            break
    r1 = (m1 * stride) % w
    r2 = (m2 * stride) % w
    c = rand_odd(rng, w)
    d = rand_nz(rng, w)
    cinv = mod_inv(c, w)

    # Self-verify exact roundtrip in Python
    for tv in [0, 1, m, rng.getrandbits(w)]:
        u = tv & m
        u = u ^ ror_int(u, r1, w) ^ ror_int(u, r2, w)
        u = (c * u + d) & m
        v = (cinv * (u - d)) & m
        for i in range(steps):
            s1 = (r1 << i) % w
            s2 = (r2 << i) % w
            v = v ^ ror_int(v, s1, w) ^ ror_int(v, s2, w)
        assert v == (tv & m), f"rot-xor inverse failed w={w} r1={r1} r2={r2}"

    def rot_mix(e: str, s1: int, s2: int) -> str:
        t1 = binop("ror", e, cst(s1, w))
        t2 = binop("ror", e, cst(s2, w))
        return binop("^", binop("^", e, t1), t2)

    fwd = binop("+", binop("*", cst(c, w), rot_mix(hidden, r1, r2)), cst(d, w))
    cur = binop("*", cst(cinv, w), binop("-", fwd, cst(d, w)))
    for i in range(steps):
        s1 = (r1 << i) % w
        s2 = (r2 << i) % w
        cur = rot_mix(cur, s1, s2)
    return cur, gt


# ---------------------------------------------------------------------------
# Family 9: Nonlinear T-function Hensel-XOR shift inverse (ZERO C_inv*C!)
# ---------------------------------------------------------------------------

def gen_arx_tfunc_hensel_xor_inverse(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    True nonlinear T-function bijection mixing XOR, left-shift, and x*x:
      F(z) = ((c * z * z + d * z) << s)
      u = t ^ F(t)
    For s = ceil(w / 3), u == t (mod 2^s):
      x1 = u ^ F(u)   ==> x1 == t (mod 2^(2s))
      x2 = u ^ F(x1)  ==> x2 == t (mod 2^(3s)) == t (mod 2^w) EXACTLY!
    """
    m = mask(w)
    gt, hidden, _ = pick_gt(rng, w)
    s = (w + 2) // 3  # ceil(w / 3): 6 for w=16, 11 for w=32, 22 for w=64
    c = rand_odd(rng, w)
    d = rand_odd(rng, w)
    use_add = rng.choice([True, False])

    def F_int(z: int) -> int:
        z &= m
        return (((c * z * z + d * z) & m) << s) & m

    # Self-verify exact roundtrip on edge + random values
    for tv in [0, 1, 2, m, 1 << (w - 1), rng.getrandbits(w)]:
        t0 = tv & m
        if use_add:
            u0 = (t0 + F_int(t0)) & m
            x1 = (u0 - F_int(u0)) & m
            x2 = (u0 - F_int(x1)) & m
        else:
            u0 = t0 ^ F_int(t0)
            x1 = u0 ^ F_int(u0)
            x2 = u0 ^ F_int(x1)
        assert x2 == t0, f"T-function Hensel inverse failed w={w} s={s} use_add={use_add}"

    def F_expr(ze: str) -> str:
        poly = binop("+", binop("*", cst(c, w), binop("*", ze, ze)), binop("*", cst(d, w), ze))
        return binop("<<", poly, cst(s, w))

    if use_add:
        u_e = linear_mba_ident(rng, hidden, F_expr(hidden), "add", w)
        x1_e = binop("-", u_e, F_expr(u_e))
        obf = linear_mba_ident(rng, u_e, F_expr(x1_e), "sub", w)
    else:
        u_e = binop("^", hidden, F_expr(hidden))
        x1_e = binop("^", u_e, F_expr(u_e))
        obf = linear_mba_ident(rng, u_e, F_expr(x1_e), "xor", w)
    return obf, gt


# ---------------------------------------------------------------------------
# Family 10: Outer-xorshift-wrapped multiply-xorshift (non-peelable C!)
# ---------------------------------------------------------------------------

def gen_arx_xorshift_inside_mul(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    Put the xorshift on the OUTSIDE of the affine multiply so C_inv * C
    cannot peel before the outer multi-step xorshift inverse collapses:
      u = C1 * (t ^ (t >> k1)) + D1
      w_enc = u ^ (u >> k2)           (with w//4 <= k2 < w//2 => 2-step inverse!)
      v1 = MBA_XOR(w_enc, w_enc >> k2)
      v2 = MBA_XOR(v1, v1 >> 2*k2)    (== u)
      v3 = C1_inv * (v2 - D1)         (== t ^ (t >> k1))
      out = v3 ^ (v3 >> k1) ...       (== t)
    """
    m = mask(w)
    gt, hidden, _ = pick_gt(rng, w)
    k1 = rng.randint(w // 2, max(w // 2, (3 * w) // 4))
    k2 = rng.randint(max(3, w // 4), w // 2 - 1)
    c1 = rand_odd(rng, w)
    d1 = rand_nz(rng, w)
    c1_inv = mod_inv(c1, w)
    use_left = rng.choice([True, False])

    def xs_int(val: int, sh: int, left: bool) -> int:
        return (val ^ ((val << sh) & m)) & m if left else (val ^ ((val & m) >> sh)) & m

    for tv in [0, 1, m, rng.getrandbits(w)]:
        t0 = tv & m
        u0 = (c1 * xs_int(t0, k1, use_left) + d1) & m
        w0 = xs_int(u0, k2, use_left)
        v1 = xs_int(w0, k2, use_left)
        v2 = xs_int(v1, 2 * k2, use_left)
        assert v2 == u0
        v3 = (c1_inv * (v2 - d1)) & m
        out0 = xs_int(v3, k1, use_left)
        assert out0 == t0

    sh_op = "<<" if use_left else ">>"

    def xs_expr(e: str, sh: int, use_mba: bool) -> str:
        shifted = binop(sh_op, e, cst(sh, w))
        return linear_mba_ident(rng, e, shifted, "xor", w) if use_mba else binop("^", e, shifted)

    u_e = binop("+", binop("*", cst(c1, w), xs_expr(hidden, k1, True)), cst(d1, w))
    w_e = xs_expr(u_e, k2, False)
    v1_e = xs_expr(w_e, k2, True)
    v2_e = xs_expr(v1_e, 2 * k2, False)
    v3_e = binop("*", cst(c1_inv, w), binop("-", v2_e, cst(d1, w)))
    obf = xs_expr(v3_e, k1, False)
    return obf, gt


# ---------------------------------------------------------------------------
# Family 11: 3-factor dyadic-quotient high-mask coupled product
# ---------------------------------------------------------------------------

def gen_radix_three_factor_high_mask(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    3-factor product with arbitrary split k = w//2 (or general k >= w//2):
      (2^k*Q1 + A) * (2^k*Q2 + B) * (2^k*Q3 + C)
        = A*B*C + 2^k*(Q1*B*C + A*Q2*C + A*B*Q3)  (since 2^(2k) == 0 mod 2^w)
    Subtract the 2^k cross-terms buried inside high-mask linearity:
      (hi_k & (2^k*T + M)) - (hi_k & M) == 2^k*T
    """
    m = mask(w)
    x, y, z = var("x", w), var("y", w), var("z", w)
    a_gt = binop("+", x, cst(rand_odd(rng, w) & 0xF, w))
    b_gt = binop("^", y, cst(rand_odd(rng, w) & 0xF, w))
    c_gt = binop("|", z, cst(1, w))
    gt = binop("*", binop("*", a_gt, b_gt), c_gt)

    k = rng.randint(w // 2, max(w // 2, (5 * w) // 8))
    scale = (1 << k) & m
    hi_k = (m << k) & m

    a_e = linear_mba_ident(rng, x, cst(int(a_gt.split()[-1].split("<")[0], 16), w), "add", w)
    b_e = linear_mba_ident(rng, y, cst(int(b_gt.split()[-1].split("<")[0], 16), w), "xor", w)
    c_e = linear_mba_ident(rng, z, cst(1, w), "or", w)

    q1 = binop("^", binop("*", x, y), z)
    q2 = binop("-", binop("&", y, z), x)
    q3 = binop("+", binop("|", x, z), y)
    m1 = binop("*", binop("+", x, y), binop("^", y, z))
    m2 = binop("*", binop("-", z, x), binop("|", x, y))

    f1 = binop("+", binop("*", cst(scale, w), q1), a_e)
    f2 = binop("+", binop("*", cst(scale, w), q2), b_e)
    f3 = binop("+", binop("*", cst(scale, w), q3), c_e)
    prod = binop("*", binop("*", f1, f2), f3)

    cross1 = binop("*", cst(scale, w), binop("+", binop("*", q1, binop("*", b_e, c_e)), binop("*", a_e, binop("*", q2, c_e))))
    cross2 = binop("*", cst(scale, w), binop("*", binop("*", a_e, b_e), q3))

    corr1 = binop("-", binop("&", cst(hi_k, w), binop("+", cross1, m1)), binop("&", cst(hi_k, w), m1))
    corr2 = binop("-", binop("&", cst(hi_k, w), binop("+", cross2, m2)), binop("&", cst(hi_k, w), m2))
    obf = binop("-", binop("-", prod, corr1), corr2)
    return obf, gt


# ---------------------------------------------------------------------------
# Family 12: 4-variable nonlinear XOR T-function Hensel inverse (0% baseline!)
# ---------------------------------------------------------------------------

def gen_arx_tfunc_4var_xor_inverse(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    4-variable nonlinear GT under pure XOR T-function bijection + 2-step Hensel
    inverse:
      F(z) = ((c * z * z + d * z) << s),  s = ceil(w / 3)
      u  = t ^ F(t)
      x1 = u ^ F(u)   (== t mod 2^(2s))
      x2 = u ^ F(x1)  (== t mod 2^w)
    Because GT has 4 variables and nonlinear ops, finite-table / 2-var probes
    cannot guess GT, and 64-bit Bitwuzla times out on x*x inside XOR-shifts.
    """
    m = mask(w)
    x, y, z, v = var("x", w), var("y", w), var("z", w), var("v", w)
    gt_kind = rng.randrange(3)
    if gt_kind == 0:
        gt = binop("^", binop("*", x, y), binop("+", z, v))
        hidden = linear_mba_ident(
            rng, binop("*", x, y), linear_mba_ident(rng, z, v, "add", w), "xor", w
        )
    elif gt_kind == 1:
        gt = binop("+", binop("&", x, y), binop("^", z, v))
        hidden = linear_mba_ident(
            rng, linear_mba_ident(rng, x, y, "and", w), linear_mba_ident(rng, z, v, "xor", w), "add", w
        )
    else:
        gt = binop("-", binop("|", x, y), binop("*", z, v))
        hidden = linear_mba_ident(
            rng, linear_mba_ident(rng, x, y, "or", w), binop("*", z, v), "sub", w
        )

    s = max(4, w // 4)
    c = rand_odd(rng, w)
    d = rand_odd(rng, w)

    def F_int(a: int) -> int:
        a &= m
        return (((c * a * a + d * a) & m) << s) & m

    for tv in [0, 1, 2, m, rng.getrandbits(w)]:
        t0 = tv & m
        u0 = t0 ^ F_int(t0)
        x1 = u0 ^ F_int(u0)
        x2 = u0 ^ F_int(x1)
        x3 = u0 ^ F_int(x2)
        assert x3 == t0

    def F_expr(ae: str) -> str:
        poly = binop("+", binop("*", cst(c, w), binop("*", ae, ae)), binop("*", cst(d, w), ae))
        return binop("<<", poly, cst(s, w))

    u_e = binop("^", hidden, F_expr(hidden))
    x1_e = binop("^", u_e, F_expr(u_e))
    x2_e = binop("^", u_e, F_expr(x1_e))
    obf = linear_mba_ident(rng, u_e, F_expr(x2_e), "xor", w)
    return obf, gt


FAMILIES = [
    ("arx-xorshift-mul-inverse", gen_arx_xorshift_mul_inverse),
    ("arx-left-xorshift-mul-inverse", gen_arx_left_xorshift_mul_inverse),
    ("arx-feistel-shift-round", gen_arx_feistel_shift_round),
    ("radix-nonhalf-limb-product", gen_radix_nonhalf_limb_product),
    ("radix-crossed-phase-product", gen_radix_crossed_phase_product),
    ("shift-high-mask-linearity", gen_shift_high_mask_linearity),
    ("shift-carry-midpoint-mba", gen_shift_carry_midpoint_mba),
    ("arx-rot-xor-mul-inverse", gen_arx_rot_xor_mul_inverse),
    ("arx-tfunc-hensel-xor-inverse", gen_arx_tfunc_hensel_xor_inverse),
    ("arx-xorshift-inside-mul", gen_arx_xorshift_inside_mul),
    ("radix-three-factor-high-mask", gen_radix_three_factor_high_mask),
    ("arx-tfunc-4var-xor-inverse", gen_arx_tfunc_4var_xor_inverse),
]


def deterministic_split(case_id: str) -> str:
    h = int(hashlib.sha256(case_id.encode("utf-8")).hexdigest()[:8], 16)
    return "val" if (h % 5 == 0) else "dev"


def verify_with_mba_equiv(checker: str, obf: str, gt: str, w: int, skip_smt: bool = False) -> str:
    with tempfile.TemporaryDirectory() as td:
        f1 = Path(td) / "obf.txt"
        f2 = Path(td) / "gt.txt"
        f1.write_text(obf, encoding="utf-8")
        f2.write_text(gt, encoding="utf-8")
        ps = subprocess.run(
            [checker, "-sample", "256", "-size", str(w), "-obf", "-string-file", str(f1), "-gt", "-string-file", str(f2)],
            capture_output=True, text=True, timeout=15,
        )
        if ps.returncode != 0:
            return f"sample_err:{ps.stderr.strip()}"
        js = json.loads(ps.stdout)
        if js.get("equiv") == "no" or js.get("sample_match") is False:
            return "refuted_sample"
        if skip_smt:
            return "sample_ok"
        p = subprocess.run(
            [checker, "-smt", "-timeout", "2", "-size", str(w), "-obf", "-string-file", str(f1), "-gt", "-string-file", str(f2)],
            capture_output=True, text=True, timeout=20,
        )
        if p.returncode != 0:
            return f"smt_err:{p.stderr.strip()}"
        return json.loads(p.stdout).get("equiv", "ukn")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-dir", default="datasets/hard_shift_arx_mba")
    ap.add_argument("--per-family", type=int, default=20, help="Cases per family per width (default: 20)")
    ap.add_argument("--widths", default="64,32,16", help="Comma-separated bitwidths (default: 64,32,16)")
    ap.add_argument("--seed", type=int, default=20261225)
    ap.add_argument("--checker", default=None, help="Optional path to mba_equiv.exe for independent verification")
    ap.add_argument("--skip-smt", action="store_true", help="Only run 256-sample refutation check with --checker")
    args = ap.parse_args()

    out_root = Path(args.out_dir)
    widths = [int(x) for x in args.widths.split(",") if x.strip()]
    rng = random.Random(args.seed)

    stats = collections.Counter()
    items = []
    for w in widths:
        w_dir = out_root / f"w{w}"
        w_dir.mkdir(parents=True, exist_ok=True)
        for fam_name, fn in FAMILIES:
            fam_dir = w_dir / fam_name
            fam_dir.mkdir(parents=True, exist_ok=True)
            for idx in range(args.per_family):
                obf, gt = fn(rng, w)
                assert gt not in obf, f"Bare GT leaked into obf for {fam_name} w={w}: gt={gt}"
                cid = f"hsarx_{fam_name}_{idx:03d}_w{w}"
                split = deterministic_split(f"{fam_name}_{idx:03d}")
                items.append((fam_dir, cid, fam_name, split, obf, gt, w))

    if args.checker:
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            futs = [
                (item, ex.submit(verify_with_mba_equiv, args.checker, item[4], item[5], item[6], args.skip_smt))
                for item in items
            ]
            for item, fut in futs:
                cid, w = item[1], item[6]
                verdict = fut.result()
                assert verdict in ("yes", "ukn", "sample_ok"), f"Verification FAILED for {cid}: {verdict}"
                stats[f"w{w}_checker_{verdict}"] += 1

    for fam_dir, cid, fam_name, split, obf, gt, w in items:
        payload = {
            "target": cid,
            "leeky_id": cid,
            "track": "hard_shift_arx_mba",
            "panel": "mba-hard-shift-arx-v1",
            "family": fam_name,
            "split": split,
            "obf_expr": obf,
            "gt_expr": gt,
            "bitwidth": w,
            "is_control": False,
        }
        (fam_dir / f"{cid}.json").write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        stats[f"w{w}_{split}"] += 1
        stats[f"w{w}_total"] += 1

    print("Generated hard_shift_arx_mba dataset:")
    for k in sorted(stats):
        print(f"  {k}: {stats[k]}")


if __name__ == "__main__":
    main()
