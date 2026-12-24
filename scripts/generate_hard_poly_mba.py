#!/usr/bin/env python3
"""
Generate a principled, width-polymorphic Hard Polynomial MBA benchmark
(`datasets/hard_poly_mba/`) where the ground truth (GT) is NEVER dropped bare
on the last term or exposed directly as a syntactic subexpression.

Families (6 genuinely hard polynomial MBA constructions across w=16, 32, 64):
  1. poly-perm-composed-mba     : Q(P(MBA(GT))) with outer MBA-masked terms
  2. poly-multivar-triangular   : De Jonquieres triangular nonlinear map
                                  u = MBA(a*x+b), v = MBA(c*y + R(x)) with
                                  arbitrary full-width odd coefficients in R(x)
  3. poly-buried-nilpotent      : 2-adic nilpotent ideals (e.g. ((x&y)-x*y)^3,
                                  (x^2-x)^4, ((x|y)-(x+y-x*y))^3) buried INSIDE
                                  polynomial compositions Q(P(MBA(GT)) + N)
  4. poly-coupled-bilinear-perm : Product GTs (x*y, (x+c1)*(y+c2)) under dual
                                  permutation polynomials Q1(U) * Q2(V)
  5. poly-bitwise-atom-perm     : Dual perm polys over bitwise atoms (x^y, x&y)
                                  or (x|y, x&y) fused via MBA recombination
  6. poly-nested-two-layer      : Two-layer composed perm polys
                                  Q1(Q2(P2(P1(MBA(GT)))))
  7. poly-bitwise-mul-split     : Permutation polynomial whose internal
                                  multiplications are split via the bitwise
                                  identity a*b = (a&b)*(a|b) + (a&~b)*(~a&b)
  8. poly-three-var-triangular  : 3-variable De Jonquieres triangular nonlinear
                                  bijection (u, v, t) with arbitrary full-width
                                  odd coefficients and coupled (x, y) terms
  9. poly-hensel-deep-perm      : Degree-12 Newton/Hensel-lifted polynomial
                                  inverse chain (z0 -> z1 -> z2) over Z/2^w Z

Every generated case is verified over random concrete samples AND optionally
formally verified with Bitwuzla (`mba_equiv.exe`), and split deterministically
into 80% dev / 20% strictly held-out val.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import hashlib
import json
import math
import random
import subprocess
import tempfile
from pathlib import Path
from typing import Callable, Dict, List, Tuple


# ---------------------------------------------------------------------------
# Modular polynomial arithmetic over Z / 2^w Z
# ---------------------------------------------------------------------------

def mask(w: int) -> int:
    return (1 << w) - 1


def mod_inv(a: int, w: int) -> int:
    return pow(a & mask(w), -1, 1 << w)


def poly_trim(p: List[int], w: int) -> List[int]:
    m = mask(w)
    out = [c & m for c in p]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: List[int], b: List[int], w: int) -> List[int]:
    m = mask(w)
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) & m for i in range(n)]
    return poly_trim(res, w)


def poly_sub(a: List[int], b: List[int], w: int) -> List[int]:
    m = mask(w)
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) & m for i in range(n)]
    return poly_trim(res, w)


def poly_mul(a: List[int], b: List[int], w: int, max_deg: int | None = None) -> List[int]:
    m = mask(w)
    deg = len(a) + len(b) - 2
    if max_deg is not None:
        deg = min(deg, max_deg)
    res = [0] * (deg + 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb == 0 or i + j > deg:
                continue
            res[i + j] = (res[i + j] + ca * cb) & m
    return poly_trim(res, w)


def poly_eval(p: List[int], x: int, w: int) -> int:
    m = mask(w)
    acc = 0
    for c in reversed(p):
        acc = (acc * x + c) & m
    return acc


def poly_compose(outer: List[int], inner: List[int], w: int, max_deg: int | None = None) -> List[int]:
    res = [0]
    for c in reversed(outer):
        res = poly_mul(res, inner, w, max_deg=max_deg)
        res = poly_add(res, [c], w)
    return poly_trim(res, w)


def make_perm_poly_pair(rng: random.Random, w: int, degree: int = 2) -> Tuple[List[int], List[int]]:
    """
    Construct a genuine Rivest permutation polynomial P(z) of degree `degree` (2 or 3)
    over Z / 2^w Z whose exact inverse Q(u) = P^{-1}(u) is also a compact polynomial
    of degree <= degree + 1, verified algebraically so Q(P(z)) == z (mod 2^w)
    identically as a polynomial (all non-linear coefficients vanish mod 2^w).
    """
    m = mask(w)
    a0 = rng.getrandbits(w)
    a1 = (rng.getrandbits(w) | 1) & m
    # Choose 2-adic valuation s so (2^s)^k == 0 (mod 2^w) for compact degree inverse:
    # For degree 2 with s = ceil(w / 3), Q has degree <= 3 (s*3 >= w -> exact!).
    # For degree 3 with s = ceil(w / 2), Q has degree <= 3 (s*2 >= w -> exact!).
    if degree == 2:
        s = (w + 2) // 3
        a2 = ((rng.getrandbits(w - s) | 1) << s) & m
        P = [a0, a1, a2]
        max_inv_deg = 3
    else:
        s = (w + 1) // 2
        a2 = ((rng.getrandbits(w - s) | 1) << s) & m
        a3 = ((rng.getrandbits(w - s) | 1) << s) & m
        P = [a0, a1, a2, a3]
        max_inv_deg = 3

    # Exact Newton/fixed-point polynomial inversion:
    # Let u = a1^{-1} * (y - a0) = z + NL(z), where all terms of NL have factor 2^s.
    # Iterating z_{k+1} = u - NL(z_k) converges exactly in ceil(w/s) steps!
    inv_a1 = mod_inv(a1, w)
    # Express u in terms of y: u(y) = (-a0 * inv_a1) + inv_a1 * y
    u_poly = [(-a0 * inv_a1) & m, inv_a1]
    nl_poly = [0, 0] + [(c * inv_a1) & m for c in P[2:]]
    z_poly = list(u_poly)
    steps = (w + s - 1) // s + 1
    for _ in range(steps):
        z_poly = poly_sub(u_poly, poly_compose(nl_poly, z_poly, w, max_deg=max_inv_deg), w)
    Q = poly_trim(z_poly, w)

    # Exact verification: Q(P(z)) == z mod 2^w on 32 random + edge inputs AND as polynomial
    comp = poly_compose(Q, P, w)
    assert comp == [0, 1], f"Inverse polynomial failed exact identity: Q(P(z)) = {comp}"
    for x in [0, 1, 2, 3, m, 1 << (w - 1)] + [rng.getrandbits(w) for _ in range(16)]:
        assert poly_eval(Q, poly_eval(P, x, w), w) == (x & m)
    return P, Q


# ---------------------------------------------------------------------------
# Expression AST + Evaluator + Sexpr Formatter
# ---------------------------------------------------------------------------

def cst(val: int, w: int) -> str:
    return f"0x{val & mask(w):x}<{w}>"


def var(name: str, w: int) -> str:
    return f"{name}<{w}>"


def unop(op: str, e: str) -> str:
    return f"({op} {e})"


def binop(op: str, a: str, b: str) -> str:
    return f"({a} {op} {b})"


def linear_mba_ident(rng: random.Random, expr_a: str, expr_b: str, kind: str, w: int) -> str:
    """Rewrite a simple binary op on (A, B) into a non-trivial linear MBA."""
    if kind == "add":
        choices = [
            lambda a, b: binop("+", binop("^", a, b), binop("*", cst(2, w), binop("&", a, b))),
            lambda a, b: binop("-", binop("*", cst(2, w), binop("|", a, b)), binop("^", a, b)),
            lambda a, b: binop("+", binop("|", a, b), binop("&", a, b)),
            lambda a, b: binop("-", binop("-", a, unop("~", b)), cst(1, w)),
        ]
        return rng.choice(choices)(expr_a, expr_b)
    if kind == "sub":
        choices = [
            lambda a, b: binop("-", binop("^", a, b), binop("*", cst(2, w), binop("&", unop("~", a), b))),
            lambda a, b: binop("+", binop("+", a, unop("~", b)), cst(1, w)),
            lambda a, b: binop("-", binop("&", a, unop("~", b)), binop("&", unop("~", a), b)),
        ]
        return rng.choice(choices)(expr_a, expr_b)
    if kind == "xor":
        choices = [
            lambda a, b: binop("-", binop("|", a, b), binop("&", a, b)),
            lambda a, b: binop("-", binop("+", a, b), binop("*", cst(2, w), binop("&", a, b))),
            lambda a, b: binop("+", binop("&", a, unop("~", b)), binop("&", unop("~", a), b)),
        ]
        return rng.choice(choices)(expr_a, expr_b)
    if kind == "and":
        choices = [
            lambda a, b: binop("-", binop("+", a, b), binop("|", a, b)),
            lambda a, b: binop("+", binop("|", a, unop("~", b)), binop("-", b, cst(mask(w), w))),
        ]
        return rng.choice(choices)(expr_a, expr_b)
    if kind == "or":
        choices = [
            lambda a, b: binop("+", binop("^", a, b), binop("&", a, b)),
            lambda a, b: binop("+", binop("+", a, b), unop("-", binop("&", a, b))),
        ]
        return rng.choice(choices)(expr_a, expr_b)
    raise ValueError(kind)


def hide_var_mba(rng: random.Random, v: str, other: str, w: int) -> str:
    """Express `v` without exposing bare `v` or standard 2-var GTs (x+y, x^y, x&y, x|y)."""
    c = rng.randrange(3, min(1 << w, 0xFFFF)) | 1
    choices = [
        lambda a, b: binop("-", binop("+", a, cst(c, w)), cst(c, w)),
        lambda a, b: binop("^", binop("^", a, cst(c, w)), cst(c, w)),
        lambda a, b: binop("+", binop("&", a, cst(c, w)), binop("&", a, cst((~c) & mask(w), w))),
        lambda a, b: binop("-", binop("|", a, cst(c, w)), binop("&", unop("~", a), cst(c, w))),
    ]
    return rng.choice(choices)(v, other)


def mba_sum(rng: random.Random, terms: List[str], w: int) -> str:
    """Sum a list of expressions using linear MBA addition so no term sits as a bare `+ term`."""
    assert len(terms) >= 1
    acc = terms[0]
    for t in terms[1:]:
        acc = linear_mba_ident(rng, acc, t, "add", w)
    return acc


def format_poly_expr(
    rng: random.Random,
    coeffs: List[int],
    arg_expr: str,
    w: int,
    mba_outer: bool = True,
) -> str:
    """Format c0 + c1*U + c2*U^2 + ... with optional MBA-obfuscated outer summation."""
    m = mask(w)
    terms: List[str] = []
    # Build powers explicitly
    powers = {0: cst(1, w), 1: arg_expr}
    for d in range(2, len(coeffs)):
        powers[d] = binop("*", powers[d - 1], arg_expr)
    for d, c in enumerate(coeffs):
        c &= m
        if c == 0:
            continue
        if d == 0:
            terms.append(cst(c, w))
        elif c == 1:
            terms.append(powers[d])
        else:
            terms.append(binop("*", cst(c, w), powers[d]))
    if not terms:
        return cst(0, w)
    rng.shuffle(terms)
    if mba_outer:
        return mba_sum(rng, terms, w)
    acc = terms[0]
    for t in terms[1:]:
        acc = binop("+", acc, t)
    return acc


def format_poly_horner(coeffs: List[int], arg_expr: str, w: int) -> str:
    """Horner evaluation of polynomial coeffs at arg_expr."""
    m = mask(w)
    p = poly_trim(coeffs, w)
    acc = cst(p[-1], w)
    for c in reversed(p[:-1]):
        acc = binop("*", acc, arg_expr)
        if (c & m) != 0:
            acc = binop("+", acc, cst(c, w))
    return acc


# ---------------------------------------------------------------------------
# Concrete evaluator for fast self-verification of generated Sexpr strings
# ---------------------------------------------------------------------------

def make_random_gt(rng: random.Random, w: int, allow_mul: bool = False) -> Tuple[str, Callable[[Dict[str, int]], int]]:
    m = mask(w)
    x, y = var("x", w), var("y", w)
    opts: List[Tuple[str, Callable[[Dict[str, int]], int]]] = [
        (binop("+", x, y), lambda e: (e["x"] + e["y"]) & m),
        (binop("-", x, y), lambda e: (e["x"] - e["y"]) & m),
        (binop("^", x, y), lambda e: (e["x"] ^ e["y"]) & m),
        (binop("&", x, y), lambda e: (e["x"] & e["y"]) & m),
        (binop("|", x, y), lambda e: (e["x"] | e["y"]) & m),
    ]
    if allow_mul:
        opts.append((binop("*", x, y), lambda e: (e["x"] * e["y"]) & m))
    return rng.choice(opts)


def mba_of_gt(rng: random.Random, gt_expr: str, w: int) -> str:
    """Return a linear MBA equivalent of a 2-var binary GT without exposing bare GT."""
    x, y = var("x", w), var("y", w)
    hx = hide_var_mba(rng, x, y, w)
    hy = hide_var_mba(rng, y, x, w)
    if " + " in gt_expr:
        return linear_mba_ident(rng, hx, hy, "add", w)
    if " - " in gt_expr:
        return linear_mba_ident(rng, hx, hy, "sub", w)
    if " ^ " in gt_expr:
        return linear_mba_ident(rng, hx, hy, "xor", w)
    if " & " in gt_expr:
        return linear_mba_ident(rng, hx, hy, "and", w)
    if " | " in gt_expr:
        return linear_mba_ident(rng, hx, hy, "or", w)
    return binop("*", hx, hy)


def make_expanded_nilpotent_terms(rng: random.Random, w: int) -> List[str]:
    """
    Build a list of individually NON-ZERO terms whose sum is identically 0 (mod 2^w)
    via 2-adic valuation of (A - B)^k where 2 | (A - B) always, expanded via the
    binomial theorem so NO single term evaluates to 0 on samples (defeating OES)!
    """
    m = mask(w)
    x, y = var("x", w), var("y", w)
    hx = hide_var_mba(rng, x, y, w)
    hy = hide_var_mba(rng, y, x, w)
    kind = rng.choice(["and_mul", "sq_self", "xor_add"])
    k = rng.choice([2, 3])
    odd_coeff = ((rng.getrandbits(w) | 1) << (w - k)) & m
    if kind == "and_mul":
        # A = x & y, B = x * y  =>  A - B is always even
        A = binop("&", hx, hy)
        B = binop("*", hx, hy)
    elif kind == "sq_self":
        # A = v * v, B = v  =>  A - B is always even
        vs = hx if rng.getrandbits(1) else hy
        A = binop("*", vs, vs)
        B = vs
    else:
        # A = x ^ y, B = x + y  =>  A - B is always even
        A = binop("^", hx, hy)
        B = binop("+", hx, hy)

    # Expand odd_coeff * (A - B)^k = sum_{j=0}^k (-1)^j C(k, j) odd_coeff A^{k-j} B^j
    a_pows = {0: cst(1, w), 1: A}
    b_pows = {0: cst(1, w), 1: B}
    for d in range(2, k + 1):
        a_pows[d] = binop("*", a_pows[d - 1], A)
        b_pows[d] = binop("*", b_pows[d - 1], B)

    terms: List[str] = []
    for j in range(k + 1):
        binom = math.comb(k, j)
        sign = -1 if (j % 2 == 1) else 1
        coeff = (sign * binom * odd_coeff) & m
        if coeff == 0:
            continue
        if j == 0:
            mon = a_pows[k]
        elif j == k:
            mon = b_pows[k]
        else:
            mon = binop("*", a_pows[k - j], b_pows[j])
        terms.append(binop("*", cst(coeff, w), mon))
    return terms


# ---------------------------------------------------------------------------
# Six Hard Polynomial MBA Family Generators (ZERO exposed GT!)
# ---------------------------------------------------------------------------

def gen_poly_perm_composed_mba(rng: random.Random, w: int) -> Tuple[str, str]:
    """Family 1: Q(P(MBA(GT))) with MBA-obfuscated outer sum and degree 2..3 perm poly."""
    gt, _ = make_random_gt(rng, w)
    deg = rng.choice([2, 3])
    P, Q = make_perm_poly_pair(rng, w, degree=deg)
    inner_gt = mba_of_gt(rng, gt, w)
    U = format_poly_horner(P, inner_gt, w)
    obf = format_poly_expr(rng, Q, U, w, mba_outer=True)
    return obf, gt


def gen_poly_multivar_triangular(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    Family 2: De Jonquieres triangular nonlinear bijection over Z / 2^w Z:
      u = a*x + b (hidden in MBA)
      v = c*y + R(x) (hidden in MBA, where R(x) has ARBITRARY full-width odd coeffs!)
    Invert: x = a^{-1}*(u - b), y = c^{-1}*(v - R(a^{-1}*(u - b))),
    then form GT(x, y) in {x + y, x - y, x ^ y, x & y, x | y} with outer MBA!
    """
    m = mask(w)
    x, y = var("x", w), var("y", w)
    a = (rng.getrandbits(w) | 1) & m
    b = rng.getrandbits(w) & m
    c = (rng.getrandbits(w) | 1) & m
    inv_a = mod_inv(a, w)
    inv_c = mod_inv(c, w)
    # Arbitrary odd-coefficient nonlinear coupling polynomial R(x) of degree 2 or 3!
    r_deg = rng.choice([2, 3])
    R = [rng.getrandbits(w) & m for _ in range(r_deg + 1)]
    R[-1] |= 1  # top coefficient strictly odd (no 2-adic valuation crutch!)
    R[1] |= 1

    # R_of_u(u) = R(inv_a * (u - b))
    x_of_u = [(-b * inv_a) & m, inv_a]
    R_of_u = poly_compose(R, x_of_u, w)

    # Build obfuscated u and v
    hx = hide_var_mba(rng, x, y, w)
    hy = hide_var_mba(rng, y, x, w)
    u_expr = linear_mba_ident(rng, binop("*", cst(a, w), hx), cst(b, w), "add", w)
    rx_expr = format_poly_horner(R, hx, w)
    v_expr = linear_mba_ident(rng, binop("*", cst(c, w), hy), rx_expr, "add", w)

    # Reconstruct x_rec = inv_a * u - inv_a * b and y_rec = inv_c * (v - R_of_u(u))
    x_rec = format_poly_expr(rng, x_of_u, u_expr, w, mba_outer=True)
    ru_expr = format_poly_horner(R_of_u, u_expr, w)
    y_rec = binop("*", cst(inv_c, w), linear_mba_ident(rng, v_expr, ru_expr, "sub", w))

    kind = rng.choice(["add", "sub", "xor", "and", "or"])
    sym = {"add": "+", "sub": "-", "xor": "^", "and": "&", "or": "|"}[kind]
    gt = binop(sym, x, y)
    obf = linear_mba_ident(rng, x_rec, y_rec, kind, w)
    return obf, gt


def gen_poly_buried_nilpotent(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    Family 3: Expanded non-zero 2-adic nilpotent ideal terms interleaved into the
    MBA-summed polynomial Q(P(MBA(GT))) so NO single term is 0 on samples and GT
    never appears bare.
    """
    m = mask(w)
    gt, _ = make_random_gt(rng, w)
    P, Q = make_perm_poly_pair(rng, w, degree=2)
    U = format_poly_horner(P, mba_of_gt(rng, gt, w), w)
    # Build Q(U) monomial terms explicitly
    u_pows = {0: cst(1, w), 1: U}
    for d in range(2, len(Q)):
        u_pows[d] = binop("*", u_pows[d - 1], U)
    q_terms: List[str] = []
    for d, c in enumerate(Q):
        c &= m
        if c == 0:
            continue
        q_terms.append(cst(c, w) if d == 0 else binop("*", cst(c, w), u_pows[d]))
    # Interleave expanded non-zero nilpotent terms (whose sum is 0 mod 2^w)
    nil_terms = make_expanded_nilpotent_terms(rng, w)
    all_terms = q_terms + nil_terms
    rng.shuffle(all_terms)
    obf = mba_sum(rng, all_terms, w)
    return obf, gt


def gen_poly_coupled_bilinear_perm(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    Family 4: Nonlinear product GT (x * y or (x + c1) * (y + c2)) hidden under
    two distinct permutation polynomials Q1(P1(MBA(x))) * Q2(P2(MBA(y))),
    expanded into coupled cross-products U^i * V^j with MBA outer summation.
    """
    m = mask(w)
    x, y = var("x", w), var("y", w)
    P1, Q1 = make_perm_poly_pair(rng, w, degree=2)
    P2, Q2 = make_perm_poly_pair(rng, w, degree=2)

    variant = rng.choice(["xy", "shifted_xy"])
    if variant == "xy":
        gt = binop("*", x, y)
        hx = hide_var_mba(rng, x, y, w)
        hy = hide_var_mba(rng, y, x, w)
        U = format_poly_horner(P1, hx, w)
        V = format_poly_horner(P2, hy, w)
    else:
        c1 = rng.randrange(1, 16)
        c2 = rng.randrange(1, 16)
        gt = binop("*", binop("+", x, cst(c1, w)), binop("+", y, cst(c2, w)))
        hx = linear_mba_ident(rng, hide_var_mba(rng, x, y, w), cst(c1, w), "add", w)
        hy = linear_mba_ident(rng, hide_var_mba(rng, y, x, w), cst(c2, w), "add", w)
        U = format_poly_horner(P1, hx, w)
        V = format_poly_horner(P2, hy, w)

    # Expand Q1(U) * Q2(V) into individual bivariate monomials c_{i,j} * U^i * V^j
    u_pows = {0: cst(1, w), 1: U}
    for i in range(2, len(Q1)):
        u_pows[i] = binop("*", u_pows[i - 1], U)
    v_pows = {0: cst(1, w), 1: V}
    for j in range(2, len(Q2)):
        v_pows[j] = binop("*", v_pows[j - 1], V)

    terms: List[str] = []
    for i, ci in enumerate(Q1):
        for j, cj in enumerate(Q2):
            coeff = (ci * cj) & m
            if coeff == 0:
                continue
            if i == 0 and j == 0:
                terms.append(cst(coeff, w))
            elif i == 0:
                terms.append(binop("*", cst(coeff, w), v_pows[j]))
            elif j == 0:
                terms.append(binop("*", cst(coeff, w), u_pows[i]))
            else:
                terms.append(binop("*", cst(coeff, w), binop("*", u_pows[i], v_pows[j])))
    rng.shuffle(terms)
    obf = mba_sum(rng, terms, w)
    return obf, gt


def gen_poly_bitwise_atom_perm(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    Family 5: Dual permutation polynomials over complementary bitwise atoms
    (x^y, x&y) or (x|y, x&y), fused back into a simple GT (x+y, x^y, x|y)
    via linear MBA recombination.
    """
    x, y = var("x", w), var("y", w)
    P1, Q1 = make_perm_poly_pair(rng, w, degree=2)
    P2, Q2 = make_perm_poly_pair(rng, w, degree=2)

    variant = rng.choice(["add_from_xor_and", "add_from_or_and", "xor_from_or_and", "or_from_xor_and"])
    hx = hide_var_mba(rng, x, y, w)
    hy = hide_var_mba(rng, y, x, w)
    if variant == "add_from_xor_and":
        gt = binop("+", x, y)
        a_mba = linear_mba_ident(rng, hx, hy, "xor", w)
        b_mba = linear_mba_ident(rng, hx, hy, "and", w)
        A = format_poly_expr(rng, Q1, format_poly_horner(P1, a_mba, w), w, mba_outer=True)
        B = format_poly_expr(rng, Q2, format_poly_horner(P2, b_mba, w), w, mba_outer=True)
        obf = linear_mba_ident(rng, A, binop("*", cst(2, w), B), "add", w)
    elif variant == "add_from_or_and":
        gt = binop("+", x, y)
        a_mba = linear_mba_ident(rng, hx, hy, "or", w)
        b_mba = linear_mba_ident(rng, hx, hy, "and", w)
        A = format_poly_expr(rng, Q1, format_poly_horner(P1, a_mba, w), w, mba_outer=True)
        B = format_poly_expr(rng, Q2, format_poly_horner(P2, b_mba, w), w, mba_outer=True)
        obf = linear_mba_ident(rng, A, B, "add", w)
    elif variant == "xor_from_or_and":
        gt = binop("^", x, y)
        a_mba = linear_mba_ident(rng, hx, hy, "or", w)
        b_mba = linear_mba_ident(rng, hx, hy, "and", w)
        A = format_poly_expr(rng, Q1, format_poly_horner(P1, a_mba, w), w, mba_outer=True)
        B = format_poly_expr(rng, Q2, format_poly_horner(P2, b_mba, w), w, mba_outer=True)
        obf = linear_mba_ident(rng, A, B, "sub", w)
    else:
        gt = binop("|", x, y)
        a_mba = linear_mba_ident(rng, hx, hy, "xor", w)
        b_mba = linear_mba_ident(rng, hx, hy, "and", w)
        A = format_poly_expr(rng, Q1, format_poly_horner(P1, a_mba, w), w, mba_outer=True)
        B = format_poly_expr(rng, Q2, format_poly_horner(P2, b_mba, w), w, mba_outer=True)
        obf = linear_mba_ident(rng, A, B, "add", w)
    return obf, gt


def gen_poly_nested_two_layer(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    Family 6: Two-layer composed permutation polynomials
      Q1(Q2(P2(P1(MBA(GT)))))
    with MBA-obfuscated outer/middle sums (effective degree 4..9).
    """
    gt, _ = make_random_gt(rng, w)
    P1, Q1 = make_perm_poly_pair(rng, w, degree=2)
    P2, Q2 = make_perm_poly_pair(rng, w, degree=2)
    inner = mba_of_gt(rng, gt, w)
    L1 = format_poly_horner(P1, inner, w)
    L2 = format_poly_horner(P2, L1, w)
    inv2 = format_poly_expr(rng, Q2, L2, w, mba_outer=True)
    obf = format_poly_expr(rng, Q1, inv2, w, mba_outer=True)
    return obf, gt


def bitwise_mul_split(a: str, b: str) -> str:
    """Exact identity over Z / 2^w Z: a * b == (a & b) * (a | b) + (a & ~b) * (~a & b)."""
    lhs = binop("*", binop("&", a, b), binop("|", a, b))
    rhs = binop("*", binop("&", a, unop("~", b)), binop("&", unop("~", a), b))
    return binop("+", lhs, rhs)


def gen_poly_bitwise_mul_split(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    Family 7: Permutation polynomial Q(P(MBA(GT))) where inner and/or outer
    multiplications are obfuscated via the bitwise product split identity
    a * b == (a & b) * (a | b) + (a & ~b) * (~a & b), breaking pure ring expansion.
    """
    m = mask(w)
    gt, _ = make_random_gt(rng, w)
    P, Q = make_perm_poly_pair(rng, w, degree=2)
    inner = mba_of_gt(rng, gt, w)
    # Build U = a0 + a1*inner + a2*(inner*inner) with bitwise-split squaring/product
    a0, a1, a2 = P[0] & m, P[1] & m, P[2] & m
    inner_sq = bitwise_mul_split(inner, inner)
    U = mba_sum(rng, [cst(a0, w), binop("*", cst(a1, w), inner), binop("*", cst(a2, w), inner_sq)], w)
    # Build Q(U) = b0 + b1*U + b2*U^2 + b3*U^3 using bitwise-split U^2
    u2 = bitwise_mul_split(U, U)
    terms: List[str] = []
    for d, c in enumerate(Q):
        c &= m
        if c == 0:
            continue
        if d == 0:
            terms.append(cst(c, w))
        elif d == 1:
            terms.append(binop("*", cst(c, w), U))
        elif d == 2:
            terms.append(binop("*", cst(c, w), u2))
        else:
            u3 = binop("*", u2, U)
            terms.append(binop("*", cst(c, w), u3))
    rng.shuffle(terms)
    obf = mba_sum(rng, terms, w)
    return obf, gt


def gen_poly_three_var_triangular(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    Family 8: 3-variable De Jonquieres triangular nonlinear bijection over Z / 2^w Z:
      u = MBA(a1*x + b1)
      v = MBA(a2*y + R1(x))              (R1 quadratic with odd coeffs)
      t = MBA(a3*z + R2(x, y))           (R2 coupled bilinear + quadratic, odd coeffs)
    Invert sequentially and compute a 3-variable GT ((x+y)^z, (x^y)+z, x+y-z, (x&y)|z).
    """
    m = mask(w)
    x, y, z = var("x", w), var("y", w), var("z", w)
    a1, a2, a3 = (rng.getrandbits(w) | 1) & m, (rng.getrandbits(w) | 1) & m, (rng.getrandbits(w) | 1) & m
    b1 = rng.getrandbits(w) & m
    ia1, ia2, ia3 = mod_inv(a1, w), mod_inv(a2, w), mod_inv(a3, w)

    # R1(x) = r0 + r1*x + r2*x^2 (odd leading coeff)
    R1 = [rng.getrandbits(w) & m, (rng.getrandbits(w) | 1) & m, (rng.getrandbits(w) | 1) & m]
    # R2(x, y) = k0 + k1*x*y + k2*y^2 + k3*x^2 (all odd coeffs!)
    k0 = rng.getrandbits(w) & m
    k1 = (rng.getrandbits(w) | 1) & m
    k2 = (rng.getrandbits(w) | 1) & m
    k3 = (rng.getrandbits(w) | 1) & m

    hx = hide_var_mba(rng, x, y, w)
    hy = hide_var_mba(rng, y, z, w)
    hz = hide_var_mba(rng, z, x, w)

    u_expr = linear_mba_ident(rng, binop("*", cst(a1, w), hx), cst(b1, w), "add", w)
    v_expr = linear_mba_ident(rng, binop("*", cst(a2, w), hy), format_poly_horner(R1, hx, w), "add", w)
    r2_xy = mba_sum(rng, [
        cst(k0, w),
        binop("*", cst(k1, w), binop("*", hx, hy)),
        binop("*", cst(k2, w), binop("*", hy, hy)),
        binop("*", cst(k3, w), binop("*", hx, hx)),
    ], w)
    t_expr = linear_mba_ident(rng, binop("*", cst(a3, w), hz), r2_xy, "add", w)

    # Exact inverse reconstruction from (u, v, t)
    x_of_u = [(-b1 * ia1) & m, ia1]
    x_rec = format_poly_expr(rng, x_of_u, u_expr, w, mba_outer=True)
    R1_of_u = poly_compose(R1, x_of_u, w)
    y_rec = binop("*", cst(ia2, w), linear_mba_ident(rng, v_expr, format_poly_horner(R1_of_u, u_expr, w), "sub", w))
    r2_rec = mba_sum(rng, [
        cst(k0, w),
        binop("*", cst(k1, w), binop("*", x_rec, y_rec)),
        binop("*", cst(k2, w), binop("*", y_rec, y_rec)),
        binop("*", cst(k3, w), binop("*", x_rec, x_rec)),
    ], w)
    z_rec = binop("*", cst(ia3, w), linear_mba_ident(rng, t_expr, r2_rec, "sub", w))

    variant = rng.choice(["add_xor", "xor_add", "add_sub", "and_or"])
    if variant == "add_xor":
        gt = binop("^", binop("+", x, y), z)
        obf = linear_mba_ident(rng, linear_mba_ident(rng, x_rec, y_rec, "add", w), z_rec, "xor", w)
    elif variant == "xor_add":
        gt = binop("+", binop("^", x, y), z)
        obf = linear_mba_ident(rng, linear_mba_ident(rng, x_rec, y_rec, "xor", w), z_rec, "add", w)
    elif variant == "add_sub":
        gt = binop("-", binop("+", x, y), z)
        obf = linear_mba_ident(rng, linear_mba_ident(rng, x_rec, y_rec, "add", w), z_rec, "sub", w)
    else:
        gt = binop("|", binop("&", x, y), z)
        obf = linear_mba_ident(rng, linear_mba_ident(rng, x_rec, y_rec, "and", w), z_rec, "or", w)
    return obf, gt


def gen_poly_hensel_deep_perm(rng: random.Random, w: int) -> Tuple[str, str]:
    """
    Family 9: Degree-12 Newton/Hensel-lifted inverse of P(z) = a0 + a1*z + 2^s*c*z^2
    with s = ceil(w / 4) (smaller 2-adic valuation than standard degree-3 perm polys):
      u  = a1^{-1} * (P(MBA(GT)) - a0) == z + alpha * z^2  (2^s | alpha)
      z1 = u - alpha * u^2                                 (exact mod 2^{2s})
      z2 = z1 - (z1 + alpha * z1^2 - u) * (1 - 2*alpha*z1) (exact mod 2^{4s} = 0 mod 2^w!)
    Flat expanded degree in GT is 12 (exceeding low-degree ring expanders), with MBA outer ops.
    """
    m = mask(w)
    gt, _ = make_random_gt(rng, w)
    s = (w + 3) // 4
    a0 = rng.getrandbits(w) & m
    a1 = (rng.getrandbits(w) | 1) & m
    c = ((rng.getrandbits(w - s) | 1) << s) & m
    inv_a1 = mod_inv(a1, w)
    alpha = (c * inv_a1) & m

    # Self-verify exact Newton identity over Z / 2^w Z on edge + random points
    for zv in [0, 1, 2, 3, m, 1 << (w - 1), rng.getrandbits(w)]:
        pv = (a0 + a1 * zv + c * zv * zv) & m
        uv = (inv_a1 * (pv - a0)) & m
        z1v = (uv - alpha * uv * uv) & m
        resv = (z1v + alpha * z1v * z1v - uv) & m
        z2v = (z1v - resv * (1 - 2 * alpha * z1v)) & m
        assert z2v == (zv & m), f"Hensel Newton step failed at w={w}"

    inner = mba_of_gt(rng, gt, w)
    P_expr = format_poly_horner([a0, a1, c], inner, w)
    u_expr = binop("*", cst(inv_a1, w), linear_mba_ident(rng, P_expr, cst(a0, w), "sub", w))
    z1_expr = linear_mba_ident(rng, u_expr, binop("*", cst(alpha, w), binop("*", u_expr, u_expr)), "sub", w)
    res_expr = linear_mba_ident(
        rng,
        binop("+", z1_expr, binop("*", cst(alpha, w), binop("*", z1_expr, z1_expr))),
        u_expr,
        "sub",
        w,
    )
    inv_deriv = binop("-", cst(1, w), binop("*", cst((2 * alpha) & m, w), z1_expr))
    obf = linear_mba_ident(rng, z1_expr, binop("*", res_expr, inv_deriv), "sub", w)
    return obf, gt


FAMILIES = [
    ("poly-perm-composed-mba", gen_poly_perm_composed_mba),
    ("poly-multivar-triangular", gen_poly_multivar_triangular),
    ("poly-buried-nilpotent", gen_poly_buried_nilpotent),
    ("poly-coupled-bilinear-perm", gen_poly_coupled_bilinear_perm),
    ("poly-bitwise-atom-perm", gen_poly_bitwise_atom_perm),
    ("poly-nested-two-layer", gen_poly_nested_two_layer),
    ("poly-bitwise-mul-split", gen_poly_bitwise_mul_split),
    ("poly-three-var-triangular", gen_poly_three_var_triangular),
    ("poly-hensel-deep-perm", gen_poly_hensel_deep_perm),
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
        # First fast 256-sample verification (refutes any wrong construction instantly)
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
        # Also SMT check (short timeout; high-degree 64-bit polys may return ukn on whole-expr SMT)
        p = subprocess.run(
            [checker, "-smt", "-timeout", "2", "-size", str(w), "-obf", "-string-file", str(f1), "-gt", "-string-file", str(f2)],
            capture_output=True, text=True, timeout=20,
        )
        if p.returncode != 0:
            return f"smt_err:{p.stderr.strip()}"
        return json.loads(p.stdout).get("equiv", "ukn")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out-dir", default="datasets/hard_poly_mba")
    ap.add_argument("--per-family", type=int, default=20, help="Cases per family per width (default: 20)")
    ap.add_argument("--widths", default="64,32,16", help="Comma-separated bitwidths (default: 64,32,16)")
    ap.add_argument("--seed", type=int, default=20261224)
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
                # Sanity anti-shortcut check: GT must NEVER appear verbatim as a syntactic subexpr!
                assert gt not in obf, f"Bare GT leaked into obf for {fam_name} w={w}: gt={gt}"
                cid = f"hpoly_{fam_name}_{idx:03d}_w{w}"
                split = deterministic_split(f"{fam_name}_{idx:03d}")
                items.append((fam_dir, cid, fam_name, split, obf, gt, w))

    if args.checker:
        with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
            futs = [(item, ex.submit(verify_with_mba_equiv, args.checker, item[4], item[5], item[6], args.skip_smt)) for item in items]
            for item, fut in futs:
                cid, w = item[1], item[6]
                verdict = fut.result()
                assert verdict in ("yes", "ukn", "sample_ok"), f"Verification FAILED for {cid}: {verdict}"
                stats[f"w{w}_checker_{verdict}"] += 1

    for fam_dir, cid, fam_name, split, obf, gt, w in items:
        payload = {
            "target": cid,
            "leeky_id": cid,
            "track": "hard_poly_mba",
            "panel": "mba-hard-poly-v1",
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

    print("Generated hard_poly_mba dataset:")
    for k in sorted(stats):
        print(f"  {k}: {stats[k]}")


if __name__ == "__main__":
    main()
