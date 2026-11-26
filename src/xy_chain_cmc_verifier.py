"""
XY-CMC-NEEL-CERT-1.0 — AST-Audited Zero-Float Exact Rational Verifier for:
  Mode 1: Symmetric CMC polyhedron duality, BSA lower bound & Corollary 1 local-noise decomposition;
  Mode 2: Exact 4-qubit Néel-state singlet optimality, secular dominance & exact cubic E_G enclosure;
  Mode 3: Exact 4-qubit periodic XX chain thermodynamics via H^5 - 12 H^3 + 32 H = 0 & rational Taylor bounds;
  Mode 4: Zero-float exact rational LDL^T + Gershgorin proof of thermal PPT-bound entanglement across all 7 bipartitions.

All arithmetic is strictly integer (`int`) and exact rational (`fractions.Fraction`).
No floating-point literals, float()/complex() casts, true-division '/', '**', or float libraries are permitted.

Author: Lluis Eriksson (with Google Antigravity assistance).
License: MIT.
"""

from __future__ import annotations

import ast
import hashlib
import json
import pathlib
from fractions import Fraction
from typing import Any


# ---------------------------------------------------------------------------
# Strict Type & AST Zero-Float Guards
# ---------------------------------------------------------------------------

def _is_strict_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def _req_int(obj: dict[str, Any], key: str) -> int:
    if key not in obj or not _is_strict_int(obj[key]):
        raise ValueError(f"Expected strict int for '{key}', got {obj.get(key)!r}")
    return obj[key]


def _req_bool(obj: dict[str, Any], key: str) -> bool:
    if key not in obj or not isinstance(obj[key], bool):
        raise ValueError(f"Expected strict bool for '{key}', got {obj.get(key)!r}")
    return obj[key]


def _parse_frac(spec: Any, label: str) -> Fraction:
    if not isinstance(spec, list) or len(spec) != 2:
        raise ValueError(f"{label}: expected [num, den] list")
    num, den = spec
    if not (_is_strict_int(num) and _is_strict_int(den)) or den <= 0:
        raise ValueError(f"{label}: invalid rational pair {spec!r}")
    f = Fraction(num, den)
    if f.numerator != num or f.denominator != den:
        raise ValueError(f"{label}: {num}/{den} is not in lowest terms")
    return f


def _parse_vec3(spec: Any, label: str) -> tuple[Fraction, Fraction, Fraction]:
    if not isinstance(spec, list) or len(spec) != 3:
        raise ValueError(f"{label}: expected 3-component rational vector")
    return (_parse_frac(spec[0], f"{label}[0]"),
            _parse_frac(spec[1], f"{label}[1]"),
            _parse_frac(spec[2], f"{label}[2]"))


def audit_zero_float_ast(py_path: pathlib.Path) -> tuple[bool, list[str]]:
    """Verify a Python source file contains zero float/complex literals, float(), '/', '**', or float libs."""
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(py_path))
    violations: list[str] = []
    banned_imports = {"math", "cmath", "numpy", "scipy", "decimal", "statistics", "random"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex", "eval", "exec"}:
                violations.append(f"line {node.lineno}: call to {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {
                "fromhex", "as_integer_ratio", "from_float", "from_decimal"
            }:
                violations.append(f"line {node.lineno}: float method {node.func.attr}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: true-division '/' banned (use '//' or Fraction)")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            violations.append(f"line {node.lineno}: '**' banned (use integer power helper)")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            violations.append(f"line {node.lineno}: augmented '/=' or '**=' banned")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_imports:
                    violations.append(f"line {node.lineno}: banned import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_imports:
                violations.append(f"line {node.lineno}: banned import-from '{node.module}'")
    return (len(violations) == 0, violations)


# ---------------------------------------------------------------------------
# Exact Integer / Rational Algebra Helpers
# ---------------------------------------------------------------------------

def frac_pow(x: Fraction, e: int) -> Fraction:
    if not _is_strict_int(e) or e < 0:
        raise ValueError(f"Exponent must be nonnegative int, got {e!r}")
    res = Fraction(1, 1)
    base = x
    k = e
    while k > 0:
        if k & 1:
            res = res * base
        base = base * base
        k >>= 1
    return res


def dot3(u: tuple[Fraction, Fraction, Fraction], v: tuple[Fraction, Fraction, Fraction]) -> Fraction:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def iv_scale(c: Fraction, a: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    if c >= 0:
        return (c * a[0], c * a[1])
    return (c * a[1], c * a[0])


def iv_div_pos(num: tuple[Fraction, Fraction], den: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    if den[0] <= 0:
        raise ValueError("Interval denominator must be strictly positive")
    lo = num[0] * Fraction(1, 1)
    hi = num[1] * Fraction(1, 1)
    # Exact endpoints: min/max of {lo/den[0], lo/den[1], hi/den[0], hi/den[1]} using Fraction(a, b)
    cands = [
        Fraction(lo.numerator * den[0].denominator, lo.denominator * den[0].numerator),
        Fraction(lo.numerator * den[1].denominator, lo.denominator * den[1].numerator),
        Fraction(hi.numerator * den[0].denominator, hi.denominator * den[0].numerator),
        Fraction(hi.numerator * den[1].denominator, hi.denominator * den[1].numerator),
    ]
    return (min(cands), max(cands))


def exact_cosh_sinh_enclosures(beta: Fraction, terms: int) -> dict[str, tuple[Fraction, Fraction]]:
    """
    Rigorous exact-rational Taylor interval enclosures for the 4 XX-chain hyperbolic functions:
      a = cosh(2*beta)               = sum_{m>=0} (4*beta^2)^m / (2m)!
      b = sinh(2*beta)               = sum_{m>=0} 2*beta * (4*beta^2)^m / (2m+1)!
      c = cosh(2*sqrt(2)*beta)       = sum_{m>=0} (8*beta^2)^m / (2m)!
      d = sqrt(2)*sinh(2*sqrt(2)*beta) = sum_{m>=0} 4*beta * (8*beta^2)^m / (2m+1)!
    For every series with positive terms u_m and ratio r_m = u_{m+1}/u_m <= r < 1 at m = terms,
    the tail sum_{m>=terms} u_m is strictly bounded in [0, u_{terms} / (1 - r)].
    """
    if beta <= 0:
        raise ValueError("beta must be strictly positive")
    if terms < 6:
        raise ValueError("terms must be >= 6")
    b2 = beta * beta
    x_even_a = Fraction(4, 1) * b2
    x_even_c = Fraction(8, 1) * b2

    def enclose_series(x: Fraction, pref: Fraction, odd: bool) -> tuple[Fraction, Fraction]:
        s = Fraction(0, 1)
        fact = 1
        x_pow = Fraction(1, 1)
        for m in range(terms):
            if m > 0:
                if odd:
                    fact *= (2 * m) * (2 * m + 1)
                else:
                    fact *= (2 * m - 1) * (2 * m)
                x_pow = x_pow * x
            s += pref * x_pow * Fraction(1, fact)
        # Next term u_{terms}:
        if odd:
            next_fact = fact * (2 * terms) * (2 * terms + 1)
            next_ratio_den = (2 * terms + 2) * (2 * terms + 3)
        else:
            next_fact = fact * (2 * terms - 1) * (2 * terms)
            next_ratio_den = (2 * terms + 1) * (2 * terms + 2)
        u_next = pref * (x_pow * x) * Fraction(1, next_fact)
        r = x * Fraction(1, next_ratio_den)
        if r >= Fraction(1, 1):
            raise ValueError(f"Taylor series order {terms} too small for beta={beta} (ratio={r} >= 1)")
        one_minus_r = Fraction(1, 1) - r
        tail_hi = Fraction(u_next.numerator * one_minus_r.denominator, u_next.denominator * one_minus_r.numerator)
        return (s, s + tail_hi)

    return {
        "a": enclose_series(x_even_a, Fraction(1, 1), odd=False),
        "b": enclose_series(x_even_a, Fraction(2, 1) * beta, odd=True),
        "c": enclose_series(x_even_c, Fraction(1, 1), odd=False),
        "d": enclose_series(x_even_c, Fraction(4, 1) * beta, odd=True),
    }


# ---------------------------------------------------------------------------
# Exact 16x16 Periodic 4-Qubit XX Matrix & Exact Rational LDL^T Cholesky
# ---------------------------------------------------------------------------

def build_H_xx4() -> list[list[Fraction]]:
    H = [[Fraction(0, 1) for _ in range(16)] for _ in range(16)]
    for st in range(16):
        for j in range(4):
            jn = (j + 1) & 3
            if ((st >> j) & 1) != ((st >> jn) & 1):
                nxt = st ^ (1 << j) ^ (1 << jn)
                H[nxt][st] -= Fraction(1, 1)
    return H


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    out = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for k in range(n):
            aik = Ai[k]
            if aik != 0:
                Bk = B[k]
                for j in range(n):
                    if Bk[j] != 0:
                        oi[j] += aik * Bk[j]
    return out


def mat_trace(A: list[list[Fraction]]) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0, 1))


def partial_transpose_mat(M: list[list[Any]], sub_sites: list[int]) -> list[list[Any]]:
    """Exact partial transpose of a 16x16 4-qubit matrix over subsystem `sub_sites`."""
    mask = 0
    for s in sub_sites:
        mask |= (1 << s)
    keep = 15 ^ mask
    out = [[None for _ in range(16)] for _ in range(16)]
    for r in range(16):
        for c in range(16):
            r2 = (r & keep) | (c & mask)
            c2 = (c & keep) | (r & mask)
            out[r2][c2] = M[r][c]
    return out


def exact_ldlt_strictly_pd(M: list[list[Fraction]]) -> tuple[bool, Fraction]:
    """
    Exact rational LDL^T factorization over Q of a symmetric matrix M.
    Returns `(True, min_pivot)` iff M is symmetric and EVERY diagonal pivot D_ii > 0 strictly
    (by Sylvester's criterion, necessary and sufficient for M strictly positive definite).
    """
    n = len(M)
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False, Fraction(0, 1)
    L = [[Fraction(1 if i == j else 0, 1) for j in range(n)] for i in range(n)]
    D = [Fraction(0, 1) for _ in range(n)]
    for j in range(n):
        s = M[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False, s
        D[j] = s
        inv_s = Fraction(s.denominator, s.numerator)
        for i in range(j + 1, n):
            t = M[i][j]
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t * inv_s
    return True, min(D)


def build_gibbs_interval_xx4(beta: Fraction, terms: int) -> tuple[list[list[tuple[Fraction, Fraction]]], dict[str, tuple[Fraction, Fraction]]]:
    """Build exact 16x16 interval enclosure of unnormalized G_beta = exp(-beta H_XX^(4))."""
    enc = exact_cosh_sinh_enclosures(beta, terms)
    a, b, c, d = enc["a"], enc["b"], enc["c"], enc["d"]
    # Exact polynomial coefficients:
    # c0 = 1
    I16 = [[Fraction(1 if i == j else 0, 1) for j in range(16)] for i in range(16)]
    H1 = build_H_xx4()
    H2 = mat_mul(H1, H1)
    H3 = mat_mul(H2, H1)
    H4 = mat_mul(H3, H1)
    H5 = mat_mul(H4, H1)
    # Always verify minimal polynomial H^5 - 12 H^3 + 32 H = 0 directly!
    for i in range(16):
        for j in range(16):
            if H5[i][j] - Fraction(12, 1) * H3[i][j] + Fraction(32, 1) * H1[i][j] != 0:
                raise AssertionError("Minimal polynomial H^5 - 12 H^3 + 32 H = 0 failed!")
    Hpows = [I16, H1, H2, H3, H4]

    # Combine entry-by-entry directly in terms of (1, a, b, c, d) to avoid dependency inflation!
    # Basis coefficients of each H^m in [1, a, b, c, d]:
    bmat = [
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(1, 4)],
        [Fraction(-3, 8), Fraction(1, 2), Fraction(0, 1), Fraction(-1, 8), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(1, 8), Fraction(0, 1), Fraction(-1, 16)],
        [Fraction(1, 32), Fraction(-1, 16), Fraction(0, 1), Fraction(1, 32), Fraction(0, 1)],
    ]
    basis_ivs = [(Fraction(1, 1), Fraction(1, 1)), a, b, c, d]
    G_iv: list[list[tuple[Fraction, Fraction]]] = [[(Fraction(0, 1), Fraction(0, 1)) for _ in range(16)] for _ in range(16)]
    for i in range(16):
        for j in range(16):
            # Collect exact rational coefficients on [1, a, b, c, d]
            w = [Fraction(0, 1)] * 5
            for m in range(5):
                hij = Hpows[m][i][j]
                if hij != 0:
                    for idx in range(5):
                        w[idx] += hij * bmat[m][idx]
            acc = (Fraction(0, 1), Fraction(0, 1))
            for idx in range(5):
                if w[idx] != 0:
                    acc = iv_add(acc, iv_scale(w[idx], basis_ivs[idx]))
            G_iv[i][j] = acc
    return G_iv, enc


# ---------------------------------------------------------------------------
# Certificate Mode Verifiers (Modes 1–4)
# ---------------------------------------------------------------------------

def _verify_mode1_cmc_duality(cert: dict[str, Any]) -> dict[str, Any]:
    sx = _parse_frac(cert.get("s_x"), "s_x")
    sy = _parse_frac(cert.get("s_y"), "s_y")
    sz = _parse_frac(cert.get("s_z"), "s_z")
    if sx < 0 or sy < 0 or sz < 0:
        raise ValueError("Structure factors must be nonnegative")
    claimed_omega = _parse_frac(cert.get("claimed_omega_cmc"), "claimed_omega_cmc")
    claimed_bsa = _parse_frac(cert.get("claimed_bsa_lower"), "claimed_bsa_lower")
    claimed_regime = cert.get("claimed_regime")
    claimed_entangled = _req_bool(cert, "claimed_entangled")

    cands = {
        "three_mode": Fraction(1, 2) * (sx + sy + sz),
        "planar_xy": sx + sy,
        "planar_yz": sy + sz,
        "planar_zx": sz + sx,
    }
    actual_omega = min(cands.values())
    if actual_omega != claimed_omega:
        raise AssertionError(f"omega_CMC mismatch: got {actual_omega}, claimed {claimed_omega}")
    if claimed_regime not in cands or cands[claimed_regime] != actual_omega:
        raise AssertionError(f"claimed_regime {claimed_regime!r} does not attain minimum {actual_omega}")

    actual_bsa = max(Fraction(0, 1), Fraction(1, 1) - actual_omega)
    if actual_bsa != claimed_bsa:
        raise AssertionError(f"BSA lower bound mismatch: got {actual_bsa}, claimed {claimed_bsa}")

    actual_entangled = actual_omega < Fraction(1, 1)
    if actual_entangled != claimed_entangled:
        raise AssertionError(f"entangled flag mismatch: got {actual_entangled}, claimed {claimed_entangled}")

    # Verify Corollary 1 primal-dual equivalence explicitly!
    deficit_sum = max(Fraction(0, 1), Fraction(1, 1) - sx) + max(Fraction(0, 1), Fraction(1, 1) - sy) + max(Fraction(0, 1), Fraction(1, 1) - sz)
    if (actual_omega >= Fraction(1, 1)) != (deficit_sum <= Fraction(1, 1)):
        raise AssertionError("Corollary 1 equivalence violated!")

    if not actual_entangled:
        # Check optional or constructed local-noise vector (x_x, x_y, x_z)
        xx = max(Fraction(0, 1), Fraction(1, 1) - sx)
        xy = max(Fraction(0, 1), Fraction(1, 1) - sy)
        xz = Fraction(1, 1) - xx - xy
        if not (xx >= 0 and xy >= 0 and xz >= 0 and xx + xy + xz == Fraction(1, 1)):
            raise AssertionError("Corollary 1 constructive noise vector invalid")
        if not (sx >= Fraction(1, 1) - xx and sy >= Fraction(1, 1) - xy and sz >= Fraction(1, 1) - xz):
            raise AssertionError("Corollary 1 PSD remainder condition failed")
        if "claimed_noise_vector" in cert and cert["claimed_noise_vector"] is not None:
            nv = _parse_vec3(cert["claimed_noise_vector"], "claimed_noise_vector")
            if nv[0] < 0 or nv[1] < 0 or nv[2] < 0 or nv[0] + nv[1] + nv[2] != Fraction(1, 1):
                raise AssertionError("claimed_noise_vector not on simplex")
            if not (sx >= Fraction(1, 1) - nv[0] and sy >= Fraction(1, 1) - nv[1] and sz >= Fraction(1, 1) - nv[2]):
                raise AssertionError("claimed_noise_vector fails Gamma - (I - X) >= 0")

    return {
        "mode": "cmc_polyhedron_duality_audit",
        "omega_cmc": str(actual_omega),
        "regime": claimed_regime,
        "bsa_lower": str(actual_bsa),
        "entangled": actual_entangled,
        "status": "PASS",
    }


def _neel_cubic_eval(lam: Fraction, mu: Fraction) -> Fraction:
    return frac_pow(mu, 3) - (lam + Fraction(1, 1)) * (mu * mu) + (lam - Fraction(2, 1) * lam * lam) * mu + lam * lam


def _verify_mode2_neel_optimality(cert: dict[str, Any]) -> dict[str, Any]:
    rs_raw = cert.get("bloch_vectors")
    if not isinstance(rs_raw, list) or len(rs_raw) != 4:
        raise ValueError("bloch_vectors must be a list of 4 rational 3-vectors")
    rs = [_parse_vec3(rs_raw[i], f"bloch_vectors[{i}]") for i in range(4)]
    for i, r in enumerate(rs):
        if dot3(r, r) != Fraction(1, 1):
            raise ValueError(f"bloch_vectors[{i}] is not a unit vector (|r|^2 = {dot3(r, r)})")

    claimed_p0 = _parse_frac(cert.get("claimed_p0"), "claimed_p0")
    claimed_p1 = _parse_frac(cert.get("claimed_p1"), "claimed_p1")
    claimed_p2 = _parse_frac(cert.get("claimed_p2"), "claimed_p2")
    lam = _parse_frac(cert.get("lambda_neg"), "lambda_neg")
    mu_lo = _parse_frac(cert.get("claimed_mu_neel_lo"), "claimed_mu_neel_lo")
    mu_hi = _parse_frac(cert.get("claimed_mu_neel_hi"), "claimed_mu_neel_hi")

    if lam >= 0:
        raise ValueError("lambda_neg must be strictly negative")
    L = -lam
    if not (L < mu_lo < mu_hi):
        raise ValueError("Require -lambda < mu_lo < mu_hi")

    d12, d13, d14 = dot3(rs[0], rs[1]), dot3(rs[0], rs[2]), dot3(rs[0], rs[3])
    d23, d24, d34 = dot3(rs[1], rs[2]), dot3(rs[1], rs[3]), dot3(rs[2], rs[3])
    S2 = d12 + d13 + d14 + d23 + d24 + d34
    Q = d12 * d34 + d13 * d24 + d14 * d23
    norm_sum_sq = Fraction(4, 1) + Fraction(2, 1) * S2

    p0 = Fraction(1, 24) * (Fraction(3, 1) - S2 + Q)
    p2 = Fraction(1, 2) * p0 + Fraction(1, 16) * norm_sum_sq
    p1 = Fraction(1, 1) - p0 - p2

    if p0 != claimed_p0 or p1 != claimed_p1 or p2 != claimed_p2:
        raise AssertionError(f"Spin weights mismatch: got ({p0},{p1},{p2}), claimed ({claimed_p0},{claimed_p1},{claimed_p2})")
    if p0 > Fraction(1, 3):
        raise AssertionError(f"Singlet bound violated: p0={p0} > 1/3")
    if Fraction(2, 1) * p2 < p0:
        raise AssertionError("Spin-sector inequality 2*p2 >= p0 violated")

    # Verify exact secular dominance at mu_hi > L:
    def sec_val(a0: Fraction, a1: Fraction, a2: Fraction, mu: Fraction) -> Fraction:
        d0 = mu - L
        d1 = mu
        d2 = mu + Fraction(2, 1) * L
        return (Fraction(a0.numerator * d0.denominator, a0.denominator * d0.numerator)
                + Fraction(a1.numerator * d1.denominator, a1.denominator * d1.numerator)
                + Fraction(a2.numerator * d2.denominator, a2.denominator * d2.numerator))

    f_phi = sec_val(p0, p1, p2, mu_hi)
    f_neel = sec_val(Fraction(1, 3), Fraction(1, 2), Fraction(1, 6), mu_hi)
    if f_phi > f_neel:
        raise AssertionError(f"Secular dominance failed: f_phi={f_phi} > f_neel={f_neel}")

    # Certify exact cubic root enclosure P_lam(mu_lo) < 0 < P_lam(mu_hi) with mu_lo > -lam!
    # Note: for mu > -lam, f_Neel(mu) strictly decreases from +infty to 0, and
    # P_lam(mu) = mu*(mu - L)*(mu + 2L) * (1 - f_Neel(mu)), so P_lam has a UNIQUE root in (L, +infty)
    # where P_lam(mu_lo) < 0 and P_lam(mu_hi) > 0!
    val_lo = _neel_cubic_eval(lam, mu_lo)
    val_hi = _neel_cubic_eval(lam, mu_hi)
    if not (val_lo < 0 and val_hi > 0):
        raise AssertionError(f"Cubic root enclosure failed: P(lo)={val_lo}, P(hi)={val_hi}")

    eg_lower = None
    if "witness_omega_cmc" in cert and cert["witness_omega_cmc"] is not None:
        om = _parse_frac(cert["witness_omega_cmc"], "witness_omega_cmc")
        if not (Fraction(0, 1) <= om < Fraction(1, 1)):
            raise ValueError(f"witness_omega_cmc must lie in [0, 1), got {om}")
        claimed_eg = _parse_frac(cert["claimed_eg_lower"], "claimed_eg_lower")
        w = om - Fraction(1, 1)
        eg_bound = Fraction(1, 1) + lam * w - mu_hi
        if eg_bound < claimed_eg:
            raise AssertionError(f"Certified E_G bound {eg_bound} < claimed {claimed_eg}")
        eg_lower = str(eg_bound)

    return {
        "mode": "neel_singlet_cubic_audit",
        "p0": str(p0),
        "p1": str(p1),
        "p2": str(p2),
        "mu_neel_width": str(mu_hi - mu_lo),
        "eg_lower": eg_lower,
        "status": "PASS",
    }


def build_Sx_pi_xx4() -> list[list[Fraction]]:
    """Exact 16x16 matrix for S_x(pi) = (1/4) (sigma_0^x - sigma_1^x + sigma_2^x - sigma_3^x)^2."""
    M = [[Fraction(0, 1) for _ in range(16)] for _ in range(16)]
    signs = [1, -1, 1, -1]
    for st in range(16):
        M[st][st] += Fraction(1, 1)  # 4 diagonal terms (1/4)*4 = 1
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                nxt = st ^ (1 << (3 - i)) ^ (1 << (3 - j))
                M[nxt][st] += Fraction(signs[i] * signs[j], 4)
    return M


def build_Sz_0_xx4() -> list[list[Fraction]]:
    """Exact 16x16 diagonal matrix for S_z(0) = (1/4) (sum_j sigma_j^z)^2."""
    M = [[Fraction(0, 1) for _ in range(16)] for _ in range(16)]
    for st in range(16):
        m_z = sum(1 if ((st >> (3 - i)) & 1) == 0 else -1 for i in range(4))
        M[st][st] = Fraction(m_z * m_z, 4)
    return M


def _iv_trace_prod(G_iv: list[list[tuple[Fraction, Fraction]]], Op: list[list[Fraction]]) -> tuple[Fraction, Fraction]:
    """Exact rational interval enclosure for Tr(G_iv * Op) = sum_{i,j} G_iv[i][j] * Op[j][i]."""
    acc = (Fraction(0, 1), Fraction(0, 1))
    for i in range(16):
        for j in range(16):
            c = Op[j][i]
            if c != 0:
                acc = iv_add(acc, iv_scale(c, G_iv[i][j]))
    return acc


def _verify_mode3_xx4_thermodynamics(cert: dict[str, Any]) -> dict[str, Any]:
    beta = _parse_frac(cert.get("beta"), "beta")
    terms = _req_int(cert, "taylor_terms")
    claimed_omega_lo = _parse_frac(cert.get("claimed_omega_lo"), "claimed_omega_lo")
    claimed_omega_hi = _parse_frac(cert.get("claimed_omega_hi"), "claimed_omega_hi")
    claimed_entangled = _req_bool(cert, "claimed_entangled")

    G_iv, enc = build_gibbs_interval_xx4(beta, terms)
    a, b, c, d = enc["a"], enc["b"], enc["c"], enc["d"]

    # Closed-form Z, Z*Sx(pi), Z*Sz(0), Z*omega_CMC from Theorem C (ferromagnetic -H):
    Z_iv = iv_add((Fraction(10, 1), Fraction(10, 1)),
                  iv_add(iv_scale(Fraction(4, 1), a), iv_scale(Fraction(2, 1), c)))
    Z_Sx_iv = iv_add(
        (Fraction(7, 1), Fraction(7, 1)),
        iv_add(
            iv_add(iv_scale(Fraction(6, 1), a), iv_scale(Fraction(-4, 1), b)),
            iv_add(iv_scale(Fraction(3, 1), c), iv_scale(Fraction(-2, 1), d)),
        ),
    )
    Z_Sz_iv = iv_add((Fraction(12, 1), Fraction(12, 1)), iv_scale(Fraction(4, 1), a))
    Z_om_iv = iv_add(Z_Sx_iv, iv_scale(Fraction(1, 2), Z_Sz_iv))
    om_iv = iv_div_pos(Z_om_iv, Z_iv)

    # Independently cross-check 16x16 matrix traces Tr(G), Tr(G S_x(pi)), and Tr(G S_z(0))!
    tr_lo = sum((G_iv[i][i][0] for i in range(16)), Fraction(0, 1))
    tr_hi = sum((G_iv[i][i][1] for i in range(16)), Fraction(0, 1))
    if tr_lo > Z_iv[1] or tr_hi < Z_iv[0]:
        raise AssertionError("16x16 matrix trace interval disagrees with closed-form Z(beta)")
    mat_Sx_iv = _iv_trace_prod(G_iv, build_Sx_pi_xx4())
    if mat_Sx_iv[0] > Z_Sx_iv[1] or mat_Sx_iv[1] < Z_Sx_iv[0]:
        raise AssertionError("16x16 Tr(G S_x(pi)) disagrees with closed-form Z*S_x(pi)")
    mat_Sz_iv = _iv_trace_prod(G_iv, build_Sz_0_xx4())
    if mat_Sz_iv[0] > Z_Sz_iv[1] or mat_Sz_iv[1] < Z_Sz_iv[0]:
        raise AssertionError("16x16 Tr(G S_z(0)) disagrees with closed-form Z*S_z(0)")

    if om_iv[0] < claimed_omega_lo or om_iv[1] > claimed_omega_hi:
        raise AssertionError(f"omega interval [{om_iv[0]}, {om_iv[1]}] outside claimed [{claimed_omega_lo}, {claimed_omega_hi}]")

    if claimed_entangled:
        if om_iv[1] >= Fraction(1, 1):
            raise AssertionError(f"Failed to certify entanglement: omega_hi = {om_iv[1]} >= 1")
    else:
        if om_iv[0] <= Fraction(1, 1):
            raise AssertionError(f"Failed to certify CMC-separability: omega_lo = {om_iv[0]} <= 1")

    return {
        "mode": "xx4_exact_thermodynamics_audit",
        "beta": str(beta),
        "taylor_terms": terms,
        "omega_width": str(om_iv[1] - om_iv[0]),
        "entangled": claimed_entangled,
        "status": "PASS",
    }


def _verify_mode4_ppt_bound_entanglement(cert: dict[str, Any]) -> dict[str, Any]:
    beta = _parse_frac(cert.get("beta"), "beta")
    terms = _req_int(cert, "taylor_terms")
    claimed_min_pivot_lb = _parse_frac(cert.get("claimed_min_ldlt_pivot_lb"), "claimed_min_ldlt_pivot_lb")
    claimed_omega_ub = _parse_frac(cert.get("claimed_omega_ub"), "claimed_omega_ub")
    if claimed_omega_ub >= Fraction(1, 1):
        raise ValueError("PPT-bound entanglement certificate requires claimed_omega_ub < 1")
    if claimed_min_pivot_lb <= 0:
        raise ValueError("PPT-bound entanglement certificate requires claimed_min_ldlt_pivot_lb > 0")

    G_iv, enc = build_gibbs_interval_xx4(beta, terms)
    a, b, c, d = enc["a"], enc["b"], enc["c"], enc["d"]

    # 1. Certify entanglement strictly via omega_hi <= claimed_omega_ub < 1
    Z_iv = iv_add((Fraction(10, 1), Fraction(10, 1)),
                  iv_add(iv_scale(Fraction(4, 1), a), iv_scale(Fraction(2, 1), c)))
    Z_om_iv = iv_add(
        (Fraction(13, 1), Fraction(13, 1)),
        iv_add(
            iv_add(iv_scale(Fraction(8, 1), a), iv_scale(Fraction(-4, 1), b)),
            iv_add(iv_scale(Fraction(3, 1), c), iv_scale(Fraction(-2, 1), d)),
        ),
    )
    om_iv = iv_div_pos(Z_om_iv, Z_iv)
    # Cross-check exact 16x16 matrix traces directly against closed-form Z*omega_CMC!
    mat_om_iv = iv_add(
        _iv_trace_prod(G_iv, build_Sx_pi_xx4()),
        iv_scale(Fraction(1, 2), _iv_trace_prod(G_iv, build_Sz_0_xx4())),
    )
    if mat_om_iv[0] > Z_om_iv[1] or mat_om_iv[1] < Z_om_iv[0]:
        raise AssertionError("16x16 matrix witness trace disagrees with closed-form Z*omega_CMC")
    if om_iv[1] > claimed_omega_ub or om_iv[1] >= Fraction(1, 1):
        raise AssertionError(f"Failed entanglement bound: omega_hi={om_iv[1]} vs ub={claimed_omega_ub}")

    # 2. Certify STRICT positive definiteness of ALL 7 nontrivial partial transposes via
    #    exact rational midpoint M^{T_A} - delta_A * I_16 and exact LDL^T Cholesky over Q!
    bipartitions = [[0], [1], [2], [3], [0, 1], [0, 2], [0, 3]]
    global_min_pivot: Fraction | None = None
    max_gershgorin_rad = Fraction(0, 1)
    for bp in bipartitions:
        PT_iv = partial_transpose_mat(G_iv, bp)
        mid = [[Fraction(1, 2) * (PT_iv[i][j][0] + PT_iv[i][j][1]) for j in range(16)] for i in range(16)]
        # Exact Gershgorin upper bound on ||G^{T_A} - mid||_op <= max_i sum_j rad_ij
        delta = Fraction(0, 1)
        for i in range(16):
            row_rad = sum((Fraction(1, 2) * (PT_iv[i][j][1] - PT_iv[i][j][0]) for j in range(16)), Fraction(0, 1))
            if row_rad > delta:
                delta = row_rad
        if delta > max_gershgorin_rad:
            max_gershgorin_rad = delta
        shifted = [
            [mid[i][j] - (delta if i == j else Fraction(0, 1)) for j in range(16)]
            for i in range(16)
        ]
        ok_pd, min_piv = exact_ldlt_strictly_pd(shifted)
        if not ok_pd or min_piv <= 0:
            raise AssertionError(f"Bipartition {bp} failed strict PPT LDL^T certification (min_pivot={min_piv})")
        if global_min_pivot is None or min_piv < global_min_pivot:
            global_min_pivot = min_piv

    assert global_min_pivot is not None
    # Normalize pivot lower bound by Z_hi so it corresponds to the normalized density matrix rho_beta!
    norm_min_pivot = Fraction(global_min_pivot.numerator * Z_iv[1].denominator,
                              global_min_pivot.denominator * Z_iv[1].numerator)
    if norm_min_pivot < claimed_min_pivot_lb:
        raise AssertionError(f"Normalized min LDL^T pivot {norm_min_pivot} < claimed {claimed_min_pivot_lb}")

    return {
        "mode": "xx4_zero_float_ppt_bound_entanglement_audit",
        "beta": str(beta),
        "bipartitions_certified_pd": 7,
        "omega_hi_lt_1": True,
        "max_gershgorin_rad": str(max_gershgorin_rad),
        "status": "PASS",
    }


def verify_certificate(cert: dict[str, Any]) -> dict[str, Any]:
    if not isinstance(cert, dict):
        raise ValueError("Certificate must be a JSON object")
    if cert.get("schema") != "XY-CMC-NEEL-CERT-1.0":
        raise ValueError(f"Unsupported schema {cert.get('schema')!r}")
    mode = cert.get("mode")
    if mode == "cmc_polyhedron_duality_audit":
        return _verify_mode1_cmc_duality(cert)
    if mode == "neel_singlet_cubic_audit":
        return _verify_mode2_neel_optimality(cert)
    if mode == "xx4_exact_thermodynamics_audit":
        return _verify_mode3_xx4_thermodynamics(cert)
    if mode == "xx4_zero_float_ppt_bound_entanglement_audit":
        return _verify_mode4_ppt_bound_entanglement(cert)
    raise ValueError(f"Unknown certificate mode {mode!r}")


def verify_directory(cert_dir: pathlib.Path) -> list[dict[str, Any]]:
    results = []
    for path in sorted(cert_dir.glob("*.json")):
        if path.name == "MANIFEST.sha256":
            continue
        data = json.loads(path.read_text(encoding="utf-8"))
        res = verify_certificate(data)
        res["file"] = path.name
        res["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
        results.append(res)
    return results


if __name__ == "__main__":
    import sys

    ok_ast, errs = audit_zero_float_ast(pathlib.Path(__file__))
    if not ok_ast:
        raise SystemExit(f"AST ZERO-FLOAT AUDIT FAILED: {errs}")
    target = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path("certificates")
    out = verify_directory(target)
    print(f"AST zero-float audit: PASS | Verified {len(out)} certificates: ALL PASS")
    for r in out:
        print(" ", json.dumps(r))
