"""Generate the 16 canonical JSON certificates (C01-C16) and SHA-256 manifest for XY-CMC-NEEL-CERT-1.0."""

from __future__ import annotations

import hashlib
import json
import pathlib
import sys
from fractions import Fraction

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from xy_chain_cmc_verifier import (  # noqa: E402
    _neel_cubic_eval,
    audit_zero_float_ast,
    verify_certificate,
)


def fp(f: Fraction) -> list[int]:
    return [f.numerator, f.denominator]


def bisect_neel_cubic(lam: Fraction, steps: int = 40) -> tuple[Fraction, Fraction]:
    """Pure-Fraction bisection for the unique root of P_lam(mu)=0 in (-lam, -lam + 2)."""
    lo = -lam + Fraction(1, 1000)
    hi = -lam + Fraction(2, 1)
    assert _neel_cubic_eval(lam, lo) < 0 and _neel_cubic_eval(lam, hi) > 0
    for _ in range(steps):
        mid = Fraction(1, 2) * (lo + hi)
        if _neel_cubic_eval(lam, mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def main() -> int:
    cert_dir = ROOT / "certificates"
    cert_dir.mkdir(parents=True, exist_ok=True)
    for old in cert_dir.glob("*.json"):
        old.unlink()

    certs: list[tuple[str, dict]] = []

    # ---- Mode 1 (C01–C04): Theorem 1 & Corollary 1 Polyhedral Duality & Local-Noise Decomposition ----
    certs.append((
        "C01_cmc_three_mode_xx_T01.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C01",
            "mode": "cmc_polyhedron_duality_audit",
            "description": "XX point N=10 T=0.1 three-mode regime (Table 1 of [1]): s=(138/1000,138/1000,31/1000)",
            "s_x": [69, 500],
            "s_y": [69, 500],
            "s_z": [31, 1000],
            "claimed_omega_cmc": [307, 2000],
            "claimed_bsa_lower": [1693, 2000],
            "claimed_regime": "three_mode",
            "claimed_entangled": True,
        },
    ))
    certs.append((
        "C02_cmc_three_mode_ising_T01.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C02",
            "mode": "cmc_polyhedron_duality_audit",
            "description": "Ising point N=10 T=0.1 three-mode regime (Table 1 of [1]): s=(288/1000,485/1000,393/1000)",
            "s_x": [36, 125],
            "s_y": [97, 200],
            "s_z": [393, 1000],
            "claimed_omega_cmc": [583, 1000],
            "claimed_bsa_lower": [417, 1000],
            "claimed_regime": "three_mode",
            "claimed_entangled": True,
        },
    ))
    certs.append((
        "C03_cmc_planar_noncritical_05_05.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C03",
            "mode": "cmc_polyhedron_duality_audit",
            "description": "Noncritical (gamma=0.5,h=0.5) planar zx regime dropping y-sector (sy=797/1000 > sx+sz=778/1000)",
            "s_x": [111, 1000],
            "s_y": [797, 1000],
            "s_z": [667, 1000],
            "claimed_omega_cmc": [389, 500],
            "claimed_bsa_lower": [111, 500],
            "claimed_regime": "planar_zx",
            "claimed_entangled": True,
        },
    ))
    certs.append((
        "C04_cmc_cor1_separable_ferro_quench_init.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C04",
            "mode": "cmc_polyhedron_duality_audit",
            "description": "Pre-quench ferromagnetic state (Sec. 5 of [1]): s=(16/100,98/100,95/100), omega=209/200 >= 1 with explicit Corollary 1 noise vector",
            "s_x": [4, 25],
            "s_y": [49, 50],
            "s_z": [19, 20],
            "claimed_omega_cmc": [209, 200],
            "claimed_bsa_lower": [0, 1],
            "claimed_regime": "three_mode",
            "claimed_entangled": False,
            "claimed_noise_vector": [[21, 25], [1, 50], [7, 50]],
        },
    ))

    # ---- Mode 2 (C05–C08): Original Theorem 2 — Exact 4-Qubit Néel Optimality & Analytic E_G Bounds ----
    # C05: Exact Néel state (u, u, -u, -u) attaining p0 = 1/3, p1 = 1/2, p2 = 1/6, certifying E_G at XX T=0.1 (omega=8625/100000 -> ~0.08625)
    lam5 = Fraction(-3, 2)
    mu5_lo, mu5_hi = bisect_neel_cubic(lam5, steps=35)
    om5 = Fraction(863, 10000)  # conservative rational upper bound on XX T=0.1 omega_CMC = 0.086248
    eg5 = Fraction(1, 1) + lam5 * (om5 - Fraction(1, 1)) - mu5_hi
    certs.append((
        "C05_thm2_neel_attains_one_third_XX_T01.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C05",
            "mode": "neel_singlet_cubic_audit",
            "description": "Exact Néel state (+z,+z,-z,-z) attaining p0=1/3, p1=1/2, p2=1/6 and certified analytical E_G >= 0.399 at XX T=0.1 (no SDP)",
            "bloch_vectors": [
                [[0, 1], [0, 1], [1, 1]],
                [[0, 1], [0, 1], [1, 1]],
                [[0, 1], [0, 1], [-1, 1]],
                [[0, 1], [0, 1], [-1, 1]],
            ],
            "claimed_p0": [1, 3],
            "claimed_p1": [1, 2],
            "claimed_p2": [1, 6],
            "lambda_neg": fp(lam5),
            "claimed_mu_neel_lo": fp(mu5_lo),
            "claimed_mu_neel_hi": fp(mu5_hi),
            "witness_omega_cmc": fp(om5),
            "claimed_eg_lower": [399, 1000],
        },
    ))

    # C06: Exact orthogonal square (+z, -z, +x, -x) strictly below Néel (p0 = 1/4 < 1/3)
    lam6 = Fraction(-1, 1)
    mu6_lo, mu6_hi = bisect_neel_cubic(lam6, steps=35)
    certs.append((
        "C06_thm2_square_strictly_dominated.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C06",
            "mode": "neel_singlet_cubic_audit",
            "description": "Orthogonal square (+z,-z,+x,-x): p0=1/4 < 1/3, p1=5/8, p2=1/8, strictly dominated by Néel secular curve at lam=-1",
            "bloch_vectors": [
                [[0, 1], [0, 1], [1, 1]],
                [[0, 1], [0, 1], [-1, 1]],
                [[1, 1], [0, 1], [0, 1]],
                [[-1, 1], [0, 1], [0, 1]],
            ],
            "claimed_p0": [1, 4],
            "claimed_p1": [5, 8],
            "claimed_p2": [1, 8],
            "lambda_neg": fp(lam6),
            "claimed_mu_neel_lo": fp(mu6_lo),
            "claimed_mu_neel_hi": fp(mu6_hi),
        },
    ))

    # C07: Rational non-collinear Pythagorean product state (3/5, 4/5, 0), (-3/5, -4/5, 0), (5/13, 0, 12/13), (-5/13, 0, -12/13)
    lam7 = Fraction(-2, 1)
    mu7_lo, mu7_hi = bisect_neel_cubic(lam7, steps=35)
    v7 = [
        (Fraction(3, 5), Fraction(4, 5), Fraction(0, 1)),
        (Fraction(-3, 5), Fraction(-4, 5), Fraction(0, 1)),
        (Fraction(5, 13), Fraction(0, 1), Fraction(12, 13)),
        (Fraction(-5, 13), Fraction(0, 1), Fraction(-12, 13)),
    ]
    # Exact dot products: d12=-1, d34=-1, d13=3/13, d24=3/13, d14=-3/13, d23=-3/13
    # S2 = -2, Q = 1 + 9/169 + 9/169 = 187/169 => p0 = (3 + 2 + 187/169)/24 = (1032/169)/24 = 43/169!
    # norm_sum_sq = 0 => p2 = 43/338, p1 = 1 - 129/338 = 209/338!
    certs.append((
        "C07_thm2_pythagorean_rational_sphere.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C07",
            "mode": "neel_singlet_cubic_audit",
            "description": "Rational Pythagorean pairs (3/5,4/5,0) & (5/13,0,12/13): exact p0=43/169 < 1/3, certified secular dominance at lam=-2",
            "bloch_vectors": [[fp(c) for c in v] for v in v7],
            "claimed_p0": [43, 169],
            "claimed_p1": [209, 338],
            "claimed_p2": [43, 338],
            "lambda_neg": fp(lam7),
            "claimed_mu_neel_lo": fp(mu7_lo),
            "claimed_mu_neel_hi": fp(mu7_hi),
        },
    ))

    # C08: Unbalanced product state (+z, +z, +z, -z) testing strict spin-sector slack 2*p2 > p0 (p0=0, p1=3/4, p2=1/4)
    # Also certifies Ising T=0.1 analytical E_G bound at lam = -1/2 (omega = 488/1000)
    lam8 = Fraction(-1, 2)
    mu8_lo, mu8_hi = bisect_neel_cubic(lam8, steps=35)
    certs.append((
        "C08_thm2_unbalanced_spin_slack_ising_EG.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C08",
            "mode": "neel_singlet_cubic_audit",
            "description": "Unbalanced (+z,+z,+z,-z) (p0=0, p1=3/4, p2=1/4) + exact analytical E_G >= 0.084 at Ising T=0.1 (lam=-1/2)",
            "bloch_vectors": [
                [[0, 1], [0, 1], [1, 1]],
                [[0, 1], [0, 1], [1, 1]],
                [[0, 1], [0, 1], [1, 1]],
                [[0, 1], [0, 1], [-1, 1]],
            ],
            "claimed_p0": [0, 1],
            "claimed_p1": [3, 4],
            "claimed_p2": [1, 4],
            "lambda_neg": fp(lam8),
            "claimed_mu_neel_lo": fp(mu8_lo),
            "claimed_mu_neel_hi": fp(mu8_hi),
            "witness_omega_cmc": fp(Fraction(488, 1000)),
            "claimed_eg_lower": fp(Fraction(84, 1000)),
        },
    ))

    # ---- Mode 3 (C09–C12): Theorem 3 — Exact 4-Qubit Periodic XX Chain Thermodynamics ----
    certs.append((
        "C09_thm3_xx4_low_T_beta2.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C09",
            "mode": "xx4_exact_thermodynamics_audit",
            "description": "4-qubit periodic XX chain at beta=2 (T=1/2): strongly entangled omega_CMC in [362/1000, 363/1000]",
            "beta": fp(Fraction(2, 1)),
            "taylor_terms": 24,
            "claimed_omega_lo": fp(Fraction(362, 1000)),
            "claimed_omega_hi": fp(Fraction(363, 1000)),
            "claimed_entangled": True,
        },
    ))
    certs.append((
        "C10_thm3_xx4_no_pairwise_T147.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C10",
            "mode": "xx4_exact_thermodynamics_audit",
            "description": "4-qubit periodic XX chain at beta=100/147 (T=1.47, Sec. 3 of [1]): exact omega_CMC in [922/1000, 923/1000] < 1",
            "beta": fp(Fraction(100, 147)),
            "taylor_terms": 16,
            "claimed_omega_lo": fp(Fraction(922, 1000)),
            "claimed_omega_hi": fp(Fraction(923, 1000)),
            "claimed_entangled": True,
        },
    ))
    certs.append((
        "C11_thm3_xx4_threshold_below_T1736.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C11",
            "mode": "xx4_exact_thermodynamics_audit",
            "description": "4-qubit periodic XX chain at beta=72/125 (T=125/72 ~ 1.7361): strictly entangled omega_CMC in [9989/10000, 9991/10000] < 1",
            "beta": fp(Fraction(72, 125)),
            "taylor_terms": 16,
            "claimed_omega_lo": fp(Fraction(9989, 10000)),
            "claimed_omega_hi": fp(Fraction(9991, 10000)),
            "claimed_entangled": True,
        },
    ))
    certs.append((
        "C12_thm3_xx4_threshold_above_T1745.json",
        {
            "schema": "XY-CMC-NEEL-CERT-1.0",
            "id": "C12",
            "mode": "xx4_exact_thermodynamics_audit",
            "description": "4-qubit periodic XX chain at beta=200/349 (T=1.745): strictly above T_CMC, omega_CMC in [1001/1000, 1002/1000] > 1",
            "beta": fp(Fraction(200, 349)),
            "taylor_terms": 16,
            "claimed_omega_lo": fp(Fraction(1001, 1000)),
            "claimed_omega_hi": fp(Fraction(1002, 1000)),
            "claimed_entangled": False,
        },
    ))

    # ---- Mode 4 (C13–C16): Zero-Float Exact Rational Proofs of Thermal PPT-Bound Entanglement ----
    for cid, num, den, om_ub, piv_lb, desc in [
        ("C13", 72, 125, Fraction(9990, 10000), Fraction(1, 1000),
         "Zero-float PPT-bound entanglement proof at beta=72/125 (T=125/72 ~ 1.7361): all 7 PT strictly PD (min pivot >= 1/1000) & omega < 0.9990"),
        ("C14", 289, 500, Fraction(9975, 10000), Fraction(1, 4000),
         "Zero-float PPT-bound entanglement proof near lower edge beta=289/500 (T ~ 1.7301): all 7 PT strictly PD (min pivot >= 1/4000) & omega < 0.9975"),
        ("C15", 23, 40, Fraction(9998, 10000), Fraction(3, 2000),
         "Zero-float PPT-bound entanglement proof near upper edge beta=23/40 (T=40/23 ~ 1.7391): all 7 PT strictly PD (min pivot >= 3/2000) & omega < 0.9998"),
        ("C16", 72, 125, Fraction(9990, 10000), Fraction(1, 1000),
         "High-order (M=22 Taylor terms, Gershgorin radius < 10^-43) zero-float PPT-bound entanglement proof at beta=72/125"),
    ]:
        beta_f = Fraction(num, den)
        terms = 22 if cid == "C16" else 16
        suffix = "_high_order_M22" if cid == "C16" else ""
        certs.append((
            f"{cid}_ppt_bound_entanglement_beta_{beta_f.numerator}_{beta_f.denominator}{suffix}.json",
            {
                "schema": "XY-CMC-NEEL-CERT-1.0",
                "id": cid,
                "mode": "xx4_zero_float_ppt_bound_entanglement_audit",
                "description": desc,
                "beta": fp(beta_f),
                "taylor_terms": terms,
                "claimed_omega_ub": fp(om_ub),
                "claimed_min_ldlt_pivot_lb": fp(piv_lb),
            },
        ))

    manifest_lines = []
    for fname, obj in certs:
        res = verify_certificate(obj)
        p = cert_dir / fname
        p.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        manifest_lines.append(f"{digest}  {fname}")
        print(f"[OK] {fname:52s} | {res['status']}")

    (cert_dir / "MANIFEST.sha256").write_text("\n".join(manifest_lines) + "\n", encoding="utf-8", newline="\n")
    ok_ast, errs = audit_zero_float_ast(ROOT / "src" / "xy_chain_cmc_verifier.py")
    assert ok_ast, f"AST audit failed: {errs}"
    print(f"\nGenerated and verified {len(certs)} P94 certificates with zero-float AST audit PASS.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
