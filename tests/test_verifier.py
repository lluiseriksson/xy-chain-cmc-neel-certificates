"""Comprehensive unit and adversarial forgery-rejection tests for XY-CMC-NEEL-CERT-1.0."""

from __future__ import annotations

import copy
import hashlib
import json
import pathlib
import sys
from fractions import Fraction

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import xy_chain_cmc_verifier as v  # noqa: E402

CERT_DIR = ROOT / "certificates"


def _load_cert(prefix: str) -> dict:
    matches = sorted(CERT_DIR.glob(f"{prefix}_*.json"))
    assert len(matches) == 1, f"Expected 1 certificate for {prefix}, found {matches}"
    return json.loads(matches[0].read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. Zero-Float AST Audit Tests
# ---------------------------------------------------------------------------


def test_ast_zero_float_self_audit() -> None:
    ok, errs = v.audit_zero_float_ast(ROOT / "src" / "xy_chain_cmc_verifier.py")
    assert ok, f"AST self-audit failed: {errs}"


@pytest.mark.parametrize(
    "bad_code",
    [
        "x = 1.5\n",
        "x = 1j\n",
        "x = float(3)\n",
        "x = complex(1, 2)\n",
        "x = 3 / 2\n",
        "x = 2 ** 5\n",
        "import math\n",
        "from numpy import array\n",
        "import scipy\n",
        "x = 1; x /= 2\n",
        "x = 2; x **= 3\n",
        "from fractions import Fraction\nx = Fraction.from_float(0.5)\n",
        "x = eval('1+1')\n",
    ],
)
def test_ast_audit_rejects_forbidden_constructs(tmp_path: pathlib.Path, bad_code: str) -> None:
    p = tmp_path / "bad.py"
    p.write_text(bad_code, encoding="utf-8")
    ok, errs = v.audit_zero_float_ast(p)
    assert not ok and len(errs) >= 1


# ---------------------------------------------------------------------------
# 2. Exact Matrix & Algebraic Invariant Tests
# ---------------------------------------------------------------------------


def test_xx4_minimal_polynomial_and_witness_traces_exact() -> None:
    H = v.build_H_xx4()
    H2 = v.mat_mul(H, H)
    H3 = v.mat_mul(H2, H)
    H4 = v.mat_mul(H2, H2)
    H5 = v.mat_mul(H4, H)
    for i in range(16):
        for j in range(16):
            val = H5[i][j] - 12 * H3[i][j] + 32 * H[i][j]
            assert val == 0, f"Minimal polynomial nonzero at ({i},{j}): {val}"
    assert v.mat_trace(H) == 0
    assert v.mat_trace(H2) == 32
    assert v.mat_trace(H4) == 192
    # Direct exact matrix-trace verification for ferromagnetic H = -1/2 sum (XX + YY):
    Sx_pi = v.build_Sx_pi_xx4()
    Sz_0 = v.build_Sz_0_xx4()
    assert v.mat_trace(Sx_pi) == 16
    assert v.mat_trace(v.mat_mul(H, Sx_pi)) == 16
    assert v.mat_trace(v.mat_mul(H2, Sx_pi)) == 48
    assert v.mat_trace(v.mat_mul(H3, Sx_pi)) == 96
    assert v.mat_trace(v.mat_mul(H4, Sx_pi)) == 288
    assert v.mat_trace(Sz_0) == 16
    assert v.mat_trace(v.mat_mul(H, Sz_0)) == 0
    assert v.mat_trace(v.mat_mul(H2, Sz_0)) == 16
    assert v.mat_trace(v.mat_mul(H4, Sz_0)) == 64


def test_exact_ldlt_detects_npt_at_low_temperature() -> None:
    G_iv, _ = v.build_gibbs_interval_xx4(Fraction(2, 1), 24)
    PT_iv = v.partial_transpose_mat(G_iv, [0])
    mid = [[Fraction(1, 2) * (PT_iv[i][j][0] + PT_iv[i][j][1]) for j in range(16)] for i in range(16)]
    ok_pd, min_piv = v.exact_ldlt_strictly_pd(mid)
    assert not ok_pd and min_piv < 0


def test_exact_ldlt_detects_npt_at_T147() -> None:
    G_iv, _ = v.build_gibbs_interval_xx4(Fraction(100, 147), 16)
    any_npt = False
    for bp in ([0], [0, 1], [0, 2], [0, 3]):
        PT_iv = v.partial_transpose_mat(G_iv, bp)
        mid = [[Fraction(1, 2) * (PT_iv[i][j][0] + PT_iv[i][j][1]) for j in range(16)] for i in range(16)]
        ok_pd, min_piv = v.exact_ldlt_strictly_pd(mid)
        if not ok_pd and min_piv < 0:
            any_npt = True
    assert any_npt


def test_exact_cosh_sinh_enclosure_tightness() -> None:
    enc = v.exact_cosh_sinh_enclosures(Fraction(72, 125), 16)
    for k in ("a", "b", "c", "d"):
        lo, hi = enc[k]
        assert lo < hi
        assert hi - lo < Fraction(1, 10**25)


# ---------------------------------------------------------------------------
# 3. Canonical Certificate Suite & MANIFEST Integrity (16/16)
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_canonical_certificate_passes(cid: str) -> None:
    cert = _load_cert(cid)
    res = v.verify_certificate(cert)
    assert res["status"] == "PASS"


def test_directory_and_manifest_integrity() -> None:
    results = v.verify_directory(CERT_DIR)
    assert len(results) == 16
    manifest = CERT_DIR / "MANIFEST.sha256"
    assert manifest.exists()
    lines = [l.strip() for l in manifest.read_text(encoding="utf-8").splitlines() if l.strip()]
    assert len(lines) == 16
    for line in lines:
        digest, fname = line.split("  ", 1)
        actual = hashlib.sha256((CERT_DIR / fname).read_bytes()).hexdigest()
        assert actual == digest, f"SHA-256 mismatch for {fname}"


# ---------------------------------------------------------------------------
# 4. Adversarial Forgery-Rejection Tests (22+ attacks)
# ---------------------------------------------------------------------------


def test_reject_non_dict_certificate() -> None:
    with pytest.raises(ValueError):
        v.verify_certificate(["not", "a", "dict"])  # type: ignore[arg-type]


def test_reject_wrong_schema() -> None:
    c = _load_cert("C01")
    c["schema"] = "WRONG-SCHEMA-1.0"
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_unknown_mode() -> None:
    c = _load_cert("C01")
    c["mode"] = "bogus_mode"
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_bool_as_int_in_fraction() -> None:
    c = _load_cert("C01")
    c["s_x"] = [True, 1]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_unreduced_fraction() -> None:
    c = _load_cert("C01")
    c["claimed_omega_cmc"] = [2, 4]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_zero_denominator_fraction() -> None:
    c = _load_cert("C01")
    c["s_x"] = [1, 0]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_forged_omega_cmc_mode1() -> None:
    c = _load_cert("C01")
    c["claimed_omega_cmc"] = [1, 2]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_wrong_regime_mode1() -> None:
    c = _load_cert("C01")
    c["claimed_regime"] = "planar_xy"
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_wrong_entangled_flag_mode1() -> None:
    c = _load_cert("C01")
    c["claimed_entangled"] = False
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_forged_bsa_lower_bound_mode1() -> None:
    c = _load_cert("C02")
    c["claimed_bsa_lower"] = [9, 10]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_invalid_noise_vector_mode1() -> None:
    c = _load_cert("C04")
    c["claimed_noise_vector"] = [[1, 2], [1, 2], [1, 2]]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_non_unit_bloch_vector_mode2() -> None:
    c = _load_cert("C05")
    c["bloch_vectors"][0] = [[2, 1], [0, 1], [0, 1]]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_forged_singlet_weight_mode2() -> None:
    c = _load_cert("C06")
    c["claimed_p0"] = [1, 3]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_non_negative_lambda_mode2() -> None:
    c = _load_cert("C05")
    c["lambda_neg"] = [1, 2]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_out_of_domain_mu_bracket_mode2() -> None:
    c = _load_cert("C05")
    c["claimed_mu_neel_lo"] = [1, 1]
    c["claimed_mu_neel_hi"] = [11, 10]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_wrong_root_mu_bracket_mode2() -> None:
    c = _load_cert("C05")
    # C05 has -lambda < 2, so [3, 4] is strictly in domain but misses the true root
    c["claimed_mu_neel_lo"] = [3, 1]
    c["claimed_mu_neel_hi"] = [4, 1]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_inflated_eg_lower_bound_mode2() -> None:
    c = _load_cert("C05")
    c["claimed_eg_lower"] = [9, 10]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_invalid_witness_omega_ge_one_mode2() -> None:
    c = _load_cert("C05")
    c["witness_omega_cmc"] = [1, 1]
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_false_entanglement_above_Tcmc_mode3() -> None:
    c = _load_cert("C12")
    c["claimed_entangled"] = True
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_false_separability_below_Tcmc_mode3() -> None:
    c = _load_cert("C11")
    c["claimed_entangled"] = False
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_wrong_omega_bracket_mode3() -> None:
    c = _load_cert("C09")
    c["claimed_omega_lo"] = [1, 2]
    c["claimed_omega_hi"] = [3, 5]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_non_bool_claimed_entangled_mode3() -> None:
    c = _load_cert("C09")
    c["claimed_entangled"] = 1
    with pytest.raises(ValueError):
        v.verify_certificate(c)


def test_reject_ppt_claim_on_npt_low_T_state_mode4() -> None:
    c = copy.deepcopy(_load_cert("C13"))
    c["beta"] = [100, 147]
    c["claimed_omega_ub"] = [99, 100]
    c["claimed_min_ldlt_pivot_lb"] = [1, 100000]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_ppt_bound_entanglement_claim_above_Tcmc_mode4() -> None:
    c = copy.deepcopy(_load_cert("C13"))
    c["beta"] = [200, 349]
    c["claimed_omega_ub"] = [9999, 10000]
    c["claimed_min_ldlt_pivot_lb"] = [1, 1000]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_inflated_ldlt_pivot_bound_mode4() -> None:
    c = copy.deepcopy(_load_cert("C13"))
    c["claimed_min_ldlt_pivot_lb"] = [1, 10]
    with pytest.raises(AssertionError):
        v.verify_certificate(c)


def test_reject_omega_ub_ge_one_mode4() -> None:
    c = copy.deepcopy(_load_cert("C13"))
    c["claimed_omega_ub"] = [1, 1]
    with pytest.raises(ValueError):
        v.verify_certificate(c)
