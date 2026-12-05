"""Adversarial pytest suite (>= 64 checks) for Erdos 396 Kummer Carry Kernel."""

import ast
import hashlib
import json
import math
import os
import sys

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SCRIPTS_DIR = os.path.join(ROOT, "scripts")
CERTS_DIR = os.path.join(ROOT, "artifacts", "certificates")
sys.path.insert(0, SCRIPTS_DIR)

import verify_erdos396 as v  # noqa: E402


# ---------------------------------------------------------------------------
# 1. AST-Purity & Zero-Float Certificate Integrity Tests
# ---------------------------------------------------------------------------

def test_verifier_ast_zero_float_purity():
    """Verify scripts/verify_erdos396.py contains zero floats, `/`, `**`, or float()."""
    vpath = os.path.join(SCRIPTS_DIR, "verify_erdos396.py")
    with open(vpath, "r", encoding="utf-8") as fh:
        source = fh.read()
    tree = ast.parse(source)
    banned_calls = {"float", "sqrt", "limit_denominator"}
    banned_modules = {"numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Forbidden float literal: {node.value}")
        if isinstance(node, ast.Div):
            pytest.fail("Forbidden true-division `/` operator found in AST")
        if isinstance(node, ast.Pow):
            pytest.fail("Forbidden `**` power operator found in AST")
        if isinstance(node, ast.Name) and node.id in banned_calls:
            pytest.fail(f"Forbidden call target `{node.id}` in AST")
        if isinstance(node, ast.Attribute) and node.attr in banned_calls:
            pytest.fail(f"Forbidden attribute call `{node.attr}` in AST")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert alias.name.split(".")[0] not in banned_modules
            elif node.module:
                assert node.module.split(".")[0] not in banned_modules


def _assert_no_floats(obj):
    if isinstance(obj, float):
        pytest.fail(f"Float leaked into JSON artifact: {obj}")
    elif isinstance(obj, dict):
        for val in obj.values():
            _assert_no_floats(val)
    elif isinstance(obj, list):
        for val in obj:
            _assert_no_floats(val)


def test_manifest_and_all_16_certificates_sha256():
    """Re-verify MANIFEST.json and SHA-256 hashes of all 16 certificates."""
    manifest_path = os.path.join(CERTS_DIR, "MANIFEST.json")
    assert os.path.isfile(manifest_path)
    with open(manifest_path, "r", encoding="utf-8") as fh:
        manifest = json.load(fh)
    assert manifest["certificate_count"] == 16
    assert len(manifest["certificates"]) == 16
    for idx, entry in enumerate(manifest["certificates"], start=1):
        cid = f"C{idx:02d}"
        assert entry["certificate_id"] == cid
        cpath = os.path.join(CERTS_DIR, entry["file"])
        assert os.path.isfile(cpath)
        with open(cpath, "r", encoding="utf-8") as cfh:
            cert = json.load(cfh)
        _assert_no_floats(cert)
        core = {
            "certificate_id": cert["certificate_id"],
            "title": cert["title"],
            "summary": cert["summary"],
            "payload": cert["payload"],
        }
        re_hash = hashlib.sha256(
            json.dumps(core, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        assert cert["sha256"] == entry["sha256"] == re_hash


# ---------------------------------------------------------------------------
# 2. Exact Kummer & Carry-Shift Conservation Tests
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("p", [2, 3, 5, 7, 11, 13, 17, 19])
@pytest.mark.parametrize("n", [1, 7, 15, 29, 64, 105])
def test_kummer_matches_math_comb(p, n):
    """Exact match v_p(C(2n,n)) == kummer_carries(p, n)."""
    cbin = math.comb(2 * n, n)
    assert v.vp(cbin, p) == v.kummer_carries(p, n)


@pytest.mark.parametrize("p,e,i,q", [
    (5, 1, 2, 17),
    (7, 2, 3, 19),
    (11, 3, 5, 42),
    (13, 2, 6, 88),
    (17, 1, 8, 101),
    (29, 3, 14, 15),
])
def test_shift_conservation_holds_below_half(p, e, i, q):
    """2i < p enforces exact invariance kummer_carries(p, p^e*q + i) == kummer_carries(p, q)."""
    assert 2 * i < p
    n_val = v.ipow(p, e) * q + i
    assert v.kummer_carries(p, n_val) == v.kummer_carries(p, q)


@pytest.mark.parametrize("p,q", [(5, 1), (7, 3), (11, 4), (13, 2), (19, 6)])
def test_shift_conservation_breaks_at_half_threshold(p, q):
    """Adversarial check: at i = (p+1)//2 (so 2i > p), j=1 acquires an extra carry when e>=2."""
    i = (p + 1) // 2
    assert 2 * i > p
    n_val = v.ipow(p, 2) * q + i
    # j=1 carries (1 extra carry), j=2 is 0, higher digits match q!
    assert v.kummer_carries(p, n_val) == v.kummer_carries(p, q) + 1


# ---------------------------------------------------------------------------
# 3. Smoothness & Cube-Root Digit Obstruction Boundary Tests
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("p,i,q", [
    (7, 0, 3),   # 2n = 42 < 49
    (11, 2, 5),  # 2n = 114 < 121
    (13, 6, 5),  # 2n = 142 < 169
    (17, 4, 8),  # 2n = 280 < 289
    (29, 10, 14),
])
def test_smoothness_barrier_forces_zero_carries(p, i, q):
    """When 2i < p and 2*(p*q + i) < p^2, every carry vanishes and solution is impossible."""
    n_val = p * q + i
    assert 2 * i < p
    assert 2 * n_val < p * p
    assert v.kummer_carries(p, n_val) == 0


@pytest.mark.parametrize("p,e,i,q", [
    (7, 2, 1, 3),    # 2*(49*3+1)=296 < 343
    (11, 2, 3, 5),   # 2*(121*5+3)=1216 < 1331
    (13, 2, 2, 6),   # 2*(169*6+2)=2032 < 2197
])
def test_cube_root_no_square_div_forces_zero_carries(p, e, i, q):
    """When p^2 | n-i, 2i < p, and 2n < p^3, zero carries exist so p^2 fails divisibility."""
    n_val = v.ipow(p, e) * q + i
    assert 2 * n_val < v.ipow(p, 3)
    assert v.kummer_carries(p, n_val) == 0


@pytest.mark.parametrize("p", [7, 11, 13, 17, 29, 47])
def test_cube_root_digit_sharp_transition(p):
    """Exact sharp transition at q%p = (p-1)//2 vs (p+1)//2 inside 2n < p^3."""
    a = (p - 3) // 2
    b_low = (p - 1) // 2
    b_high = (p + 1) // 2
    q_low = a * p + b_low
    q_high = a * p + b_high
    n_low = p * q_low + 1
    n_high = p * q_high + 1
    assert 2 * n_low < v.ipow(p, 3)
    assert 2 * n_high < v.ipow(p, 3)
    assert v.kummer_carries(p, n_low) == 0
    assert v.kummer_carries(p, n_high) >= 1


# ---------------------------------------------------------------------------
# 4. Small-Prime CRT & Concrete Ground Witnesses Tests
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("n", [2, 210, 460, 561, 989, 1222, 1457, 1599])
def test_k1_exact_bigint_solutions(n):
    """Every certified k=1 witness satisfies exact BigInt divisibility n*(n-1) | C(2n,n)."""
    assert v.is_erdos396_solution(n, 1)
    cbin = math.comb(2 * n, n)
    assert cbin % (n * (n - 1)) == 0


@pytest.mark.parametrize("n", [2480, 3478, 8177, 8178, 12194, 13066, 13975, 15198])
def test_k2_certified_solutions(n):
    """Certified k=2 solutions pass exact Kummer valuation audit."""
    assert v.is_erdos396_solution(n, 2)


@pytest.mark.parametrize("n", [8178, 44255, 45153, 46002, 681551, 118634399, 147949199])
def test_k3_quadruple_witnesses(n):
    """Quadruple+ witnesses (including k=4 at 118634399 and k=5 at 147949199) solve k<=3."""
    assert v.is_erdos396_solution(n, 3)
    assert v.is_erdos396_solution(n, 2)
    assert v.is_erdos396_solution(n, 1)
    assert v.is_erdos396_solution(n, 0)


def test_k4_and_k5_crt_breakthrough_witnesses():
    """Certified k=4 (5 consecutive) and k=5 (6 consecutive factors) CRT witnesses."""
    assert v.is_erdos396_solution(118634399, 4)
    assert not v.is_erdos396_solution(118634399, 5)
    assert v.is_erdos396_solution(147949199, 5)


def test_adversarial_near_miss_8177_fails_k3_and_8179_fails_k2():
    """Adversarial check around twin 8177/8178: 8177 fails k=3 strictly, 8179 fails k=2."""
    assert v.is_erdos396_solution(8177, 2)
    assert not v.is_erdos396_solution(8177, 3)
    # 8174 = 2 * 4087 = 2 * 61 * 67 -> 67^2 = 4489 <= 16354, check why 8177 fails k=3!
    failed_primes = [
        p for p, req in v.desc_fact_valuation(8177, 3).items()
        if v.kummer_carries(p, 8177) < req
    ]
    assert len(failed_primes) >= 1
    assert not v.is_erdos396_solution(8179, 2)


def test_minimal_sols_strictly_minimal():
    """Verify minimality of 2 (k=1), 2480 (k=2), and 8178 (k=3)."""
    assert all(not v.is_erdos396_solution(n, 2) for n in range(3, 2480))
    assert all(not v.is_erdos396_solution(n, 3) for n in range(4, 8178))


def test_crt_small_prime_dominance_against_k_up_to_8():
    """Construct CRT modulus for k=1..8 and verify strict positive slack on every p <= k+1."""
    for k in range(1, 9):
        small_ps = v.primes_up_to(k + 1)
        m_mod = 1
        l_map = {}
        for p in small_ps:
            l_val = 2 * v.legendre_fact(k + 1, p)
            if v.ipow(p, l_val) <= k + 1:
                l_val += 1
            l_map[p] = l_val
            m_mod *= v.ipow(p, l_val)
        n_val = m_mod - 1
        for p in small_ps:
            req = sum(v.vp(n_val - i, p) for i in range(k + 1))
            assert req == v.legendre_fact(k + 1, p)
            assert v.kummer_carries(p, n_val) >= l_map[p] > req


@pytest.mark.parametrize("k,D,M", [(1, 1, 6), (2, 2, 12), (3, 3, 24), (5, 4, 60)])
def test_density_balance_boundary_exact(k, D, M):
    """Tightest admissible B = 8*D*(k+1), T = 64*D^2*(k+1)^2*M strictly satisfies < T."""
    b_val = 8 * D * (k + 1)
    t_val = 64 * D * D * (k + 1) * (k + 1) * M
    s_val = math.isqrt(M * t_val)
    assert s_val * s_val <= M * t_val
    lhs = D * (2 * (k + 1) * (t_val // b_val + s_val + 1))
    assert lhs < t_val
    assert 4 * lhs < 3 * t_val + 4 * D * 2 * (k + 1)


def test_ipow_and_helper_edge_cases():
    """Adversarial domain checks for helper functions."""
    assert v.ipow(7, 0) == 1
    assert v.ipow(3, 5) == 243
    with pytest.raises(ValueError):
        v.ipow(2, -1)
    with pytest.raises(ValueError):
        v.vp(0, 2)
    assert not v.is_prime(1)
    assert v.is_prime(109)
    assert not v.is_prime(481)
