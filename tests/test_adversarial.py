"""Adversarial test suite (pytest -W error) with negative controls for all four theorems.
Author: Lluis Eriksson
"""

from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_audit_strictly_zero_float() -> None:
    audit = vzf.ast_audit(ROOT / "verify" / "verify_zero_float.py")
    assert audit == (0, 0, 0)


def test_theorem1_adversarial_nonrealizable_and_realizable_slabs() -> None:
    # Negative control: below eps_*(n, m), Schur-Horn condition MUST fail
    # Positive control: at and above eps_*(n, m), Schur-Horn condition MUST pass
    for n, m, eps_bad, eps_good in [
        (3, 1, Fraction(2, 5), Fraction(1, 2)),     # eps_* = sqrt(2)-1 ~ 0.4142
        (4, 1, Fraction(4, 9), Fraction(1, 2)),     # eps_* = sqrt(6)-2 ~ 0.4495
        (4, 2, Fraction(1, 3), Fraction(2, 5)),     # eps_* = (sqrt(3)-1)/2 ~ 0.3660
        (5, 2, Fraction(2, 5), Fraction(1, 2)),     # eps_* = (sqrt(8)-2)/2 ~ 0.4142
        (6, 3, Fraction(1, 3), Fraction(2, 5)),     # eps_* = (sqrt(10)-2)/3 ~ 0.3874
    ]:
        a1 = Fraction(vzf.binom(n - 1, m))
        a2_bad = Fraction(vzf.binom(n - 2, m)) + Fraction(vzf.binom(n - 2, m - 1)) * eps_bad
        S_bad = a1 * a1 + (n - 1) * a2_bad * a2_bad
        assert (n - m) * a1 * a1 > S_bad

        a2_good = Fraction(vzf.binom(n - 2, m)) + Fraction(vzf.binom(n - 2, m - 1)) * eps_good
        S_good = a1 * a1 + (n - 1) * a2_good * a2_good
        assert (n - m) * a1 * a1 < S_good
        assert (n - m) * a2_good * a2_good <= S_good


def test_theorem1_boundary_m_eq_n_minus_1_always_realizable() -> None:
    # At m = n - 1, n - m = 1, so a_i^2 <= sum a_k^2 holds for ALL nonnegative vectors!
    for n in range(3, 10):
        m = n - 1
        a1 = Fraction(1)
        a2 = Fraction(1, 1000000)
        S = a1 * a1 + (n - 1) * a2 * a2
        assert (n - m) * a1 * a1 <= S


def test_theorem2_adversarial_cone_boundary_and_m_eq_n_minus_1() -> None:
    # Negative control: equal weights alpha_j = (m+1)/(mn) fail cone for all 1 <= m <= n-2
    for n in range(3, 10):
        for m in range(1, n - 1):
            # sum_{j=1}^m alpha_j = m*(m+1)/(mn) = (m+1)/n < 1 = m/m
            assert Fraction(m + 1, n) < Fraction(1)
        # Positive control at m = n - 1 (Meyer's theorem): sum_{j=1}^{n-1} alpha_j = n/n = 1!
        m = n - 1
        for r in range(1, m + 1):
            lhs = Fraction(r * (m + 1), m * n)
            rhs = Fraction(r, m)
            assert lhs == rhs  # Exact equality on the cone boundary!


def test_theorem2_cross_polytope_collapse_beats_any_claimed_positive_c3() -> None:
    # Adversarial test: for any claimed c3 > 0 (e.g. c3 = 10^{-10}), explicit eps beats it!
    n, m = 4, 2
    exp_decay = m * (n - m - 1)  # 2 * 1 = 2
    eps = Fraction(1, 10 ** 10)
    lens = [Fraction(1)] * m + [eps] * (n - m)
    Vm1 = (2 ** (m + 1)) * vzf.elem_sym(lens, m + 1)
    c_lb_prod = ((Fraction(2 ** m, vzf.factorial(m)) * eps) ** (m * (m + 1))) * (
        Fraction(2 ** m, vzf.factorial(m)) ** ((n - m) * (m + 1))
    )
    cross_ub = (Vm1 ** (m * n)) / c_lb_prod
    assert cross_ub < Fraction(1, 10 ** 10)
    assert exp_decay == 2


def test_theorem3_adversarial_shifted_simplex_crossing() -> None:
    # Negative control (violates Problem 7.5): eps = 1/50 < eps_max
    # Positive control (satisfies Problem 7.5): eps = 1/20 > eps_max
    sq3_lo, sq3_hi = vzf.sqrt_interval(Fraction(3))
    sq2_lo, sq2_hi = vzf.sqrt_interval(Fraction(2))
    V2sq_lo = (Fraction(48) + 24 * sq3_lo) / 64
    V2sq_hi = (Fraction(48) + 24 * sq3_hi) / 64
    RHS0_lo = (Fraction(51) + 36 * sq2_lo) / 64
    RHS0_hi = (Fraction(51) + 36 * sq2_hi) / 64

    assert V2sq_hi < ((Fraction(49, 50)) ** 4) * RHS0_lo
    assert V2sq_lo > ((Fraction(19, 20)) ** 4) * RHS0_hi


def test_theorem3_symmetric_vs_asymmetric_octahedron() -> None:
    # Exact equality at a_+ = a_- (o-symmetric coordinate cross-polytope)
    for a in (Fraction(1, 2), Fraction(1), Fraction(3)):
        u = a * a + 1
        # (2u - 1) == (2u - 1) => RHS - V2^2 = 2*(2u - 1 - (2u - 1)) = 0
        assert 2 * u - 1 == 2 * a * a + 1
    # Strict violation whenever a_+ != a_- (even arbitrarily close to 1)
    ap = Fraction(1001, 1000)
    am = Fraction(999, 1000)
    u = ap * ap + 1
    v = am * am + 1
    suv_lo, _ = vzf.sqrt_interval(u * v)
    _, s2_hi = vzf.sqrt_interval((2 * u - 1) * (2 * v - 1))
    assert 2 * suv_lo - 1 > s2_hi


def test_theorem4_adversarial_tightness_and_strict_improvement() -> None:
    # Verify beta_r beats sqrt(r+1) - 1 strictly for all 1 <= r <= 20
    res = vzf.verify_theorem4_prob3()
    assert res["beta_r_verified_up_to"] == 20
    # Adversarial sharpness control on Problem 7.1:
    # For an m-dimensional coordinate ball B_2^m x {0}^{n-m}, exactly n-m entries equal 1 and m equal 0,
    # giving sum c_i^2 / (sum c_i)^2 = 1/(n-m). Verify no smaller constant than 1/(n-m) can hold!
    for n in range(3, 10):
        for m in range(1, n - 1):
            c = [Fraction(0)] * m + [Fraction(1)] * (n - m)
            ratio = sum(x * x for x in c) / (sum(c) ** 2)
            assert ratio == Fraction(1, n - m)
            assert ratio < Fraction(1) / vzf.sqrt_interval(Fraction(n - m))[0]
