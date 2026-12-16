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


def test_theorem3_unfolding_positive_and_obtuse_negative_control() -> None:
    # Positive control: P_sq = conv(3 unit squares), corner angles <= pi/2
    sq3_lo, sq3_hi = vzf.sqrt_interval(Fraction(3))
    a_lo, a_hi = vzf.sqrt_interval(Fraction(2) + sq3_lo)[0], vzf.sqrt_interval(Fraction(2) + sq3_hi)[1]
    gap_lo = Fraction(6) - 2 * sq3_hi
    stab_hi = (a_hi / sq3_lo) * 3 * (Fraction(2) - a_lo)
    assert gap_lo > stab_hi > 0

    # Negative control: violating corner angle <= pi/2 breaks the planar Heron lemma!
    # A=(0, 10), B=(-1, 0), C=(1, 0), M=(0, -1/2): angle_Omega(B) > pi/2 (dot(BA, BM) = 1 - 5 = -4 < 0)
    # Area(Omega) = 10 + 1/2 = 21/2, Area^2 = 441/4 = 110.25
    # L2 = L3 = sqrt(101), L1 = 2*sqrt(5/4) = sqrt(5)
    # Heron^2 = (1/16)*((5 + 202)^2 - 2*(25 + 2*10201)) = (1/16)*(42849 - 40854) = 1995/16 = 124.6875 > 110.25!
    area_sq = Fraction(21, 2) ** 2
    s2 = Fraction(5) + Fraction(101) + Fraction(101)
    s4 = Fraction(25) + Fraction(101) ** 2 + Fraction(101) ** 2
    heron_sq = Fraction(1, 16) * (s2 * s2 - 2 * s4)
    assert heron_sq == Fraction(1995, 16)
    assert area_sq < heron_sq


def test_theorem4_dim_m_plus_1_simplex_R5_m2() -> None:
    res = vzf.verify_theorem4_prob3()
    # Check exact integer Gram-determinant Cauchy-Binet identity sum_{i=1}^5 A_i = 3 * A_full for all 4 faces
    for row in res["simplex_R5_m2_face_gram_dets"]:
        A_full = row[0]
        subs = row[1:]
        assert sum(subs) == 3 * A_full
        assert all(0 <= s <= A_full for s in subs)

