"""Exact zero-float rational and rigorous interval verifier for:
'Resolution of Four Open Problems of Campi, Gardner, and Gronchi on Reverse
and Dual Loomis-Whitney-Type Inequalities for Intrinsic Volumes'
Author: Lluis Eriksson

Strictly zero-float: AST audit verifies (0 float literals, 0 float calls, 0 forbidden imports).
Uses only Python stdlib (ast, fractions, json, pathlib) with pure integer arithmetic.
"""

import ast
import json
from fractions import Fraction
from pathlib import Path


def isqrt_exact(n: int) -> int:
    """Pure-integer floor square root via Newton iteration (no math import)."""
    if n < 0:
        raise ValueError("negative argument")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def sqrt_interval(q: Fraction, scale_pow10: int = 35) -> tuple[Fraction, Fraction]:
    """Rigorous rational interval [lo, hi] containing sqrt(q) for q >= 0."""
    if q < 0:
        raise ValueError("negative argument")
    if q == 0:
        return (Fraction(0), Fraction(0))
    S = 10 ** scale_pow10
    num = q.numerator * S * S
    den = q.denominator
    k = isqrt_exact(num // den)
    while Fraction(k * k, S * S) > q:
        k -= 1
    while Fraction((k + 1) * (k + 1), S * S) < q:
        k += 1
    lo = Fraction(k, S)
    hi = Fraction(k + 1, S)
    assert lo * lo <= q <= hi * hi
    return (lo, hi)


def root4_interval(q: Fraction, scale_pow10: int = 35) -> tuple[Fraction, Fraction]:
    """Rigorous rational interval [lo, hi] containing q^(1/4) for q >= 0."""
    lo1, hi1 = sqrt_interval(q, scale_pow10 + 4)
    lo2, _ = sqrt_interval(lo1, scale_pow10)
    _, hi2 = sqrt_interval(hi1, scale_pow10)
    assert lo2 ** 4 <= q <= hi2 ** 4
    return (lo2, hi2)


def pi_interval(terms: int = 30) -> tuple[Fraction, Fraction]:
    """Rigorous rational interval [pi_lo, pi_hi] via Machin's formula:
    pi/4 = 4*arctan(1/5) - arctan(1/239).
    Alternating Taylor series for arctan(1/m) gives exact alternating brackets.
    """
    def atan_inv(m: int, n_terms: int) -> tuple[Fraction, Fraction]:
        s = Fraction(0)
        m2 = m * m
        p = m
        for k in range(n_terms):
            term = Fraction(1, (2 * k + 1) * p)
            if k % 2 == 0:
                s += term
            else:
                s -= term
            p *= m2
        next_term = Fraction(1, (2 * n_terms + 1) * p)
        if n_terms % 2 == 0:
            return (s, s + next_term)
        else:
            return (s - next_term, s)

    a5_lo, a5_hi = atan_inv(5, terms)
    a239_lo, a239_hi = atan_inv(239, terms)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    assert pi_lo < pi_hi
    assert Fraction(3141592653589793, 10 ** 15) < pi_lo < pi_hi < Fraction(3141592653589794, 10 ** 15)
    return (pi_lo, pi_hi)


def fmt_interval(lo: Fraction, hi: Fraction, digits: int = 12) -> str:
    """Format decimal string certified to `digits` places after decimal point."""
    S = 10 ** digits
    assert hi - lo < Fraction(1, 10 ** (digits + 6)), f"interval too wide: {hi - lo}"
    r_lo = (lo * S + Fraction(1, 2)).__floor__()
    r_hi = (hi * S + Fraction(1, 2)).__floor__()
    assert r_lo == r_hi, f"rounding ambiguity at {digits} digits: {r_lo} vs {r_hi}"
    int_part = r_lo // S
    frac_part = r_lo % S
    return f"{int_part}.{frac_part:0{digits}d}"


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    r = 1
    for i in range(1, min(k, n - k) + 1):
        r = r * (n - i + 1) // i
    return r


def factorial(n: int) -> int:
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def elem_sym(vals: list[Fraction], k: int) -> Fraction:
    """Exact elementary symmetric polynomial e_k(vals)."""
    n = len(vals)
    if k == 0:
        return Fraction(1)
    if k > n or k < 0:
        return Fraction(0)
    dp = [Fraction(0)] * (k + 1)
    dp[0] = Fraction(1)
    for v in vals:
        for j in range(k, 0, -1):
            dp[j] += dp[j - 1] * v
    return dp[k]


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_T(A: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def verify_theorem1_prob2() -> dict:
    """Theorem 1: Complete resolution of Problem 7.2 (prob2).
    1) Verify exact 2x2 zero-off-diagonal Givens step.
    2) Construct and verify an explicit non-decomposable 4x4 rational rank-2 projection Q
       with 4 distinct prescribed diagonal entries via 3 exact Pythagorean Givens rotations.
    3) Verify slab non-realizability threshold eps_*(n, m) for all 3 <= n <= 12, 1 <= m <= n-2.
    """
    for a, c, d in [
        (Fraction(1), Fraction(0), Fraction(16, 25)),
        (Fraction(1), Fraction(9, 25), Fraction(369, 625)),
        (Fraction(481, 625), Fraction(0), Fraction(144 * 481, 169 * 625)),
    ]:
        assert Fraction(0) <= c < d < a <= Fraction(1)
        c2 = (d - c) / (a - c)
        s2 = (a - d) / (a - c)
        assert c2 + s2 == Fraction(1)
        assert a * c2 + c * s2 == d
        assert a * s2 + c * c2 == a + c - d
        assert Fraction(0) < a + c - d < Fraction(1)

    Q = [[Fraction(1 if i == j and i < 2 else 0) for j in range(4)] for i in range(4)]

    def apply_givens(M, p, q, cs, sn):
        assert cs * cs + sn * sn == Fraction(1)
        assert M[p][q] == Fraction(0) and M[q][p] == Fraction(0)
        G = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
        G[p][p] = cs
        G[p][q] = -sn
        G[q][p] = sn
        G[q][q] = cs
        return mat_mul(mat_mul(G, M), mat_T(G))

    Q = apply_givens(Q, 0, 2, Fraction(4, 5), Fraction(3, 5))
    Q = apply_givens(Q, 1, 2, Fraction(3, 5), Fraction(4, 5))
    Q = apply_givens(Q, 2, 3, Fraction(12, 13), Fraction(5, 13))

    assert Q == mat_T(Q), "Q not symmetric"
    assert mat_mul(Q, Q) == Q, "Q not idempotent"
    diag_Q = [Q[i][i] for i in range(4)]
    assert sum(diag_Q) == Fraction(2), "trace != 2"
    assert len(set(diag_Q)) == 4, "diagonals not distinct"
    expected_diag = [
        Fraction(16, 25),
        Fraction(369, 625),
        Fraction(69264, 105625),
        Fraction(12025, 105625),
    ]
    assert diag_Q == expected_diag
    assert Q[0][2] != 0 and Q[1][2] != 0 and Q[2][3] != 0 and Q[0][3] != 0

    thresholds = {}
    for n in range(3, 13):
        for m in range(1, n - 1):
            rad = Fraction((n - 1) * (n - 1 - m))
            r_lo, r_hi = sqrt_interval(rad)
            e_lo = (r_lo - (n - 1 - m)) / m
            e_hi = (r_hi - (n - 1 - m)) / m
            assert Fraction(0) < e_lo <= e_hi < Fraction(1)
            eps_below = e_lo - Fraction(1, 1000)
            if eps_below <= 0:
                eps_below = e_lo / 2
            a1 = Fraction(binom(n - 1, m))
            a2_below = Fraction(binom(n - 2, m)) + Fraction(binom(n - 2, m - 1)) * eps_below
            S_below = a1 * a1 + (n - 1) * a2_below * a2_below
            assert a1 * a1 * (n - m) > S_below, f"Expected violation below eps_* at ({n},{m})"
            eps_above = e_hi + Fraction(1, 1000)
            a2_above = Fraction(binom(n - 2, m)) + Fraction(binom(n - 2, m - 1)) * eps_above
            S_above = a1 * a1 + (n - 1) * a2_above * a2_above
            assert a1 * a1 * (n - m) < S_above, f"Expected realizability above eps_* at ({n},{m})"
            assert a2_above * a2_above * (n - m) <= S_above
            if n <= 6:
                thresholds[f"({n},{m})"] = fmt_interval(e_lo, e_hi, 12)

    return {
        "rational_4x4_diag": [str(x) for x in diag_Q],
        "rational_4x4_Q": [[str(x) for x in row] for row in Q],
        "slab_thresholds": thresholds,
        "slab_pairs_checked": sum(n - 2 for n in range(3, 13)),
    }


def verify_theorem2_prob5() -> dict:
    """Theorem 2: Complete negative resolution of Problem 7.4 (prob5) +
    exact feasibility cone iff classification + universal unconditional repair constant.
    """
    collapse_table = {}
    for n in range(3, 9):
        for m in range(1, n - 1):
            exp_decay = m * (n - m - 1)
            assert exp_decay >= m >= 1
            ratios = []
            for denom in (10, 100, 1000):
                eps = Fraction(1, denom)
                lens = [Fraction(1)] * m + [eps] * (n - m)
                Vm1 = (2 ** (m + 1)) * elem_sym(lens, m + 1)
                sec_prod = Fraction(1)
                for i in range(n):
                    sub = lens[:i] + lens[i + 1:]
                    Vm_i = (2 ** m) * elem_sym(sub, m)
                    sec_prod *= Vm_i ** (m + 1)
                box_ratio = (Vm1 ** (m * n)) / sec_prod
                bound = (Fraction(binom(n, m + 1)) ** (m * n)) / (Fraction(n - m) ** (m * (m + 1))) * (eps ** exp_decay)
                assert box_ratio <= bound
                c_lb_prod = ((Fraction(2 ** m, factorial(m)) * eps) ** (m * (m + 1))) * (
                    Fraction(2 ** m, factorial(m)) ** ((n - m) * (m + 1))
                )
                cross_ub = (Vm1 ** (m * n)) / c_lb_prod
                cross_closed = (
                    (Fraction(factorial(m)) ** (n * (m + 1)))
                    * (Fraction(binom(n, m + 1)) ** (m * n))
                    * (eps ** exp_decay)
                )
                assert cross_ub <= cross_closed
                ratios.append((denom, box_ratio, cross_ub))
            assert ratios[0][1] > ratios[1][1] > ratios[2][1] > 0
            assert ratios[0][2] > ratios[1][2] > ratios[2][2] > 0
            if n <= 5:
                collapse_table[f"({n},{m})"] = {
                    "decay_exponent": exp_decay,
                    "box_ratio_eps_1_100": f"{ratios[1][1].numerator}/{ratios[1][1].denominator}",
                }

    repair_constants = {}
    order_checks = 0
    for n in range(3, 8):
        for m in range(1, n):
            c_pow_m = Fraction(1, (factorial(m + 1) ** m) * (binom(n - 1, m) ** (m + 1)))
            if n <= 5:
                repair_constants[f"({n},{m})"] = str(c_pow_m)
            test_tuples = [
                [Fraction(1)] * n,
                [Fraction(n - i) for i in range(n)],
                [Fraction(100)] * m + [Fraction(1)] * (n - m),
                [Fraction(1000)] * (m + 1) + [Fraction(1)] * (n - m - 1),
                [Fraction(2 ** (n - 1 - i)) for i in range(n)],
            ]
            for a in test_tuples:
                es = [elem_sym(a[:j] + a[j + 1:], m) for j in range(n)]
                for j in range(n - 1):
                    assert es[j] <= es[j + 1]
                prod_em = Fraction(1)
                for j in range(m + 1):
                    prod_em *= es[j]
                prod_a = Fraction(1)
                for j in range(m + 1):
                    prod_a *= a[j]
                assert prod_em <= (binom(n - 1, m) ** (m + 1)) * (prod_a ** m)
                order_checks += 1

    alpha_infeas_r1 = [Fraction(1, 3), Fraction(2, 3), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)]
    assert sum(alpha_infeas_r1) == Fraction(3, 2)
    assert Fraction(1, 2) - alpha_infeas_r1[0] == Fraction(1, 6)
    r_vals = []
    for denom in (10, 100, 1000):
        eps = Fraction(1, denom)
        lens = [Fraction(1)] + [eps] * 4
        V3 = 8 * elem_sym(lens, 3)
        secs = sorted([4 * elem_sym(lens[:i] + lens[i + 1:], 2) for i in range(5)])
        val6 = (V3 ** 6) / (secs[0] ** 2 * secs[1] ** 4 * secs[2] * secs[3] * secs[4])
        r_vals.append(val6)
    assert r_vals[0] > r_vals[1] > r_vals[2] > 0

    return {
        "collapse_pairs_checked": sum(n - 2 for n in range(3, 9)),
        "order_stat_checks": order_checks,
        "collapse_samples": collapse_table,
        "repair_constants_c_pow_m": repair_constants,
    }


def verify_theorem3_prob5a() -> dict:
    """Theorem 3: Complete negative resolution of Problem 7.5 (prob5a) as stated
    + exact shifted-simplex threshold + one-axis asymmetric octahedron theorem
    + positive o-symmetric coordinate bipyramid repair.
    """
    assert 8 * 8 * 3 == 192
    assert 1 + 12 * 12 * 2 == 289
    assert 192 < 289

    sq3_lo, sq3_hi = sqrt_interval(Fraction(3))
    sq2_lo, sq2_hi = sqrt_interval(Fraction(2))
    V2sq_lo = (Fraction(48) + 24 * sq3_lo) / 64
    V2sq_hi = (Fraction(48) + 24 * sq3_hi) / 64
    RHS0_lo = (Fraction(51) + 36 * sq2_lo) / 64
    RHS0_hi = (Fraction(51) + 36 * sq2_hi) / 64
    assert V2sq_hi < RHS0_lo
    ratio_T_lo = V2sq_lo / RHS0_hi
    ratio_T_hi = V2sq_hi / RHS0_lo

    q_lo = V2sq_lo / RHS0_hi
    q_hi = V2sq_hi / RHS0_lo
    r4_lo, _ = root4_interval(q_lo)
    _, r4_hi = root4_interval(q_hi)
    eps_max_lo = Fraction(1) - r4_hi
    eps_max_hi = Fraction(1) - r4_lo
    assert Fraction(3, 100) < eps_max_lo < eps_max_hi < Fraction(32, 1000)

    eps_wit = Fraction(1, 50)
    assert Fraction(0) < eps_wit < Fraction(1, 3)
    factor4 = (Fraction(1) - eps_wit) ** 4
    assert V2sq_hi < factor4 * RHS0_lo
    rat_shifted_lo = V2sq_lo / (factor4 * RHS0_hi)
    rat_shifted_hi = V2sq_hi / (factor4 * RHS0_lo)

    s1_sq = Fraction(8)
    s2_sq = Fraction(45, 4)
    rhs_oct = Fraction(1, 16) * ((s1_sq + 2 * s2_sq) ** 2 - 2 * (s1_sq ** 2 + 2 * s2_sq ** 2))
    assert rhs_oct == Fraction(37, 2)
    assert (3 * 3 * 6) == 54 < 64 == (8 * 8)
    sq6_lo, sq6_hi = sqrt_interval(Fraction(6))
    v2_oct_lo = Fraction(21, 2) + 3 * sq6_lo
    v2_oct_hi = Fraction(21, 2) + 3 * sq6_hi
    assert v2_oct_hi < rhs_oct
    rat_oct_lo = v2_oct_lo / rhs_oct
    rat_oct_hi = v2_oct_hi / rhs_oct

    asym_checks = 0
    for ap, am in [
        (Fraction(2), Fraction(1, 2)),
        (Fraction(3), Fraction(1)),
        (Fraction(11, 10), Fraction(9, 10)),
        (Fraction(101, 100), Fraction(99, 100)),
        (Fraction(5), Fraction(1, 5)),
    ]:
        u = ap * ap + 1
        v = am * am + 1
        suv_lo, _ = sqrt_interval(u * v)
        _, s2_hi = sqrt_interval((2 * u - 1) * (2 * v - 1))
        diff_lo = 2 * (2 * suv_lo - 1 - s2_hi)
        assert diff_lo > 0, f"Expected strict violation for ({ap},{am})"
        asym_checks += 1

    bipyramid_checks = 0
    for a in (Fraction(1, 3), Fraction(1), Fraction(5, 2), Fraction(10)):
        for b in (Fraction(1, 2), Fraction(1), Fraction(3)):
            for c in (Fraction(1, 2), Fraction(2), Fraction(4)):
                for s1 in (Fraction(3), Fraction(4), Fraction(7, 2)):
                    s1sq = s1 * s1
                    s2sq = 4 * (a * a + c * c)
                    s3sq = 4 * (a * a + b * b)
                    rhs_bp = Fraction(1, 16) * (
                        (s1sq + s2sq + s3sq) ** 2 - 2 * (s1sq ** 2 + s2sq ** 2 + s3sq ** 2)
                    )
                    lhs_lb = a * a * s1sq + 4 * b * b * c * c
                    expected_sq = (Fraction(1, 4) * s1sq - (b * b + c * c)) ** 2
                    assert lhs_lb - rhs_bp == expected_sq
                    bipyramid_checks += 1

    # Exact zero-float unfolding certificate for P_sq = conv(3 unit squares):
    # V2(P_sq) = 6 + 2*sqrt(3), sqrt(H) = 4*sqrt(3), gap = 6 - 2*sqrt(3)
    # Unfolded equilateral chord a = sqrt(2 + sqrt(3)), circumradius R = a / sqrt(3),
    # stability bound R * 3 * (2 - a) = sqrt(3) * a * (2 - a)
    v2_psq_lo = Fraction(6) + 2 * sq3_lo
    v2_psq_hi = Fraction(6) + 2 * sq3_hi
    sqH_psq_lo = 4 * sq3_lo
    sqH_psq_hi = 4 * sq3_hi
    gap_psq_lo = Fraction(6) - 2 * sq3_hi
    gap_psq_hi = Fraction(6) - 2 * sq3_lo
    a_ch_lo, _ = sqrt_interval(Fraction(2) + sq3_lo)
    _, a_ch_hi = sqrt_interval(Fraction(2) + sq3_hi)
    R_psq_lo = a_ch_lo / sq3_hi
    R_psq_hi = a_ch_hi / sq3_lo
    stab_psq_lo = R_psq_lo * 3 * (Fraction(2) - a_ch_hi)
    stab_psq_hi = R_psq_hi * 3 * (Fraction(2) - a_ch_lo)
    assert Fraction(0) < stab_psq_lo < stab_psq_hi < gap_psq_lo < gap_psq_hi

    return {
        "simplex_V2sq": fmt_interval(V2sq_lo, V2sq_hi, 12),
        "simplex_RHS": fmt_interval(RHS0_lo, RHS0_hi, 12),
        "simplex_ratio": fmt_interval(ratio_T_lo, ratio_T_hi, 12),
        "shifted_simplex_eps_max": fmt_interval(eps_max_lo, eps_max_hi, 12),
        "shifted_simplex_1_50_ratio": fmt_interval(rat_shifted_lo, rat_shifted_hi, 12),
        "octahedron_2_half_V2sq": fmt_interval(v2_oct_lo, v2_oct_hi, 12),
        "octahedron_2_half_RHS": "18.500000000000",
        "octahedron_2_half_ratio": fmt_interval(rat_oct_lo, rat_oct_hi, 12),
        "asym_octahedron_checks": asym_checks,
        "bipyramid_identity_checks": bipyramid_checks,
        "unfolding_Psq_V2": fmt_interval(v2_psq_lo, v2_psq_hi, 12),
        "unfolding_Psq_sqrtH": fmt_interval(sqH_psq_lo, sqH_psq_hi, 12),
        "unfolding_Psq_gap": fmt_interval(gap_psq_lo, gap_psq_hi, 12),
        "unfolding_Psq_chord": fmt_interval(a_ch_lo, a_ch_hi, 12),
        "unfolding_Psq_stab_lb": fmt_interval(stab_psq_lo, stab_psq_hi, 12),
    }


def verify_theorem4_prob3() -> dict:
    """Theorem 4: Complete resolution of Problem 7.1 (prob3 / eq. (11)) for all compact
    convex sets via universal constant 1/(1 + beta_{n-m-1}) < 1/sqrt(n-m), plus exact
    sharp constant 1/(n-m) and (CGconj) for all zonoids.
    """
    pi_lo, pi_hi = pi_interval(30)
    betas: dict[int, tuple[Fraction, Fraction]] = {}
    betas[1] = (Fraction(1), Fraction(1))
    betas[2] = (pi_lo / 2, pi_hi / 2)
    for r in range(1, 25):
        lo, hi = betas[r]
        betas[r + 2] = (lo * Fraction(r + 1, r), hi * Fraction(r + 1, r))

    beta_table = {}
    for r in range(1, 21):
        b_lo, b_hi = betas[r]
        bn_lo, bn_hi = betas[r + 1]
        assert b_lo * bn_lo <= pi_hi * r / 2
        assert pi_lo * r / 2 <= b_hi * bn_hi
        assert b_lo * b_lo >= Fraction(r), f"beta_{r} < sqrt({r})"
        assert (1 + b_lo) * (1 + b_lo) > Fraction(r + 1), f"1+beta_{r} <= sqrt({r+1})"
        inv_hi = Fraction(1) / (1 + b_lo)
        inv_lo = Fraction(1) / (1 + b_hi)
        sq_lo, sq_hi = sqrt_interval(Fraction(r + 1))
        assert inv_hi < Fraction(1) / sq_hi
        if r <= 6:
            beta_table[str(r)] = {
                "beta_r": fmt_interval(b_lo, b_hi, 12),
                "inv_1_plus_beta_r": fmt_interval(inv_lo, inv_hi, 12),
                "inv_sqrt_r_plus_1": fmt_interval(Fraction(1) / sq_hi, Fraction(1) / sq_lo, 12),
            }

    vecs = [
        (1, 0, 0, 1, 0),
        (0, 1, 0, 1, 1),
        (0, 0, 1, 0, 1),
        (1, 1, 0, 0, 1),
        (1, 0, 1, 1, 1),
    ]

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def area2(u, v):
        return Fraction(dot(u, u) * dot(v, v) - dot(u, v) ** 2)

    n, m = 5, 2
    proj_lo = [Fraction(0)] * n
    proj_hi = [Fraction(0)] * n
    for a in range(len(vecs)):
        for b in range(a + 1, len(vecs)):
            A_full = area2(vecs[a], vecs[b])
            assert A_full > 0
            sum_sub = Fraction(0)
            for i in range(n):
                ua = vecs[a][:i] + vecs[a][i + 1:]
                ub = vecs[b][:i] + vecs[b][i + 1:]
                A_i = area2(ua, ub)
                assert Fraction(0) <= A_i <= A_full
                sum_sub += A_i
                lo_i, hi_i = sqrt_interval(A_i)
                proj_lo[i] += lo_i
                proj_hi[i] += hi_i
            assert sum_sub == (n - m) * A_full

    sum_lo = sum(proj_lo)
    sum_hi = sum(proj_hi)
    for k in range(n):
        assert proj_hi[k] * (n - m) < sum_lo, f"CGconj failed at k={k}"
    sum_sq_hi = sum(x * x for x in proj_hi)
    assert sum_sq_hi * (n - m) < sum_lo * sum_lo, "Sharp 1/(n-m) reverse CS failed"

    # Non-zonoid 3D simplex K = conv{0, v1, v2, v3} in R^5 (dim K = m + 1 = 3, m = 2, n = 5)
    # 4 triangular 2-faces: (0,v1,v2), (0,v1,v3), (0,v2,v3), (v1,v2,v3)
    # Edge pairs for each face: (v1,v2), (v1,v3), (v2,v3), (v2-v1, v3-v1)
    s_verts = [
        (1, 0, 0, 1, 0),
        (0, 1, 0, 1, 1),
        (0, 0, 1, 0, 1),
    ]
    def vsub(u, v):
        return tuple(a - b for a, b in zip(u, v))
    face_pairs = [
        (s_verts[0], s_verts[1]),
        (s_verts[0], s_verts[2]),
        (s_verts[1], s_verts[2]),
        (vsub(s_verts[1], s_verts[0]), vsub(s_verts[2], s_verts[0])),
    ]
    # V_2(K) = (1/2) * sum_faces (1/2)*sqrt(area2) = (1/4) * sum_faces sqrt(area2)
    simp_V2_lo = Fraction(0)
    simp_V2_hi = Fraction(0)
    simp_proj_lo = [Fraction(0)] * n
    simp_proj_hi = [Fraction(0)] * n
    simp_face_sq = []
    for u, v in face_pairs:
        A_f = area2(u, v)
        assert A_f > 0
        lo_f, hi_f = sqrt_interval(A_f)
        simp_V2_lo += lo_f / 4
        simp_V2_hi += hi_f / 4
        row_sq = [int(A_f)]
        sum_sub = Fraction(0)
        for i in range(n):
            ui = u[:i] + u[i + 1:]
            vi = v[:i] + v[i + 1:]
            A_i = area2(ui, vi)
            assert Fraction(0) <= A_i <= A_f
            sum_sub += A_i
            row_sq.append(int(A_i))
            lo_i, hi_i = sqrt_interval(A_i)
            simp_proj_lo[i] += lo_i / 4
            simp_proj_hi[i] += hi_i / 4
        assert sum_sub == (n - m) * A_f
        simp_face_sq.append(row_sq)

    simp_sum_lo = sum(simp_proj_lo)
    simp_sum_hi = sum(simp_proj_hi)
    # Verify CG33: (n - m) * V_2(K) <= sum V_2(K | e_i^perp)
    assert (n - m) * simp_V2_hi < simp_sum_lo
    # Verify CGconj: (n - m) * V_2(K | e_k^perp) <= sum V_2(K | e_i^perp)
    for k in range(n):
        assert (n - m) * simp_proj_hi[k] < simp_sum_lo
    # Verify sharp 1/(n-m) reverse Cauchy-Schwarz
    simp_sumsq_lo = sum(x * x for x in simp_proj_lo)
    simp_sumsq_hi = sum(x * x for x in simp_proj_hi)
    assert (n - m) * simp_sumsq_hi < simp_sum_lo * simp_sum_lo

    return {
        "beta_r_verified_up_to": 20,
        "beta_table": beta_table,
        "zonotope_R5_m2_generators": [list(v) for v in vecs],
        "zonotope_R5_m2_proj": [fmt_interval(proj_lo[i], proj_hi[i], 10) for i in range(n)],
        "zonotope_R5_m2_ratio": fmt_interval(
            sum(x * x for x in proj_lo) / (sum_hi * sum_hi),
            sum_sq_hi / (sum_lo * sum_lo),
            10,
        ),
        "simplex_R5_m2_face_gram_dets": simp_face_sq,
        "simplex_R5_m2_V2": fmt_interval(simp_V2_lo, simp_V2_hi, 10),
        "simplex_R5_m2_proj": [fmt_interval(simp_proj_lo[i], simp_proj_hi[i], 10) for i in range(n)],
        "simplex_R5_m2_ratio": fmt_interval(
            simp_sumsq_lo / (simp_sum_hi * simp_sum_hi),
            simp_sumsq_hi / (simp_sum_lo * simp_sum_lo),
            10,
        ),
    }


def ast_audit(path: Path) -> tuple[int, int, int]:
    """Strict AST audit: returns (float_literals, float_calls, forbidden_imports)."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    forbidden = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "random", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                bad_imports += 1
    return (float_lits, float_calls, bad_imports)


def main() -> None:
    audit = ast_audit(Path(__file__))
    assert audit == (0, 0, 0), f"AST audit failed: {audit}"
    res = {
        "ast_audit": list(audit),
        "theorem1_prob2": verify_theorem1_prob2(),
        "theorem2_prob5": verify_theorem2_prob5(),
        "theorem3_prob5a": verify_theorem3_prob5a(),
        "theorem4_prob3": verify_theorem4_prob3(),
    }
    out_path = Path(__file__).parent / "certificates.json"
    out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print(f"AST_AUDIT={audit}")
    print("THEOREM_1_PROB2_PASS")
    print("THEOREM_2_PROB5_PASS")
    print("THEOREM_3_PROB5A_PASS")
    print("THEOREM_4_PROB3_PASS")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()
