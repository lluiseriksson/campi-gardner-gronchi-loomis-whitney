"""60-digit mpmath cross-verification against verify/certificates.json.
Author: Lluis Eriksson
"""

import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 60


def check_close(name: str, expected_str: str, val: mp.mpf, digits: int = 12) -> None:
    got = mp.nstr(val, digits + 5)
    diff = abs(val - mp.mpf(expected_str))
    tol = mp.mpf(10) ** (-digits)
    assert diff < tol, f"{name}: mismatch! cert={expected_str}, mpmath={got}, diff={diff}"


def main() -> None:
    cert_path = Path(__file__).parent / "certificates.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    # 1. Theorem 1 slab thresholds eps_*(n, m)
    for key, val_str in cert["theorem1_prob2"]["slab_thresholds"].items():
        n, m = [int(x) for x in key.strip("()").split(",")]
        eps_star = (mp.sqrt((n - 1) * (n - 1 - m)) - (n - 1 - m)) / m
        check_close(f"eps_*({n},{m})", val_str, eps_star, 12)

    # 2. Theorem 3 simplex, shifted simplex, asymmetric octahedron
    t3 = cert["theorem3_prob5a"]
    v2_sq = (mp.mpf(48) + 24 * mp.sqrt(3)) / 64
    rhs_0 = (mp.mpf(51) + 36 * mp.sqrt(2)) / 64
    check_close("simplex_V2sq", t3["simplex_V2sq"], v2_sq, 12)
    check_close("simplex_RHS", t3["simplex_RHS"], rhs_0, 12)
    check_close("simplex_ratio", t3["simplex_ratio"], v2_sq / rhs_0, 12)

    eps_max = 1 - (v2_sq / rhs_0) ** mp.mpf("0.25")
    check_close("shifted_simplex_eps_max", t3["shifted_simplex_eps_max"], eps_max, 12)
    check_close(
        "shifted_simplex_1_50_ratio",
        t3["shifted_simplex_1_50_ratio"],
        v2_sq / ((mp.mpf(49) / 50) ** 4 * rhs_0),
        12,
    )

    v2_oct = mp.mpf(21) / 2 + 3 * mp.sqrt(6)
    rhs_oct = mp.mpf(37) / 2
    check_close("octahedron_2_half_V2sq", t3["octahedron_2_half_V2sq"], v2_oct, 12)
    check_close("octahedron_2_half_ratio", t3["octahedron_2_half_ratio"], v2_oct / rhs_oct, 12)

    # 3. Theorem 4 beta_r = sqrt(pi) * Gamma((r+1)/2) / Gamma(r/2)
    t4 = cert["theorem4_prob3"]
    for r_str, entry in t4["beta_table"].items():
        r = int(r_str)
        beta_r = mp.sqrt(mp.pi) * mp.gamma(mp.mpf(r + 1) / 2) / mp.gamma(mp.mpf(r) / 2)
        check_close(f"beta_{r}", entry["beta_r"], beta_r, 12)
        check_close(f"1/(1+beta_{r})", entry["inv_1_plus_beta_r"], 1 / (1 + beta_r), 12)
        check_close(f"1/sqrt({r+1})", entry["inv_sqrt_r_plus_1"], 1 / mp.sqrt(r + 1), 12)
        assert 1 / (1 + beta_r) < 1 / mp.sqrt(r + 1)

    # Check beta_r >= sqrt(r) and 1+beta_r > sqrt(r+1) up to r=100 at 60 digits
    for r in range(1, 101):
        beta_r = mp.sqrt(mp.pi) * mp.gamma(mp.mpf(r + 1) / 2) / mp.gamma(mp.mpf(r) / 2)
        assert beta_r >= mp.sqrt(r) - mp.mpf("1e-55")
        assert 1 + beta_r > mp.sqrt(r + 1)

    # 4. Theorem 4 R^5 m=2 zonotope cross-check
    vecs = [
        (1, 0, 0, 1, 0),
        (0, 1, 0, 1, 1),
        (0, 0, 1, 0, 1),
        (1, 1, 0, 0, 1),
        (1, 0, 1, 1, 1),
    ]
    projs = [mp.mpf(0)] * 5
    for a in range(len(vecs)):
        for b in range(a + 1, len(vecs)):
            for i in range(5):
                ua = vecs[a][:i] + vecs[a][i + 1:]
                ub = vecs[b][:i] + vecs[b][i + 1:]
                d11 = sum(x * x for x in ua)
                d22 = sum(x * x for x in ub)
                d12 = sum(x * y for x, y in zip(ua, ub))
                projs[i] += mp.sqrt(d11 * d22 - d12 * d12)
    for i in range(5):
        check_close(f"zonotope_proj_{i}", t4["zonotope_R5_m2_proj"][i], projs[i], 10)
    ratio = sum(p * p for p in projs) / (sum(projs) ** 2)
    check_close("zonotope_R5_m2_ratio", t4["zonotope_R5_m2_ratio"], ratio, 10)
    assert ratio < mp.mpf(1) / 3

    # Theorem 3(b) unfolding certificate for P_sq = conv(3 unit squares)
    t3 = cert["theorem3_prob5a"]
    sq3 = mp.sqrt(3)
    v2_psq = 6 + 2 * sq3
    sqH_psq = 4 * sq3
    gap_psq = 6 - 2 * sq3
    a_ch = mp.sqrt(2 + sq3)
    R_psq = a_ch / sq3
    stab_psq = R_psq * 3 * (2 - a_ch)
    check_close("unfolding_Psq_V2", t3["unfolding_Psq_V2"], v2_psq, 12)
    check_close("unfolding_Psq_sqrtH", t3["unfolding_Psq_sqrtH"], sqH_psq, 12)
    check_close("unfolding_Psq_gap", t3["unfolding_Psq_gap"], gap_psq, 12)
    check_close("unfolding_Psq_chord", t3["unfolding_Psq_chord"], a_ch, 12)
    check_close("unfolding_Psq_stab_lb", t3["unfolding_Psq_stab_lb"], stab_psq, 12)
    assert gap_psq > stab_psq > 0

    # Theorem 4(c) 3D non-zonoid simplex in R^5, m=2
    s_verts = [(1, 0, 0, 1, 0), (0, 1, 0, 1, 1), (0, 0, 1, 0, 1)]
    face_pairs = [
        (s_verts[0], s_verts[1]),
        (s_verts[0], s_verts[2]),
        (s_verts[1], s_verts[2]),
        (tuple(b - a for a, b in zip(s_verts[0], s_verts[1])),
         tuple(c - a for a, c in zip(s_verts[0], s_verts[2]))),
    ]
    def gdet(u, v):
        return sum(x*x for x in u) * sum(y*y for y in v) - (sum(x*y for x, y in zip(u, v)) ** 2)
    s_v2 = sum(mp.sqrt(gdet(u, v)) / 4 for u, v in face_pairs)
    s_projs = [mp.mpf(0)] * 5
    for u, v in face_pairs:
        for i in range(5):
            s_projs[i] += mp.sqrt(gdet(u[:i] + u[i+1:], v[:i] + v[i+1:])) / 4
    check_close("simplex_R5_m2_V2", t4["simplex_R5_m2_V2"], s_v2, 10)
    for i in range(5):
        check_close(f"simplex_R5_m2_proj_{i}", t4["simplex_R5_m2_proj"][i], s_projs[i], 10)
    s_ratio = sum(p * p for p in s_projs) / (sum(s_projs) ** 2)
    check_close("simplex_R5_m2_ratio", t4["simplex_R5_m2_ratio"], s_ratio, 10)
    assert 3 * s_v2 < sum(s_projs)
    assert s_ratio < mp.mpf(1) / 3

    print("HP_60_DIGITS_VERIFIED")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
