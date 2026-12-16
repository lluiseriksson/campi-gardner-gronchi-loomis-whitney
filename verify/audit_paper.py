"""Audit script for paper/main.tex, paper/main.pdf, and exact parity with verify/certificates.json.
Author: Lluis Eriksson
"""

import json
import re
import subprocess
from fractions import Fraction
from pathlib import Path


def main() -> None:
    repo = Path(__file__).resolve().parents[1]
    tex_path = repo / "paper" / "main.tex"
    log_path = repo / "paper" / "pdflatex.log"
    cert_path = repo / "verify" / "certificates.json"

    tex = tex_path.read_text(encoding="utf-8")
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    # 1. Check zero dashes (-- / --- / unicode en/em dash)
    assert "--" not in tex, "Found '--' in paper/main.tex!"
    assert "\u2013" not in tex, "Found Unicode en-dash in paper/main.tex!"
    assert "\u2014" not in tex, "Found Unicode em-dash in paper/main.tex!"

    # 2. Check canonical author name (zero accented Lluis)
    assert "Llu\u00eds" not in tex, "Found accented Lluis in paper/main.tex!"
    assert "Llu\\'i" not in tex and "Llu\\'{i}" not in tex, "Found TeX-accented Lluis!"
    assert "Lluis Eriksson" in tex, "Missing canonical author 'Lluis Eriksson'!"

    # 3. Check pdflatex log for zero warnings / overfull / underfull
    if log_path.exists():
        log = log_path.read_text(encoding="utf-8", errors="ignore")
        bad = [
            line for line in log.splitlines()
            if any(k in line for k in ("Warning", "Overfull", "Underfull", "Fatal", "Emergency"))
        ]
        if bad:
            print("LATEX_WARNINGS_FOUND:")
            for b in bad:
                print(" ", b)
            raise SystemExit(1)
        print("LATEX_AUDIT=ZERO_WARNINGS_OVERFULLS_UNDERFULLS")

    # 4. Check PDF text for zero em-dash/en-dash/accented Lluis
    pdf_path = repo / "paper" / "main.pdf"
    if pdf_path.exists():
        pdf_txt = subprocess.check_output(["pdftotext", str(pdf_path), "-"], text=True)
        assert "\u2013" not in pdf_txt, "Found en-dash in compiled PDF!"
        assert "\u2014" not in pdf_txt, "Found em-dash in compiled PDF!"
        assert "Llu\u00eds" not in pdf_txt, "Found accented Lluis in compiled PDF!"
        assert "Lluis Eriksson" in pdf_txt
        pages = subprocess.check_output(["pdfinfo", str(pdf_path)], text=True)
        for line in pages.splitlines():
            if line.startswith("Pages:"):
                print("PDF_" + line.replace(" ", "").upper())

    # 5. Exact digit-by-digit parity of every certified decimal constant in paper/main.tex
    must_match = []
    for k, v in cert["theorem1_prob2"]["slab_thresholds"].items():
        must_match.append((f"slab_threshold{k}", v))
    t3 = cert["theorem3_prob5a"]
    for k in [
        "simplex_V2sq", "simplex_RHS", "simplex_ratio",
        "shifted_simplex_eps_max", "shifted_simplex_1_50_ratio",
        "octahedron_2_half_V2sq", "octahedron_2_half_RHS", "octahedron_2_half_ratio",
        "unfolding_Psq_V2", "unfolding_Psq_sqrtH", "unfolding_Psq_gap",
        "unfolding_Psq_chord", "unfolding_Psq_stab_lb",
    ]:
        must_match.append((k, t3[k]))
    for r, entry in cert["theorem4_prob3"]["beta_table"].items():
        must_match.append((f"beta_{r}", entry["beta_r"]))
        must_match.append((f"inv_1_plus_beta_{r}", entry["inv_1_plus_beta_r"]))
        must_match.append((f"inv_sqrt_{r}+1", entry["inv_sqrt_r_plus_1"]))
    for idx, val in enumerate(cert["theorem4_prob3"]["zonotope_R5_m2_proj"]):
        must_match.append((f"zonotope_proj_{idx}", val))
    must_match.append(("zonotope_ratio", cert["theorem4_prob3"]["zonotope_R5_m2_ratio"]))
    must_match.append(("simplex_R5_m2_V2", cert["theorem4_prob3"]["simplex_R5_m2_V2"]))
    for idx, val in enumerate(cert["theorem4_prob3"]["simplex_R5_m2_proj"]):
        must_match.append((f"simplex_R5_m2_proj_{idx}", val))
    must_match.append(("simplex_R5_m2_ratio", cert["theorem4_prob3"]["simplex_R5_m2_ratio"]))

    for name, val in must_match:
        assert val in tex, f"PARITY MISMATCH: {name} = {val} missing from paper/main.tex!"

    # Check the 6 rounded scientific/decimal approximations in Table tab:prob5-certs!
    samples = cert["theorem2_prob5"]["collapse_samples"]
    expected_approx = {
        "(3,1)": ("0.019509", 6),
        "(4,1)": ("8.316", 3),
        "(4,2)": ("3.733", 3),
        "(5,1)": ("5.443", 3),
        "(5,2)": ("6.532", 3),
        "(5,3)": ("7.007", 3),
    }
    for key, (shown, _) in expected_approx.items():
        num, den = samples[key]["box_ratio_eps_1_100"].split("/")
        f = Fraction(int(num), int(den))
        val = float(f)
        if key == "(3,1)":
            assert f"{val:.6f}" == shown, f"{key}: {val:.6f} != {shown}"
        else:
            mant = f"{val:.3e}".split("e")[0]
            assert mant == shown, f"{key}: {val:.3e} mantissa {mant} != {shown}"
            exp_int = int(f"{val:.3e}".split("e")[1])
            assert f"{shown} \\times 10^{{{exp_int}}}" in tex, f"Missing {shown} x 10^{exp_int} in tex"

    print(f"DIGIT_PARITY_VERIFIED={len(must_match) + len(expected_approx)}_CONSTANTS")
    print("PAPER_AUDIT_ALL_PASS")


if __name__ == "__main__":
    main()
