# Resolution of Four Open Problems of Campi, Gardner, and Gronchi on Reverse and Dual Loomis-Whitney Inequalities

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and five independent verification layers for the complete resolution across all dimensions $n \ge 3$ of four of the five open problems posed in Section 7 of S. Campi, R. J. Gardner, and P. Gronchi, *Reverse and dual Loomis-Whitney-type inequalities*, Trans. Amer. Math. Soc. 368 (2016), no. 7, 5093-5124 (`arXiv:1311.7076v2`):

1. **Theorem 1 (Problem 7.2 / `prob2`, Positive Complete Classification):** Exact iff characterization of when an $m$-dimensional convex set $L \in \mathcal{K}^n$ matches the $m$-th intrinsic volumes of the coordinate projections of $K \in \mathcal{K}^n$, with constructive real Schur-Horn proof via at most $n - 1$ Givens rotations, unique volume formula, zonoid minimality, and exact coordinate-slab threshold $\epsilon_*(n, m)$.
2. **Theorem 2 & Corollary 2 (Problem 7.4 / `prob5`, Complete Negative Resolution + Exact Cone Repair):** Complete four-way equivalence characterizing homogeneous ordered-section inequalities for unconditional convex bodies, $o$-symmetric coordinate cross-polytopes, and coordinate boxes via the partial-sum cone $\sum_{j=1}^r \alpha_j \ge r/m$ ($1 \le r \le m$). Proves that Problem 7.4 fails with infimum $0$ for every $n \ge 3$ and every $1 \le m \le n - 2$ (even inside $o$-symmetric coordinate cross-polytopes), while providing a universal repair constant on the valid cone.
3. **Theorem 3 (Problem 7.5 / `prob5a`, Refutation as Stated + $o$-Symmetric Bipyramid Repair):** Refutes the 3D intrinsic-volume cross-section inequality as stated for general convex bodies with $0 \in \operatorname{int}(K)$ via shifted orthogonal simplices and one-axis asymmetric octahedra (explicit rational witness $K(2, 1/2, 1, 1)$), and proves the sharp positive inequality with quantitative stability and equality rigidity for all $o$-symmetric coordinate bipyramids.
4. **Theorem 4 (Problem 7.1 / `prob3`, Positive Resolution as Stated + Zonoid Sharp Theorem):** Proves a universal reverse Cauchy-Schwarz inequality with constant $(1 + \beta_{n-m-1})^{-1} < (n - m)^{-1/2}$ for all compact convex sets $K \subset \mathbb{R}^n$ and all $1 \le m \le n - 2$, establishes the sharper constant $(n - m)^{-1}$ and Conjecture `(CGconj)` for all zonoids with exact zonotope equality characterization, and gives an exact mixed-volume equivalence for the remaining non-zonoid sharp conjecture.

## Verification Layers

| Layer | Location | Description |
| --- | --- | --- |
| 1. Zero-Float Exact Verifier | `verify/verify_zero_float.py` | Pure Python stdlib (`fractions`, `ast`), AST audit `(0, 0, 0)`, exact rational & interval certificates (`verify/certificates.json`). |
| 2. 60-Digit High-Precision Check | `verify/hp_check.py` | Independent `mpmath` cross-check to 60 decimal digits (`HP_ALL_PASS`). |
| 3. Adversarial Test Suite | `tests/test_adversarial.py` | 8 negative-control and boundary tests under `pytest -v -W error`. |
| 4. Pure-`Init` Lean 4.36.0 Proof | `lean/LoomisWhitney.lean`, `lean/AuditAxioms.lean` | Zero Mathlib, `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`; all 20 named theorems use only standard axioms contained in `{propext, Quot.sound}`. |
| 5. Manuscript & Parity Audit | `verify/audit_paper.py` | Checks zero TeX warnings/overfulls/underfulls, zero dashes, canonical author string, and digit-by-digit parity of all 48 constants in `paper/main.tex` against `verify/certificates.json`. |

## Reproducing All Checks

```bash
# Layer 1: Zero-float exact verifier (Python stdlib only)
python3 verify/verify_zero_float.py

# Layer 2: 60-digit mpmath check
python3 verify/hp_check.py

# Layer 3: Adversarial pytest suite
pytest -v -W error tests/test_adversarial.py

# Layer 4: Pure-Init Lean 4.36.0 build and axiom audit
cd lean && lake build --wfail && lake env lean AuditAxioms.lean && cd ..

# Layer 5: Manuscript and exact constant parity audit
python3 verify/audit_paper.py
```
