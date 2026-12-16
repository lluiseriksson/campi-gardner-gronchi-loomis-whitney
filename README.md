# On Four Open Problems of Campi, Gardner, and Gronchi: Isometric Unfolding, Projection Matching, Cross-Section Collapse, and Reverse Cauchy-Schwarz Inequalities

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript (`paper/main.tex`, `paper/main.pdf`) and five independent verification layers for our study across all dimensions $n \ge 3$ of four open problems from Section 7 of S. Campi, R. J. Gardner, and P. Gronchi, *Reverse and dual Loomis-Whitney-type inequalities*, Trans. Amer. Math. Soc. 368 (2016), no. 7, 5093-5124 (`arXiv:1311.7076v2`):

1. **Theorem 1 (Problem 7.2 / `prob2`):** Complete iff characterization of when an $m$-dimensional $L \in \mathcal{K}^n$ matches the coordinate-projection $m$-th intrinsic volumes of $K \in \mathcal{K}^n$, with constructive real Schur-Horn / Kadison synthesis (at most $n - 1$ Givens rotations together with a coordinate permutation), unique volume formula, zonoid minimality matching Theorem 6.5 of Campi, Gardner, and Gronchi, and exact coordinate-slab threshold $\epsilon_*(n, m)$.
2. **Theorem 2 & Corollary 2 (Problem 7.4 / `prob5`):** Complete negative resolution for every $n \ge 3$ and $1 \le m \le n - 2$ with exact collapse rate $\Theta(\epsilon^{m(n-m-1)}) \to 0$ on both coordinate boxes and $o$-symmetric coordinate cross-polytopes, four-way cone iff classification $\sum_{j=1}^r \alpha_j \ge r/m$ ($1 \le r \le m$), and universal unconditional repair constant $c_{\mathrm{unc}}(n, m)$.
3. **Theorem 3 (Problem 7.5 / `prob5a`):** Refutation as stated for general convex bodies with $0 \in \operatorname{int}(K)$ via shifted orthogonal simplices and one-axis asymmetric octahedra ($a_+, a_- > 0$, $a_+ \neq a_-$), **complete positive resolution with quantitative stability and full equality rigidity for all $1$-unconditional convex bodies in $\mathbb{R}^3$** via isometric outerplanar unfolding and the Planar Right-Angle Heron Theorem, plus a closed-form algebraic repair for all $o$-symmetric coordinate bipyramids.
4. **Theorem 4 (Problem 7.1 / `prob3` & Campi-Gronchi Conjecture):** Unconditional proof of literal printed `eq11` in `arXiv:1311.7076v2` with universal constant $(1 + \beta_{n-m-1})^{-1} < (n - m)^{-1/2}$ for all compact convex sets $K \subset \mathbb{R}^n$ ($1 \le m \le n - 2$); complete proof of the Campi-Gronchi coordinate cap `CGconj`, the Campi-Gronchi conjecture $(d-m)V_m(L) \le \sum_{i=1}^d V_m(L|e_i^\perp)$, and the sharp constant $(n - m)^{-1}$ both for all zonoids (with exact zonotope equality characterization) and for all compact convex sets $K \subset \mathbb{R}^n$ with $\dim K \le m + 1$ (including non-zonoid $(m+1)$-simplices); plus an exact mixed-volume equivalence for the remaining full-dimensional non-zonoid case.

## Verification Layers

| Layer | Location | Description |
| --- | --- | --- |
| 1. Zero-Float Exact Verifier | `verify/verify_zero_float.py` | Pure Python stdlib (`fractions`, `ast`), AST audit `(0, 0, 0)`, exact rational & interval certificates (`verify/certificates.json`). |
| 2. 60-Digit High-Precision Check | `verify/hp_check.py` | Independent `mpmath` cross-check to 60 decimal digits (`HP_ALL_PASS`). |
| 3. Adversarial Test Suite | `tests/test_adversarial.py` | 10 negative-control and boundary tests under `pytest -v -W error`. |
| 4. Pure-`Init` Lean 4.36.0 Proof | `lean/LoomisWhitney.lean`, `lean/AuditAxioms.lean` | Zero Mathlib, `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`; all 24 named theorems use only standard axioms contained in `{propext, Quot.sound}`. |
| 5. Manuscript & Parity Audit | `verify/audit_paper.py` | Checks zero TeX warnings/overfulls/underfulls, zero dashes, canonical author string, and digit-by-digit parity of all 60 constants in `paper/main.tex` against `verify/certificates.json`. |

## Reproducing All Checks

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -v -W error tests/test_adversarial.py
cd lean && lake build --wfail && lake env lean AuditAxioms.lean && cd ..
python3 verify/audit_paper.py
```
