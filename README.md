# Double Kerr-Schild Algebraic Engine

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25865461.svg)](https://doi.org/10.5281/zenodo.25865461) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Lean 4 + Mathlib formalization of the algebraic double Kerr-Schild ansatz over an arbitrary field `F` and finite index type `n`:

```
g = η + 2 H1 (η k1)(η k1)ᵀ + 2 H2 (η k2)(η k2)ᵀ
```

with candidate linear inverse

```
g_lin = η⁻¹ - 2 H1 k1 k1ᵀ - 2 H2 k2 k2ᵀ
```

Pure linear algebra (`Mathlib.Data.Matrix`). No curvature, Ricci tensor, Einstein field equations, vacuum solutions, or spacetime claims are made.

Extends the single Kerr-Schild formalization (`BenFrohman/kerr-schild-lean`, Zenodo [10.5281/zenodo.25262007](https://doi.org/10.5281/zenodo.25262007)).

**Author:** Benjamin Stanley Frohman (ORCID [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718); Independent Researcher, Texas, United States).
Prepared with AI assistance from Grok (Mr. Pumpkin Head; writing and checking aid, not an author).

## Proved Theorems (Machine-Checked)

All hypotheses are explicit in every theorem statement:

1. **Double-null and mutual orthogonality (`double_kSchild_nulls`):**
   "If η is symmetric, k1 and k2 are η-null, and η(k1, k2) = 0, then k1 and k2 are g-null and g-orthogonal."
   *(Note: `η.IsSymm` is required for `g(k2, k2) = 0`, since `g(k2, k2)` contains `2 H1 (η(k2, k1))²`.)*

2. **General product expansion (`double_kSchild_mul_linearInv_general`):**
   "For symmetric invertible η and arbitrary H1, H2, k1, k2 (no nullness or orthogonality assumed): g * g_lin equals 1 minus the four rank-1 remainder terms proportional to η(k1, k1), η(k1, k2), η(k1, k2), and η(k2, k2)."

3. **Exact linear inverse, right (`double_kSchild_mul_linearInv`):**
   "For symmetric invertible η with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: g * g_lin = 1."

4. **Exact linear inverse, left (`doubleLinearInv_mul_double_kSchild`):**
   "For symmetric invertible η with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: g_lin * g = 1."

5. **Invertibility (`double_kSchild_det_isUnit`):**
   "For symmetric invertible η with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: det g is a unit."

6. **Matrix inverse formula (`double_kSchild_inv`):**
   "For symmetric invertible η with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: g⁻¹ = η⁻¹ - 2 H1 k1 k1ᵀ - 2 H2 k2 k2ᵀ."

7. **Determinant identity (`det_double_kSchild`):**
   "For invertible η (symmetry not required) with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: det g = det η."

8. **Necessity of the null and orthogonality conditions (`double_linearInv_necessity`):**
   "For symmetric invertible η, 2 ≠ 0 in F, H1 ≠ 0, H2 ≠ 0, and linearly independent k1, k2: g * g_lin = 1 implies η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0."
   *(All three added hypotheses `2 ≠ 0`, `H1 ≠ 0 ∧ H2 ≠ 0`, and `LinearIndependent F ![k1, k2]` are strictly necessary: in characteristic 2, `2 H_i = 0`; if `H2 = 0`, `k2` is unconstrained; if `k1 = k2` and `H2 = -H1 ≠ 0`, the perturbations cancel identically.)*

9. **Biconditional characterization (`double_kSchild_mul_linearInv_iff`):**
   "For symmetric invertible η, 2 ≠ 0 in F, H1 ≠ 0, H2 ≠ 0, and linearly independent k1, k2: g * g_lin = 1 if and only if η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0."

10. **Non-degeneracy Prop (`DoubleKSNondegenerate`):**
   "DoubleKSNondegenerate η H1 H2 k1 k2 holds exactly when 2 ≠ 0 in F, H1 ≠ 0, H2 ≠ 0, and k1, k2 are linearly independent over F."
   The symmetry hypothesis of `double_kSchild_nulls` stays as Mathlib's `Matrix.IsSymm`.

11. **Release lemmas:**
   "If 2 is nonzero in F (for instance under NeZero (2 : F) or CharZero F), H1 ≠ 0, H2 ≠ 0, and k1, k2 are linearly independent, then DoubleKSNondegenerate η H1 H2 k1 k2 holds."
   "If k1 ≠ 0 and k2 is not a scalar multiple of k1, then k1, k2 are linearly independent."
   Nullness and orthogonality alone do not give linear independence: `k1 = 0` is null and orthogonal to every vector, and `![0, k2]` is dependent.

12. **Necessity through the Prop (`double_linearInv_necessity_nd`):**
   "For symmetric invertible η, if DoubleKSNondegenerate η H1 H2 k1 k2 holds, then g * g_lin = 1 implies η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0."

13. **Biconditional through the Prop (`double_kSchild_mul_linearInv_iff_nd`):**
   "For symmetric invertible η, if DoubleKSNondegenerate η H1 H2 k1 k2 holds, then g * g_lin = 1 if and only if η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0."

14. **Necessity in characteristic zero (`double_linearInv_necessity_charZero`):**
   "In characteristic zero, for symmetric invertible η, H1 ≠ 0, H2 ≠ 0, and linearly independent k1, k2: g * g_lin = 1 implies η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0."

15. **Biconditional in characteristic zero (`double_kSchild_mul_linearInv_iff_charZero`):**
   "In characteristic zero, for symmetric invertible η, H1 ≠ 0, H2 ≠ 0, and linearly independent k1, k2: g * g_lin = 1 if and only if η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0."

16. **Counterexample, characteristic 2 (`necessity_counterexample_charTwo`):**
   "Over ZMod 2, with η = 1, H1 = H2 = 1, k1 = (1, 0) and k2 = (0, 1), the inverse equation holds although k1 is not η-null, and 2 = 0."

17. **Counterexample, H2 = 0 (`necessity_counterexample_H2_zero`):**
   "Over ℚ, with η = diag(-1, 1), H1 = 1, H2 = 0, k1 = (1, 1) and k2 = (1, 0), the inverse equation holds although k2 is not η-null."

18. **Counterexample, dependent vectors (`necessity_counterexample_dependent`):**
   "Over ℚ, with η = diag(-1, 1), H1 = 1, H2 = -1 and k1 = k2 = (1, 0), the inverse equation holds although k1 is not η-null."

19. **Counterexample, non-symmetric η (`nulls_counterexample_nonsymm`):**
   "Over ℚ, with η = [[0, 1], [0, 0]], H1 = H2 = 1, k1 = (0, 1) and k2 = (1, 0), k1 and k2 are η-null and η(k1, k2) = 0, but η is not symmetric and k2 is not g-null."

## Verification and Rebuild

Toolchain: `leanprover/lean4:v4.22.0` with Mathlib `v4.22.0` (pinned in `lean-toolchain` and `lake-manifest.json`).

```bash
lake exe cache get
lake build
lake env lean VerifyAxioms.lean
lake env lean PrintAxioms.lean
bash scripts/verify-lock.sh --require-approval
```

Every public theorem uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `admit`, and zero `native_decide`. CI additionally replays the compiled environment with `lean4checker` (`v4.22.0`).

## License

Apache-2.0 (see `LICENSE` and `NOTICE`). The paper in `paper/` ([PDF](paper/paper.pdf)) is licensed under CC BY 4.0 (see `paper/NOTICE`).

## Citation

If you use this formalization or the accompanying paper ([`paper/paper.pdf`](paper/paper.pdf)), please cite [`CITATION.cff`](CITATION.cff) and the published Zenodo record:

- **Paper & Archive DOI:** [10.5281/zenodo.25865461](https://doi.org/10.5281/zenodo.25865461) (Concept DOI: [10.5281/zenodo.25855788](https://doi.org/10.5281/zenodo.25855788))

```bibtex
@misc{frohman2026doublekerrschild,
  author       = {Frohman, Benjamin Stanley},
  title        = {The Double Kerr--Schild Ansatz over an Arbitrary Field: A Kernel-Certified Lean 4 Formalization of Double-Null Preservation, the Exactly Linear Inverse, and $\det g = \det \eta$},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {1.0.0},
  doi          = {10.5281/zenodo.25865461},
  url          = {https://doi.org/10.5281/zenodo.25865461}
}
```
