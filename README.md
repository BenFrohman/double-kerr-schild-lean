# Double Kerr-Schild Algebraic Engine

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

Apache-2.0 (see `LICENSE` and `NOTICE`). Any accompanying paper will be licensed under CC BY 4.0.
