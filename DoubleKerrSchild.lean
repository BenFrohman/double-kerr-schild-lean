/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

SPDX-License-Identifier: Apache-2.0

Double Kerr-Schild algebraic formalization.
Extension of the single Kerr-Schild algebra (Zenodo 10.5281/zenodo.25262007).
Pure linear algebra over an arbitrary field `F`: double-null and mutual-orthogonality
preservation, exact linear inverse, determinant identity `det g = det η`, and necessity of
the null and orthogonality hypotheses for the linear inverse. No curvature, Ricci, or
Einstein equations are claimed.
Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import Mathlib

namespace DoubleKerrSchild

open Matrix

variable {n : Type*} [Fintype n] {F : Type*} [Field F]

/-- Index lowering with the background metric `η`: `v_μ = η_{μν} v^ν`. -/
def lower (η : Matrix n n F) (v : n → F) : n → F := η *ᵥ v

/-- The bilinear form of `η`: `η(v, w) = η_{μν} v^μ w^ν = vᵀ η w`. -/
def form (η : Matrix n n F) (v w : n → F) : F := v ⬝ᵥ (η *ᵥ w)

/-- The vector `k` is null for `η`: `η(k, k) = 0`. -/
def IsNull (η : Matrix n n F) (k : n → F) : Prop := form η k k = 0

/-- The vectors `k1` and `k2` are `η`-orthogonal: `η(k1, k2) = 0`. -/
def IsOrthogonal (η : Matrix n n F) (k1 k2 : n → F) : Prop := form η k1 k2 = 0

/-- The double Kerr-Schild metric
`g = η + 2 H1 (η k1)(η k1)ᵀ + 2 H2 (η k2)(η k2)ᵀ`. -/
def doubleKSchild (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F) : Matrix n n F :=
  η + (2 * H1) • vecMulVec (lower η k1) (lower η k1) +
    (2 * H2) • vecMulVec (lower η k2) (lower η k2)

section InverseDefs

variable [DecidableEq n]

/-- Index raising with the metric `η`: `w^μ = η^{μν} w_ν`. -/
noncomputable def raise (η : Matrix n n F) (w : n → F) : n → F := η⁻¹ *ᵥ w

/-- The candidate linear inverse
`η⁻¹ - 2 H1 k1 k1ᵀ - 2 H2 k2 k2ᵀ` of the double Kerr-Schild metric. -/
noncomputable def doubleLinearInv (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F) : Matrix n n F :=
  η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2

end InverseDefs

/-! ### Basic matrix and bilinear-form helpers -/

theorem vecMulVec_mulVec_field (u v w : n → F) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype n] in
theorem smul_vecMulVec_field (c : F) (u v : n → F) :
    c • vecMulVec u v = vecMulVec u (c • v) := by
  ext i j
  simp [vecMulVec_apply, mul_left_comm]

theorem mul_vecMulVec_field (M : Matrix n n F) (u v : n → F) :
    M * vecMulVec u v = vecMulVec (M *ᵥ u) v := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem vecMulVec_mul_field (M : Matrix n n F) (u v : n → F) :
    vecMulVec u v * M = vecMulVec u (v ᵥ* M) := by
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]

theorem lower_dotProduct (η : Matrix n n F) (u v : n → F) :
    lower η u ⬝ᵥ v = form η v u := by
  unfold lower form
  exact dotProduct_comm _ _

theorem lower_dotProduct_self (η : Matrix n n F) (k : n → F) :
    lower η k ⬝ᵥ k = form η k k :=
  lower_dotProduct η k k

theorem form_symm (η : Matrix n n F) (hη : η.IsSymm) (u v : n → F) :
    form η u v = form η v u := by
  unfold form
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hη, dotProduct_comm]

theorem double_kSchild_mulVec (η : Matrix n n F) (H1 H2 : F) (k1 k2 v : n → F) :
    doubleKSchild η H1 H2 k1 k2 *ᵥ v =
      η *ᵥ v +
        (2 * H1 * (lower η k1 ⬝ᵥ v)) • lower η k1 +
        (2 * H2 * (lower η k2 ⬝ᵥ v)) • lower η k2 := by
  unfold doubleKSchild
  rw [add_mulVec, add_mulVec, smul_mulVec_assoc, smul_mulVec_assoc,
    vecMulVec_mulVec_field, vecMulVec_mulVec_field, smul_smul, smul_smul]

theorem double_kSchild_isSymm (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) : (doubleKSchild η H1 H2 k1 k2).IsSymm := by
  unfold doubleKSchild
  unfold Matrix.IsSymm at hη ⊢
  rw [transpose_add, transpose_add, transpose_smul, transpose_smul,
    transpose_vecMulVec, transpose_vecMulVec, hη]

/-! ### Double-null and mutual-orthogonality preservation -/

/-- Under symmetry of `η`, `η`-nullness of `k1`, and `η`-orthogonality `η(k1, k2) = 0`,
lowering `k1` with `g` agrees with lowering `k1` with `η`: `g k1 = η k1`. -/
theorem double_kSchild_mulVec_k1
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hk1 : IsNull η k1) (horth : IsOrthogonal η k1 k2) :
    doubleKSchild η H1 H2 k1 k2 *ᵥ k1 = η *ᵥ k1 := by
  rw [double_kSchild_mulVec, lower_dotProduct_self, lower_dotProduct]
  unfold IsNull at hk1
  unfold IsOrthogonal at horth
  rw [hk1, horth]
  simp

/-- Under symmetry of `η`, `η`-nullness of `k2`, and `η`-orthogonality `η(k1, k2) = 0`,
lowering `k2` with `g` agrees with lowering `k2` with `η`: `g k2 = η k2`. -/
theorem double_kSchild_mulVec_k2
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    doubleKSchild η H1 H2 k1 k2 *ᵥ k2 = η *ᵥ k2 := by
  rw [double_kSchild_mulVec, lower_dotProduct, lower_dotProduct_self, form_symm η hη k2 k1]
  unfold IsNull at hk2
  unfold IsOrthogonal at horth
  rw [hk2, horth]
  simp

/-- **Double-null and mutual orthogonality.**
If `η` is symmetric, `k1` and `k2` are `η`-null, and `η(k1, k2) = 0`, then `k1` and `k2`
remain null and mutually orthogonal with respect to `g = doubleKSchild η H1 H2 k1 k2`.

Note: symmetry `hη : η.IsSymm` is required for `IsNull g k2`, because `g(k2, k2)` contains
`2 * H1 * (η(k2, k1))^2` and `IsOrthogonal η k1 k2` only gives `η(k1, k2) = 0`. -/
theorem double_kSchild_nulls
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm)
    (hk1 : IsNull η k1) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    IsNull (doubleKSchild η H1 H2 k1 k2) k1 ∧
    IsNull (doubleKSchild η H1 H2 k1 k2) k2 ∧
    IsOrthogonal (doubleKSchild η H1 H2 k1 k2) k1 k2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsNull form
    rw [double_kSchild_mulVec_k1 η H1 H2 k1 k2 hk1 horth]
    exact hk1
  · unfold IsNull form
    rw [double_kSchild_mulVec_k2 η H1 H2 k1 k2 hη hk2 horth]
    exact hk2
  · unfold IsOrthogonal form
    rw [double_kSchild_mulVec_k2 η H1 H2 k1 k2 hη hk2 horth]
    exact horth

/-! ### Exact linear inverse -/

section LinearInverse

variable [DecidableEq n]

/-- For a symmetric invertible `η`, `(η k) ᵥ* η⁻¹ = k`. -/
theorem lower_vecMul_inv (η : Matrix n n F) (hη : η.IsSymm) (hdet : IsUnit η.det)
    (k : n → F) : lower η k ᵥ* η⁻¹ = k := by
  have h1 : lower η k = k ᵥ* η := by
    unfold lower
    rw [← Matrix.vecMul_transpose, hη]
  rw [h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv η hdet, Matrix.vecMul_one]

/-- Raising a lowered vector with `η⁻¹` recovers the vector: `η⁻¹ (η v) = v`. -/
theorem raise_lower (η : Matrix n n F) (hdet : IsUnit η.det) (v : n → F) :
    raise η (lower η v) = v := by
  unfold raise lower
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul η hdet, Matrix.one_mulVec]

/-- **General product expansion (no nullness or orthogonality assumed).**
For symmetric invertible `η` and arbitrary `H1, H2, k1, k2`:
`g * (η⁻¹ - 2 H1 k1 k1ᵀ - 2 H2 k2 k2ᵀ)` equals `1` minus the four rank-1 remainder terms
proportional to `η(k1, k1)`, `η(k1, k2)`, `η(k1, k2)`, and `η(k2, k2)`. -/
theorem double_kSchild_mul_linearInv_general
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det) :
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 =
      1
      - ((2 * H1) * (2 * H1) * form η k1 k1) • vecMulVec (lower η k1) k1
      - ((2 * H1) * (2 * H2) * form η k1 k2) • vecMulVec (lower η k1) k2
      - ((2 * H2) * (2 * H1) * form η k1 k2) • vecMulVec (lower η k2) k1
      - ((2 * H2) * (2 * H2) * form η k2 k2) • vecMulVec (lower η k2) k2 := by
  unfold doubleKSchild doubleLinearInv
  have h11 : vecMulVec (lower η k1) (form η k1 k1 • k1) =
      form η k1 k1 • vecMulVec (lower η k1) k1 := by
    rw [← smul_vecMulVec_field]
  have h12 : vecMulVec (lower η k1) (form η k1 k2 • k2) =
      form η k1 k2 • vecMulVec (lower η k1) k2 := by
    rw [← smul_vecMulVec_field]
  have h21 : vecMulVec (lower η k2) (form η k1 k2 • k1) =
      form η k1 k2 • vecMulVec (lower η k2) k1 := by
    rw [← smul_vecMulVec_field]
  have h22 : vecMulVec (lower η k2) (form η k2 k2 • k2) =
      form η k2 k2 • vecMulVec (lower η k2) k2 := by
    rw [← smul_vecMulVec_field]
  have hd12 : lower η k1 ⬝ᵥ k2 = form η k1 k2 := by
    rw [lower_dotProduct, form_symm η hη k2 k1]
  have hd21 : lower η k2 ⬝ᵥ k1 = form η k1 k2 :=
    lower_dotProduct η k2 k1
  have e1 : η *ᵥ k1 = lower η k1 := rfl
  have e2 : η *ᵥ k2 = lower η k2 := rfl
  rw [Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.mul_sub,
    Matrix.mul_nonsing_inv η hdet,
    Matrix.mul_smul, Matrix.mul_smul,
    mul_vecMulVec_field, mul_vecMulVec_field, e1, e2,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
    vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
    vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
    vecMulVec_mul_field, vecMulVec_mul_field,
    lower_vecMul_inv η hη hdet k1, lower_vecMul_inv η hη hdet k2,
    lower_dotProduct_self, lower_dotProduct_self, hd12, hd21,
    h11, h12, h21, h22]
  module

/-- **Exact linear inverse (right).**
Under symmetry and invertibility of `η`, `η`-nullness of `k1` and `k2`, and
`η`-orthogonality `η(k1, k2) = 0`:
`doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1`. -/
theorem double_kSchild_mul_linearInv
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hk1 : IsNull η k1) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 := by
  rw [double_kSchild_mul_linearInv_general η H1 H2 k1 k2 hη hdet]
  unfold IsNull at hk1 hk2
  unfold IsOrthogonal at horth
  rw [hk1, hk2, horth]
  simp

/-- **Exact linear inverse (left).** -/
theorem doubleLinearInv_mul_double_kSchild
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hk1 : IsNull η k1) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    doubleLinearInv η H1 H2 k1 k2 * doubleKSchild η H1 H2 k1 k2 = 1 :=
  Matrix.mul_eq_one_comm.mp
    (double_kSchild_mul_linearInv η H1 H2 k1 k2 hη hdet hk1 hk2 horth)

/-- Under the null and orthogonality hypotheses, `doubleKSchild` is invertible. -/
theorem double_kSchild_det_isUnit
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hk1 : IsNull η k1) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    IsUnit (doubleKSchild η H1 H2 k1 k2).det :=
  Matrix.isUnit_det_of_right_inverse
    (double_kSchild_mul_linearInv η H1 H2 k1 k2 hη hdet hk1 hk2 horth)

/-- **Exact linear inverse, stated with `Matrix.inv`.** -/
theorem double_kSchild_inv
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hk1 : IsNull η k1) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    (doubleKSchild η H1 H2 k1 k2)⁻¹ = doubleLinearInv η H1 H2 k1 k2 :=
  Matrix.inv_eq_right_inv
    (double_kSchild_mul_linearInv η H1 H2 k1 k2 hη hdet hk1 hk2 horth)

/-! ### Determinant identity `det g = det η` -/

private theorem det_add_rank1_helper (A : Matrix n n F) (hdet : IsUnit A.det) (u v : n → F) :
    (A + vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  have e : A + vecMulVec u v = A + replicateCol Unit u * replicateRow Unit v := by
    rw [vecMulVec_eq (ι := Unit)]
  rw [e, det_add_replicateCol_mul_replicateRow hdet]
  congr 1
  have hm : replicateRow Unit v * A⁻¹ * replicateCol Unit u =
      Matrix.of fun _ _ => v ⬝ᵥ (A⁻¹ *ᵥ u) := by
    ext i j
    simp only [Matrix.mul_apply, replicateRow_apply, replicateCol_apply, Matrix.of_apply,
      mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hm, det_unique]
  simp

/-- **Determinant identity `det g = det η`.**
Proved by two successive applications of the rank-1 matrix determinant lemma.
Notice that symmetry of `η` is not required: only `IsUnit η.det`, `IsNull η k1`,
`IsNull η k2`, and `IsOrthogonal η k1 k2`. -/
theorem det_double_kSchild
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hdet : IsUnit η.det)
    (hk1 : IsNull η k1) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    (doubleKSchild η H1 H2 k1 k2).det = η.det := by
  set g1 : Matrix n n F := η + (2 * H1) • vecMulVec (lower η k1) (lower η k1)
  have hg1_det_eq : g1.det = η.det := by
    have e1 : g1 = η + vecMulVec ((2 * H1) • lower η k1) (lower η k1) := by
      simp [g1, smul_vecMulVec]
    rw [e1, det_add_rank1_helper η hdet]
    have hinv1 : η⁻¹ *ᵥ ((2 * H1) • lower η k1) = (2 * H1) • k1 := by
      rw [mulVec_smul]
      have hrl : η⁻¹ *ᵥ lower η k1 = k1 := raise_lower η hdet k1
      rw [hrl]
    rw [hinv1, dotProduct_smul, lower_dotProduct_self, smul_eq_mul]
    unfold IsNull at hk1
    rw [hk1]
    simp
  have hg1_unit : IsUnit g1.det := hg1_det_eq ▸ hdet
  have e2 : doubleKSchild η H1 H2 k1 k2 =
      g1 + vecMulVec ((2 * H2) • lower η k2) (lower η k2) := by
    unfold doubleKSchild
    simp [g1, smul_vecMulVec]
  rw [e2, det_add_rank1_helper g1 hg1_unit, hg1_det_eq]
  set c : F := 2 * H1 * (lower η k1 ⬝ᵥ k2)
  have hg1_k1 : g1 *ᵥ k1 = lower η k1 := by
    simp only [g1, add_mulVec, smul_mulVec_assoc, vecMulVec_mulVec_field, smul_smul,
      lower_dotProduct_self]
    unfold IsNull at hk1
    rw [hk1]
    simp [lower]
  have hg1_k2 : g1 *ᵥ k2 = lower η k2 + c • lower η k1 := by
    simp only [g1, add_mulVec, smul_mulVec_assoc, vecMulVec_mulVec_field, smul_smul]
    rfl
  have hg1_v : g1 *ᵥ (k2 - c • k1) = lower η k2 := by
    rw [mulVec_sub, mulVec_smul, hg1_k2, hg1_k1]
    simp
  have hg1_inv_l2 : g1⁻¹ *ᵥ lower η k2 = k2 - c • k1 := by
    rw [← hg1_v, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g1 hg1_unit, Matrix.one_mulVec]
  have hinv2 : g1⁻¹ *ᵥ ((2 * H2) • lower η k2) = (2 * H2) • (k2 - c • k1) := by
    rw [mulVec_smul, hg1_inv_l2]
  rw [hinv2, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    lower_dotProduct_self, lower_dotProduct]
  unfold IsNull at hk2
  unfold IsOrthogonal at horth
  rw [hk2, horth]
  simp

/-! ### Necessity of the null and orthogonality hypotheses -/

omit [Fintype n] [DecidableEq n] in
private lemma linIndep_pair_eq_zero {k1 k2 : n → F} (hli : LinearIndependent F ![k1, k2])
    {a b : F} (h : a • k1 + b • k2 = 0) : a = 0 ∧ b = 0 := by
  have hsum : ∑ i : Fin 2, (![a, b] i) • (![k1, k2] i) = 0 := by
    simpa [Fin.sum_univ_two] using h
  have hzero := Fintype.linearIndependent_iff.mp hli ![a, b] hsum
  exact ⟨hzero 0, hzero 1⟩

private lemma dotProduct_forall_eq_zero {v : n → F} (h : ∀ w : n → F, v ⬝ᵥ w = 0) : v = 0 := by
  ext i
  have hi := h (Pi.single i 1)
  simpa [dotProduct_single] using hi

/-- **Necessity of the null and orthogonality hypotheses for the linear inverse.**
If `η` is symmetric and invertible, `2 ≠ 0` in `F`, `H1 ≠ 0`, `H2 ≠ 0`, and `k1, k2` are
linearly independent over `F`, then `doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1`
implies `IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2`.

Note on minimal hypotheses (each is strictly necessary):
* `h2 : (2 : F) ≠ 0`: in characteristic 2, `2 * H1 = 2 * H2 = 0`, so `g = η` and `g_lin = η⁻¹`
  identically for all `k1, k2`.
* `hH1 : H1 ≠ 0` and `hH2 : H2 ≠ 0`: if e.g. `H2 = 0`, then `k2` does not enter `doubleKSchild`
  or `doubleLinearInv`, so `IsNull η k2` and `IsOrthogonal η k1 k2` are unconstrained.
* `hli : LinearIndependent F ![k1, k2]`: if `k1 = k2` is non-null and `H2 = -H1 ≠ 0`, the two
  rank-1 perturbations cancel identically (`g = η`, `g_lin = η⁻¹`) while `IsNull η k1` fails. -/
theorem double_linearInv_necessity
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (h2 : (2 : F) ≠ 0) (hH1 : H1 ≠ 0) (hH2 : H2 ≠ 0)
    (hli : LinearIndependent F ![k1, k2])
    (hinv : doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1) :
    IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2 := by
  rw [double_kSchild_mul_linearInv_general η H1 H2 k1 k2 hη hdet] at hinv
  set c11 : F := (2 * H1) * (2 * H1) * form η k1 k1
  set c12 : F := (2 * H1) * (2 * H2) * form η k1 k2
  set c21 : F := (2 * H2) * (2 * H1) * form η k1 k2
  set c22 : F := (2 * H2) * (2 * H2) * form η k2 k2
  have hR :
      c11 • vecMulVec (lower η k1) k1 +
      c12 • vecMulVec (lower η k1) k2 +
      c21 • vecMulVec (lower η k2) k1 +
      c22 • vecMulVec (lower η k2) k2 = 0 := by
    have hsub := congrArg (fun M => 1 - M) hinv
    dsimp only at hsub
    rw [sub_self] at hsub
    have hEq :
        1 - (1 - c11 • vecMulVec (lower η k1) k1
               - c12 • vecMulVec (lower η k1) k2
               - c21 • vecMulVec (lower η k2) k1
               - c22 • vecMulVec (lower η k2) k2) =
        c11 • vecMulVec (lower η k1) k1 +
        c12 • vecMulVec (lower η k1) k2 +
        c21 • vecMulVec (lower η k2) k1 +
        c22 • vecMulVec (lower η k2) k2 := by
      abel
    rw [hEq] at hsub
    exact hsub
  have hM :
      c11 • vecMulVec k1 k1 +
      c12 • vecMulVec k1 k2 +
      c21 • vecMulVec k2 k1 +
      c22 • vecMulVec k2 k2 = 0 := by
    have hm := congrArg (fun M => η⁻¹ * M) hR
    dsimp only at hm
    rw [Matrix.mul_zero, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      mul_vecMulVec_field, mul_vecMulVec_field, mul_vecMulVec_field, mul_vecMulVec_field] at hm
    have hl1 : η⁻¹ *ᵥ lower η k1 = k1 := raise_lower η hdet k1
    have hl2 : η⁻¹ *ᵥ lower η k2 = k2 := raise_lower η hdet k2
    rw [hl1, hl2] at hm
    exact hm
  have hcoeff : ∀ w : n → F,
      (c11 • k1 + c12 • k2) ⬝ᵥ w = 0 ∧ (c21 • k1 + c22 • k2) ⬝ᵥ w = 0 := by
    intro w
    have hw := congrArg (fun M => M *ᵥ w) hM
    dsimp only at hw
    rw [Matrix.zero_mulVec, add_mulVec, add_mulVec, add_mulVec,
      smul_mulVec_assoc, smul_mulVec_assoc, smul_mulVec_assoc, smul_mulVec_assoc,
      vecMulVec_mulVec_field, vecMulVec_mulVec_field,
      vecMulVec_mulVec_field, vecMulVec_mulVec_field,
      smul_smul, smul_smul, smul_smul, smul_smul] at hw
    have hcomb :
        ((c11 • k1 + c12 • k2) ⬝ᵥ w) • k1 + ((c21 • k1 + c22 • k2) ⬝ᵥ w) • k2 = 0 := by
      rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, smul_dotProduct, add_smul, add_smul]
      simp only [smul_eq_mul]
      rw [← hw]
      abel
    exact linIndep_pair_eq_zero hli hcomb
  have hv1 : c11 • k1 + c12 • k2 = 0 := dotProduct_forall_eq_zero (fun w => (hcoeff w).1)
  have hv2 : c21 • k1 + c22 • k2 = 0 := dotProduct_forall_eq_zero (fun w => (hcoeff w).2)
  have ⟨hc11, hc12⟩ := linIndep_pair_eq_zero hli hv1
  have ⟨_, hc22⟩ := linIndep_pair_eq_zero hli hv2
  have h2H1 : 2 * H1 ≠ 0 := mul_ne_zero h2 hH1
  have h2H2 : 2 * H2 ≠ 0 := mul_ne_zero h2 hH2
  refine ⟨?_, ?_, ?_⟩
  · unfold IsNull
    exact (mul_eq_zero.mp hc11).resolve_left (mul_ne_zero h2H1 h2H1)
  · unfold IsNull
    exact (mul_eq_zero.mp hc22).resolve_left (mul_ne_zero h2H2 h2H2)
  · unfold IsOrthogonal
    exact (mul_eq_zero.mp hc12).resolve_left (mul_ne_zero h2H1 h2H2)

/-- **Biconditional characterization of the linear inverse.** -/
theorem double_kSchild_mul_linearInv_iff
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (h2 : (2 : F) ≠ 0) (hH1 : H1 ≠ 0) (hH2 : H2 ≠ 0)
    (hli : LinearIndependent F ![k1, k2]) :
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 ↔
      IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2 :=
  ⟨double_linearInv_necessity η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli,
   fun ⟨hk1, hk2, horth⟩ => double_kSchild_mul_linearInv η H1 H2 k1 k2 hη hdet hk1 hk2 horth⟩

end LinearInverse

/-! ### The non-degeneracy Prop, its release lemmas, and the theorems stated through it -/

section Nondegenerate

variable [DecidableEq n]

/-- **Non-degeneracy of the double Kerr-Schild data** for the necessity direction:
`2 ≠ 0` in `F`, both profile functions nonzero, and `k1`, `k2` linearly independent.
These are exactly the extra conditions under which `g * g_lin = 1` forces
`η(k1, k1) = η(k2, k2) = η(k1, k2) = 0`. The argument `η` is carried so that the Prop is
attached to the background metric of the ansatz; the conditions themselves do not depend on it. -/
def DoubleKSNondegenerate (_η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F) : Prop :=
  (2 : F) ≠ 0 ∧ H1 ≠ 0 ∧ H2 ≠ 0 ∧ LinearIndependent F ![k1, k2]

omit [Fintype n] [DecidableEq n] in
/-- Constructor: the four conditions give non-degeneracy. -/
theorem DoubleKSNondegenerate.of_conditions {η : Matrix n n F} {H1 H2 : F} {k1 k2 : n → F}
    (h2 : (2 : F) ≠ 0) (hH1 : H1 ≠ 0) (hH2 : H2 ≠ 0)
    (hli : LinearIndependent F ![k1, k2]) : DoubleKSNondegenerate η H1 H2 k1 k2 :=
  ⟨h2, hH1, hH2, hli⟩

omit [Fintype n] [DecidableEq n] in
/-- Release from `NeZero (2 : F)`: only `H1 ≠ 0`, `H2 ≠ 0` and linear independence remain. -/
theorem DoubleKSNondegenerate.of_neZero_two [NeZero (2 : F)] {η : Matrix n n F} {H1 H2 : F}
    {k1 k2 : n → F} (hH1 : H1 ≠ 0) (hH2 : H2 ≠ 0) (hli : LinearIndependent F ![k1, k2]) :
    DoubleKSNondegenerate η H1 H2 k1 k2 :=
  ⟨NeZero.ne (2 : F), hH1, hH2, hli⟩

omit [Fintype n] [DecidableEq n] in
/-- Release in characteristic zero: only `H1 ≠ 0`, `H2 ≠ 0` and linear independence remain. -/
theorem DoubleKSNondegenerate.of_charZero [CharZero F] {η : Matrix n n F} {H1 H2 : F}
    {k1 k2 : n → F} (hH1 : H1 ≠ 0) (hH2 : H2 ≠ 0) (hli : LinearIndependent F ![k1, k2]) :
    DoubleKSNondegenerate η H1 H2 k1 k2 :=
  ⟨two_ne_zero, hH1, hH2, hli⟩

omit [Fintype n] [DecidableEq n] in
/-- Release of linear independence from a natural non-proportionality condition:
if `k1 ≠ 0` and `k2` is not a scalar multiple of `k1`, then `k1, k2` are linearly independent.
Nullness and orthogonality are not needed, and they cannot replace `k1 ≠ 0`:
`k1 = 0` is null and orthogonal to every `k2`, yet `![0, k2]` is linearly dependent. -/
theorem linearIndependent_pair_of_not_smul {k1 k2 : n → F} (hk1 : k1 ≠ 0)
    (hnp : ∀ c : F, k2 ≠ c • k1) : LinearIndependent F ![k1, k2] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · subst ht
    rw [zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.mp hst).resolve_right hk1, rfl⟩
  · exfalso
    apply hnp (-(t⁻¹ * s))
    have h2 : t • k2 = -(s • k1) := eq_neg_of_add_eq_zero_right hst
    calc k2 = t⁻¹ • (t • k2) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = t⁻¹ • (-(s • k1)) := by rw [h2]
      _ = (-(t⁻¹ * s)) • k1 := by rw [smul_neg, smul_smul, neg_smul]

omit [Fintype n] [DecidableEq n] in
/-- Release of non-degeneracy from `2 ≠ 0`, `H1 ≠ 0`, `H2 ≠ 0`, `k1 ≠ 0` and
"`k2` is not a scalar multiple of `k1`". -/
theorem DoubleKSNondegenerate.of_not_smul {η : Matrix n n F} {H1 H2 : F} {k1 k2 : n → F}
    (h2 : (2 : F) ≠ 0) (hH1 : H1 ≠ 0) (hH2 : H2 ≠ 0) (hk1 : k1 ≠ 0)
    (hnp : ∀ c : F, k2 ≠ c • k1) : DoubleKSNondegenerate η H1 H2 k1 k2 :=
  ⟨h2, hH1, hH2, linearIndependent_pair_of_not_smul hk1 hnp⟩

/-- **Necessity, stated through the non-degeneracy Prop.** -/
theorem double_linearInv_necessity_nd
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hnd : DoubleKSNondegenerate η H1 H2 k1 k2)
    (hinv : doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1) :
    IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2 :=
  double_linearInv_necessity η H1 H2 k1 k2 hη hdet hnd.1 hnd.2.1 hnd.2.2.1 hnd.2.2.2 hinv

/-- **Biconditional, stated through the non-degeneracy Prop.** -/
theorem double_kSchild_mul_linearInv_iff_nd
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hnd : DoubleKSNondegenerate η H1 H2 k1 k2) :
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 ↔
      IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2 :=
  double_kSchild_mul_linearInv_iff η H1 H2 k1 k2 hη hdet hnd.1 hnd.2.1 hnd.2.2.1 hnd.2.2.2

/-- **Necessity in characteristic zero**, with the non-degeneracy Prop released. -/
theorem double_linearInv_necessity_charZero [CharZero F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hH1 : H1 ≠ 0) (hH2 : H2 ≠ 0) (hli : LinearIndependent F ![k1, k2])
    (hinv : doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1) :
    IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2 :=
  double_linearInv_necessity_nd η H1 H2 k1 k2 hη hdet
    (DoubleKSNondegenerate.of_charZero hH1 hH2 hli) hinv

/-- **Biconditional in characteristic zero**, with the non-degeneracy Prop released. -/
theorem double_kSchild_mul_linearInv_iff_charZero [CharZero F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hH1 : H1 ≠ 0) (hH2 : H2 ≠ 0) (hli : LinearIndependent F ![k1, k2]) :
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 ↔
      IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2 :=
  double_kSchild_mul_linearInv_iff_nd η H1 H2 k1 k2 hη hdet
    (DoubleKSNondegenerate.of_charZero hH1 hH2 hli)

end Nondegenerate

/-! ### Counterexamples: each extra condition is necessary

Small concrete data over `ℚ` and `ZMod 2`. Each counterexample keeps all the other
hypotheses and drops exactly one condition. -/

section Counterexamples

/-- The Minkowski matrix `diag(-1, 1)` over `ℚ`. -/
def minkowski2Q : Matrix (Fin 2) (Fin 2) ℚ := !![(-1 : ℚ), 0; 0, 1]

/-- The non-symmetric matrix `!![0, 1; 0, 0]` over `ℚ`. -/
def nonsymmQ : Matrix (Fin 2) (Fin 2) ℚ := !![(0 : ℚ), 1; 0, 0]

theorem minkowski2Q_isSymm : minkowski2Q.IsSymm := by
  unfold Matrix.IsSymm minkowski2Q
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem minkowski2Q_det_isUnit : IsUnit minkowski2Q.det := by
  rw [minkowski2Q, Matrix.det_fin_two_of]
  norm_num

/-- **Characteristic 2.** Over `ZMod 2`, with `η = 1`, `H1 = H2 = 1`, `k1 = (1, 0)`,
`k2 = (0, 1)`: `η` is symmetric and invertible, `H1 ≠ 0`, `H2 ≠ 0`, `k1, k2` are linearly
independent, and `g * g_lin = 1`, but `k1` is not `η`-null. So `(2 : F) ≠ 0` cannot be dropped. -/
theorem necessity_counterexample_charTwo :
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).IsSymm ∧
    IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ∧
    (1 : ZMod 2) ≠ 0 ∧ (1 : ZMod 2) ≠ 0 ∧
    LinearIndependent (ZMod 2) ![(![1, 0] : Fin 2 → ZMod 2), ![0, 1]] ∧
    doubleKSchild (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 ![1, 0] ![0, 1] *
      doubleLinearInv (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 ![1, 0] ![0, 1] = 1 ∧
    ¬ IsNull (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ![1, 0] ∧
    (2 : ZMod 2) = 0 := by
  refine ⟨Matrix.isSymm_one, ?_, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · rw [Matrix.det_one]; exact isUnit_one
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · have h2 : (2 : ZMod 2) = 0 := by decide
    simp [doubleKSchild, doubleLinearInv, h2]
  · simp [IsNull, form, dotProduct, Fin.sum_univ_two]

/-- **`H2 = 0`.** Over `ℚ`, with `η = diag(-1, 1)`, `H1 = 1`, `H2 = 0`, `k1 = (1, 1)`,
`k2 = (1, 0)`: `η` is symmetric and invertible, `2 ≠ 0`, `H1 ≠ 0`, `k1, k2` are linearly
independent, `k1` is `η`-null, and `g * g_lin = 1`, but `k2` is not `η`-null. So `H2 ≠ 0`
cannot be dropped. -/
theorem necessity_counterexample_H2_zero :
    minkowski2Q.IsSymm ∧ IsUnit minkowski2Q.det ∧ (2 : ℚ) ≠ 0 ∧ (1 : ℚ) ≠ 0 ∧
    LinearIndependent ℚ ![(![1, 1] : Fin 2 → ℚ), ![1, 0]] ∧
    IsNull minkowski2Q ![1, 1] ∧
    doubleKSchild minkowski2Q 1 0 ![1, 1] ![1, 0] *
      doubleLinearInv minkowski2Q 1 0 ![1, 1] ![1, 0] = 1 ∧
    ¬ IsNull minkowski2Q ![1, 0] := by
  refine ⟨minkowski2Q_isSymm, minkowski2Q_det_isUnit, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    exact ⟨h1, by rw [h1] at h0; linarith⟩
  · simp [IsNull, form, minkowski2Q, dotProduct, mulVec, Fin.sum_univ_two]
  · rw [double_kSchild_mul_linearInv_general minkowski2Q 1 0 ![1, 1] ![1, 0]
      minkowski2Q_isSymm minkowski2Q_det_isUnit]
    simp [form, minkowski2Q, dotProduct, mulVec, Fin.sum_univ_two]
  · simp [IsNull, form, minkowski2Q, dotProduct, mulVec, Fin.sum_univ_two]


/-- **`k1 = k2` with `H2 = -H1`.** Over `ℚ`, with `η = diag(-1, 1)`, `H1 = 1`, `H2 = -1`,
`k1 = k2 = (1, 0)`: `η` is symmetric and invertible, `2 ≠ 0`, `H1 ≠ 0`, `H2 ≠ 0`, and
`g * g_lin = 1`, but `k1` is not `η`-null (and `k1, k2` are linearly dependent). So linear
independence cannot be dropped. -/
theorem necessity_counterexample_dependent :
    minkowski2Q.IsSymm ∧ IsUnit minkowski2Q.det ∧ (2 : ℚ) ≠ 0 ∧ (1 : ℚ) ≠ 0 ∧ (-1 : ℚ) ≠ 0 ∧
    ¬ LinearIndependent ℚ ![(![1, 0] : Fin 2 → ℚ), ![1, 0]] ∧
    doubleKSchild minkowski2Q 1 (-1) ![1, 0] ![1, 0] *
      doubleLinearInv minkowski2Q 1 (-1) ![1, 0] ![1, 0] = 1 ∧
    ¬ IsNull minkowski2Q ![1, 0] := by
  refine ⟨minkowski2Q_isSymm, minkowski2Q_det_isUnit, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_⟩
  · intro hli
    have h := (LinearIndependent.pair_iff.mp hli) 1 (-1) (by simp)
    norm_num at h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [doubleKSchild, doubleLinearInv, minkowski2Q, lower, Matrix.mul_apply,
        Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two,
        Fin.sum_univ_two]
  · simp [IsNull, form, minkowski2Q, dotProduct, mulVec, Fin.sum_univ_two]

/-- **Non-symmetric `η`.** Over `ℚ`, with `η = !![0, 1; 0, 0]`, `H1 = 1`, `H2 = 1`,
`k1 = (0, 1)`, `k2 = (1, 0)`: `k1` and `k2` are `η`-null and `η(k1, k2) = 0`, but `η` is not
symmetric and `k2` is not null for `g`. So symmetry of `η` cannot be dropped from
`double_kSchild_nulls`. -/
theorem nulls_counterexample_nonsymm :
    ¬ nonsymmQ.IsSymm ∧
    IsNull nonsymmQ ![0, 1] ∧ IsNull nonsymmQ ![1, 0] ∧ IsOrthogonal nonsymmQ ![0, 1] ![1, 0] ∧
    ¬ IsNull (doubleKSchild nonsymmQ 1 1 ![0, 1] ![1, 0]) ![1, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hs
    have h := congrFun (congrFun hs 1) 0
    simp [nonsymmQ, Matrix.transpose_apply] at h
  · simp [IsNull, form, nonsymmQ, dotProduct, mulVec, Fin.sum_univ_two]
  · simp [IsNull, form, nonsymmQ, dotProduct, mulVec, Fin.sum_univ_two]
  · simp [IsOrthogonal, form, nonsymmQ, dotProduct, mulVec, Fin.sum_univ_two]
  · simp [IsNull, form, doubleKSchild, nonsymmQ, lower, dotProduct, mulVec, vecMulVec_apply,
      Fin.sum_univ_two]

end Counterexamples

end DoubleKerrSchild


