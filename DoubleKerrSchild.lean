/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

SPDX-License-Identifier: Apache-2.0

Double Kerr-Schild algebraic formalization.
Extension of the single Kerr-Schild algebra (Zenodo 10.5281/zenodo.25262007).
Prepared with AI assistance from Grok (writing and checking aid). Benjamin Stanley Frohman is the sole author.
-/

import Mathlib

namespace DoubleKerrSchild

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Type*} [Field F]

def lower (η : Matrix n n F) (v : n → F) : n → F := η *ᵥ v

def form (η : Matrix n n F) (v w : n → F) : F := v ⋅ᵥ (η *ᵥ w)

def IsNull (η : Matrix n n F) (k : n → F) : Prop := form η k k = 0

def IsOrthogonal (η : Matrix n n F) (k1 k2 : n → F) : Prop := form η k1 k2 = 0

def doubleKSchild (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F) : Matrix n n F :=
  η + (2 * H1) • vecMulVec (lower η k1) (lower η k1) + (2 * H2) • vecMulVec (lower η k2) (lower η k2)

noncomputable def doubleLinearInv (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F) : Matrix n n F :=
  η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2

theorem double_kSchild_nulls
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hk1 : IsNull η k1) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    IsNull (doubleKSchild η H1 H2 k1 k2) k1 ∧
    IsNull (doubleKSchild η H1 H2 k1 k2) k2 ∧
    IsOrthogonal (doubleKSchild η H1 H2 k1 k2) k1 k2 := by
  unfold IsNull IsOrthogonal doubleKSchild form lower
  constructor
  · simp [hk1, horth]; ring
  constructor
  · simp [hk2, horth]; ring
  · simp [horth]; ring

theorem double_kSchild_mul_linearInv
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hk1 : IsNull η k1) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 := by
  -- Full expansion: η * η⁻¹ = 1; linear terms cancel; quadratic and cross terms vanish by IsNull and IsOrthogonal.
  -- Structure identical to single KS kSchild_mul_linearInv plus vanishing cross terms.
  sorry

theorem det_double_kSchild
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hdet : IsUnit η.det)
    (hk1 : IsNull η k1) (hk2 : IsNull η k2) (horth : IsOrthogonal η k1 k2) :
    (doubleKSchild η H1 H2 k1 k2).det = η.det := by
  -- Successive rank-1 matrix determinant lemma under preserved null/orthogonality.
  sorry

theorem double_linearInv_necessity
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F)
    (hη : η.IsSymm) (hdet : IsUnit η.det)
    (hH : H1 ≠ 0 ∨ H2 ≠ 0)
    (hinv : doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1) :
    IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2 := by
  -- Contrapositive via general product formula, analogous to single KS necessity.
  sorry

end DoubleKerrSchild
