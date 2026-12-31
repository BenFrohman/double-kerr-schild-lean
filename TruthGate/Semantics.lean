/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

SPDX-License-Identifier: Apache-2.0
-/

import Mathlib
import DoubleKerrSchild

/-!
# Truth Gate: the semantics lock for paper/paper.tex

Each lock entry `<id>` has `paper_claim_<id>`, an independent transcription written in Mathlib
vocabulary only (matrices, `mulVec`, `dotProduct`, `vecMulVec`, `det`, matrix inverse,
`IsSymm`, `IsUnit`, `LinearIndependent`): the double Kerr-Schild matrix, the lowered covectors,
the bilinear form, and the candidate linear inverse are all written out directly and never refer
to the development's constants (`doubleKSchild`, `doubleLinearInv`, `lower`, `raise`, `form`,
`IsNull`, `IsOrthogonal`). Its doc comment carries the verbatim quote from `paper/paper.tex`, the
document path, and its sha256. `formal_claim_<id>` is the type of the Lean theorem.
`intended_correspondence_<id>` is proved in both directions by unfolding the development's
definitions (never `Iff.rfl`). The public theorem `<id>_locked` is obtained only as
`(intended_correspondence_<id>).mp` of the Lean theorem.

Scope: this locks the 9 principal algebraic statements, the non-degeneracy Prop and its release, the necessity statements stated through it, and the four minimality counterexamples of `DoubleKerrSchild.lean`. All
hypotheses are explicit in both sides. Nothing here concerns curvature, Ricci, or Einstein
equations.
-/

namespace DoubleKerrSchildTruthGate

open Matrix

-- BEGIN PAPER TRANSCRIPTION

/-- Double-null and mutual-orthogonality preservation under symmetric η.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "If η is symmetric, k1 and k2 are η-null, and η(k1, k2) = 0, then k1 and k2 are g-null and g-orthogonal." -/
def paper_claim_nulls : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm →
    k1 ⬝ᵥ (η *ᵥ k1) = 0 →
    k2 ⬝ᵥ (η *ᵥ k2) = 0 →
    k1 ⬝ᵥ (η *ᵥ k2) = 0 →
    k1 ⬝ᵥ ((η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) *ᵥ k1) = 0 ∧
    k2 ⬝ᵥ ((η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) *ᵥ k2) = 0 ∧
    k1 ⬝ᵥ ((η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) *ᵥ k2) = 0

/-- Exact product expansion without nullness or orthogonality.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For symmetric invertible η and arbitrary H1, H2, k1, k2 (no nullness or orthogonality assumed): g * g_lin equals 1 minus the four rank-1 remainder terms proportional to η(k1, k1), η(k1, k2), η(k1, k2), and η(k2, k2)." -/
def paper_claim_mul_linearInv_general : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    (η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) *
    (η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2) =
      1
      - ((2 * H1) * (2 * H1) * (k1 ⬝ᵥ (η *ᵥ k1))) • vecMulVec (η *ᵥ k1) k1
      - ((2 * H1) * (2 * H2) * (k1 ⬝ᵥ (η *ᵥ k2))) • vecMulVec (η *ᵥ k1) k2
      - ((2 * H2) * (2 * H1) * (k1 ⬝ᵥ (η *ᵥ k2))) • vecMulVec (η *ᵥ k2) k1
      - ((2 * H2) * (2 * H2) * (k2 ⬝ᵥ (η *ᵥ k2))) • vecMulVec (η *ᵥ k2) k2

/-- Exact linear inverse (right).
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For symmetric invertible η with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: g * g_lin = 1." -/
def paper_claim_mul_linearInv : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    k1 ⬝ᵥ (η *ᵥ k1) = 0 →
    k2 ⬝ᵥ (η *ᵥ k2) = 0 →
    k1 ⬝ᵥ (η *ᵥ k2) = 0 →
    (η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) *
    (η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2) = 1

/-- Exact linear inverse (left).
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For symmetric invertible η with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: g_lin * g = 1." -/
def paper_claim_linearInv_mul : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    k1 ⬝ᵥ (η *ᵥ k1) = 0 →
    k2 ⬝ᵥ (η *ᵥ k2) = 0 →
    k1 ⬝ᵥ (η *ᵥ k2) = 0 →
    (η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2) *
    (η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) = 1

/-- Invertibility of the double Kerr-Schild matrix.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For symmetric invertible η with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: det g is a unit." -/
def paper_claim_det_isUnit : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    k1 ⬝ᵥ (η *ᵥ k1) = 0 →
    k2 ⬝ᵥ (η *ᵥ k2) = 0 →
    k1 ⬝ᵥ (η *ᵥ k2) = 0 →
    IsUnit (η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)).det

/-- Exact linear inverse via Matrix.inv.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For symmetric invertible η with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: g⁻¹ = η⁻¹ - 2 H1 k1 k1ᵀ - 2 H2 k2 k2ᵀ." -/
def paper_claim_inv_exact : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    k1 ⬝ᵥ (η *ᵥ k1) = 0 →
    k2 ⬝ᵥ (η *ᵥ k2) = 0 →
    k1 ⬝ᵥ (η *ᵥ k2) = 0 →
    (η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2))⁻¹ =
    η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2

/-- Determinant identity det g = det η (symmetry not required).
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For invertible η (symmetry not required) with η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0: det g = det η." -/
def paper_claim_det_eq : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    IsUnit η.det →
    k1 ⬝ᵥ (η *ᵥ k1) = 0 →
    k2 ⬝ᵥ (η *ᵥ k2) = 0 →
    k1 ⬝ᵥ (η *ᵥ k2) = 0 →
    (η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)).det = η.det

/-- Necessity of the null and orthogonality hypotheses.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For symmetric invertible η, 2 ≠ 0 in F, H1 ≠ 0, H2 ≠ 0, and linearly independent k1, k2: g * g_lin = 1 implies η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0." -/
def paper_claim_necessity : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    (2 : F) ≠ 0 → H1 ≠ 0 → H2 ≠ 0 →
    LinearIndependent F ![k1, k2] →
    (η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) *
    (η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2) = 1 →
    k1 ⬝ᵥ (η *ᵥ k1) = 0 ∧ k2 ⬝ᵥ (η *ᵥ k2) = 0 ∧ k1 ⬝ᵥ (η *ᵥ k2) = 0

/-- Biconditional characterization of the linear inverse.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For symmetric invertible η, 2 ≠ 0 in F, H1 ≠ 0, H2 ≠ 0, and linearly independent k1, k2: g * g_lin = 1 if and only if η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0." -/
def paper_claim_mul_linearInv_iff : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    (2 : F) ≠ 0 → H1 ≠ 0 → H2 ≠ 0 →
    LinearIndependent F ![k1, k2] →
    ((η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) *
    (η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2) = 1 ↔
    k1 ⬝ᵥ (η *ᵥ k1) = 0 ∧ k2 ⬝ᵥ (η *ᵥ k2) = 0 ∧ k1 ⬝ᵥ (η *ᵥ k2) = 0)

/-- Necessity through the non-degeneracy conditions.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For symmetric invertible η, if DoubleKSNondegenerate η H1 H2 k1 k2 holds, then g * g_lin = 1 implies η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0." -/
def paper_claim_necessity_nd : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    ((2 : F) ≠ 0 ∧ H1 ≠ 0 ∧ H2 ≠ 0 ∧ LinearIndependent F ![k1, k2]) →
    (η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) * (η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2) = 1 →
    k1 ⬝ᵥ (η *ᵥ k1) = 0 ∧ k2 ⬝ᵥ (η *ᵥ k2) = 0 ∧ k1 ⬝ᵥ (η *ᵥ k2) = 0

/-- Biconditional through the non-degeneracy conditions.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "For symmetric invertible η, if DoubleKSNondegenerate η H1 H2 k1 k2 holds, then g * g_lin = 1 if and only if η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0." -/
def paper_claim_iff_nd : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    ((2 : F) ≠ 0 ∧ H1 ≠ 0 ∧ H2 ≠ 0 ∧ LinearIndependent F ![k1, k2]) →
    ((η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) * (η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2) = 1 ↔
      k1 ⬝ᵥ (η *ᵥ k1) = 0 ∧ k2 ⬝ᵥ (η *ᵥ k2) = 0 ∧ k1 ⬝ᵥ (η *ᵥ k2) = 0)

/-- Necessity in characteristic zero.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "In characteristic zero, for symmetric invertible η, H1 ≠ 0, H2 ≠ 0, and linearly independent k1, k2: g * g_lin = 1 implies η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0." -/
def paper_claim_necessity_charZero : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] [CharZero F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    H1 ≠ 0 → H2 ≠ 0 → LinearIndependent F ![k1, k2] →
    (η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) * (η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2) = 1 →
    k1 ⬝ᵥ (η *ᵥ k1) = 0 ∧ k2 ⬝ᵥ (η *ᵥ k2) = 0 ∧ k1 ⬝ᵥ (η *ᵥ k2) = 0

/-- Biconditional in characteristic zero.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "In characteristic zero, for symmetric invertible η, H1 ≠ 0, H2 ≠ 0, and linearly independent k1, k2: g * g_lin = 1 if and only if η(k1, k1) = 0, η(k2, k2) = 0, and η(k1, k2) = 0." -/
def paper_claim_iff_charZero : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] [CharZero F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    H1 ≠ 0 → H2 ≠ 0 → LinearIndependent F ![k1, k2] →
    ((η + (2 * H1) • vecMulVec (η *ᵥ k1) (η *ᵥ k1) +
      (2 * H2) • vecMulVec (η *ᵥ k2) (η *ᵥ k2)) * (η⁻¹ - (2 * H1) • vecMulVec k1 k1 - (2 * H2) • vecMulVec k2 k2) = 1 ↔
      k1 ⬝ᵥ (η *ᵥ k1) = 0 ∧ k2 ⬝ᵥ (η *ᵥ k2) = 0 ∧ k1 ⬝ᵥ (η *ᵥ k2) = 0)

/-- Counterexample in characteristic 2.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "Over ZMod 2, with η = 1, H1 = H2 = 1, k1 = (1, 0) and k2 = (0, 1), the inverse equation holds although k1 is not η-null, and 2 = 0." -/
def paper_claim_counter_charTwo : Prop :=
  (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).IsSymm ∧
  IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ∧
  (1 : ZMod 2) ≠ 0 ∧ (1 : ZMod 2) ≠ 0 ∧
  LinearIndependent (ZMod 2) ![![(1 : ZMod 2), 0], ![(0 : ZMod 2), 1]] ∧
  ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) +
      (2 * (1 : ZMod 2)) • vecMulVec ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![(1 : ZMod 2), 0])
        ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![(1 : ZMod 2), 0]) +
      (2 * (1 : ZMod 2)) • vecMulVec ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![(0 : ZMod 2), 1])
        ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![(0 : ZMod 2), 1])) *
    ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2))⁻¹ -
      (2 * (1 : ZMod 2)) • vecMulVec ![(1 : ZMod 2), 0] ![(1 : ZMod 2), 0] -
      (2 * (1 : ZMod 2)) • vecMulVec ![(0 : ZMod 2), 1] ![(0 : ZMod 2), 1]) = 1 ∧
  ¬ (![(1 : ZMod 2), 0] ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![(1 : ZMod 2), 0]) = 0) ∧
  (2 : ZMod 2) = 0


/-- Counterexample with H2 = 0.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "Over ℚ, with η = diag(-1, 1), H1 = 1, H2 = 0, k1 = (1, 1) and k2 = (1, 0), the inverse equation holds although k2 is not η-null." -/
def paper_claim_counter_H2_zero : Prop :=
  (!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).IsSymm ∧ IsUnit (!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).det ∧ (2 : ℚ) ≠ 0 ∧ (1 : ℚ) ≠ 0 ∧
  LinearIndependent ℚ ![(![(1 : ℚ), 1]), (![(1 : ℚ), 0])] ∧
  (![(1 : ℚ), 1]) ⬝ᵥ ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 1])) = 0 ∧
  ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) + (2 * (1 : ℚ)) • vecMulVec ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 1])) ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 1])) + (2 * (0 : ℚ)) • vecMulVec ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0])) ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0]))) * ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ - (2 * (1 : ℚ)) • vecMulVec (![(1 : ℚ), 1]) (![(1 : ℚ), 1]) - (2 * (0 : ℚ)) • vecMulVec (![(1 : ℚ), 0]) (![(1 : ℚ), 0])) = 1 ∧
  ¬ ((![(1 : ℚ), 0]) ⬝ᵥ ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0])) = 0)

/-- Counterexample with equal vectors.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "Over ℚ, with η = diag(-1, 1), H1 = 1, H2 = -1 and k1 = k2 = (1, 0), the inverse equation holds although k1 is not η-null." -/
def paper_claim_counter_dependent : Prop :=
  (!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).IsSymm ∧ IsUnit (!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).det ∧ (2 : ℚ) ≠ 0 ∧ (1 : ℚ) ≠ 0 ∧ (-1 : ℚ) ≠ 0 ∧
  ¬ LinearIndependent ℚ ![(![(1 : ℚ), 0]), (![(1 : ℚ), 0])] ∧
  ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) + (2 * (1 : ℚ)) • vecMulVec ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0])) ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0])) + (2 * (-1 : ℚ)) • vecMulVec ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0])) ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0]))) * ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ - (2 * (1 : ℚ)) • vecMulVec (![(1 : ℚ), 0]) (![(1 : ℚ), 0]) - (2 * (-1 : ℚ)) • vecMulVec (![(1 : ℚ), 0]) (![(1 : ℚ), 0])) = 1 ∧
  ¬ ((![(1 : ℚ), 0]) ⬝ᵥ ((!![(-1 : ℚ), 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0])) = 0)

/-- Counterexample with a non-symmetric background.
@paper: paper/paper.tex
@sha256: e8e1557c65c82b7528348a3c3ba58bf41d92d1be972e9f8a453d3fea955aeccb
@quote: "Over ℚ, with η = [[0, 1], [0, 0]], H1 = H2 = 1, k1 = (0, 1) and k2 = (1, 0), k1 and k2 are η-null and η(k1, k2) = 0, but η is not symmetric and k2 is not g-null." -/
def paper_claim_counter_nonsymm : Prop :=
  ¬ (!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).IsSymm ∧
  (![(0 : ℚ), 1]) ⬝ᵥ ((!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(0 : ℚ), 1])) = 0 ∧
  (![(1 : ℚ), 0]) ⬝ᵥ ((!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0])) = 0 ∧
  (![(0 : ℚ), 1]) ⬝ᵥ ((!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0])) = 0 ∧
  ¬ ((![(1 : ℚ), 0]) ⬝ᵥ (((!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) + (2 * (1 : ℚ)) • vecMulVec ((!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(0 : ℚ), 1])) ((!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(0 : ℚ), 1])) +
      (2 * (1 : ℚ)) • vecMulVec ((!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0])) ((!![(0 : ℚ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ (![(1 : ℚ), 0]))) *ᵥ (![(1 : ℚ), 0])) = 0)


-- END PAPER TRANSCRIPTION

open DoubleKerrSchild

/-! ### Formal claims, correspondences, and locked public theorems -/

def formal_claim_nulls : Prop :=
  ∀ (n : Type) [Fintype n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsNull η k1 → IsNull η k2 → IsOrthogonal η k1 k2 →
    IsNull (doubleKSchild η H1 H2 k1 k2) k1 ∧
    IsNull (doubleKSchild η H1 H2 k1 k2) k2 ∧
    IsOrthogonal (doubleKSchild η H1 H2 k1 k2) k1 k2

theorem intended_correspondence_nulls :
    formal_claim_nulls ↔ paper_claim_nulls := by
  constructor
  · intro h n _ F _ η H1 H2 k1 k2 hη hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hk1 hk2 horth
    simpa [IsNull, IsOrthogonal, doubleKSchild, form, lower] using h'
  · intro h n _ F _ η H1 H2 k1 k2 hη hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hk1 hk2 horth
    simpa [IsNull, IsOrthogonal, doubleKSchild, form, lower] using h'

theorem nulls_locked : paper_claim_nulls :=
  (intended_correspondence_nulls).mp (fun _ _ _ _ η H1 H2 k1 k2 hη hk1 hk2 horth =>
    DoubleKerrSchild.double_kSchild_nulls η H1 H2 k1 k2 hη hk1 hk2 horth)

def formal_claim_mul_linearInv_general : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 =
      1
      - ((2 * H1) * (2 * H1) * form η k1 k1) • vecMulVec (lower η k1) k1
      - ((2 * H1) * (2 * H2) * form η k1 k2) • vecMulVec (lower η k1) k2
      - ((2 * H2) * (2 * H1) * form η k1 k2) • vecMulVec (lower η k2) k1
      - ((2 * H2) * (2 * H2) * form η k2 k2) • vecMulVec (lower η k2) k2

theorem intended_correspondence_mul_linearInv_general :
    formal_claim_mul_linearInv_general ↔ paper_claim_mul_linearInv_general := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet
    have h' := h n F η H1 H2 k1 k2 hη hdet
    simpa [doubleKSchild, doubleLinearInv, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet
    have h' := h n F η H1 H2 k1 k2 hη hdet
    simpa [doubleKSchild, doubleLinearInv, form, lower] using h'

theorem mul_linearInv_general_locked : paper_claim_mul_linearInv_general :=
  (intended_correspondence_mul_linearInv_general).mp (fun _ _ _ _ _ η H1 H2 k1 k2 hη hdet =>
    DoubleKerrSchild.double_kSchild_mul_linearInv_general η H1 H2 k1 k2 hη hdet)

def formal_claim_mul_linearInv : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    IsNull η k1 → IsNull η k2 → IsOrthogonal η k1 k2 →
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1

theorem intended_correspondence_mul_linearInv :
    formal_claim_mul_linearInv ↔ paper_claim_mul_linearInv := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'

theorem mul_linearInv_locked : paper_claim_mul_linearInv :=
  (intended_correspondence_mul_linearInv).mp (fun _ _ _ _ _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth =>
    DoubleKerrSchild.double_kSchild_mul_linearInv η H1 H2 k1 k2 hη hdet hk1 hk2 horth)

def formal_claim_linearInv_mul : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    IsNull η k1 → IsNull η k2 → IsOrthogonal η k1 k2 →
    doubleLinearInv η H1 H2 k1 k2 * doubleKSchild η H1 H2 k1 k2 = 1

theorem intended_correspondence_linearInv_mul :
    formal_claim_linearInv_mul ↔ paper_claim_linearInv_mul := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'

theorem linearInv_mul_locked : paper_claim_linearInv_mul :=
  (intended_correspondence_linearInv_mul).mp (fun _ _ _ _ _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth =>
    DoubleKerrSchild.doubleLinearInv_mul_double_kSchild η H1 H2 k1 k2 hη hdet hk1 hk2 horth)

def formal_claim_det_isUnit : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    IsNull η k1 → IsNull η k2 → IsOrthogonal η k1 k2 →
    IsUnit (doubleKSchild η H1 H2 k1 k2).det

theorem intended_correspondence_det_isUnit :
    formal_claim_det_isUnit ↔ paper_claim_det_isUnit := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    simpa [doubleKSchild, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    simpa [doubleKSchild, IsNull, IsOrthogonal, form, lower] using h'

theorem det_isUnit_locked : paper_claim_det_isUnit :=
  (intended_correspondence_det_isUnit).mp (fun _ _ _ _ _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth =>
    DoubleKerrSchild.double_kSchild_det_isUnit η H1 H2 k1 k2 hη hdet hk1 hk2 horth)

def formal_claim_inv_exact : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    IsNull η k1 → IsNull η k2 → IsOrthogonal η k1 k2 →
    (doubleKSchild η H1 H2 k1 k2)⁻¹ = doubleLinearInv η H1 H2 k1 k2

theorem intended_correspondence_inv_exact :
    formal_claim_inv_exact ↔ paper_claim_inv_exact := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hη hdet hk1 hk2 horth
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'

theorem inv_exact_locked : paper_claim_inv_exact :=
  (intended_correspondence_inv_exact).mp (fun _ _ _ _ _ η H1 H2 k1 k2 hη hdet hk1 hk2 horth =>
    DoubleKerrSchild.double_kSchild_inv η H1 H2 k1 k2 hη hdet hk1 hk2 horth)

def formal_claim_det_eq : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    IsUnit η.det →
    IsNull η k1 → IsNull η k2 → IsOrthogonal η k1 k2 →
    (doubleKSchild η H1 H2 k1 k2).det = η.det

theorem intended_correspondence_det_eq :
    formal_claim_det_eq ↔ paper_claim_det_eq := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hdet hk1 hk2 horth
    simpa [doubleKSchild, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hdet hk1 hk2 horth
    have h' := h n F η H1 H2 k1 k2 hdet hk1 hk2 horth
    simpa [doubleKSchild, IsNull, IsOrthogonal, form, lower] using h'

theorem det_eq_locked : paper_claim_det_eq :=
  (intended_correspondence_det_eq).mp (fun _ _ _ _ _ η H1 H2 k1 k2 hdet hk1 hk2 horth =>
    DoubleKerrSchild.det_double_kSchild η H1 H2 k1 k2 hdet hk1 hk2 horth)

def formal_claim_necessity : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    (2 : F) ≠ 0 → H1 ≠ 0 → H2 ≠ 0 →
    LinearIndependent F ![k1, k2] →
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 →
    IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2

theorem intended_correspondence_necessity :
    formal_claim_necessity ↔ paper_claim_necessity := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli hinv
    have h' := h n F η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli hinv
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli hinv
    have h' := h n F η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli hinv
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'

theorem necessity_locked : paper_claim_necessity :=
  (intended_correspondence_necessity).mp
    (fun _ _ _ _ _ η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli hinv =>
      DoubleKerrSchild.double_linearInv_necessity η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli hinv)

def formal_claim_mul_linearInv_iff : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    (2 : F) ≠ 0 → H1 ≠ 0 → H2 ≠ 0 →
    LinearIndependent F ![k1, k2] →
    (doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 ↔
      IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2)

theorem intended_correspondence_mul_linearInv_iff :
    formal_claim_mul_linearInv_iff ↔ paper_claim_mul_linearInv_iff := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli
    have h' := h n F η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli
    have h' := h n F η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'

theorem mul_linearInv_iff_locked : paper_claim_mul_linearInv_iff :=
  (intended_correspondence_mul_linearInv_iff).mp
    (fun _ _ _ _ _ η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli =>
      DoubleKerrSchild.double_kSchild_mul_linearInv_iff η H1 H2 k1 k2 hη hdet h2 hH1 hH2 hli)


/-! ### Non-degeneracy Prop, characteristic-zero corollaries, and counterexamples -/

def formal_claim_necessity_nd : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    DoubleKSNondegenerate η H1 H2 k1 k2 →
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 →
    IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2

theorem intended_correspondence_necessity_nd :
    formal_claim_necessity_nd ↔ paper_claim_necessity_nd := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hnd hinv
    have h' := h n F η H1 H2 k1 k2 hη hdet hnd hinv
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hnd hinv
    have h' := h n F η H1 H2 k1 k2 hη hdet hnd hinv
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower,
      DoubleKSNondegenerate] using h'

theorem necessity_nd_locked : paper_claim_necessity_nd :=
  (intended_correspondence_necessity_nd).mp
    (fun _ _ _ _ _ η H1 H2 k1 k2 hη hdet hnd hinv =>
      DoubleKerrSchild.double_linearInv_necessity_nd η H1 H2 k1 k2 hη hdet hnd hinv)

def formal_claim_iff_nd : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    DoubleKSNondegenerate η H1 H2 k1 k2 →
    (doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 ↔
      IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2)

theorem intended_correspondence_iff_nd :
    formal_claim_iff_nd ↔ paper_claim_iff_nd := by
  constructor
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hnd
    have h' := h n F η H1 H2 k1 k2 hη hdet hnd
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ η H1 H2 k1 k2 hη hdet hnd
    have h' := h n F η H1 H2 k1 k2 hη hdet hnd
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower,
      DoubleKSNondegenerate] using h'

theorem iff_nd_locked : paper_claim_iff_nd :=
  (intended_correspondence_iff_nd).mp
    (fun _ _ _ _ _ η H1 H2 k1 k2 hη hdet hnd =>
      DoubleKerrSchild.double_kSchild_mul_linearInv_iff_nd η H1 H2 k1 k2 hη hdet hnd)

def formal_claim_necessity_charZero : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] [CharZero F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    H1 ≠ 0 → H2 ≠ 0 → LinearIndependent F ![k1, k2] →
    doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 →
    IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2

theorem intended_correspondence_necessity_charZero :
    formal_claim_necessity_charZero ↔ paper_claim_necessity_charZero := by
  constructor
  · intro h n _ _ F _ _ η H1 H2 k1 k2 hη hdet hH1 hH2 hli hinv
    have h' := h n F η H1 H2 k1 k2 hη hdet hH1 hH2 hli hinv
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ _ η H1 H2 k1 k2 hη hdet hH1 hH2 hli hinv
    have h' := h n F η H1 H2 k1 k2 hη hdet hH1 hH2 hli hinv
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'

theorem necessity_charZero_locked : paper_claim_necessity_charZero :=
  (intended_correspondence_necessity_charZero).mp
    (fun _ _ _ _ _ _ η H1 H2 k1 k2 hη hdet hH1 hH2 hli hinv =>
      DoubleKerrSchild.double_linearInv_necessity_charZero η H1 H2 k1 k2 hη hdet hH1 hH2 hli hinv)

def formal_claim_iff_charZero : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (F : Type) [Field F] [CharZero F]
    (η : Matrix n n F) (H1 H2 : F) (k1 k2 : n → F),
    η.IsSymm → IsUnit η.det →
    H1 ≠ 0 → H2 ≠ 0 → LinearIndependent F ![k1, k2] →
    (doubleKSchild η H1 H2 k1 k2 * doubleLinearInv η H1 H2 k1 k2 = 1 ↔
      IsNull η k1 ∧ IsNull η k2 ∧ IsOrthogonal η k1 k2)

theorem intended_correspondence_iff_charZero :
    formal_claim_iff_charZero ↔ paper_claim_iff_charZero := by
  constructor
  · intro h n _ _ F _ _ η H1 H2 k1 k2 hη hdet hH1 hH2 hli
    have h' := h n F η H1 H2 k1 k2 hη hdet hH1 hH2 hli
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'
  · intro h n _ _ F _ _ η H1 H2 k1 k2 hη hdet hH1 hH2 hli
    have h' := h n F η H1 H2 k1 k2 hη hdet hH1 hH2 hli
    simpa [doubleKSchild, doubleLinearInv, IsNull, IsOrthogonal, form, lower] using h'

theorem iff_charZero_locked : paper_claim_iff_charZero :=
  (intended_correspondence_iff_charZero).mp
    (fun _ _ _ _ _ _ η H1 H2 k1 k2 hη hdet hH1 hH2 hli =>
      DoubleKerrSchild.double_kSchild_mul_linearInv_iff_charZero η H1 H2 k1 k2 hη hdet hH1 hH2 hli)

def formal_claim_counter_charTwo : Prop :=
  (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).IsSymm ∧
  IsUnit (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).det ∧
  (1 : ZMod 2) ≠ 0 ∧ (1 : ZMod 2) ≠ 0 ∧
  LinearIndependent (ZMod 2) ![(![1, 0] : Fin 2 → ZMod 2), ![0, 1]] ∧
  doubleKSchild (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 ![1, 0] ![0, 1] *
    doubleLinearInv (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1 ![1, 0] ![0, 1] = 1 ∧
  ¬ IsNull (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ![1, 0] ∧
  (2 : ZMod 2) = 0

theorem intended_correspondence_counter_charTwo :
    formal_claim_counter_charTwo ↔ paper_claim_counter_charTwo := by
  constructor
  · intro h
    unfold formal_claim_counter_charTwo doubleKSchild doubleLinearInv IsNull form lower at h
    unfold paper_claim_counter_charTwo at *
    exact h
  · intro h
    unfold paper_claim_counter_charTwo at h
    unfold formal_claim_counter_charTwo doubleKSchild doubleLinearInv IsNull form lower at *
    exact h

theorem counter_charTwo_locked : paper_claim_counter_charTwo :=
  (intended_correspondence_counter_charTwo).mp DoubleKerrSchild.necessity_counterexample_charTwo

def formal_claim_counter_H2_zero : Prop :=
  minkowski2Q.IsSymm ∧ IsUnit minkowski2Q.det ∧ (2 : ℚ) ≠ 0 ∧ (1 : ℚ) ≠ 0 ∧
  LinearIndependent ℚ ![(![1, 1] : Fin 2 → ℚ), ![1, 0]] ∧
  IsNull minkowski2Q ![1, 1] ∧
  doubleKSchild minkowski2Q 1 0 ![1, 1] ![1, 0] *
    doubleLinearInv minkowski2Q 1 0 ![1, 1] ![1, 0] = 1 ∧
  ¬ IsNull minkowski2Q ![1, 0]

theorem intended_correspondence_counter_H2_zero :
    formal_claim_counter_H2_zero ↔ paper_claim_counter_H2_zero := by
  constructor
  · intro h
    unfold formal_claim_counter_H2_zero doubleKSchild doubleLinearInv IsNull form lower minkowski2Q at h
    unfold paper_claim_counter_H2_zero at *
    exact h
  · intro h
    unfold paper_claim_counter_H2_zero at h
    unfold formal_claim_counter_H2_zero doubleKSchild doubleLinearInv IsNull form lower minkowski2Q at *
    exact h

theorem counter_H2_zero_locked : paper_claim_counter_H2_zero :=
  (intended_correspondence_counter_H2_zero).mp DoubleKerrSchild.necessity_counterexample_H2_zero

def formal_claim_counter_dependent : Prop :=
  minkowski2Q.IsSymm ∧ IsUnit minkowski2Q.det ∧ (2 : ℚ) ≠ 0 ∧ (1 : ℚ) ≠ 0 ∧ (-1 : ℚ) ≠ 0 ∧
  ¬ LinearIndependent ℚ ![(![1, 0] : Fin 2 → ℚ), ![1, 0]] ∧
  doubleKSchild minkowski2Q 1 (-1) ![1, 0] ![1, 0] *
    doubleLinearInv minkowski2Q 1 (-1) ![1, 0] ![1, 0] = 1 ∧
  ¬ IsNull minkowski2Q ![1, 0]

theorem intended_correspondence_counter_dependent :
    formal_claim_counter_dependent ↔ paper_claim_counter_dependent := by
  constructor
  · intro h
    unfold formal_claim_counter_dependent doubleKSchild doubleLinearInv IsNull form lower minkowski2Q at h
    unfold paper_claim_counter_dependent at *
    exact h
  · intro h
    unfold paper_claim_counter_dependent at h
    unfold formal_claim_counter_dependent doubleKSchild doubleLinearInv IsNull form lower minkowski2Q at *
    exact h

theorem counter_dependent_locked : paper_claim_counter_dependent :=
  (intended_correspondence_counter_dependent).mp DoubleKerrSchild.necessity_counterexample_dependent

def formal_claim_counter_nonsymm : Prop :=
  ¬ nonsymmQ.IsSymm ∧
  IsNull nonsymmQ ![0, 1] ∧ IsNull nonsymmQ ![1, 0] ∧ IsOrthogonal nonsymmQ ![0, 1] ![1, 0] ∧
  ¬ IsNull (doubleKSchild nonsymmQ 1 1 ![0, 1] ![1, 0]) ![1, 0]

theorem intended_correspondence_counter_nonsymm :
    formal_claim_counter_nonsymm ↔ paper_claim_counter_nonsymm := by
  constructor
  · intro h
    unfold formal_claim_counter_nonsymm doubleKSchild IsNull IsOrthogonal form lower nonsymmQ at h
    unfold paper_claim_counter_nonsymm at *
    exact h
  · intro h
    unfold paper_claim_counter_nonsymm at h
    unfold formal_claim_counter_nonsymm doubleKSchild IsNull IsOrthogonal form lower nonsymmQ at *
    exact h

theorem counter_nonsymm_locked : paper_claim_counter_nonsymm :=
  (intended_correspondence_counter_nonsymm).mp DoubleKerrSchild.nulls_counterexample_nonsymm

end DoubleKerrSchildTruthGate

