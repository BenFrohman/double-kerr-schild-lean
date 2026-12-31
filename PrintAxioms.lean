/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Independent double-check of `VerifyAxioms.lean`: the built-in `#print axioms` command is run
explicitly on every public theorem of the package (37 theorems).
Run: lake env lean PrintAxioms.lean

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import DoubleKerrSchild

#print axioms DoubleKerrSchild.vecMulVec_mulVec_field
#print axioms DoubleKerrSchild.smul_vecMulVec_field
#print axioms DoubleKerrSchild.mul_vecMulVec_field
#print axioms DoubleKerrSchild.vecMulVec_mul_field
#print axioms DoubleKerrSchild.lower_dotProduct
#print axioms DoubleKerrSchild.lower_dotProduct_self
#print axioms DoubleKerrSchild.form_symm
#print axioms DoubleKerrSchild.double_kSchild_mulVec
#print axioms DoubleKerrSchild.double_kSchild_isSymm
#print axioms DoubleKerrSchild.double_kSchild_mulVec_k1
#print axioms DoubleKerrSchild.double_kSchild_mulVec_k2
#print axioms DoubleKerrSchild.double_kSchild_nulls
#print axioms DoubleKerrSchild.lower_vecMul_inv
#print axioms DoubleKerrSchild.raise_lower
#print axioms DoubleKerrSchild.double_kSchild_mul_linearInv_general
#print axioms DoubleKerrSchild.double_kSchild_mul_linearInv
#print axioms DoubleKerrSchild.doubleLinearInv_mul_double_kSchild
#print axioms DoubleKerrSchild.double_kSchild_det_isUnit
#print axioms DoubleKerrSchild.double_kSchild_inv
#print axioms DoubleKerrSchild.det_double_kSchild
#print axioms DoubleKerrSchild.double_linearInv_necessity
#print axioms DoubleKerrSchild.double_kSchild_mul_linearInv_iff
#print axioms DoubleKerrSchild.DoubleKSNondegenerate.of_conditions
#print axioms DoubleKerrSchild.DoubleKSNondegenerate.of_neZero_two
#print axioms DoubleKerrSchild.DoubleKSNondegenerate.of_charZero
#print axioms DoubleKerrSchild.linearIndependent_pair_of_not_smul
#print axioms DoubleKerrSchild.DoubleKSNondegenerate.of_not_smul
#print axioms DoubleKerrSchild.double_linearInv_necessity_nd
#print axioms DoubleKerrSchild.double_kSchild_mul_linearInv_iff_nd
#print axioms DoubleKerrSchild.double_linearInv_necessity_charZero
#print axioms DoubleKerrSchild.double_kSchild_mul_linearInv_iff_charZero
#print axioms DoubleKerrSchild.minkowski2Q_isSymm
#print axioms DoubleKerrSchild.minkowski2Q_det_isUnit
#print axioms DoubleKerrSchild.necessity_counterexample_charTwo
#print axioms DoubleKerrSchild.necessity_counterexample_H2_zero
#print axioms DoubleKerrSchild.necessity_counterexample_dependent
#print axioms DoubleKerrSchild.nulls_counterexample_nonsymm
