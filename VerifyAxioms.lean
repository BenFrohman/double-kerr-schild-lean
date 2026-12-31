/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
  (ORCID 0009-0006-7068-3718; Independent Researcher, Texas, United States)

Axiom audit for every theorem and definition in the namespace `DoubleKerrSchild`.
Run: lake env lean VerifyAxioms.lean   (fails, via logError, if any check fails).

Checks:
1. every theorem / definition of the package uses only the standard axioms
   `propext`, `Classical.choice`, `Quot.sound` (in particular no placeholder axiom);
2. no theorem has type `True` (no vacuous statement);
3. nullness and orthogonality gate: every theorem in `nullOrthGated` carries explicit
   `IsNull` and `IsOrthogonal` hypotheses.

Prepared with AI assistance from Grok (a writing and checking aid). Benjamin Stanley
Frohman is the sole author. Grok is not an author.
-/

import Lean
import DoubleKerrSchild

open Lean Elab Command

/-- Allowed axioms: the three standard ones. -/
def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Theorems that assume nullness and mutual orthogonality of `k1, k2`. -/
def nullOrthGated : List Name :=
  [`DoubleKerrSchild.double_kSchild_nulls,
   `DoubleKerrSchild.double_kSchild_mul_linearInv,
   `DoubleKerrSchild.doubleLinearInv_mul_double_kSchild,
   `DoubleKerrSchild.double_kSchild_det_isUnit,
   `DoubleKerrSchild.double_kSchild_inv,
   `DoubleKerrSchild.det_double_kSchild]

/-- Kind of a user-facing package declaration. -/
def packageKind (env : Environment) (n : Name) : Option String :=
  if !(`DoubleKerrSchild).isPrefixOf n || n.isInternal || n.isInternalDetail then none
  else if isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n then none
  else if Lean.Meta.isMatcherCore env n then none
  else if (n.toString.splitOn "noConfusionType").length > 1 then none
  else
    let last := match n with | .str _ s => s | _ => ""
    if (last.startsWith "eq_" && (last.drop 3).all Char.isDigit) || last == "eq_def" ||
        last == "mk" || last == "injEq" || last == "inj" || last == "sizeOf_spec" ||
        last == "rec" || last == "casesOn" then none
    else match env.find? n with
      | some (.thmInfo _) => some "theorem"
      | some (.defnInfo _) => some "def"
      | some (.inductInfo _) => some "structure"
      | _ => none

def hasHypNamed (target : Name) : Expr → Bool
  | .forallE _ dom body _ =>
    (dom.getAppFn.constName? == some target) || hasHypNamed target body
  | _ => false

elab "#verify_axioms" : command => do
  let env ← getEnv
  let mut failed : Nat := 0
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let names := ((env.constants.toList.map (·.1)).filterMap
    (fun n => (packageKind env n).map (n, ·))).toArray.qsort (fun a b => a.1.toString < b.1.toString)
  let forbidden : List Expr := [mkConst `True]
  for (n, kind) in names do
    let axs ← liftCoreM (collectAxioms n)
    let bad := axs.filter (fun a => !allowedAxioms.contains a)
    if kind == "theorem" then nThm := nThm + 1 else nDef := nDef + 1
    if !bad.isEmpty then
      logError m!"[FAIL] {n} ({kind}): non-standard axioms {bad.toList}"
      failed := failed + 1
      continue
    if kind == "theorem" then
      if let some ci := env.find? n then
        if forbidden.any (· == ci.type) then
          logError m!"[FAIL] {n} (theorem): has type True"
          failed := failed + 1
          continue
    logInfo (s!"[PASS] {n} ({kind})  axioms: {axs.toList}" : String)
  let mut nGated : Nat := 0
  for n in nullOrthGated do
    match env.find? n with
    | none =>
      logError m!"[FAIL] nullOrthGated: missing declaration {n}"
      failed := failed + 1
    | some ci =>
      let hasNull := hasHypNamed `DoubleKerrSchild.IsNull ci.type
      let hasOrth := hasHypNamed `DoubleKerrSchild.IsOrthogonal ci.type
      if !hasNull || !hasOrth then
        logError m!"[FAIL] {n}: missing explicit IsNull or IsOrthogonal hypothesis"
        failed := failed + 1
      else
        nGated := nGated + 1
  if failed == 0 then
    logInfo (s!"[PASS] all targets: standard axioms only ({nThm} theorems, {nDef} defs/structures; {nGated}/{nullOrthGated.length} null+orth-gated)" : String)
  else
    logError m!"[FAIL] {failed} check(s) failed"

#verify_axioms
