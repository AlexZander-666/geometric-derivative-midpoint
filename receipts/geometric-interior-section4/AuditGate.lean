import Lean

import GeometricInteriorConsequences

set_option warningAsError true

set_option autoImplicit false

set_option pp.explicit true

set_option pp.universes true

set_option pp.fullNames true

set_option pp.proofs false

open Lean Elab Command Meta

run_cmd do
  let parsed ← match Parser.runParserCategory (← getEnv) `term "∀ t : ℝ, -1 < t → t < 0 → Filter.Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (Finset.range N).sum (fun k : ℕ => (((k+1 : ℕ) : ℝ) * OrderedPartitions.GeometricMidpoint.printedError (k+1) t)^2)) Filter.atTop (nhds (2 * ((1 - t * OrderedPartitions.GeometricMidpoint.logRatio t)^2 + Real.pi^2 * t^2)))" with
    | .ok stx => pure stx
    | .error err => throwError "Invalid expected_type: {err}"
  let expected : TSyntax `term := ⟨parsed⟩
  let target := mkIdent `OrderedPartitions.GeometricMidpoint.tendsto_printedError_sq_mean_interior
  let spec := mkIdent `AuditGate.spec_0
  elabCommand (← `(command| theorem $spec:ident : $expected:term := @$target:ident))
  let actualInfo ← getConstInfo `OrderedPartitions.GeometricMidpoint.tendsto_printedError_sq_mean_interior
  let specInfo ← getConstInfo `AuditGate.spec_0
  unless actualInfo.levelParams.length == specInfo.levelParams.length do
    throwError "Universe-parameter count mismatch for OrderedPartitions.GeometricMidpoint.tendsto_printedError_sq_mean_interior"
  let specType := specInfo.type.instantiateLevelParams specInfo.levelParams
    (actualInfo.levelParams.map Level.param)
  liftTermElabM do
    unless ← isDefEq actualInfo.type specType do
      throwError "Full declaration type mismatch for OrderedPartitions.GeometricMidpoint.tendsto_printedError_sq_mean_interior"
  logInfo "GATE_TYPE_MATCH:OrderedPartitions.GeometricMidpoint.tendsto_printedError_sq_mean_interior:AuditGate.spec_0"

#check @OrderedPartitions.GeometricMidpoint.tendsto_printedError_sq_mean_interior
set_option pp.universes false in
#print axioms OrderedPartitions.GeometricMidpoint.tendsto_printedError_sq_mean_interior
set_option pp.universes false in
#print axioms AuditGate.spec_0

run_cmd do
  let parsed ← match Parser.runParserCategory (← getEnv) `term "∀ t : ℝ, t < 0 → 0 < 2 * ((1 - t * OrderedPartitions.GeometricMidpoint.logRatio t)^2 + Real.pi^2 * t^2)" with
    | .ok stx => pure stx
    | .error err => throwError "Invalid expected_type: {err}"
  let expected : TSyntax `term := ⟨parsed⟩
  let target := mkIdent `OrderedPartitions.GeometricMidpoint.interior_mean_square_pos
  let spec := mkIdent `AuditGate.spec_1
  elabCommand (← `(command| theorem $spec:ident : $expected:term := @$target:ident))
  let actualInfo ← getConstInfo `OrderedPartitions.GeometricMidpoint.interior_mean_square_pos
  let specInfo ← getConstInfo `AuditGate.spec_1
  unless actualInfo.levelParams.length == specInfo.levelParams.length do
    throwError "Universe-parameter count mismatch for OrderedPartitions.GeometricMidpoint.interior_mean_square_pos"
  let specType := specInfo.type.instantiateLevelParams specInfo.levelParams
    (actualInfo.levelParams.map Level.param)
  liftTermElabM do
    unless ← isDefEq actualInfo.type specType do
      throwError "Full declaration type mismatch for OrderedPartitions.GeometricMidpoint.interior_mean_square_pos"
  logInfo "GATE_TYPE_MATCH:OrderedPartitions.GeometricMidpoint.interior_mean_square_pos:AuditGate.spec_1"

#check @OrderedPartitions.GeometricMidpoint.interior_mean_square_pos
set_option pp.universes false in
#print axioms OrderedPartitions.GeometricMidpoint.interior_mean_square_pos
set_option pp.universes false in
#print axioms AuditGate.spec_1

run_cmd do
  let parsed ← match Parser.runParserCategory (← getEnv) `term "∀ t : ℝ, -1 < t → t < 0 → ¬ Filter.Tendsto (fun n : ℕ => (n : ℝ)*OrderedPartitions.GeometricMidpoint.printedError n t) Filter.atTop (nhds 0)" with
    | .ok stx => pure stx
    | .error err => throwError "Invalid expected_type: {err}"
  let expected : TSyntax `term := ⟨parsed⟩
  let target := mkIdent `OrderedPartitions.GeometricMidpoint.printedError_not_littleO_interior
  let spec := mkIdent `AuditGate.spec_2
  elabCommand (← `(command| theorem $spec:ident : $expected:term := @$target:ident))
  let actualInfo ← getConstInfo `OrderedPartitions.GeometricMidpoint.printedError_not_littleO_interior
  let specInfo ← getConstInfo `AuditGate.spec_2
  unless actualInfo.levelParams.length == specInfo.levelParams.length do
    throwError "Universe-parameter count mismatch for OrderedPartitions.GeometricMidpoint.printedError_not_littleO_interior"
  let specType := specInfo.type.instantiateLevelParams specInfo.levelParams
    (actualInfo.levelParams.map Level.param)
  liftTermElabM do
    unless ← isDefEq actualInfo.type specType do
      throwError "Full declaration type mismatch for OrderedPartitions.GeometricMidpoint.printedError_not_littleO_interior"
  logInfo "GATE_TYPE_MATCH:OrderedPartitions.GeometricMidpoint.printedError_not_littleO_interior:AuditGate.spec_2"

#check @OrderedPartitions.GeometricMidpoint.printedError_not_littleO_interior
set_option pp.universes false in
#print axioms OrderedPartitions.GeometricMidpoint.printedError_not_littleO_interior
set_option pp.universes false in
#print axioms AuditGate.spec_2

run_cmd do
  let parsed ← match Parser.runParserCategory (← getEnv) `term "∀ t : ℝ, (∃ (r : NNReal) (H : ℂ → ℂ), OrderedPartitions.GeometricMidpoint.poleRadius t < (r : ℝ) ∧ DifferentiableOn ℂ H (Metric.closedBall 0 (r : ℝ)) ∧ Filter.Eventually (fun z : ℂ => H z = OrderedPartitions.GeometricMidpoint.poleSubtractedGF t z) (nhds 0)) ↔ -1 ≤ t ∧ t < 0" with
    | .ok stx => pure stx
    | .error err => throwError "Invalid expected_type: {err}"
  let expected : TSyntax `term := ⟨parsed⟩
  let target := mkIdent `OrderedPartitions.GeometricMidpoint.hasPoleSubtractedExtension_iff
  let spec := mkIdent `AuditGate.spec_3
  elabCommand (← `(command| theorem $spec:ident : $expected:term := @$target:ident))
  let actualInfo ← getConstInfo `OrderedPartitions.GeometricMidpoint.hasPoleSubtractedExtension_iff
  let specInfo ← getConstInfo `AuditGate.spec_3
  unless actualInfo.levelParams.length == specInfo.levelParams.length do
    throwError "Universe-parameter count mismatch for OrderedPartitions.GeometricMidpoint.hasPoleSubtractedExtension_iff"
  let specType := specInfo.type.instantiateLevelParams specInfo.levelParams
    (actualInfo.levelParams.map Level.param)
  liftTermElabM do
    unless ← isDefEq actualInfo.type specType do
      throwError "Full declaration type mismatch for OrderedPartitions.GeometricMidpoint.hasPoleSubtractedExtension_iff"
  logInfo "GATE_TYPE_MATCH:OrderedPartitions.GeometricMidpoint.hasPoleSubtractedExtension_iff:AuditGate.spec_3"

#check @OrderedPartitions.GeometricMidpoint.hasPoleSubtractedExtension_iff
set_option pp.universes false in
#print axioms OrderedPartitions.GeometricMidpoint.hasPoleSubtractedExtension_iff
set_option pp.universes false in
#print axioms AuditGate.spec_3
