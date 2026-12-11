import Lean

import OrderedPartitions.HistoricalClaimChecks

set_option warningAsError true

set_option autoImplicit false

set_option pp.explicit true

set_option pp.universes true

set_option pp.fullNames true

set_option pp.proofs false

open Lean Elab Command Meta

run_cmd do
  let parsed ← match Parser.runParserCategory (← getEnv) `term "¬ ∃ w : ℕ → ℝ, (∀ n, w n ∈ Set.Ioo (-1) 0) ∧ Filter.Tendsto w Filter.atTop (nhds (-1)) ∧ ∀ ε : ℝ, 0 < ε → Filter.Eventually (fun n : ℕ => ∀ t ∈ Set.Icc (w n) ((-1) - w n), |(n : ℝ) * OrderedPartitions.GeometricMidpoint.printedError n t| < ε) Filter.atTop" with
    | .ok stx => pure stx
    | .error err => throwError "Invalid expected_type: {err}"
  let expected : TSyntax `term := ⟨parsed⟩
  let target := mkIdent `OrderedPartitions.GeometricMidpoint.ClaimChecks.noUniformWindow
  let spec := mkIdent `AuditGate.spec_0
  elabCommand (← `(command| theorem $spec:ident : $expected:term := @$target:ident))
  let actualInfo ← getConstInfo `OrderedPartitions.GeometricMidpoint.ClaimChecks.noUniformWindow
  let specInfo ← getConstInfo `AuditGate.spec_0
  unless actualInfo.levelParams.length == specInfo.levelParams.length do
    throwError "Universe-parameter count mismatch for OrderedPartitions.GeometricMidpoint.ClaimChecks.noUniformWindow"
  let specType := specInfo.type.instantiateLevelParams specInfo.levelParams
    (actualInfo.levelParams.map Level.param)
  liftTermElabM do
    unless ← isDefEq actualInfo.type specType do
      throwError "Full declaration type mismatch for OrderedPartitions.GeometricMidpoint.ClaimChecks.noUniformWindow"
  logInfo "GATE_TYPE_MATCH:OrderedPartitions.GeometricMidpoint.ClaimChecks.noUniformWindow:AuditGate.spec_0"

#check @OrderedPartitions.GeometricMidpoint.ClaimChecks.noUniformWindow
set_option pp.universes false in
#print axioms OrderedPartitions.GeometricMidpoint.ClaimChecks.noUniformWindow
set_option pp.universes false in
#print axioms AuditGate.spec_0

run_cmd do
  let parsed ← match Parser.runParserCategory (← getEnv) `term "∀ m : ℕ, 0 < m → 4 * (m : ℝ) * OrderedPartitions.GeometricMidpoint.printedError (4 * m) (-(1 / 2)) < -2" with
    | .ok stx => pure stx
    | .error err => throwError "Invalid expected_type: {err}"
  let expected : TSyntax `term := ⟨parsed⟩
  let target := mkIdent `OrderedPartitions.GeometricMidpoint.ClaimChecks.strictMidpoint
  let spec := mkIdent `AuditGate.spec_1
  elabCommand (← `(command| theorem $spec:ident : $expected:term := @$target:ident))
  let actualInfo ← getConstInfo `OrderedPartitions.GeometricMidpoint.ClaimChecks.strictMidpoint
  let specInfo ← getConstInfo `AuditGate.spec_1
  unless actualInfo.levelParams.length == specInfo.levelParams.length do
    throwError "Universe-parameter count mismatch for OrderedPartitions.GeometricMidpoint.ClaimChecks.strictMidpoint"
  let specType := specInfo.type.instantiateLevelParams specInfo.levelParams
    (actualInfo.levelParams.map Level.param)
  liftTermElabM do
    unless ← isDefEq actualInfo.type specType do
      throwError "Full declaration type mismatch for OrderedPartitions.GeometricMidpoint.ClaimChecks.strictMidpoint"
  logInfo "GATE_TYPE_MATCH:OrderedPartitions.GeometricMidpoint.ClaimChecks.strictMidpoint:AuditGate.spec_1"

#check @OrderedPartitions.GeometricMidpoint.ClaimChecks.strictMidpoint
set_option pp.universes false in
#print axioms OrderedPartitions.GeometricMidpoint.ClaimChecks.strictMidpoint
set_option pp.universes false in
#print axioms AuditGate.spec_1

run_cmd do
  let parsed ← match Parser.runParserCategory (← getEnv) `term "Filter.Tendsto (fun m : ℕ => 4 * (m : ℝ) * OrderedPartitions.GeometricMidpoint.printedError (4*m) (-(1/2))) Filter.atTop (nhds (-2))" with
    | .ok stx => pure stx
    | .error err => throwError "Invalid expected_type: {err}"
  let expected : TSyntax `term := ⟨parsed⟩
  let target := mkIdent `OrderedPartitions.GeometricMidpoint.ClaimChecks.midpointLimit
  let spec := mkIdent `AuditGate.spec_2
  elabCommand (← `(command| theorem $spec:ident : $expected:term := @$target:ident))
  let actualInfo ← getConstInfo `OrderedPartitions.GeometricMidpoint.ClaimChecks.midpointLimit
  let specInfo ← getConstInfo `AuditGate.spec_2
  unless actualInfo.levelParams.length == specInfo.levelParams.length do
    throwError "Universe-parameter count mismatch for OrderedPartitions.GeometricMidpoint.ClaimChecks.midpointLimit"
  let specType := specInfo.type.instantiateLevelParams specInfo.levelParams
    (actualInfo.levelParams.map Level.param)
  liftTermElabM do
    unless ← isDefEq actualInfo.type specType do
      throwError "Full declaration type mismatch for OrderedPartitions.GeometricMidpoint.ClaimChecks.midpointLimit"
  logInfo "GATE_TYPE_MATCH:OrderedPartitions.GeometricMidpoint.ClaimChecks.midpointLimit:AuditGate.spec_2"

#check @OrderedPartitions.GeometricMidpoint.ClaimChecks.midpointLimit
set_option pp.universes false in
#print axioms OrderedPartitions.GeometricMidpoint.ClaimChecks.midpointLimit
set_option pp.universes false in
#print axioms AuditGate.spec_2
