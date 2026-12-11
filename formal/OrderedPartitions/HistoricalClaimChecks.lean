import OrderedPartitions.GeometricMidpointStrictLimit

/-! Exact claim types for the historical midpoint and moving-window statements. -/

namespace OrderedPartitions.GeometricMidpoint.ClaimChecks

open Filter Set
open scoped Topology

/-- Every positive multiple of four at the midpoint, in the normalization of Theorem 5. -/
def StrictMidpoint : Prop :=
  ∀ m : ℕ, 0 < m → 4 * (m : ℝ) * printedError (4 * m) (-(1 / 2)) < -2

/-- The subsequence has limit minus two in the same normalization. -/
def MidpointLimit : Prop :=
  Tendsto (fun m : ℕ ↦ 4 * (m : ℝ) * printedError (4 * m) (-(1 / 2))) atTop (𝓝 (-2))

/-- Negation of uniform little-o over the printed moving intervals for an admissible window. -/
def NoUniformWindow : Prop :=
  ¬ ∃ w : ℕ → ℝ, (∀ n, w n ∈ Ioo (-1) 0) ∧ Tendsto w atTop (𝓝 (-1)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (w n) (-1 - w n),
        |(n : ℝ) * printedError n t| < ε

theorem strictMidpoint : StrictMidpoint := scaled_printed_error_lt_neg_two
theorem midpointLimit : MidpointLimit := tendsto_scaled_printed_error
theorem noUniformWindow : NoUniformWindow := geometric_derivative_theorem_five_counterexample

#print StrictMidpoint
#print MidpointLimit
#print NoUniformWindow
#print axioms strictMidpoint
#print axioms midpointLimit
#print axioms noUniformWindow

end OrderedPartitions.GeometricMidpoint.ClaimChecks
