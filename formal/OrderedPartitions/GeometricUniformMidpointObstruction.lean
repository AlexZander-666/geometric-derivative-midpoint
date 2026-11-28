import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! A midpoint subsequence test for the moving-interval little-o estimate
in Theorem 5 of arXiv:2602.15718v2. The residual here includes its factor n. -/
noncomputable section
namespace OrderedPartitions.GeometricUniform
open Set Filter Real
open scoped Topology

def movingUniformZero (R : ℕ → ℝ → ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x ∈ Icc (w n) (-1-w n), |R n x| < e

theorem phase_midpoint_four_mul (k : ℕ) :
    2 * cos ((((4*k+2:ℕ):ℝ) * π) / 2) = -2 := by
  have arg : ((((4*k+2:ℕ):ℝ) * π) / 2) = (((2*k+1:ℕ):ℝ) * π) := by push_cast;ring
  rw [arg,cos_nat_mul_pi,pow_succ,pow_mul]
  norm_num

theorem no_moving_uniform_of_midpoint_subsequence (R : ℕ → ℝ → ℝ)
    (w : ℕ → ℝ) (limit : Tendsto w atTop (𝓝 (-1)))
    (bad : ∀ k : ℕ, 0 < k → R (4*k) (-(1/2)) ≤ -2) :
    ¬ movingUniformZero R w := by
  intro h
  have included : ∀ᶠ n in atTop, w n < -(1/2:ℝ) :=
    limit.eventually_lt_const (by norm_num)
  obtain ⟨N,after⟩ := eventually_atTop.mp (included.and (h 1 zero_lt_one))
  let k := N+1
  have big : N ≤ 4*k := by dsimp [k];omega
  obtain ⟨left,bound⟩ := after _ big
  have err := bound (-(1/2)) ⟨left.le,by linarith⟩
  have neg := bad k (by dsimp [k];omega)
  linarith [(abs_lt.mp err).1]

#print axioms phase_midpoint_four_mul
#print axioms no_moving_uniform_of_midpoint_subsequence
end OrderedPartitions.GeometricUniform
