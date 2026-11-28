import OrderedPartitions.GeometricPrintedStatement
import Mathlib.Analysis.SpecificLimits.Normed

/-! Strict midpoint obstruction and its limit for the printed geometric-polynomial error. -/

noncomputable section

namespace OrderedPartitions.GeometricMidpoint

open Filter Real
open scoped Topology

/-- Tail after the unit term of the odd Dirichlet series. -/
def midpointTail (m : ℕ) : ℝ := ∑' i : ℕ, oddTerm (4*m+2) (i+1)

private theorem tail_summable (m : ℕ) : Summable (fun i : ℕ ↦ oddTerm (4*m+2) (i+1)) :=
  (summable_nat_add_iff 1).2 (midpoint_hasSum m).summable

theorem midpointTail_pos (m : ℕ) : 0 < midpointTail m := by
  apply lt_of_lt_of_le _ ((tail_summable m).le_tsum 0 (fun i _ ↦ by unfold oddTerm; positivity))
  norm_num [oddTerm]

private theorem tail_term_bound (m i : ℕ) :
    oddTerm (4*m+2) (i+1) ≤ (1/81:ℝ)^m * oddTerm 2 (i+1) := by
  let b : ℝ := ((2*(i+1)+1 : ℕ) : ℝ)
  have hb : 3 ≤ b := by dsimp [b]; push_cast; linarith
  have bp : 0 < b := by linarith
  have p : (1/b)^4 ≤ (1/3:ℝ)^4 :=
    pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hb) 4
  change 1/b^(4*m+2) ≤ (1/81:ℝ)^m * (1/b^2)
  rw [← one_div_pow, pow_add, pow_mul, one_div_pow _ 2]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  norm_num at p ⊢
  exact p

/-- The tail is bounded by the inverse fourth power of three at every step. -/
theorem midpointTail_le (m : ℕ) : midpointTail m ≤ (1/81:ℝ)^m * midpointTail 0 := by
  unfold midpointTail
  rw [← tsum_mul_left]
  exact (tail_summable m).tsum_le_tsum (tail_term_bound m)
    ((tail_summable 0).mul_left _)

/-- Exact signed defect of the derivative of the original Stirling polynomial. -/
theorem scaled_printed_error_tail (m : ℕ) (hm : 0 < m) :
    (4*(m:ℝ))*printedError (4*m) (-(1/2)) = -2-2*(4*(m:ℝ)+1)*midpointTail m := by
  have v0 : normalizedValue (4*m) (-(1/2)) = 0 := by
    rw [normalizedValue, realPolynomial_midpoint, bernoulli_eq_zero_of_odd
      (show Odd (4*m+1) from ⟨2*m, by omega⟩) (by omega)]
    simp
  have v1 : normalizedValue (4*m+1) (-(1/2)) = midpointValue m := by
    rw [normalizedValue, poleRadius_midpoint, realPolynomial_midpoint]
    convert normalized_bernoulli_eq m using 1
    push_cast
    ring
  have split := (midpoint_hasSum m).summable.sum_add_tsum_nat_add 1
  change _ + midpointTail m = _ at split
  have total : (∑' l : ℕ, oddTerm (4*m+2) l) = 1+midpointTail m := by
    rw [← split]
    simp [oddTerm]
  have pos : 0 < 4*m := by omega
  have exactValue := (scaled_printedError (4*m) (-(1/2))).trans
    (residual_from_values (4*m) pos (-(1/2)))
  rw [v0, v1, realMode_midpoint, midpoint_eq_odd_sum, total] at exactValue
  push_cast at exactValue
  rw [exactValue]
  ring

/-- The scaled printed error is strictly below its limiting value at every positive index 4m. -/
theorem scaled_printed_error_lt_neg_two (m : ℕ) (hm : 0 < m) :
    (4*(m:ℝ))*printedError (4*m) (-(1/2)) < -2 := by
  rw [scaled_printed_error_tail m hm]
  linarith only [mul_pos (show 0 < 2*(4*(m:ℝ)+1) by positivity) (midpointTail_pos m)]

/-- Limit along the positive multiples of four in Theorem 5's original normalization. -/
theorem tendsto_scaled_printed_error :
    Tendsto (fun m : ℕ ↦ (4*(m:ℝ))*printedError (4*m) (-(1/2))) atTop (𝓝 (-2)) := by
  have hlin := tendsto_self_mul_const_pow_of_lt_one (r := (1/81:ℝ)) (by norm_num) (by norm_num)
  have hgeo := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/81:ℝ)) (by norm_num) (by norm_num)
  have major : Tendsto (fun m : ℕ ↦ 2*(4*(m:ℝ)+1)*((1/81:ℝ)^m*midpointTail 0))
      atTop (𝓝 0) := by
    convert ((hlin.const_mul 8).add (hgeo.const_mul 2)).mul_const (midpointTail 0) using 1
    · funext m
      ring
    · simp
  have tail : Tendsto (fun m : ℕ ↦ 2*(4*(m:ℝ)+1)*midpointTail m) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds major
    · intro m
      exact mul_nonneg (by positivity) (midpointTail_pos m).le
    · intro m
      exact mul_le_mul_of_nonneg_left (midpointTail_le m) (by positivity)
  have shifted := (tendsto_const_nhds (x := (-2:ℝ)) (f := atTop)).sub tail
  simpa only [sub_zero] using shifted.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    exact (scaled_printed_error_tail m hm).symm)

#print axioms scaled_printed_error_tail
#print axioms scaled_printed_error_lt_neg_two
#print axioms tendsto_scaled_printed_error

end OrderedPartitions.GeometricMidpoint
