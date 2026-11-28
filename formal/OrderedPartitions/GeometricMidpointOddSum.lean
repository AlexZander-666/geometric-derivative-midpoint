import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-! The signed odd-zeta contribution to the geometric-polynomial midpoint at index 4m+1. -/

noncomputable section

namespace OrderedPartitions.GeometricMidpoint

/-- Odd terms of the positive-integer Dirichlet sum, as a zero-based series. -/
def oddTerm (s l : ℕ) : ℝ := 1 / ((2*l+1 : ℕ) : ℝ)^s

private theorem odd_split {s : ℕ} {Z : ℝ}
    (hZ : HasSum (fun l : ℕ ↦ 1/(l:ℝ)^s) Z) :
    HasSum (oddTerm s) ((1 - 1/(2:ℝ)^s) * Z) := by
  let f := fun l : ℕ ↦ 1/(l:ℝ)^s
  have ho : Summable (oddTerm s) :=
    hZ.summable.comp_injective (i := fun l : ℕ ↦ 2*l+1) (by intro a b h; change 2*a+1=2*b+1 at h; omega)
  have he : HasSum (fun l : ℕ ↦ f (2*l)) ((1/(2:ℝ)^s)*Z) := by
    simpa [f, Nat.cast_mul, mul_pow, one_div, mul_comm] using hZ.mul_left (1/(2:ℝ)^s)
  have eq := hZ.unique (he.even_add_odd (f := f) ho.hasSum)
  convert ho.hasSum using 1
  linarith

/-- The normalized Bernoulli expression dictated by the power-series coefficient at the midpoint. -/
def midpointValue (m : ℕ) : ℝ :=
  (1-(2:ℝ)^(4*m+2)) * (bernoulli (4*m+2) : ℝ) * Real.pi^(4*m+2) /
    ((4*m+2).factorial : ℝ)

/-- Convert the normalized (4m+1)-st coefficient from the midpoint Bernoulli formula. -/
theorem normalized_bernoulli_eq (m : ℕ) :
    (1/2:ℝ) * (2*(1-2^(4*m+2))*(bernoulli (4*m+2):ℝ)/(4*(m:ℝ)+2)) *
      Real.pi^(4*m+2) / ((4*m+1).factorial : ℝ) = midpointValue m := by
  unfold midpointValue
  rw [show (4*m+2).factorial = (4*m+2) * (4*m+1).factorial from Nat.factorial_succ _]
  push_cast
  field_simp

/-- The exact signed series for every m, including m=0. -/
theorem midpoint_hasSum (m : ℕ) :
    HasSum (oddTerm (4*m+2)) (-(midpointValue m)/2) := by
  have hZ := hasSum_zeta_nat (k := 2*m+1) (by omega)
  rw [show 2*(2*m+1)=4*m+2 by omega,
      show (-1:ℝ)^((2*m+1)+1)=1 from (show Even ((2*m+1)+1) from ⟨m+1, by omega⟩).neg_one_pow,
      one_mul, show 4*m+2-1=4*m+1 by omega] at hZ
  convert odd_split hZ using 1
  simp only [midpointValue, pow_succ]
  field_simp
  ring

/-- Exact value as minus twice the sum over positive odd integers. -/
theorem midpoint_eq_odd_sum (m : ℕ) :
    midpointValue m = -2 * ∑' l : ℕ, oddTerm (4*m+2) l := by
  rw [(midpoint_hasSum m).tsum_eq]
  ring

/-- Keeping the term at odd integer one already gives the required upper bound. -/
theorem midpoint_le_neg_two (m : ℕ) : midpointValue m ≤ -2 := by
  have h := (midpoint_hasSum m).summable.le_tsum 0 (fun j _ ↦ by unfold oddTerm; positivity)
  simp only [oddTerm, mul_zero, zero_add, Nat.cast_one, one_pow, div_one] at h
  rw [midpoint_eq_odd_sum]
  exact mul_le_mul_of_nonpos_left h (by norm_num) |>.trans_eq (by ring)

/-- The subsequence of the claimed little-o error multiplied by its index is at most -2. -/
theorem scaled_error_le_neg_two (m : ℕ) (hm : 0 < m) :
    (4*(m:ℝ)) * (((4*(m:ℝ)+1)/(4*(m:ℝ)))*midpointValue m + 2) ≤ -2 := by
  have pos : 0 < 4*(m:ℝ) := by positivity
  have e : (4*(m:ℝ)) * (((4*(m:ℝ)+1)/(4*(m:ℝ)))*midpointValue m + 2) =
      (4*(m:ℝ)+1)*midpointValue m + 2*(4*(m:ℝ)) := by field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (midpoint_le_neg_two m) (show 0 ≤ 4*(m:ℝ)+1 by positivity)]

#print axioms normalized_bernoulli_eq
#print axioms midpoint_hasSum
#print axioms midpoint_eq_odd_sum
#print axioms midpoint_le_neg_two
#print axioms scaled_error_le_neg_two

end OrderedPartitions.GeometricMidpoint
