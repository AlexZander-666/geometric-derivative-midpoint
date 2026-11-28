import OrderedPartitions.GeometricUniformMidpointObstruction
import OrderedPartitions.GeometricMidpointOddSum
import OrderedPartitions.GeometricMidpointBernoulli

/-! The geometric-polynomial derivative residual from arXiv:2602.15718v2,
Theorem 5. This module reads the derivative of the genuine Stirling polynomial. -/
noncomputable section
namespace OrderedPartitions.GeometricMidpoint
open Polynomial Real Filter Set
open scoped Topology

def logRatio (t : ℝ) := log |(1+t)/t|
def poleRadius (t : ℝ) := Real.sqrt ((logRatio t)^2 + π^2)
def realMode (n : ℕ) (t : ℝ) : ℝ :=
  2*(((((logRatio t:ℝ):ℂ)+(π:ℂ)*Complex.I)/(poleRadius t:ℂ))^(n+1)).re
def realPolynomial (n : ℕ) : ℝ[X] := (geometricPolynomial n).map (algebraMap ℚ ℝ)

def derivativeResidual (n : ℕ) (t : ℝ) : ℝ :=
  (n:ℝ)*(t*(1+t)^2*(realPolynomial n).derivative.eval t*(poleRadius t)^(n+2)/
    ((n.factorial:ℝ)*(n:ℝ))-realMode (n+1) t)

@[simp] theorem logRatio_midpoint : logRatio (-(1/2)) = 0 := by
  norm_num [logRatio]

@[simp] theorem poleRadius_midpoint : poleRadius (-(1/2)) = π := by
  rw [poleRadius,logRatio_midpoint]; norm_num [Real.sqrt_sq Real.pi_nonneg]

theorem realMode_midpoint (k : ℕ) : realMode (4*k+1) (-(1/2)) = -2 := by
  simp only [realMode, logRatio_midpoint, Complex.ofReal_zero, zero_add, poleRadius_midpoint]
  rw [mul_div_cancel_left₀ Complex.I (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [show 4*k+1+1=4*k+2 by omega,pow_add,pow_mul,Complex.I_pow_four,one_pow,one_mul,
      Complex.I_sq]
  norm_num

theorem realPolynomial_succ (n : ℕ) :
    realPolynomial (n+1) = X*(1+X)*(realPolynomial n).derivative + X*realPolynomial n := by
  simp [realPolynomial,geometricPolynomial_succ,Polynomial.derivative_map]

theorem midpoint_residual_of_coefficients (k : ℕ) (hk : 0 < k)
    (evenVal : (realPolynomial (4*k)).eval (-(1/2)) = 0)
    (oddVal : (1/2:ℝ)*(realPolynomial (4*k+1)).eval (-(1/2))*π^(4*k+2)/
      ((4*k+1).factorial:ℝ)=midpointValue k) :
    derivativeResidual (4*k) (-(1/2)) ≤ -2 := by
  have recurrence := congrArg (fun p : ℝ[X] => p.eval (-(1/2))) (realPolynomial_succ (4*k))
  simp only [eval_add, eval_mul, eval_one, eval_X, evenVal, mul_zero, add_zero] at recurrence
  have slope : (realPolynomial (4*k)).derivative.eval (-(1/2)) =
      -4*(realPolynomial (4*k+1)).eval (-(1/2)) := by linarith
  have fac : ((4*k+1).factorial:ℝ)=(4*(k:ℝ)+1)*((4*k).factorial:ℝ) := by
    rw [Nat.factorial_succ];push_cast;rfl
  have positive : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold derivativeResidual
  rw [poleRadius_midpoint,realMode_midpoint,slope]
  apply le_trans _ (scaled_error_le_neg_two k hk)
  rw [←oddVal,fac]
  push_cast
  apply le_of_eq
  field_simp
  ring

/-- The value normalization used in Theorem 4 of the paper. -/
def normalizedValue (n : ℕ) (t : ℝ) : ℝ :=
  (1+t)*(realPolynomial n).eval t*(poleRadius t)^(n+1)/(n.factorial:ℝ)

/-- Exact conversion of the scaled derivative to two successive values.
It exhibits the two first-order terms before approximation. -/
theorem residual_from_values (n : ℕ) (hn : 0 < n) (t : ℝ) :
    derivativeResidual n t = ((n:ℝ)+1)*normalizedValue (n+1) t
      - t*poleRadius t*normalizedValue n t - (n:ℝ)*realMode (n+1) t := by
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold derivativeResidual normalizedValue
  rw [realPolynomial_succ, Nat.factorial_succ]
  simp only [eval_add,eval_mul,eval_one,eval_X,Nat.cast_mul,Nat.cast_succ]
  rw [show (poleRadius t) ^ (n+2) = (poleRadius t)^(n+1)*poleRadius t by
    exact pow_succ _ _]
  field_simp
  ring

theorem realPolynomial_midpoint (n : ℕ) :
    (realPolynomial n).eval (-(1/2)) =
       2*(1-(2:ℝ)^(n+1))*(bernoulli (n+1):ℝ)/((n:ℝ)+1) := by
  have atPoint : (-(1/2):ℝ) = (algebraMap ℚ ℝ) (-1/2) := by norm_num
  rw [atPoint,realPolynomial,Polynomial.eval_map_apply,eval_geometricPolynomial_midpoint]
  simp only [map_div₀, map_mul, map_sub, map_pow, map_ofNat, map_one, map_add, map_natCast]
  rfl

/-- Counterexample on every positive multiple of four at the original midpoint. -/
theorem midpoint_residual_le_neg_two (k : ℕ) (hk : 0 < k) :
    derivativeResidual (4*k) (-(1/2)) ≤ -2 := by
  apply midpoint_residual_of_coefficients k hk
  · rw [realPolynomial_midpoint,bernoulli_eq_zero_of_odd
      (show Odd (4*k+1) from ⟨2*k,by omega⟩) (by omega)]
    simp
  · rw [realPolynomial_midpoint]
    convert normalized_bernoulli_eq k using 1
    push_cast
    ring

/-- No symmetric moving bulk interval allowed in v2 Theorem 5 attains its
stated uniform little-o derivative precision. -/
theorem theorem_five_printed_rate_fails (w : ℕ → ℝ) (limit : Tendsto w atTop (𝓝 (-1))) :
    ¬ OrderedPartitions.GeometricUniform.movingUniformZero derivativeResidual w :=
  OrderedPartitions.GeometricUniform.no_moving_uniform_of_midpoint_subsequence _ w limit
    midpoint_residual_le_neg_two

#print axioms midpoint_residual_le_neg_two
#print axioms theorem_five_printed_rate_fails
#print axioms residual_from_values
#print axioms realMode_midpoint
#print axioms midpoint_residual_of_coefficients
end OrderedPartitions.GeometricMidpoint
