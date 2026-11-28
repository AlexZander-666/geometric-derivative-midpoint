import Mathlib.Combinatorics.Enumerative.Stirling
import OrderedPartitions.GeometricEulerBernoulliSeries
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! The geometric polynomials and their Bernoulli midpoint values. -/

noncomputable section

namespace OrderedPartitions.GeometricMidpoint

open Finset Polynomial

/-- The geometric polynomial from the Stirling numbers of the second kind. -/
def geometricPolynomial (n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n + 1), C ((k.factorial : ℚ) * Nat.stirlingSecond n k) * X ^ k

theorem coeff_geometricPolynomial (n k : ℕ) :
    (geometricPolynomial n).coeff k = (k.factorial : ℚ) * Nat.stirlingSecond n k := by
  simp only [geometricPolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_range]
  by_cases hk : k ≤ n
  · simp [Nat.lt_succ_of_le hk]
  · simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge hk), hk]

@[simp] theorem geometricPolynomial_zero : geometricPolynomial 0 = 1 := by
  simp [geometricPolynomial]

private theorem coeff_X_derivative (p : ℚ[X]) (k : ℕ) :
    (X * p.derivative).coeff k = (k : ℚ) * p.coeff k := by
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- The geometric-polynomial recurrence in terms of the marker derivative. -/
theorem geometricPolynomial_succ (n : ℕ) :
    geometricPolynomial (n + 1) =
      X * (1 + X) * (geometricPolynomial n).derivative + X * geometricPolynomial n := by
  let p := geometricPolynomial n
  change geometricPolynomial (n + 1) = X * (1 + X) * p.derivative + X * p
  rw [show X * (1 + X) * p.derivative + X * p =
    X * p.derivative + X * (X * p.derivative + p) by ring]
  ext k
  rw [coeff_add, coeff_X_derivative]
  cases k with
  | zero => simp [p, coeff_geometricPolynomial]
  | succ k =>
    rw [coeff_X_mul, coeff_add, coeff_X_derivative]
    simp only [p, coeff_geometricPolynomial, Nat.stirlingSecond_succ_succ, Nat.factorial_succ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_succ]
    ring

/-- The derivative at the midpoint is a linear combination of two consecutive values. -/
theorem derivative_eval_midpoint (n : ℕ) :
    (geometricPolynomial n).derivative.eval (-1 / 2) =
      -4 * (geometricPolynomial (n + 1)).eval (-1 / 2) -
        2 * (geometricPolynomial n).eval (-1 / 2) := by
  have recurrence := congrArg (Polynomial.eval (-1 / 2 : ℚ)) (geometricPolynomial_succ n)
  simp only [eval_add, eval_mul, eval_X, eval_one] at recurrence
  linarith

private def expSubOne : PowerSeries ℚ := PowerSeries.exp ℚ - 1

private theorem derivative_expSubOne_pow (k : ℕ) :
    PowerSeries.derivative ℚ (expSubOne ^ (k + 1)) =
      PowerSeries.C ((k : ℚ) + 1) * (expSubOne ^ (k + 1) + expSubOne ^ k) := by
  have derivative : PowerSeries.derivative ℚ expSubOne = PowerSeries.exp ℚ := by
    rw [expSubOne, map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]
  have exp_eq : PowerSeries.exp ℚ = expSubOne + 1 := by simp [expSubOne]
  have cast_eq : ((k + 1 : ℕ) : PowerSeries ℚ) = PowerSeries.C ((k : ℚ) + 1) := by simp
  rw [PowerSeries.derivative_pow, derivative, Nat.add_sub_cancel, cast_eq, exp_eq, pow_succ]
  ring

/-- The powers of the exponential series minus one encode the weighted Stirling numbers. -/
theorem coeff_exp_sub_one_pow (n k : ℕ) :
    PowerSeries.coeff n ((PowerSeries.exp ℚ - 1) ^ k) * (n.factorial : ℚ) =
      (k.factorial : ℚ) * Nat.stirlingSecond n k := by
  change PowerSeries.coeff n (expSubOne ^ k) * (n.factorial : ℚ) = _
  induction n generalizing k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    cases k <;> simp [expSubOne]
  | succ n ih =>
    cases k with
    | zero => simp [PowerSeries.coeff_one]
    | succ k =>
      have step := congrArg (PowerSeries.coeff (R := ℚ) n) (derivative_expSubOne_pow k)
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, map_add] at step
      calc
        _ = (PowerSeries.coeff (n + 1) (expSubOne ^ (k + 1)) * ((n : ℚ) + 1)) *
            (n.factorial : ℚ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          ring
        _ = ((k : ℚ) + 1) * (PowerSeries.coeff n (expSubOne ^ (k + 1)) * (n.factorial : ℚ) +
            PowerSeries.coeff n (expSubOne ^ k) * (n.factorial : ℚ)) := by
          rw [step]
          ring
        _ = _ := by
          rw [ih (k + 1), ih k]
          simp only [Nat.stirlingSecond_succ_succ, Nat.factorial_succ, Nat.cast_succ, Nat.cast_add,
            Nat.cast_mul]
          ring

/-- The exponential generating series of the original midpoint values. -/
def midpointSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun n ↦ (geometricPolynomial n).eval (-1 / 2) / (n.factorial : ℚ))

private def midpointRatio : PowerSeries ℚ := PowerSeries.C (-1 / 2 : ℚ) * expSubOne

private theorem coeff_midpointRatio_pow (n k : ℕ) :
    PowerSeries.coeff n (midpointRatio ^ k) * (n.factorial : ℚ) =
      (-1 / 2 : ℚ) ^ k * ((k.factorial : ℚ) * Nat.stirlingSecond n k) := by
  rw [midpointRatio, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, mul_assoc]
  exact congrArg ((-1 / 2 : ℚ) ^ k * ·) (coeff_exp_sub_one_pow n k)

private def midpointTruncation (N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ range (N + 1), midpointRatio ^ k

private theorem midpointTruncation_coeff {n N : ℕ} (h : n ≤ N) :
    PowerSeries.coeff n midpointSeries = PowerSeries.coeff n (midpointTruncation N) := by
  have fact_ne : (n.factorial : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ fact_ne
  simp only [midpointSeries, PowerSeries.coeff_mk, div_mul_cancel₀ _ fact_ne, midpointTruncation,
    map_sum, sum_mul, coeff_midpointRatio_pow]
  calc
    _ = ∑ k ∈ range (n + 1), (-1 / 2 : ℚ) ^ k * ((k.factorial : ℚ) * Nat.stirlingSecond n k) := by
      rw [geometricPolynomial, eval_finsetSum]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      exact sum_congr rfl (fun k _ ↦ mul_comm _ _)
    _ = _ := by
      apply sum_subset (range_mono (Nat.succ_le_succ h))
      intro k _ not_mem
      have nk : n < k := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using not_mem
      simp [Nat.stirlingSecond_eq_zero_of_lt nk]

/-- Multiplying the midpoint EGF by the exponential series plus one gives two. -/
theorem midpointSeries_mul_exp_add_one :
    midpointSeries * (PowerSeries.exp ℚ + 1) = (2 : PowerSeries ℚ) := by
  have Ctwo : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) :=
    map_ofNat (PowerSeries.C (R := ℚ)) 2
  have constant : PowerSeries.C (-1 / 2 : ℚ) * (2 : PowerSeries ℚ) = -1 := by
    rw [← Ctwo, ← map_mul]
    norm_num
  have denominator : PowerSeries.exp ℚ + 1 = (1 - midpointRatio) * 2 := by
    rw [midpointRatio, sub_mul, one_mul, mul_right_comm _ expSubOne, constant, neg_one_mul,
      sub_neg_eq_add, expSubOne]
    ring
  ext n : 1
  have product : PowerSeries.coeff n (midpointSeries * (PowerSeries.exp ℚ + 1)) =
      PowerSeries.coeff n (midpointTruncation n * (PowerSeries.exp ℚ + 1)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro ij hij
    have hi : ij.1 ≤ n := (Nat.le_add_right _ _).trans_eq (mem_antidiagonal.mp hij)
    rw [midpointTruncation_coeff hi]
  rw [product, denominator, ← mul_assoc, midpointTruncation, geom_sum_mul_neg]
  have zero : PowerSeries.coeff n (midpointRatio ^ (n + 1)) = 0 := by
    have fact_ne : (n.factorial : ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ fact_ne
    rw [zero_mul, coeff_midpointRatio_pow, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _)]
    simp
  rw [sub_mul, one_mul, map_sub, ← Ctwo, PowerSeries.coeff_mul_C, zero, zero_mul, sub_zero]

/-- Exact midpoint value using the Bernoulli convention with first number minus one half. -/
theorem eval_geometricPolynomial_midpoint (n : ℕ) :
    (geometricPolynomial n).eval (-1 / 2) =
      2 * (1 - (2 : ℚ) ^ (n + 1)) * bernoulli (n + 1) / ((n : ℚ) + 1) := by
  have fact_ne : (n.factorial : ℚ) ≠ 0 := by positivity
  simpa only [midpointSeries, PowerSeries.coeff_mk, div_mul_cancel₀ _ fact_ne] using
    coeff_mul_factorial_of_mul_exp_add_one midpointSeries midpointSeries_mul_exp_add_one n

#print axioms coeff_geometricPolynomial
#print axioms geometricPolynomial_succ
#print axioms derivative_eval_midpoint
#print axioms coeff_exp_sub_one_pow
#print axioms midpointSeries_mul_exp_add_one
#print axioms eval_geometricPolynomial_midpoint

end OrderedPartitions.GeometricMidpoint
