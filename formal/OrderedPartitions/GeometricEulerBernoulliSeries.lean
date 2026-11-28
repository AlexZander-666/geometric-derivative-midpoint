import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! # The Bernoulli expansion of the formal midpoint series -/

namespace OrderedPartitions.GeometricMidpoint
open PowerSeries

/-- The relation `M (exp X + 1) = 2` determines `X M` by Bernoulli rescaling. -/
theorem X_mul_eq_bernoulli_sub_rescale (M : ℚ⟦X⟧) (h : M * (exp ℚ + 1) = 2) :
    X * M = 2 * (bernoulliPowerSeries ℚ - rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) := by
  let E := exp ℚ
  let B := bernoulliPowerSeries ℚ
  let B₂ := rescale (2 : ℚ) B
  have main : B * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have Ctwo : C (2 : ℚ) = (2 : ℚ⟦X⟧) := map_ofNat (C (R := ℚ)) 2
  have exp₂ : rescale (2 : ℚ) E = E ^ 2 := by
    simpa using (exp_pow_eq_rescale_exp (A := ℚ) 2).symm
  have scaled : B₂ * (E ^ 2 - 1) = 2 * X := by
    have eq := congrArg (rescale (2 : ℚ)) main
    rwa [map_mul, map_sub, map_one, exp₂, rescale_X, Ctwo] at eq
  have nonzero : E ^ 2 - 1 ≠ 0 := by
    intro zero
    have eq := congrArg (coeff 1) zero
    rw [← exp₂] at eq
    norm_num [E, coeff_exp, coeff_rescale, coeff_one] at eq
  have difference : (B - B₂) * (E ^ 2 - 1) = X * (E - 1) := by
    calc
      _ = (B * (E - 1)) * (E + 1) - B₂ * (E ^ 2 - 1) := by ring
      _ = _ := by rw [main, scaled]; ring
  change X * M = 2 * (B - B₂)
  apply mul_right_cancel₀ nonzero
  calc
    _ = X * (M * (E + 1)) * (E - 1) := by ring
    _ = 2 * (X * (E - 1)) := by rw [show M * (E + 1) = 2 from h]; ring
    _ = _ := by rw [mul_assoc, difference]

/-- Restoring the exponential factorial gives the exact Bernoulli value at each index. -/
theorem coeff_mul_factorial_of_mul_exp_add_one (M : ℚ⟦X⟧) (h : M * (exp ℚ + 1) = 2)
    (n : ℕ) :
    coeff n M * (n.factorial : ℚ) = 2 * (1 - (2 : ℚ) ^ (n + 1)) * bernoulli (n + 1) /
      ((n : ℚ) + 1) := by
  have Ctwo : C (2 : ℚ) = (2 : ℚ⟦X⟧) := map_ofNat (C (R := ℚ)) 2
  have eq := congrArg (coeff (n + 1)) (X_mul_eq_bernoulli_sub_rescale M h)
  rw [coeff_succ_X_mul, ← Ctwo, coeff_C_mul, map_sub, coeff_rescale] at eq
  simp only [bernoulliPowerSeries, coeff_mk, Algebra.algebraMap_self, RingHom.id_apply] at eq
  rw [eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfact : (n.factorial : ℚ) ≠ 0 := by positivity
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hfact, hn]

#print axioms X_mul_eq_bernoulli_sub_rescale
#print axioms coeff_mul_factorial_of_mul_exp_add_one

end OrderedPartitions.GeometricMidpoint
