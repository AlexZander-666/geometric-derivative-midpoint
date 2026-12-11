import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OrderedPartitions.GeometricDerivativePrecision

/-! Exact formal exponential generating series attached to the original Stirling row. -/

noncomputable section
open Filter
open scoped Topology
namespace OrderedPartitions.GeometricMidpoint
open Finset Polynomial

def stirlingEGF (t : ℝ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n ↦ Complex.ofReal ((realPolynomial n).eval t) / (n.factorial : ℂ))

private def ratioSeries (t : ℝ) : PowerSeries ℂ :=
  PowerSeries.C (t : ℂ) * (PowerSeries.exp ℂ - 1)

private theorem coeff_ratioSeries_pow (t : ℝ) (n k : ℕ) :
    PowerSeries.coeff n (ratioSeries t ^ k) * (n.factorial : ℂ) =
      (t : ℂ) ^ k * ((k.factorial : ℂ) * Nat.stirlingSecond n k) := by
  have h := congrArg (algebraMap ℚ ℂ) (coeff_exp_sub_one_pow n k)
  have hmap := PowerSeries.coeff_map (algebraMap ℚ ℂ) n ((PowerSeries.exp ℚ - 1) ^ k)
  simp only [map_pow, map_sub, PowerSeries.map_exp, map_one] at hmap
  simp only [map_mul, map_natCast, ← hmap] at h
  rw [ratioSeries, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, mul_assoc, h]

private theorem eval_realPolynomial_cast (t : ℝ) (n : ℕ) :
    Complex.ofReal ((realPolynomial n).eval t) =
      ∑ k ∈ range (n + 1), (t : ℂ) ^ k * ((k.factorial : ℂ) * Nat.stirlingSecond n k) := by
  rw [realPolynomial, geometricPolynomial, Polynomial.map_sum, eval_finsetSum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  simp [mul_comm]

private def truncation (t : ℝ) (N : ℕ) : PowerSeries ℂ :=
  ∑ k ∈ range (N + 1), ratioSeries t ^ k

private theorem coeff_truncation (t : ℝ) {n N : ℕ} (h : n ≤ N) :
    PowerSeries.coeff n (stirlingEGF t) = PowerSeries.coeff n (truncation t N) := by
  have hfact : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_right_cancel₀ hfact
  simp only [stirlingEGF, PowerSeries.coeff_mk, div_mul_cancel₀ _ hfact,
    truncation, map_sum, sum_mul, coeff_ratioSeries_pow, eval_realPolynomial_cast]
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro k _ hk
  have hkn : n < k := by simpa only [mem_range, not_lt, Nat.succ_le_iff] using hk
  simp [Nat.stirlingSecond_eq_zero_of_lt hkn]

/-- The frozen Stirling coefficients are the formal inverse of the original denominator. -/
theorem stirlingEGF_mul_denominator (t : ℝ) :
    stirlingEGF t * (1 + PowerSeries.C (t : ℂ) -
      PowerSeries.C (t : ℂ) * PowerSeries.exp ℂ) = 1 := by
  rw [show 1 + PowerSeries.C (t : ℂ) - PowerSeries.C (t : ℂ) * PowerSeries.exp ℂ =
      1 - ratioSeries t by unfold ratioSeries; ring]
  ext n : 1
  have hprod : PowerSeries.coeff n (stirlingEGF t * (1 - ratioSeries t)) =
      PowerSeries.coeff n (truncation t n * (1 - ratioSeries t)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro ij hij
    have hi : ij.1 ≤ n := (Nat.le_add_right _ _).trans_eq (mem_antidiagonal.mp hij)
    rw [coeff_truncation t hi]
  rw [hprod, truncation, geom_sum_mul_neg, map_sub]
  have hzero : PowerSeries.coeff n (ratioSeries t ^ (n + 1)) = 0 := by
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : ℂ) ≠ 0)
    rw [zero_mul, coeff_ratioSeries_pow, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self _)]
    simp
  rw [hzero, sub_zero]

#print axioms stirlingEGF_mul_denominator

/-- The original denominator, with value one at the origin. -/
def geometricDenominator (t : ℝ) (z : ℂ) : ℂ :=
  1 + (t : ℂ) - (t : ℂ) * Complex.exp z

def geometricGF (t : ℝ) (z : ℂ) : ℂ :=
  (geometricDenominator t z)⁻¹

private theorem analyticAt_geometricDenominator (t : ℝ) (z : ℂ) :
    AnalyticAt ℂ (geometricDenominator t) z :=
  analyticAt_const.sub (analyticAt_const.mul analyticAt_cexp)

@[simp] private theorem geometricDenominator_zero (t : ℝ) : geometricDenominator t 0 = 1 := by
  simp [geometricDenominator]

private def taylorAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0)

private theorem coeff_taylorAtZero (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorAtZero f) = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  PowerSeries.coeff_mk _ _

private theorem taylorAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) : taylorAtZero (f * g) = taylorAtZero f * taylorAtZero g := by
  ext n : 1
  simp only [coeff_taylorAtZero, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, mul_sum,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  apply sum_congr rfl
  intro k hk
  rw [Nat.cast_choose _ (Nat.le_of_lt_succ (mem_range.mp hk))]
  field_simp [Nat.factorial_ne_zero]

private theorem taylorAtZero_const (c : ℂ) :
    taylorAtZero (fun _ ↦ c) = PowerSeries.C c := by
  ext n : 1
  cases n <;> simp [coeff_taylorAtZero, PowerSeries.coeff_C, iteratedDeriv_const]

private theorem taylorAtZero_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) : taylorAtZero (f - g) = taylorAtZero f - taylorAtZero g := by
  ext n : 1
  simp only [coeff_taylorAtZero, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt,
    mul_sub, map_sub]

private theorem taylorAtZero_exp : taylorAtZero Complex.exp = PowerSeries.exp ℂ := by
  ext n : 1
  have h := iteratedDeriv_cexp_const_mul n 1
  simp only [one_mul, one_pow] at h
  simp [coeff_taylorAtZero, h]

private theorem taylorAtZero_geometricDenominator (t : ℝ) :
    taylorAtZero (geometricDenominator t) =
      1 + PowerSeries.C (t : ℂ) - PowerSeries.C (t : ℂ) * PowerSeries.exp ℂ := by
  change taylorAtZero ((fun _ ↦ 1 + (t : ℂ)) - (fun _ ↦ (t : ℂ)) * Complex.exp) = _
  rw [taylorAtZero_sub analyticAt_const (analyticAt_const.mul analyticAt_cexp),
    taylorAtZero_mul analyticAt_const analyticAt_cexp, taylorAtZero_exp,
    taylorAtZero_const, taylorAtZero_const, map_add, map_one]

theorem stirlingEGF_coeff_eq_taylor (t : ℝ) (n : ℕ) :
    PowerSeries.coeff n (stirlingEGF t) = (n.factorial : ℂ)⁻¹ * iteratedDeriv n (geometricGF t) 0 := by
  let d := geometricDenominator t
  let f := geometricGF t
  have hd : AnalyticAt ℂ d 0 := analyticAt_geometricDenominator t 0
  have hd0 : d 0 ≠ 0 := by simp [d]
  have hf : AnalyticAt ℂ f 0 := hd.inv hd0
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), d z ≠ 0 :=
    hd.continuousAt.eventually_ne hd0
  have hprod : f * d =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) :=
    hne.mono (fun z hz ↦ inv_mul_cancel₀ hz)
  have heq : taylorAtZero (f * d) = taylorAtZero (fun _ ↦ 1) := by
    ext m : 1
    rw [coeff_taylorAtZero, coeff_taylorAtZero, (hprod.iteratedDeriv m).eq_of_nhds]
  rw [taylorAtZero_mul hf hd, taylorAtZero_const, map_one] at heq
  have hst : stirlingEGF t * taylorAtZero d = 1 := by
    rw [show taylorAtZero d = _ from taylorAtZero_geometricDenominator t]
    exact stirlingEGF_mul_denominator t
  have hd_ne : taylorAtZero d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hst
    exact zero_ne_one hst
  have ht := mul_right_cancel₀ hd_ne (hst.trans heq.symm)
  rw [ht, coeff_taylorAtZero]

/-- The Taylor expansion of the genuine reciprocal agrees with the Stirling EGF near zero. -/
theorem eventually_hasSum_stirlingEGF (t : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0,
      HasSum (fun n ↦ PowerSeries.coeff n (stirlingEGF t) * z ^ n) (geometricGF t z) := by
  have hd := analyticAt_geometricDenominator t 0
  have hd0 : geometricDenominator t 0 ≠ 0 := by simp
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), geometricDenominator t z ≠ 0 :=
    hd.continuousAt.eventually_ne hd0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hne
  have hdiff : DifferentiableOn ℂ (geometricGF t) (Metric.ball 0 r) :=
    fun z hz ↦ ((analyticAt_geometricDenominator t z).inv (hball z hz)).differentiableAt.differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
  simpa only [stirlingEGF_coeff_eq_taylor, sub_zero, smul_eq_mul, ← mul_assoc, mul_right_comm] using
    Complex.hasSum_taylorSeries_on_ball hdiff hz

#print axioms stirlingEGF_coeff_eq_taylor
#print axioms eventually_hasSum_stirlingEGF
end OrderedPartitions.GeometricMidpoint
