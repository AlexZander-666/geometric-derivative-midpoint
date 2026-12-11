import GeometricGeneratingSeries
import GeometricSection4
import Mathlib.Analysis.Analytic.OfScalars

/-! Coefficient control from the holomorphic extension of the pole-subtracted generating function. -/

noncomputable section
namespace OrderedPartitions.GeometricMidpoint
open Filter Real
open scoped Topology ComplexConjugate NNReal Interval

def nearestPole (t : ℝ) : ℂ := (logRatio t : ℂ) + (π : ℂ) * Complex.I

theorem norm_nearestPole (t : ℝ) : ‖nearestPole t‖ = poleRadius t :=
  Complex.norm_add_mul_I _ _

def poleSubtractedGF (t : ℝ) (z : ℂ) : ℂ :=
  geometricGF t z + (1 + (t : ℂ))⁻¹ *
    ((z - nearestPole t)⁻¹ + (z - conj (nearestPole t))⁻¹)

def remainderCoeff (t : ℝ) (n : ℕ) : ℂ :=
  PowerSeries.coeff n (stirlingEGF t) - (1 + (t : ℂ))⁻¹ *
    (((nearestPole t)⁻¹) ^ (n + 1) + ((conj (nearestPole t))⁻¹) ^ (n + 1))

private theorem eventually_hasSum_pole (a : ℂ) (ha : a ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n : ℕ ↦ -(a⁻¹ ^ (n + 1)) * z ^ n) (z - a)⁻¹ := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (norm_pos_iff.mpr ha)] with z hz
  have hnorm : ‖z / a‖ < 1 := by
    rw [norm_div, div_lt_one₀ (norm_pos_iff.mpr ha)]
    simpa only [mem_ball_iff_norm, sub_zero] using hz
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (-a⁻¹)
  have hvalue : -a⁻¹ * (1 - z / a)⁻¹ = (z - a)⁻¹ := by
    rw [show 1 - z / a = (a - z) / a by rw [sub_div, div_self ha], inv_div, div_eq_mul_inv,
      ← mul_assoc, neg_mul, inv_mul_cancel₀ ha, neg_one_mul, ← inv_neg, neg_sub]
  rw [hvalue] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [div_eq_mul_inv, mul_pow, pow_succ]
  ring

theorem eventually_hasSum_poleSubtractedGF (t : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n ↦ remainderCoeff t n * z ^ n) (poleSubtractedGF t z) := by
  have ha : nearestPole t ≠ 0 := norm_pos_iff.mp ((norm_nearestPole t).symm ▸ poleRadius_pos t)
  have hb : conj (nearestPole t) ≠ 0 := by simpa using ha
  filter_upwards [eventually_hasSum_stirlingEGF t, eventually_hasSum_pole _ ha,
    eventually_hasSum_pole _ hb] with z hgf hp hm
  refine (hgf.add ((hp.add hm).mul_left (1 + (t : ℂ))⁻¹)).congr_fun fun n ↦ ?_
  dsimp only [remainderCoeff]
  ring

private theorem radius_mul_inv_pole (t : ℝ) :
    (poleRadius t : ℂ) * (nearestPole t)⁻¹ = conj (interiorPhase t) := by
  have hv : Complex.normSq (nearestPole t) = poleRadius t ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_nearestPole]
  have hR : (poleRadius t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (poleRadius_pos t).ne'
  change (poleRadius t : ℂ) * (nearestPole t)⁻¹ =
    conj (nearestPole t / (poleRadius t : ℂ))
  rw [Complex.inv_def, hv, Complex.ofReal_inv, Complex.ofReal_pow, map_div₀, Complex.conj_ofReal]
  field_simp

theorem remainderCoeff_re (t : ℝ) (ht : -1 < t) (n : ℕ) :
    ((1 + t) * poleRadius t ^ (n + 1)) * (remainderCoeff t n).re = valueError n t := by
  have hC : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast (show (1 + t : ℝ) ≠ 0 by linarith)
  have hplus := radius_mul_inv_pole t
  have hminus : (poleRadius t : ℂ) * (conj (nearestPole t))⁻¹ = interiorPhase t := by
    simpa only [map_mul, Complex.conj_ofReal, map_inv₀, Complex.conj_conj] using congrArg conj hplus
  have hmode : (poleRadius t : ℂ) ^ (n + 1) *
      (((nearestPole t)⁻¹) ^ (n + 1) + ((conj (nearestPole t))⁻¹) ^ (n + 1)) =
        (realMode n t : ℂ) := by
    rw [mul_add, ← mul_pow, ← mul_pow, hplus, hminus, ← map_pow, add_comm, Complex.add_conj]
    rfl
  have hscale : ((1 + (t : ℂ)) * (poleRadius t : ℂ) ^ (n + 1)) * remainderCoeff t n =
      (valueError n t : ℂ) := by
    rw [remainderCoeff, mul_sub, show
      ((1 + (t : ℂ)) * (poleRadius t : ℂ) ^ (n + 1)) * ((1 + (t : ℂ))⁻¹ *
        (((nearestPole t)⁻¹) ^ (n + 1) + ((conj (nearestPole t))⁻¹) ^ (n + 1))) =
          (realMode n t : ℂ) by
      rw [← hmode, ← mul_assoc, mul_right_comm _ _ ((1 + (t : ℂ))⁻¹), mul_inv_cancel₀ hC, one_mul] ]
    simp only [valueError, normalizedValue, stirlingEGF, PowerSeries.coeff_mk,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  have hre := congrArg Complex.re hscale
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.mul_re] at hre
  simpa only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre

/-- A closed circle beyond the near poles suffices, provided the extension has the stated germ. -/
theorem value_bound_of_poleSubtracted_extension (t : ℝ) (ht : -1 < t) (ρ : ℝ≥0)
    (hρ : poleRadius t < ρ) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H (Metric.closedBall 0 ρ))
    (hgerm : H =ᶠ[𝓝 0] poleSubtractedGF t) : FixedPointValueBound t := by
  have hρpos : 0 < ρ := by exact_mod_cast (poleRadius_pos t).trans hρ
  let p := FormalMultilinearSeries.ofScalars ℂ (remainderCoeff t)
  have hlocal : HasFPowerSeriesAt H p 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [eventually_hasSum_poleSubtractedGF t, hgerm] with z hz heq
    simpa only [p, FormalMultilinearSeries.coeff_ofScalars, zero_add, heq, smul_eq_mul,
      mul_comm] using hz
  have hc := hH.hasFPowerSeriesOnBall hρpos
  have hp := hlocal.eq_formalMultilinearSeries hc.hasFPowerSeriesAt
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n : ℕ, ‖remainderCoeff t n‖ ≤ M * (ρ : ℝ)⁻¹ ^ n := by
    refine ⟨(2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖H (circleMap 0 ρ θ)‖, fun n ↦ ?_⟩
    have h := norm_cauchyPowerSeries_le H 0 ρ n
    rw [← hp, FormalMultilinearSeries.ofScalars_norm, abs_of_nonneg ρ.coe_nonneg] at h
    exact h
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg (remainderCoeff t 0)).trans (hM 0)
  have hs : 0 < 1 + t := by linarith
  have hR := poleRadius_pos t
  have hρR : (0 : ℝ) < ρ := hR.trans hρ
  refine ⟨(1 + t) * poleRadius t * M, poleRadius t / ρ, by positivity, by positivity,
    (div_lt_one₀ hρR).mpr hρ, fun n ↦ ?_⟩
  rw [← remainderCoeff_re t ht, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((1 + t) * poleRadius t ^ (n + 1)) * (M * (ρ : ℝ)⁻¹ ^ n) :=
      mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hM n)) (by positivity)
    _ = _ := by rw [pow_succ, div_eq_mul_inv, mul_pow]; ring

/-! The analytic extension is the remaining input to the fixed-interior theorem. -/

def HasPoleSubtractedExtension (t : ℝ) : Prop :=
  ∃ (ρ : ℝ≥0) (H : ℂ → ℂ), poleRadius t < ρ ∧
    DifferentiableOn ℂ H (Metric.closedBall 0 ρ) ∧ H =ᶠ[𝓝 0] poleSubtractedGF t

theorem tendsto_printedError_sq_mean_of_extension (t : ℝ) (ht : -1 < t)
    (hext : HasPoleSubtractedExtension t) :
    Tendsto (positiveCesaro (fun n ↦ ((n : ℝ) * printedError n t) ^ 2)) atTop
      (𝓝 (2 * ((1 - t * logRatio t) ^ 2 + π ^ 2 * t ^ 2))) := by
  obtain ⟨ρ, H, hρ, hH, hgerm⟩ := hext
  exact tendsto_printedError_sq_mean_of_value_bound t
    (value_bound_of_poleSubtracted_extension t ht ρ hρ H hH hgerm)

#print axioms eventually_hasSum_poleSubtractedGF
#print axioms remainderCoeff_re
#print axioms value_bound_of_poleSubtracted_extension
#print axioms tendsto_printedError_sq_mean_of_extension
end OrderedPartitions.GeometricMidpoint
