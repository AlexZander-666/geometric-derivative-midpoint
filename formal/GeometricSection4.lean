import GeometricCesaro
import OrderedPartitions.GeometricPrintedStatement

/-! Section 4 in the original Stirling polynomial and derivative normalization. -/

noncomputable section
namespace OrderedPartitions.GeometricMidpoint
open Filter Finset Real
open scoped Topology

def interiorPhase (t : ℝ) : ℂ :=
  ((logRatio t : ℂ) + (π : ℂ) * Complex.I) / (poleRadius t : ℂ)

def interiorAmplitude (t : ℝ) : ℂ :=
  2 * interiorPhase t * (interiorPhase t - ((t * poleRadius t : ℝ) : ℂ))

def valueError (n : ℕ) (t : ℝ) : ℝ :=
  normalizedValue n t - realMode n t

def derivativePhaseError (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 1) * valueError (n + 1) t - t * poleRadius t * valueError n t

/-- Analytic obligation for the original generating function at a single fixed point. -/
def FixedPointValueBound (t : ℝ) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ, |valueError n t| ≤ C * q ^ n

theorem poleRadius_pos (t : ℝ) : 0 < poleRadius t :=
  Real.sqrt_pos.2 (by positivity [Real.pi_pos])

theorem norm_interiorPhase (t : ℝ) : ‖interiorPhase t‖ = 1 := by
  rw [interiorPhase, norm_div, Complex.norm_add_mul_I,
    Complex.norm_of_nonneg (poleRadius_pos t).le]
  exact div_self (poleRadius_pos t).ne'

theorem interiorPhase_re (t : ℝ) : (interiorPhase t).re = logRatio t / poleRadius t := by
  simp [interiorPhase, Complex.mul_re]

theorem interiorPhase_im (t : ℝ) : (interiorPhase t).im = π / poleRadius t := by
  simp [interiorPhase, Complex.mul_im]

theorem interiorPhase_sq_ne_one (t : ℝ) : interiorPhase t ^ 2 ≠ 1 := by
  intro h
  have hi : 0 < (interiorPhase t).im := interiorPhase_im t ▸
    div_pos Real.pi_pos (poleRadius_pos t)
  rcases sq_eq_one_iff.mp h with h | h <;> simp [h] at hi

theorem norm_interiorAmplitude_sq (t : ℝ) :
    ‖interiorAmplitude t‖ ^ 2 / 2 =
      2 * ((1 - t * logRatio t) ^ 2 + π ^ 2 * t ^ 2) := by
  have hvNorm : Complex.normSq (interiorPhase t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_interiorPhase, one_pow]
  have hv : (interiorPhase t).re ^ 2 + (interiorPhase t).im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hvNorm
  have hR : poleRadius t ^ 2 = logRatio t ^ 2 + π ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr : (interiorPhase t).re * (t * poleRadius t) = t * logRatio t := by
    rw [interiorPhase_re]
    field_simp [(poleRadius_pos t).ne']
  have hs : (t * poleRadius t) ^ 2 = t ^ 2 * (logRatio t ^ 2 + π ^ 2) := by
    rw [mul_pow, hR]
  rw [Complex.sq_norm, interiorAmplitude, Complex.normSq_mul, Complex.normSq_mul, hvNorm]
  simp only [Complex.normSq_ofNat, mul_one, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith only [hv, hr, hs]

/-- Exact phase identity at every positive rank, using the frozen Stirling recurrence. -/
theorem residual_eq_phase_add_error (n : ℕ) (hn : 0 < n) (t : ℝ) :
    derivativeResidual n t = (interiorAmplitude t * interiorPhase t ^ n).re +
      derivativePhaseError n t := by
  rw [residual_from_values n hn]
  have hphase : (interiorAmplitude t * interiorPhase t ^ n).re =
      realMode (n + 1) t - t * poleRadius t * realMode n t := by
    change (interiorAmplitude t * interiorPhase t ^ n).re =
      2 * (interiorPhase t ^ (n + 1 + 1)).re -
        t * poleRadius t * (2 * (interiorPhase t ^ (n + 1)).re)
    rw [interiorAmplitude, show 2 * interiorPhase t *
        (interiorPhase t - ((t * poleRadius t : ℝ) : ℂ)) * interiorPhase t ^ n =
        2 * interiorPhase t ^ (n + 1 + 1) -
          ((2 * (t * poleRadius t) : ℝ) : ℂ) * interiorPhase t ^ (n + 1) by
      push_cast
      simp only [pow_succ]
      ring]
    simp [Complex.mul_re]
    ring
  rw [hphase, derivativePhaseError, valueError, valueError]
  ring

theorem tendsto_derivativePhaseError_of_value_bound (t : ℝ) (h : FixedPointValueBound t) :
    Tendsto (fun n ↦ derivativePhaseError n t) atTop (𝓝 0) := by
  obtain ⟨C, q, _, hq, hq1, hE⟩ := h
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  have h0 : Tendsto (fun n ↦ valueError n t) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ by simpa only [Real.norm_eq_abs] using hE n)
    simpa only [mul_zero] using hgeom.const_mul C
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) * q ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hq])
  have hweighted : Tendsto (fun n : ℕ ↦ (n : ℝ) * valueError n t) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ ↦ C * ((n : ℝ) * q ^ n))
    · intro n
      rw [norm_mul, Real.norm_natCast, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hE n) (Nat.cast_nonneg n)
    · simpa only [mul_zero] using hsum.tendsto_atTop_zero.const_mul C
  have hnext := hweighted.comp (tendsto_add_atTop_nat 1)
  have hlim := hnext.sub (h0.const_mul (t * poleRadius t))
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_zero, sub_zero,
    derivativePhaseError] using hlim

/-- The manuscript's pointwise phase approximation if the fixed-point value bound is available. -/
theorem tendsto_residual_sub_phase_of_value_bound (t : ℝ) (h : FixedPointValueBound t) :
    Tendsto (fun n ↦ derivativeResidual n t - (interiorAmplitude t * interiorPhase t ^ n).re)
      atTop (𝓝 0) := by
  apply (tendsto_derivativePhaseError_of_value_bound t h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [residual_eq_phase_add_error n hn]
  ring

/-- Reduction of the printed fixed-interior mean square to the original value estimate. -/
theorem tendsto_printedError_sq_mean_of_value_bound (t : ℝ) (h : FixedPointValueBound t) :
    Tendsto (positiveCesaro (fun n ↦ ((n : ℝ) * printedError n t) ^ 2)) atTop
      (𝓝 (2 * ((1 - t * logRatio t) ^ 2 + π ^ 2 * t ^ 2))) := by
  have hmean := tendsto_rePow_sq_mean (interiorAmplitude t) (interiorPhase t)
    (norm_interiorPhase t) (interiorPhase_sq_ne_one t)
  have hstable := tendsto_positiveCesaro_sq_of_error
    (M := ‖interiorAmplitude t‖)
    (fun n ↦ by
      simpa only [norm_mul, norm_pow, norm_interiorPhase, one_pow, mul_one] using
        Complex.abs_re_le_norm (interiorAmplitude t * interiorPhase t ^ n))
    (tendsto_derivativePhaseError_of_value_bound t h) hmean
  rw [norm_interiorAmplitude_sq] at hstable
  apply hstable.congr
  intro N
  unfold positiveCesaro
  congr 1
  apply sum_congr rfl
  intro n _
  dsimp only
  rw [scaled_printedError, residual_eq_phase_add_error (n + 1) (Nat.succ_pos n)]

theorem interior_mean_square_pos (t : ℝ) (ht : t < 0) :
    0 < 2 * ((1 - t * logRatio t) ^ 2 + π ^ 2 * t ^ 2) := by
  have : 0 < t ^ 2 := sq_pos_of_ne_zero ht.ne
  positivity [Real.pi_pos]

theorem tendsto_printedError_mean_of_value_bound (t : ℝ) (h : FixedPointValueBound t) :
    Tendsto (positiveCesaro (fun n ↦ (n : ℝ) * printedError n t)) atTop (𝓝 0) := by
  have hv : interiorPhase t ≠ 1 := fun he ↦ interiorPhase_sq_ne_one t (by simp [he])
  have hmode := tendsto_rePow_mean (interiorAmplitude t) (interiorPhase t)
    (norm_interiorPhase t).le hv
  have hlim := hmode.add (tendsto_positiveCesaro (tendsto_derivativePhaseError_of_value_bound t h))
  rw [add_zero] at hlim
  apply hlim.congr
  intro N
  simp only [positiveCesaro, ← mul_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [scaled_printedError, residual_eq_phase_add_error (n + 1) (Nat.succ_pos n)]

theorem printedError_not_littleO_of_value_bound (t : ℝ) (ht : t < 0)
    (h : FixedPointValueBound t) :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * printedError n t) atTop (𝓝 0) := by
  intro hzero
  have hsq := tendsto_positiveCesaro (by simpa only [zero_pow (by decide : 2 ≠ 0)] using hzero.pow 2)
  have hlim := tendsto_printedError_sq_mean_of_value_bound t h
  exact (interior_mean_square_pos t ht).ne (tendsto_nhds_unique hsq hlim)

#print axioms residual_eq_phase_add_error
#print axioms norm_interiorAmplitude_sq
#print axioms tendsto_residual_sub_phase_of_value_bound
#print axioms tendsto_printedError_sq_mean_of_value_bound
#print axioms interior_mean_square_pos
#print axioms tendsto_printedError_mean_of_value_bound
#print axioms printedError_not_littleO_of_value_bound
end OrderedPartitions.GeometricMidpoint
