import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! Cesàro averages of a complex unit phase, indexed from 1 to N. -/

noncomputable section
namespace OrderedPartitions.GeometricMidpoint
open Filter Finset
open scoped Topology

def positiveCesaro (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ range N, f (n + 1)

theorem tendsto_positiveCesaro {f : ℕ → ℝ} {L : ℝ} (h : Tendsto f atTop (𝓝 L)) :
    Tendsto (positiveCesaro f) atTop (𝓝 L) :=
  (h.comp (tendsto_add_atTop_nat 1)).cesaro

theorem tendsto_complexPow_mean (A u : ℂ) (hu : ‖u‖ ≤ 1) (hne : u ≠ 1) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ range N, A * u ^ (n + 1)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun N : ℕ ↦ (‖A * u‖ * (2 / ‖u - 1‖)) * (N : ℝ)⁻¹) ?_ ?_
  · intro N
    simp only [pow_succ', ← mul_sum, geom_sum_eq hne, norm_mul, norm_inv,
      Complex.norm_natCast, norm_div]
    have hpow : ‖u ^ N - 1‖ ≤ 2 := by
      calc
        ‖u ^ N - 1‖ ≤ ‖u ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (by simpa only [norm_pow] using
          (pow_le_one₀ (norm_nonneg u) hu (n := N))) (by simp)
        _ = 2 := by norm_num
    rw [← mul_assoc ‖A‖ ‖u‖]
    calc
      _ ≤ (N : ℝ)⁻¹ * (‖A‖ * ‖u‖ * (2 / ‖u - 1‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hpow (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = _ := by ring
  · simpa only [mul_zero] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (‖A * u‖ * (2 / ‖u - 1‖))

theorem tendsto_rePow_mean (A u : ℂ) (hu : ‖u‖ ≤ 1) (hne : u ≠ 1) :
    Tendsto (positiveCesaro (fun n ↦ (A * u ^ n).re)) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp (tendsto_complexPow_mean A u hu hne)
  unfold positiveCesaro
  simpa only [Function.comp_def, Complex.zero_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum] using h

private theorem re_sq (z : ℂ) :
    z.re ^ 2 = (‖z‖ ^ 2 + (z ^ 2).re) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, pow_two (a := z), Complex.mul_re]
  ring

theorem tendsto_rePow_sq_mean (A v : ℂ) (hv : ‖v‖ = 1) (hne : v ^ 2 ≠ 1) :
    Tendsto (positiveCesaro (fun n ↦ (A * v ^ n).re ^ 2)) atTop (𝓝 (‖A‖ ^ 2 / 2)) := by
  have h := tendsto_rePow_mean (A ^ 2) (v ^ 2) (by simp [norm_pow, hv]) hne
  have hlim : Tendsto (fun N ↦ ‖A‖ ^ 2 / 2 +
      positiveCesaro (fun n ↦ (A ^ 2 * (v ^ 2) ^ n).re) N / 2) atTop (𝓝 (‖A‖ ^ 2 / 2)) := by
    simpa only [zero_div, add_zero] using (h.div_const 2).const_add (‖A‖ ^ 2 / 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hcast : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm (n : ℕ) : (A * v ^ n).re ^ 2 =
      ‖A‖ ^ 2 / 2 + (A ^ 2 * (v ^ 2) ^ n).re / 2 := by
    rw [re_sq, norm_mul, norm_pow, hv, one_pow, mul_one, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    ring
  simp only [positiveCesaro, hterm, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    div_eq_mul_inv, ← sum_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hcast, one_mul]

theorem tendsto_positiveCesaro_sq_of_error {x e : ℕ → ℝ} {L M : ℝ}
    (hx : ∀ n, |x n| ≤ M) (he : Tendsto e atTop (𝓝 0))
    (hmean : Tendsto (positiveCesaro (fun n ↦ x n ^ 2)) atTop (𝓝 L)) :
    Tendsto (positiveCesaro (fun n ↦ (x n + e n) ^ 2)) atTop (𝓝 L) := by
  have hxe := bdd_le_mul_tendsto_zero' M (Eventually.of_forall hx) he
  have hdiff : Tendsto (fun n ↦ 2 * (x n * e n) + e n ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hxe.const_mul 2).add (he.pow 2)
  have h := hmean.add (tendsto_positiveCesaro hdiff)
  rw [add_zero] at h
  apply h.congr
  intro N
  have hterm (n : ℕ) : (x n + e n) ^ 2 = x n ^ 2 + (2 * (x n * e n) + e n ^ 2) := by
    ring
  simp only [positiveCesaro, hterm, sum_add_distrib, mul_add]

#print axioms tendsto_complexPow_mean
#print axioms tendsto_rePow_sq_mean
#print axioms tendsto_positiveCesaro_sq_of_error
end OrderedPartitions.GeometricMidpoint
