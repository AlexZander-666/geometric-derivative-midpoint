import GeometricPoleBound
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
namespace OrderedPartitions.GeometricMidpoint
open Filter Real
open scoped Topology ComplexConjugate NNReal

/-- Twice dividing out distinct roots, with the derivatives used at the roots. -/
private def strip (f : ℂ → ℂ) (a b : ℂ) := dslope (dslope f a) b

private theorem strip_factor {f : ℂ → ℂ} {a b : ℂ} (hab : a ≠ b)
    (ha : f a = 0) (hb : f b = 0) (z : ℂ) :
    f z = (z - a) * (z - b) * strip f a b z := by
  by_cases hza : z = a
  · simp [hza, ha]
  by_cases hzb : z = b
  · simp [hzb, hb]
  simp only [strip, dslope_of_ne _ hzb, dslope_of_ne _ hza, dslope_of_ne _ hab.symm,
    slope_def_field, ha, hb, sub_zero, sub_self, zero_div]
  field_simp [sub_ne_zero.mpr hza, sub_ne_zero.mpr hzb]

private theorem strip_diff {f : ℂ → ℂ} {a b : ℂ} {s : Set ℂ}
    (ha : s ∈ 𝓝 a) (hb : s ∈ 𝓝 b) (hf : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (strip f a b) s :=
  (Complex.differentiableOn_dslope hb).2 ((Complex.differentiableOn_dslope ha).2 hf)

/-- The nearest pair are actual zeros; every other zero has imaginary
part of absolute value at least three pi. -/
private theorem near_exp {t : ℝ} (hl : -1 < t) (hu : t < 0) :
    Complex.exp (nearestPole t) = ((1 + t) / t : ℝ) := by
  have hr : (1 + t) / t < 0 := div_neg_of_pos_of_neg (by linarith) hu
  rw [nearestPole, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
    logRatio, Real.exp_log (abs_pos.mpr hr.ne), abs_of_neg hr]
  simp

private theorem pole_disk {t : ℝ} (hl : -1 < t) (hu : t < 0) :
    ∃ ρ : ℝ≥0, poleRadius t < ρ ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) (ρ : ℝ),
      geometricDenominator t z = 0 → z = nearestPole t ∨ z = conj (nearestPole t) := by
  let r := Real.sqrt ((logRatio t)^2 + (2 * π)^2)
  refine ⟨⟨r, Real.sqrt_nonneg _⟩, ?_, ?_⟩
  · change poleRadius t < r
    apply Real.sqrt_lt_sqrt (by positivity : 0 ≤ (logRatio t)^2 + π^2)
    nlinarith [sq_pos_of_pos Real.pi_pos]
  intro z hz hD
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne
  have he : Complex.exp z = Complex.exp (nearestPole t) := by
    rw [near_exp hl hu, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
    apply (eq_div_iff ht).2
    unfold geometricDenominator at hD
    linear_combination -hD
  obtain ⟨k, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  by_cases h0 : k = 0
  · simp [h0]
  by_cases hm : k = -1
  · right
    simp [nearestPole, hm, Complex.conj_I]
    ring
  have hk : (1 : ℤ) ≤ k ∨ k ≤ -2 := by omega
  have hn := mem_closedBall_zero_iff.mp hz
  change ‖_‖ ≤ r at hn
  have hs := sq_le_sq' (le_trans (neg_nonpos.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)) hn
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hs
  simp [nearestPole, Complex.mul_re, Complex.mul_im] at hs
  have hr : r ^ 2 = (logRatio t)^2 + (2*π)^2 := Real.sq_sqrt (by positivity)
  have hout : 3 * π ≤ |π + (k : ℝ) * (2 * π)| := by
    rcases hk with hk | hk
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le])
        (le_abs_self _)
    · have hk' : (k : ℝ) ≤ -2 := by exact_mod_cast hk
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le])
        (neg_le_abs _)
  have hsq := (sq_le_sq).2 (by simpa only [abs_of_nonneg (by positivity : 0 ≤ 3*π)]
    using hout : |3 * π| ≤ |π + (k : ℝ) * (2 * π)|)
  nlinarith [sq_pos_of_pos Real.pi_pos]

private theorem denominator_deriv_at_root {t : ℝ} {z : ℂ} (h : geometricDenominator t z = 0) :
    HasDerivAt (geometricDenominator t) (-(1 + (t : ℂ))) z := by
  have hd := (hasDerivAt_const z (1 + (t : ℂ))).sub ((Complex.hasDerivAt_exp z).const_mul (t : ℂ))
  unfold geometricDenominator at h
  rw [show -(1 + (t : ℂ)) = 0 - (t : ℂ) * Complex.exp z by linear_combination -h]
  exact hd

theorem hasPoleSubtractedExtension_interior (t : ℝ) (hl : -1 < t) (hu : t < 0) :
    HasPoleSubtractedExtension t := by
  let a := nearestPole t
  let b := conj a
  let D := geometricDenominator t
  let u : ℂ := 1 + (t : ℂ)
  let F := strip D a b
  have hu0 : u ≠ 0 := by dsimp [u]; exact_mod_cast (show (1+t : ℝ) ≠ 0 by linarith)
  have hab : a ≠ b := by
    intro h
    have hi := congrArg Complex.im h
    simp [a, b, nearestPole, Complex.mul_im] at hi
    linarith [Real.pi_pos]
  have ha0 : a ≠ 0 := norm_pos_iff.mp ((norm_nearestPole t).symm ▸ poleRadius_pos t)
  have hb0 : b ≠ 0 := by simpa [b] using ha0
  have hDa : D a = 0 := by
    dsimp only [D, a, geometricDenominator]
    rw [near_exp hl hu, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hu.ne]
    ring
  have hDb : D b = 0 := by
    simpa [D, b, geometricDenominator, Complex.exp_conj] using congrArg conj hDa
  have hD : Differentiable ℂ D := by
    exact fun z => (differentiableAt_const _).sub (Complex.differentiableAt_exp.const_mul _)
  have hF : Differentiable ℂ F := differentiableOn_univ.mp
    (strip_diff Filter.univ_mem Filter.univ_mem hD.differentiableOn)
  have hfac := strip_factor hab hDa hDb
  have hd (z : ℂ) := ((((hasDerivAt_id z).sub_const a).mul
    ((hasDerivAt_id z).sub_const b)).mul (hF z).hasDerivAt)
  have hfun : (fun z => (z-a)*(z-b)*F z) = D := funext fun z => (hfac z).symm
  have da := hd a
  have db := hd b
  change HasDerivAt (fun z => (z-a)*(z-b)*F z) _ a at da
  change HasDerivAt (fun z => (z-a)*(z-b)*F z) _ b at db
  rw [hfun] at da db
  have hFa : (a-b)*F a = -u := by simpa [u] using da.unique (denominator_deriv_at_root hDa)
  have hFb : (b-a)*F b = -u := by simpa [u] using db.unique (denominator_deriv_at_root hDb)
  obtain ⟨ρ, hρ, roots⟩ := pole_disk hl hu
  let s := Metric.closedBall (0 : ℂ) (ρ : ℝ)
  have hna : s ∈ 𝓝 a := Metric.closedBall_mem_nhds_of_mem
    (mem_ball_zero_iff.mpr ((norm_nearestPole t).trans_lt hρ))
  have hnb : s ∈ 𝓝 b := Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (by
    simpa only [b, a, Complex.norm_conj, norm_nearestPole] using hρ))
  have hF0 (z : ℂ) (hz : z ∈ s) : F z ≠ 0 := by
    intro h
    have hDz : D z = 0 := (hfac z).trans (by change _ * F z = 0; rw [h, mul_zero])
    rcases roots z hz hDz with hza | hzb
    · change z = a at hza
      subst z
      simp [h, hu0] at hFa
    · change z = b at hzb
      subst z
      simp [h, hu0] at hFb
  let N (z : ℂ) := (F z)⁻¹ + u⁻¹ * ((z-a)+(z-b))
  have hN : DifferentiableOn ℂ N s := ((hF.differentiableOn).inv hF0).add
    ((((differentiable_id.sub_const a).add (differentiable_id.sub_const b)).const_mul _).differentiableOn)
  have hNa : N a = 0 := by
    have h : F a ≠ 0 := hF0 a (mem_of_mem_nhds hna)
    dsimp [N]
    field_simp [h, hu0]
    linear_combination hFa
  have hNb : N b = 0 := by
    have h : F b ≠ 0 := hF0 b (mem_of_mem_nhds hnb)
    dsimp [N]
    field_simp [h, hu0]
    linear_combination hFb
  refine ⟨ρ, strip N a b, hρ, strip_diff hna hnb hN, ?_⟩
  have hs0 : s ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds _ ((poleRadius_pos t).trans hρ)
  filter_upwards [hs0, eventually_ne_nhds ha0.symm, eventually_ne_nhds hb0.symm]
    with z hz hza hzb
  have hn := strip_factor hab hNa hNb z
  change (F z)⁻¹ + u⁻¹ * ((z-a)+(z-b)) = _ at hn
  change strip N a b z = (D z)⁻¹ + u⁻¹ * ((z-a)⁻¹+(z-b)⁻¹)
  rw [hfac z]
  change strip N a b z = ((z-a)*(z-b)*F z)⁻¹ + _
  field_simp [sub_ne_zero.mpr hza, sub_ne_zero.mpr hzb, hF0 z hz, hu0] at hn ⊢
  linear_combination -hn

theorem tendsto_printedError_sq_mean_interior (t : ℝ) (hl : -1 < t) (hu : t < 0) :
    Tendsto (positiveCesaro (fun n ↦ ((n : ℝ) * printedError n t)^2)) atTop
      (𝓝 (2 * ((1 - t * logRatio t)^2 + π^2 * t^2))) :=
  tendsto_printedError_sq_mean_of_extension t hl (hasPoleSubtractedExtension_interior t hl hu)

#print axioms hasPoleSubtractedExtension_interior
#print axioms tendsto_printedError_sq_mean_interior

/-- Clearing denominators transports the germ identity across the whole open ball. -/
private theorem cleared_on_ball {t : ℝ} {ρ : ℝ≥0} {H : ℂ → ℂ} (hρ : poleRadius t < ρ)
    (hd : DifferentiableOn ℂ H (Metric.closedBall 0 ρ)) (hg : H =ᶠ[𝓝 0] poleSubtractedGF t)
    {z : ℂ} (hz : ‖z‖ < ρ) :
    H z * geometricDenominator t z * ((z-nearestPole t)*(z-conj (nearestPole t))) =
      (z-nearestPole t)*(z-conj (nearestPole t)) + (1+(t:ℂ))⁻¹ *
        geometricDenominator t z * ((z-nearestPole t)+(z-conj (nearestPole t))) := by
  let a := nearestPole t
  let b := conj a
  let D := geometricDenominator t
  let P (w : ℂ) := (w-a)*(w-b)
  let L (w : ℂ) := (w-a)+(w-b)
  let U := Metric.ball (0 : ℂ) (ρ : ℝ)
  have hH := (hd.mono Metric.ball_subset_closedBall).analyticOnNhd Metric.isOpen_ball
  have hD (w : ℂ) : AnalyticAt ℂ D w := analyticAt_const.sub (analyticAt_const.mul analyticAt_cexp)
  have hP (w : ℂ) : AnalyticAt ℂ P w :=
    (analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)
  have hL (w : ℂ) : AnalyticAt ℂ L w :=
    (analyticAt_id.sub analyticAt_const).add (analyticAt_id.sub analyticAt_const)
  have lhs : AnalyticOnNhd ℂ (fun w => H w * D w * P w) U :=
    fun w hw => ((hH w hw).mul (hD w)).mul (hP w)
  have rhs : AnalyticOnNhd ℂ (fun w => P w + (1+(t:ℂ))⁻¹ * D w * L w) U :=
    fun w _ => (hP w).add ((analyticAt_const.mul (hD w)).mul (hL w))
  have ha : a ≠ 0 := norm_pos_iff.mp ((norm_nearestPole t).symm ▸ poleRadius_pos t)
  have hb : b ≠ 0 := by simpa [b] using ha
  have hd0 : D 0 ≠ 0 := by simp [D]
  apply lhs.eqOn_of_preconnected_of_eventuallyEq rhs (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self ((poleRadius_pos t).trans hρ)) _ (mem_ball_zero_iff.mpr hz)
  filter_upwards [hg, eventually_ne_nhds ha.symm, eventually_ne_nhds hb.symm,
    (hD 0).continuousAt.eventually_ne hd0] with w hw hwa hwb hdw
  change H w * D w * ((w-a)*(w-b)) = (w-a)*(w-b) + _ * D w * ((w-a)+(w-b))
  rw [hw]
  change ((D w)⁻¹ + _ * ((w-a)⁻¹+(w-b)⁻¹)) * D w * _ = _
  field_simp [hdw, sub_ne_zero.mpr hwa, sub_ne_zero.mpr hwb]
  ring

private theorem no_extension_positive_ratio {t : ℝ} (ht : t ≠ 0) (hr : 0 < (1+t)/t) :
    ¬ HasPoleSubtractedExtension t := by
  rintro ⟨ρ, H, hρ, hd, hg⟩
  let x : ℂ := (logRatio t : ℂ)
  have hx : ‖x‖ ≤ poleRadius t := by
    rw [← norm_nearestPole]
    simpa [x, nearestPole, Complex.mul_re] using Complex.abs_re_le_norm (nearestPole t)
  have hD : geometricDenominator t x = 0 := by
    dsimp [geometricDenominator, x, logRatio]
    rw [← Complex.ofReal_exp, abs_of_pos hr, Real.exp_log hr]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ht] <;> ring
  have he := cleared_on_ball hρ hd hg (hx.trans_lt hρ)
  rw [hD] at he
  have hi : x ≠ nearestPole t := by
    intro h
    have hh := congrArg Complex.im h
    simp [x, nearestPole, Complex.mul_im] at hh
    linarith [Real.pi_pos]
  have hj : x ≠ conj (nearestPole t) := by
    intro h
    have hh := congrArg Complex.im h
    simp [x, nearestPole, Complex.mul_im] at hh
  simp [sub_ne_zero.mpr hi, sub_ne_zero.mpr hj, eq_comm (a := (0:ℂ))] at he

private theorem no_extension_zero : ¬ HasPoleSubtractedExtension 0 := by
  rintro ⟨ρ, H, hρ, hd, hg⟩
  have he := cleared_on_ball hρ hd hg ((norm_nearestPole 0).trans_lt hρ)
  have hi := congrArg Complex.im he
  simp [geometricDenominator, nearestPole, Complex.mul_im] at hi
  linarith [Real.pi_pos]

private theorem extension_neg_one : HasPoleSubtractedExtension (-1) := by
  let r := poleRadius (-1)
  refine ⟨⟨r+1, by dsimp [r]; linarith [poleRadius_pos (-1)]⟩,
    fun z => (Complex.exp z)⁻¹, ?_, ?_, ?_⟩
  · change r < r+1
    linarith
  · exact (Complex.differentiable_exp.inv Complex.exp_ne_zero).differentiableOn
  · exact Filter.Eventually.of_forall fun z => by
      simp [poleSubtractedGF, geometricGF, geometricDenominator]

/-- The exact range of the totalized Lean predicate, including its exceptional endpoint. -/
theorem hasPoleSubtractedExtension_iff (t : ℝ) :
    HasPoleSubtractedExtension t ↔ -1 ≤ t ∧ t < 0 := by
  constructor
  · intro h
    constructor
    · by_contra! ht
      exact no_extension_positive_ratio (by linarith)
        (div_pos_of_neg_of_neg (by linarith : 1+t < 0) (by linarith)) h
    · by_contra! ht
      rcases ht.eq_or_lt with h0 | hp
      · exact no_extension_zero (h0 ▸ h)
      · exact no_extension_positive_ratio hp.ne' (div_pos (by linarith) hp) h
  · rintro ⟨hl, hu⟩
    rcases hl.eq_or_lt with h | h
    · simpa [← h] using extension_neg_one
    · exact hasPoleSubtractedExtension_interior t h hu

#check @hasPoleSubtractedExtension_interior
#check @tendsto_printedError_sq_mean_interior
#check @interior_mean_square_pos
#check @hasPoleSubtractedExtension_iff
#print axioms interior_mean_square_pos
#print axioms hasPoleSubtractedExtension_iff
end OrderedPartitions.GeometricMidpoint
