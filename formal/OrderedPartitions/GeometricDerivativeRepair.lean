import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform error transfer on the overlap of successive geometric-polynomial windows -/

namespace OrderedPartitions.GeometricMidpoint
open Filter Set
open scoped Topology

/-- Little-o of a scalar rate, uniformly in each size-dependent set. -/
def UniformLittleO {α : Type*} (error : ℕ → α → ℝ) (window : ℕ → Set α) (rate : ℕ → ℝ) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ window n, |error n t| ≤ ε * |rate n|

/-- A bounded linear combination of the current and next approximation preserves uniform
little-o on a common window when the next scale is no larger. -/
theorem uniformLittleO_two_values {α : Type*} {V J D a b : ℕ → α → ℝ}
    {W U : ℕ → Set α} {g : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (value : UniformLittleO (fun n t ↦ V n t - J n t) W g)
    (scale : ∀ᶠ n : ℕ in atTop, |g (n + 1)| ≤ |g n|)
    (overlap : ∀ᶠ n : ℕ in atTop, U n ⊆ W n ∩ W (n + 1))
    (bounds : ∀ᶠ n : ℕ in atTop, ∀ t ∈ U n, |a n t| ≤ A ∧ |b n t| ≤ B)
    (equation : ∀ᶠ n : ℕ in atTop, ∀ t ∈ U n,
      D n t = a n t * V (n + 1) t - b n t * V n t) :
    UniformLittleO (fun n t ↦ D n t - (a n t * J (n + 1) t - b n t * J n t)) U g := by
  intro ε εpos
  let η := ε / (A + B + 1)
  have den : 0 < A + B + 1 := by positivity
  have ηpos : 0 < η := div_pos εpos den
  have now := value ηpos
  have next := (tendsto_add_atTop_nat 1).eventually now
  filter_upwards [now, next, scale, overlap, bounds, equation] with n cur nxt rate incl coeff eq
  intro t ht
  have here := incl ht
  have oldError := cur t here.1
  have newError := (nxt t here.2).trans (mul_le_mul_of_nonneg_left rate ηpos.le)
  have error_budget : η * (A + B) ≤ ε := by
    calc
      _ ≤ η * (A + B + 1) := mul_le_mul_of_nonneg_left (by linarith) ηpos.le
      _ = ε := div_mul_cancel₀ ε den.ne'
  calc
    _ = |a n t * (V (n + 1) t - J (n + 1) t) - b n t * (V n t - J n t)| := by
      rw [eq t ht]
      congr 1
      ring
    _ ≤ |a n t| * |V (n + 1) t - J (n + 1) t| + |b n t| * |V n t - J n t| := by
      rw [← abs_mul, ← abs_mul]
      simpa only [sub_zero, zero_sub, abs_neg] using
        abs_sub_le (a n t * (V (n + 1) t - J (n + 1) t)) 0 (b n t * (V n t - J n t))
    _ ≤ A * (η * |g n|) + B * (η * |g n|) := add_le_add
      (mul_le_mul (coeff t ht).1 newError (abs_nonneg _) hA)
      (mul_le_mul (coeff t ht).2 oldError (abs_nonneg _) hB)
    _ = (η * (A + B)) * |g n| := by ring
    _ ≤ ε * |g n| := mul_le_mul_of_nonneg_right error_budget (abs_nonneg _)

/-- The closed interval with the prescribed left endpoint and center `-1/2`. -/
def symmetricWindow (left : ℝ) : Set ℝ := Icc left (-1 - left)

/-- Intersect successive windows and keep their endpoints at least `exp (-n)` from the boundary. -/
noncomputable def repairEndpoint (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (max (z n) (z (n + 1))) (-1 + Real.exp (-(n : ℝ)))

theorem repairWindow_subset (z : ℕ → ℝ) (n : ℕ) :
    symmetricWindow (repairEndpoint z n) ⊆ symmetricWindow (z n) ∩ symmetricWindow (z (n + 1)) := by
  intro t ht
  have old : z n ≤ repairEndpoint z n := (le_max_left _ _).trans (le_max_left _ _)
  have new : z (n + 1) ≤ repairEndpoint z n := (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨Icc_subset_Icc old (sub_le_sub_left old (-1)) ht,
    Icc_subset_Icc new (sub_le_sub_left new (-1)) ht⟩

theorem repairEndpoint_tendsto {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 (-1))) :
    Tendsto (repairEndpoint z) atTop (𝓝 (-1)) := by
  have next := hz.comp (tendsto_add_atTop_nat 1)
  have exp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have clipped := exp_zero.const_add (-1)
  change Tendsto (fun n ↦ max (max (z n) (z (n + 1))) (-1 + Real.exp (-(n : ℝ))))
    atTop (𝓝 (-1))
  simpa only [Function.comp_apply, max_self, add_zero] using (hz.max next).max clipped

theorem repairEndpoint_eventually_inside {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 (-1))) :
    ∀ᶠ n : ℕ in atTop, repairEndpoint z n ∈ Ioo (-1) (-1 / 2) := by
  have top := (repairEndpoint_tendsto hz).eventually (Iio_mem_nhds (show (-1 : ℝ) < -1 / 2 by norm_num))
  filter_upwards [top] with n hi
  have floor : (-1 : ℝ) < -1 + Real.exp (-(n : ℝ)) := by linarith [Real.exp_pos (-(n : ℝ))]
  exact ⟨floor.trans_le (le_max_right _ _), hi⟩

private theorem logRatio_bound_on_repairWindow {z : ℕ → ℝ} {n : ℕ} {t : ℝ}
    (ht : t ∈ symmetricWindow (repairEndpoint z n)) :
    |Real.log (|(1 + t) / t|)| ≤ (n : ℝ) := by
  have floor : -1 + Real.exp (-(n : ℝ)) ≤ repairEndpoint z n := le_max_right _ _
  have left : Real.exp (-(n : ℝ)) ≤ 1 + t := by linarith [ht.1]
  have right : Real.exp (-(n : ℝ)) ≤ -t := by linarith [ht.2]
  have left_pos : 0 < 1 + t := (Real.exp_pos _).trans_le left
  have right_pos : 0 < -t := (Real.exp_pos _).trans_le right
  have ratio_eq : |(1 + t) / t| = (1 + t) / (-t) := by
    rw [abs_div, abs_of_pos left_pos, abs_of_neg (neg_pos.mp right_pos)]
  have low : Real.exp (-(n : ℝ)) ≤ (1 + t) / (-t) :=
    (le_div_iff₀ right_pos).mpr ((mul_le_of_le_one_right (Real.exp_pos _).le
      (by linarith)).trans left)
  have high : (1 + t) / (-t) ≤ Real.exp (n : ℝ) := by
    refine (div_le_iff₀ right_pos).mpr ?_
    calc
      1 + t ≤ 1 := by linarith
      _ = Real.exp (n : ℝ) * Real.exp (-(n : ℝ)) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left right (Real.exp_pos _).le
  have log_low := Real.log_le_log (Real.exp_pos _) low
  have log_high := Real.log_le_log (div_pos left_pos right_pos) high
  rw [Real.log_exp] at log_low log_high
  rw [ratio_eq]
  exact abs_le.mpr ⟨log_low, log_high⟩

/-- Explicit bound for the second multiplier in the exact differentiated recurrence. -/
theorem repairWindow_multiplier_bound {z : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ symmetricWindow (repairEndpoint z n)) :
    |t * Real.sqrt ((Real.log (|(1 + t) / t|)) ^ 2 + Real.pi ^ 2) / (n : ℝ)| ≤ 1 + Real.pi := by
  let R := Real.sqrt ((Real.log (|(1 + t) / t|)) ^ 2 + Real.pi ^ 2)
  have one_le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have npos : 0 < (n : ℝ) := zero_lt_one.trans_le one_le
  have floor : -1 + Real.exp (-(n : ℝ)) ≤ repairEndpoint z n := le_max_right _ _
  have tabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, Real.exp_pos (-(n : ℝ))],
    by linarith [ht.2, Real.exp_pos (-(n : ℝ))]⟩
  have Rnonneg : 0 ≤ R := Real.sqrt_nonneg _
  have Rle : R ≤ (n : ℝ) + Real.pi := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have logsq := (sq_le_sq₀ (abs_nonneg _) npos.le).mpr (logRatio_bound_on_repairWindow ht)
    rw [sq_abs] at logsq
    nlinarith only [logsq, mul_nonneg npos.le Real.pi_pos.le]
  change |t * R / (n : ℝ)| ≤ 1 + Real.pi
  rw [abs_div, abs_mul, abs_of_nonneg Rnonneg, abs_of_nonneg npos.le]
  apply (div_le_iff₀ npos).mpr
  calc
    _ ≤ R := mul_le_of_le_one_left Rnonneg tabs
    _ ≤ (n : ℝ) + Real.pi := Rle
    _ ≤ (1 + Real.pi) * n := by
      nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr one_le)]

/-- A value estimate of the stated order transfers to the corrected derivative comparison.
The hypothesis `value` is the uniform value estimate on the original moving windows. -/
theorem expanding_window_derivative_repair {V J D : ℕ → ℝ → ℝ} {R : ℝ → ℝ}
    {z : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (radius : ∀ t, R t = Real.sqrt ((Real.log (|(1 + t) / t|)) ^ 2 + Real.pi ^ 2))
    (value : UniformLittleO (fun n t ↦ V n t - J n t) (fun n ↦ symmetricWindow (z n))
      (fun n ↦ (n : ℝ) ^ (-δ)))
    (equation : ∀ n : ℕ, 0 < n → ∀ t : ℝ,
      D n t = (1 + 1 / (n : ℝ)) * V (n + 1) t - (t * R t / (n : ℝ)) * V n t) :
    UniformLittleO (fun n t ↦ D n t -
      ((1 + 1 / (n : ℝ)) * J (n + 1) t - (t * R t / (n : ℝ)) * J n t))
      (fun n ↦ symmetricWindow (repairEndpoint z n)) (fun n ↦ (n : ℝ) ^ (-δ)) := by
  refine uniformLittleO_two_values (A := 2) (B := 1 + Real.pi)
    (by norm_num) (by positivity) value ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n + 1)) _),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    exact Real.rpow_le_rpow_of_nonpos pos (by exact_mod_cast Nat.le_succ n) (neg_nonpos.mpr hδ.le)
  · exact Eventually.of_forall (repairWindow_subset z)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    intro t ht
    refine ⟨?_, ?_⟩
    · have one_le : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have pos : 0 < (n : ℝ) := zero_lt_one.trans_le one_le
      have inv_le : (1 : ℝ) / n ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using one_le)
      rw [abs_of_nonneg (by positivity)]
      linarith
    · rw [radius t]
      exact repairWindow_multiplier_bound hn ht
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact fun t _ ↦ equation n (by omega) t

#print axioms uniformLittleO_two_values
#print axioms repairWindow_subset
#print axioms repairEndpoint_tendsto
#print axioms repairEndpoint_eventually_inside
#print axioms repairWindow_multiplier_bound
#print axioms expanding_window_derivative_repair

end OrderedPartitions.GeometricMidpoint
