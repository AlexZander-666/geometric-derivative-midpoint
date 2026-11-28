import OrderedPartitions.GeometricPrintedStatement
import OrderedPartitions.GeometricDerivativeRepair

/-! Apply the conditional uniform repair to the actual geometric polynomials. -/
namespace OrderedPartitions.GeometricMidpoint
open Real Filter
open scoped Topology

noncomputable def normalizedDerivative (n : ℕ) (t : ℝ) :=
  printedError n t + (printedMode (n+1) t).re

theorem normalizedDerivative_eq_two_rows (n : ℕ) (hn : 0 < n) (t : ℝ) :
    normalizedDerivative n t = (1+1/(n:ℝ))*normalizedValue (n+1) t -
      (t*poleRadius t/(n:ℝ))*normalizedValue n t := by
  have e := (scaled_printedError n t).trans (residual_from_values n hn t)
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [normalizedDerivative, ←cast_realMode,Complex.ofReal_re]
  apply mul_left_cancel₀ nr
  calc
    (n:ℝ) * (printedError n t + realMode (n+1) t)
      = ((n:ℝ)+1)*normalizedValue (n+1) t - t*poleRadius t*normalizedValue n t := by
        rw [mul_add,e];ring
    _ = _ := by field_simp

theorem original_corrected_expanding_window {z : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (value : UniformLittleO (fun n t => normalizedValue n t - realMode n t)
      (fun n => symmetricWindow (z n)) (fun n => (n:ℝ)^(-δ))) :
    UniformLittleO (fun n t => normalizedDerivative n t -
      ((1+1/(n:ℝ))*realMode (n+1) t - (t*poleRadius t/(n:ℝ))*realMode n t))
      (fun n => symmetricWindow (repairEndpoint z n)) (fun n => (n:ℝ)^(-δ)) :=
  expanding_window_derivative_repair hδ (fun _ => rfl) value normalizedDerivative_eq_two_rows

#print axioms normalizedDerivative_eq_two_rows
#print axioms original_corrected_expanding_window
end OrderedPartitions.GeometricMidpoint
