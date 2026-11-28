import OrderedPartitions.GeometricDerivativePrecision
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Explicit identification with the real exponent, ordinary derivative,
conjugate powers and uniform moving-interval quantifiers of v2 Theorem 5. -/
noncomputable section
namespace OrderedPartitions.GeometricMidpoint
open Polynomial Real Filter Set
open scoped Topology ComplexConjugate

def printedMode (n : ℕ) (t : ℝ) : ℂ :=
  ((((logRatio t:ℝ):ℂ)+(π:ℂ)*Complex.I)^(n+1) +
    (((logRatio t:ℝ):ℂ)-(π:ℂ)*Complex.I)^(n+1)) / (poleRadius t:ℂ)^(n+1)

theorem cast_realMode (n : ℕ) (t : ℝ) : (realMode n t:ℂ) = printedMode n t := by
  unfold realMode printedMode
  rw [← Complex.add_conj]
  simp only [map_pow, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    ←sub_eq_add_neg]
  rw [div_pow,div_pow,←add_div]

def printedError (n : ℕ) (t : ℝ) : ℝ :=
  t*(1+t)^2*(deriv (fun x : ℝ => (realPolynomial n).eval x) t)*
    ((logRatio t)^2+π^2)^(((n:ℝ)+2)/2)/((n.factorial:ℝ)*(n:ℝ))
    -(printedMode (n+1) t).re

theorem scaled_printedError (n : ℕ) (t : ℝ) :
    (n:ℝ)*printedError n t = derivativeResidual n t := by
  unfold printedError derivativeResidual
  rw [Polynomial.deriv, ←cast_realMode, Complex.ofReal_re,
    Real.rpow_div_two_eq_sqrt _ (by positivity : 0 ≤ (logRatio t)^2+π^2)]
  simp only [poleRadius, ←Nat.cast_ofNat (R:=ℝ) (n:=2), ←Nat.cast_add,Real.rpow_natCast]

/-- Negation of the existential moving-window derivative estimate. -/
theorem geometric_derivative_theorem_five_counterexample :
    ¬ ∃ w : ℕ → ℝ, (∀ n, w n ∈ Ioo (-1) 0) ∧ Tendsto w atTop (𝓝 (-1)) ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (w n) (-1-w n),
        |(n:ℝ)*printedError n t| < e := by
  rintro ⟨w,_,limit,claim⟩
  apply theorem_five_printed_rate_fails w limit
  simpa only [OrderedPartitions.GeometricUniform.movingUniformZero, scaled_printedError] using claim

#print axioms cast_realMode
#print axioms scaled_printedError
#print axioms geometric_derivative_theorem_five_counterexample
end OrderedPartitions.GeometricMidpoint
