import GeometricExtension

noncomputable section
namespace OrderedPartitions.GeometricMidpoint
open Filter
open scoped Topology

/-- At each fixed strict interior point, the derivative remainder fails little-o of 1/n. -/
theorem printedError_not_littleO_interior (t : ℝ) (hl : -1 < t) (hu : t < 0) :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * printedError n t) atTop (𝓝 0) := by
  obtain ⟨ρ, H, hρ, hd, hg⟩ := hasPoleSubtractedExtension_interior t hl hu
  exact printedError_not_littleO_of_value_bound t hu
    (value_bound_of_poleSubtracted_extension t hl ρ hρ H hd hg)

end OrderedPartitions.GeometricMidpoint
