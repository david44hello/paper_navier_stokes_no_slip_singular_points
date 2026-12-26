-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pressure
public import NoSlip.Smoothness.Wall
public import NoSlip.Smoothness.Equation

/-!
# Smoothness up to the wall from the cited theorem (Section 4, first part)

The cited theorem gives a velocity that is smooth up to the wall for positive times. The
divergence, the boundary values, the equation and the pressure are derived here.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The velocity of the cited theorem is a classical no-slip solution with a smooth pressure. -/
theorem smoothness_up_to_wall (hGaldi : Galdi_5_2) : Smoothness_up_to_wall := by
  intro Ω hΩ vel hvel b w hb hw hweak
  obtain ⟨u, hu, hae⟩ := hGaldi Ω hΩ vel hvel b w hb hw fun φ hφ =>
    smoothness_time_weak hb hw hweak hφ.smooth hφ.compact hφ.support hφ.div_free
  have hslice : ∀ t ∈ Ioc 0 b, ContDiffOn ℝ ∞ (u t) (closure Ω) := fun t ht =>
    smoothness_slice_contDiffOn hu ht
  obtain ⟨p, hp, hgrad⟩ := exists_smooth_pressure hΩ hb (smoothness_residual_contDiffOn hΩ hu)
    (smoothness_residual_orth hb hΩ hu fun t ht φ hφ =>
      smoothness_weak_equation hΩ.isOpen hvel hw hweak hu hae hφ ht)
  refine ⟨u, p, hu, hp, fun t ht x hx => ?_, fun t ht => ?_, fun t ht x hx => ?_, hae⟩
  · rw [hgrad t (Ioo_subset_Ioc_self ht) x hx, smoothness_residual_eq hΩ.isOpen hu ht hx]
    exact add_neg_cancel _
  · exact smoothness_divg hΩ.isOpen hvel (w t).2 ((hslice t ht).mono subset_closure) (hae t ht)
  · exact smoothness_frontier hΩ hvel (w t).2 (hslice t ht).continuousOn (hae t ht) hx

end NoSlip
