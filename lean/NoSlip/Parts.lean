-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Parts.Energy
public import NoSlip.Parts.Weak

/-!
# Integration by parts up to the wall

Functions that are smooth up to the boundary and vanish there have no boundary term.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The integral of a partial derivative of a function that vanishes on the boundary. -/
theorem integral_partial_eq_zero {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (hf0 : ∀ x ∈ frontier Ω, f x = 0) (i : Fin 3) :
    IntegrableOn (fun x => fderiv ℝ f x (ee i)) Ω ∧ ∫ x in Ω, fderiv ℝ f x (ee i) = 0 :=
  ⟨(parts_tame_of_contDiffOn hΩ hf).integrableOn_partial hΩ (ee i),
    parts_integral_partial hΩ (parts_tame_of_contDiffOn hΩ hf)
      (parts_vanish_of_continuousOn hf.continuousOn hf0) (ee i)⟩

/-- Derivatives of a function that is smooth on the closed domain are bounded inside. -/
theorem bounded_derivatives {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b : ℝ} (hab : a < b)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ closure Ω)) (n : ℕ) :
    ∃ M : ℝ, ∀ z ∈ Ioo a b ×ˢ Ω, ‖iteratedFDeriv ℝ n f z‖ ≤ M :=
  parts_bounded_iteratedFDeriv (isCompact_Icc.prod (parts_isCompact_closure hΩ))
    (isOpen_Ioo.prod hΩ.isOpen) (Set.prod_mono Ioo_subset_Icc_self subset_closure)
    (contDiffOn_infty.1 hf n)

/-- Partial integration for two functions that are `C^1` on the closed domain, one of which is
zero on the wall. -/
theorem parts_integral_by_parts {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {f g : E → ℝ}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (hg : ContDiffOn ℝ 1 g (closure Ω))
    (hf0 : ∀ x ∈ frontier Ω, f x = 0) (i : Fin 3) :
    IntegrableOn (fun x => fderiv ℝ f x (ee i) * g x) Ω ∧
    IntegrableOn (fun x => f x * fderiv ℝ g x (ee i)) Ω ∧
    ∫ x in Ω, fderiv ℝ f x (ee i) * g x = - ∫ x in Ω, f x * fderiv ℝ g x (ee i) :=
  parts_integral_mul hΩ (parts_tame_of_contDiffOn hΩ hf) (parts_tame_of_contDiffOn hΩ hg)
    (parts_vanish_of_continuousOn hf.continuousOn hf0) (ee i)

end NoSlip