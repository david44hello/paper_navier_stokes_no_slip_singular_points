-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Pairings with compactly supported fields

The integral against a continuous field with compact support is a bounded functional on every
Lebesgue space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Pairing with a continuous compactly supported field is a bounded functional on `Lᵖ`. -/
theorem weak_exists_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {φ : E → H} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    ∃ L : Lp H p (volume : Measure E) →L[ℝ] ℝ, ∀ g, L g = ∫ x, inner ℝ (g x) (φ x) := by
  have : ENNReal.HolderConjugate p (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp.out
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  have hmem : MemLp φ (ENNReal.conjExponent p) (volume : Measure E) :=
    hφ.memLp_of_hasCompactSupport hc
  refine ⟨((innerSL ℝ).lpPairing volume p (ENNReal.conjExponent p)).flip (hmem.toLp φ),
    fun g => ?_⟩
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx]
  rfl

/-- The gradient of a smooth field is smooth. -/
theorem weak_grad_contDiff {φ : E → E} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (grad φ) := by
  unfold grad
  rw [contDiff_piLp]
  intro i
  exact (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The gradient of a field vanishes off the support of the field. -/
theorem weak_grad_eq_zero {φ : E → E} {x : E} (hx : x ∉ tsupport φ) : grad φ x = 0 := by
  have : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  ext i
  simp [grad, this]

/-- The gradient of a compactly supported field has compact support. -/
theorem weak_grad_compact {φ : E → E} (hc : HasCompactSupport φ) :
    HasCompactSupport (grad φ) :=
  HasCompactSupport.intro hc fun _ hx => weak_grad_eq_zero hx

/-- A function that is smooth on an open set and vanishes off a closed subset is smooth. -/
theorem weak_contDiff_of_off {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω K : Set E}
    (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K ⊆ Ω) {f : E → F} (hf : ContDiffOn ℝ ∞ f Ω)
    (h0 : ∀ x ∉ K, f x = 0) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hf.contDiffAt (hΩ.mem_nhds hx)
  · have hx' : Kᶜ ∈ 𝓝 x := hK.isOpen_compl.mem_nhds fun h => hx (hKΩ h)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [hx'] with y hy using h0 y hy

end NoSlip
