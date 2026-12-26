-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Wall.Energy

/-!
# Consequences of the energy equality, and changes of the flow

The square integral of the velocity decreases, the local energy equality holds with cutoffs
that meet the wall, and the class of flows is stable under time shifts and under subtraction
of the mean of the pressure.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace NoSlip

/-- The integrated local energy equality from a time at which the cutoff vanishes. -/
theorem wall_local_energy {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b c t : ℝ}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a b Ω u p) {ζ : ℝ → E → ℝ}
    (hζ : ContDiffOn ℝ ∞ (fun z : ℝ × E => ζ z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (hc : a < c) (hct : c ≤ t) (ht : t < b) (h0 : ∀ x, ζ c x = 0) :
    (∫ x in Ω, ζ t x * ‖u t x‖ ^ 2)
      + 2 * ∫ s in Ioo c t, ∫ x in Ω, ζ s x * ‖grad (u s) x‖ ^ 2
      = ∫ s in Ioo c t, ∫ x in Ω, wall_A u p ζ s x := by
  have hsub : uIcc c t ⊆ Ioo a b := by
    rw [uIcc_of_le hct]; exact Icc_subset_Ioo hc ht
  have hA : IntervalIntegrable (fun s => ∫ x in Ω, wall_A u p ζ s x) volume c t :=
    ((wall_continuousOn_of_ext hΩ (wall_A_ext hΩ h hζ)).1.mono hsub).intervalIntegrable
  have hB : IntervalIntegrable (fun s => ∫ x in Ω, ζ s x * ‖grad (u s) x‖ ^ 2) volume c t :=
    ((wall_continuousOn_of_ext hΩ (wall_B_ext hΩ h hζ)).1.mono hsub).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => wall_energy hΩ h hζ (hsub hs)) (hA.sub (hB.const_mul 2))
  rw [intervalIntegral.integral_sub hA (hB.const_mul 2),
    intervalIntegral.integral_const_mul] at hftc
  simp only [h0, zero_mul, integral_zero, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le hct, intervalIntegral.integral_of_le hct,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  ring

/-- The square integral of the velocity does not increase. -/
theorem wall_energy_antitone {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b : ℝ}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a b Ω u p) :
    AntitoneOn (fun t => ∫ x in Ω, ‖u t x‖ ^ 2) (Ioo a b) := by
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => ∫ x in Ω, ‖u s x‖ ^ 2)
      (-(2 * ∫ x in Ω, ‖grad (u t) x‖ ^ 2)) t := by
    intro t ht
    have h1 := wall_energy hΩ h (ζ := fun _ _ => 1) contDiffOn_const ht
    simpa [wall_A] using h1
  refine antitoneOn_of_deriv_nonpos (convex_Ioo a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht => ?_
  rw [(hd t (interior_subset ht)).deriv]
  have : 0 ≤ ∫ x in Ω, ‖grad (u t) x‖ ^ 2 := integral_nonneg fun x => by positivity
  linarith

/-- The same statement for the extended integral. -/
theorem wall_energy_sup {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b c : ℝ}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a b Ω u p) (hc : c ∈ Ioo a b) :
    ∃ M : ℝ≥0, ∀ t ∈ Ico c b, ∫⁻ x in Ω, ‖u t x‖ₑ ^ 2 ≤ M := by
  refine ⟨(∫ x in Ω, ‖u c x‖ ^ 2).toNNReal, fun t ht => ?_⟩
  have htab : t ∈ Ioo a b := ⟨hc.1.trans_le ht.1, ht.2⟩
  have hint := wall_integrable_slice hΩ (h.smooth_u.norm_sq ℝ).continuousOn htab
  have heq : ∫⁻ x in Ω, ‖u t x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in Ω, ‖u t x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (wall_energy_antitone hΩ h hc htab ht.1)

/-- Time shifts. -/
theorem wall_IsFlow.shift {Ω : Set E} {a b : ℝ} {u : ℝ → E → E} {p : ℝ → E → ℝ}
    (h : wall_IsFlow a b Ω u p) (c : ℝ) :
    wall_IsFlow (a - c) (b - c) Ω (fun t => u (t + c)) (fun t => p (t + c)) := by
  have hmem : ∀ t, t ∈ Ioo (a - c) (b - c) → t + c ∈ Ioo a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmap : MapsTo (fun z : ℝ × E => (z.1 + c, z.2)) (Ioo (a - c) (b - c) ×ˢ closure Ω)
      (Ioo a b ×ˢ closure Ω) := fun z hz => ⟨hmem z.1 hz.1, hz.2⟩
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × E => (z.1 + c, z.2))
      (Ioo (a - c) (b - c) ×ˢ closure Ω) := by fun_prop
  refine ⟨h.smooth_u.comp hsm hmap, h.smooth_p.comp hsm hmap, fun t ht x hx => ?_,
    fun t ht => h.div_free _ (hmem t ht), fun t ht => h.no_slip _ (hmem t ht)⟩
  have := h.momentum _ (hmem t ht) x hx
  rwa [← deriv_comp_add_const] at this

/-- Subtracting a function of time from the pressure does not change its gradient. -/
theorem wall_gradient_sub_const (q : E → ℝ) (m : ℝ) (x : E) :
    gradient (fun y => q y - m) x = gradient q x := by
  rw [gradient, gradient, fderiv_sub_const]

/-- A solution with the mean of the pressure subtracted. -/
theorem wall_flow_of_solution {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {u₀ : E → E}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : IsNoSlipSolution 1 1 Ω u₀ u p) :
    wall_IsFlow 0 1 Ω u (fun t x => p t x - wall_mean Ω p t) := by
  refine ⟨h.smooth_u, wall_sub_mean_contDiffOn hΩ h.smooth_p, fun t ht x hx => ?_, h.div_free,
    fun t ht => h.no_slip t ⟨ht.1.le, ht.2⟩⟩
  have := h.momentum t ht x hx
  rw [one_smul] at this
  rw [wall_gradient_sub_const, this]

end NoSlip
