-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Wall.Domain

/-!
# Integrals over the domain of functions that are smooth on the closed cylinder

Such an integral is a smooth function of time, by differentiation under the integral.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem wall_isCompact_closure {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure

theorem wall_volume_lt_top {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    (volume : Measure E) Ω < ⊤ := hΩ.isBounded.measure_lt_top

omit [NormedSpace ℝ F] in
/-- A continuous function on the closed cylinder is bounded on compact time intervals. -/
theorem wall_bound {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b a' b' : ℝ}
    {g : ℝ × E → F} (hg : ContinuousOn g (Ioo a b ×ˢ closure Ω)) (ha : a < a') (hb : b' < b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a' b', ∀ x ∈ closure Ω, ‖g (t, x)‖ ≤ M := by
  have hK : IsCompact (Icc a' b' ×ˢ closure Ω) := isCompact_Icc.prod (wall_isCompact_closure hΩ)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hg.mono (prod_mono (Icc_subset_Ioo ha hb) Subset.rfl))
  exact ⟨max M 0, le_max_right _ _, fun t ht x hx => (hM (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)⟩

omit [NormedSpace ℝ F] in
theorem wall_slice_continuousOn {Ω : Set E} {a b t : ℝ}
    {g : ℝ × E → F} (hg : ContinuousOn g (Ioo a b ×ˢ closure Ω)) (ht : t ∈ Ioo a b) :
    ContinuousOn (fun x => g (t, x)) (closure Ω) :=
  hg.comp (by fun_prop) fun _ hx => ⟨ht, hx⟩

theorem wall_slice_contDiffOn {Ω : Set E} {a b t : ℝ}
    {g : ℝ × E → F} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω)) (ht : t ∈ Ioo a b) :
    ContDiffOn ℝ ∞ (fun x => g (t, x)) (closure Ω) :=
  hg.comp (by fun_prop) fun _ hx => ⟨ht, hx⟩

omit [NormedSpace ℝ F] in
theorem wall_integrable_slice {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {g : ℝ × E → F} (hg : ContinuousOn g (Ioo a b ×ˢ closure Ω)) (ht : t ∈ Ioo a b) :
    IntegrableOn (fun x => g (t, x)) Ω :=
  ((wall_slice_continuousOn hg ht).integrableOn_compact (wall_isCompact_closure hΩ)).mono_set
    subset_closure

/-- Differentiation under the integral over the domain. -/
theorem wall_hasDerivAt_integral {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {g : ℝ × E → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x in Ω, g (s, x)) (∫ x in Ω, wall_D a b Ω g (1, 0) (t, x)) t := by
  obtain ⟨a', ha', hat⟩ := exists_between ht.1
  obtain ⟨b', hbt, hb'⟩ := exists_between ht.2
  have hD := (wall_D_contDiffOn hΩ hg (1, 0)).continuousOn
  obtain ⟨M, hM0, hM⟩ := wall_bound hΩ hD ha' hb'
  have hnhds : Ioo a' b' ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hat, hbt⟩
  have hsub : Ioo a' b' ⊆ Ioo a b := Ioo_subset_Ioo ha'.le hb'.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s x => g (s, x)) (F' := fun s x => wall_D a b Ω g (1, 0) (s, x))
    (bound := fun _ => M) hnhds ?_ (wall_integrable_slice hΩ hg.continuousOn ht) ?_ ?_ ?_ ?_).2
  · filter_upwards [hnhds] with s hs
    exact (wall_integrable_slice hΩ hg.continuousOn (hsub hs)).aestronglyMeasurable
  · exact (wall_integrable_slice hΩ hD ht).aestronglyMeasurable
  · refine (ae_restrict_iff' hΩ.isOpen.measurableSet).2 (Eventually.of_forall fun x hx s hs => ?_)
    exact hM s (Ioo_subset_Icc_self hs) x (subset_closure hx)
  · exact integrableOn_const (wall_volume_lt_top hΩ).ne
  · refine (ae_restrict_iff' hΩ.isOpen.measurableSet).2 (Eventually.of_forall fun x hx s hs => ?_)
    exact wall_D_time hΩ hg (hsub hs) hx

/-- The integral over the domain is smooth in time. -/
theorem wall_integral_contDiffOn {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b : ℝ}
    {g : ℝ × E → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω)) :
    ContDiffOn ℝ ∞ (fun s => ∫ x in Ω, g (s, x)) (Ioo a b) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing g with
  | zero =>
    exact contDiffOn_zero.2 fun t ht =>
      (wall_hasDerivAt_integral hΩ hg ht).continuousAt.continuousWithinAt
  | succ n ih =>
    have h := (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := n)
      (f := fun s => ∫ x in Ω, g (s, x)) (isOpen_Ioo (a := a) (b := b))).2
      ⟨fun t ht => (wall_hasDerivAt_integral hΩ hg ht).differentiableAt.differentiableWithinAt,
        by simp, (ih (wall_D_contDiffOn hΩ hg (1, 0))).congr fun t ht =>
          (wall_hasDerivAt_integral hΩ hg ht).deriv⟩
    exact_mod_cast h

/-- The mean over the domain, as a function of time. -/
def wall_mean (Ω : Set E) (p : ℝ → E → ℝ) (t : ℝ) : ℝ :=
  (volume.real Ω)⁻¹ * ∫ x in Ω, p t x

/-- Subtracting the mean keeps smoothness up to the wall. -/
theorem wall_sub_mean_contDiffOn {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b : ℝ}
    {p : ℝ → E → ℝ}
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo a b ×ˢ closure Ω)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2 - wall_mean Ω p z.1) (Ioo a b ×ˢ closure Ω) := by
  refine hp.sub (contDiffOn_const.mul ?_)
  exact (wall_integral_contDiffOn hΩ hp).comp contDiff_fst.contDiffOn fun z hz => hz.1

theorem wall_sub_mean_integral {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {p : ℝ → E → ℝ}
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) : ∫ x in Ω, (p t x - wall_mean Ω p t) = 0 := by
  have hpos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hΩ.isOpen.measure_pos _ hΩ.isConnected.nonempty).ne'
      (wall_volume_lt_top hΩ).ne
  rw [integral_sub (wall_integrable_slice hΩ hp.continuousOn ht)
    (integrableOn_const (wall_volume_lt_top hΩ).ne)]
  simp only [integral_const, wall_mean, smul_eq_mul, measureReal_restrict_apply_univ]
  field_simp
  simp

end NoSlip
