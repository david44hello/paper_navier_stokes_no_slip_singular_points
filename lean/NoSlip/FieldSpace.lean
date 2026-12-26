-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.FieldSpace.Geometry
public import NoSlip.FieldSpace.Bounds
public import NoSlip.FieldSpace.Limit

/-!
# Smooth no-slip fields belong to the energy space (Section 5)

The zero extension of a smooth solenoidal field that vanishes on the wall is a limit of
solenoidal test fields in the gradient norm.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The zero extension of a no-slip field is in the energy space of the domain. -/
theorem noSlipField_mem {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {b : E → E} (hb : IsNoSlipField Ω b) :
    ∃ g : Xs Ω, ⇑(g : L2G) =ᵐ[volume] Ω.indicator (grad b) ∧
      ⇑(vel g) =ᵐ[volume] Ω.indicator b := by
  have hcomp : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hF : volume (frontier Ω) = 0 := fieldSpace_volume_frontier hΩ
  have hd : ∀ x ∈ Ω, DifferentiableAt ℝ b x := fun x hx =>
    ((hb.smooth x (subset_closure hx)).contDiffAt
      (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)).differentiableAt (by simp)
  obtain ⟨M, hM0, hM⟩ := fieldSpace_exists_bound hΩ.isOpen hΩ.isBounded hb.smooth
  set h : E → E := Ω.indicator b with hh
  have hhL : LipschitzWith ⟨M, hM0⟩ h :=
    fieldSpace_lipschitz hΩ.isOpen hb.smooth.continuousOn hd hM hb.no_slip
  have hhΩ : ∀ x, x ∉ Ω → h x = 0 := fun x hx => indicator_of_notMem hx b
  have hhs : tsupport h ⊆ closure Ω := closure_mono support_indicator_subset
  have hhc : HasCompactSupport h := hcomp.of_isClosed_subset (isClosed_tsupport _) hhs
  have hdiv : ∀ᵐ x ∂(volume : Measure E), divg h x = 0 := by
    filter_upwards [fieldSpace_fderiv_indicator hΩ.isOpen hF b] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [divg, hx.1 hxΩ]
      exact hb.div_free x hxΩ
    · rw [divg, hx.2 hxΩ]
      simp
  obtain ⟨n, c, hn, hnc, hc, hpush⟩ := fieldSpace_push hΩ
  let β : ContDiffBump (0 : E) := ⟨c / 2, c, by positivity, by linarith⟩
  set κ : E → ℝ := β.normed volume with hκdef
  have hκ : ContDiff ℝ ∞ κ := β.contDiff_normed
  have hκc : HasCompactSupport κ := β.hasCompactSupport_normed
  have hκ1 : ∫ v, κ v = 1 := β.integral_normed
  have hκs : ∀ v, κ v ≠ 0 → ‖v‖ ≤ c := by
    intro v hv
    have h1 : v ∈ Function.support κ := hv
    rw [hκdef, β.support_normed_eq, mem_ball_zero_iff] at h1
    exact h1.le
  obtain ⟨L, hL⟩ := fieldSpace_approx_bound hκ hκc hn hnc hhL hhc hκs
  -- a sequence of scales
  set τ : ℕ → ℝ := fun m => min c 1 / (m + 1) with hτdef
  have hτ0 : ∀ m, 0 < τ m := fun m => by positivity
  have hτle : ∀ m, τ m ≤ min c 1 := fun m =>
    div_le_self (by positivity) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hτlim : Tendsto τ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hτ0⟩
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (min c 1)
    simpa [hτdef, div_eq_mul_inv] using h1
  have hsupp := fun m => fieldSpace_approx_support (κ := κ) (h := h) hcomp hn.continuous hκs hhΩ
    (τ := τ m) fun x hx e he => hpush x hx (τ m) ⟨hτ0 m, (hτle m).trans (min_le_left _ _)⟩ e he
  have hτ1 : ∀ m, τ m ∈ Ioc (0 : ℝ) 1 := fun m => ⟨hτ0 m, (hτle m).trans (min_le_right _ _)⟩
  have htest : ∀ m, IsTestField Ω (fieldSpace_approx κ n h (τ m)) := fun m =>
    have h1 := fieldSpace_approx_smooth hκ hκc hn hnc hhL hhc hdiv (hτ0 m)
    ⟨h1.1, (hsupp m).1, (hsupp m).2, h1.2⟩
  obtain ⟨g, hg, hvg⟩ := fieldSpace_limit hcomp hvel hhL hhs htest
    (fun m => (hsupp m).2.trans subset_closure) (fun m => (hL _ (hτ1 m)).2)
    (fun m => (hL _ (hτ1 m)).1)
    (fun x => (fieldSpace_approx_tendsto hκ hκc hκ1 hn hnc hhL hhc hκs x).comp hτlim)
  exact ⟨g, hg.trans (fieldSpace_grad_indicator hΩ.isOpen hF b), hvg⟩

end NoSlip
