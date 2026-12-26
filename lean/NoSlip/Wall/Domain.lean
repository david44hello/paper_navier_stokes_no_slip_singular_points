-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Parts

/-!
# Smooth functions on a closed cylinder over a smooth bounded domain

The closed domain has unique derivatives, so that partial derivatives of a function that is
smooth up to the wall extend smoothly to the wall.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Derivatives relative to the closed domain are unique at each point of the wall. The proof uses an
open convex cone segment inside the domain. -/
theorem wall_uniqueDiffWithinAt {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {x : E}
    (hx : x ∈ frontier Ω) : UniqueDiffWithinAt ℝ (closure Ω) x := by
  obtain ⟨ρ, U, hU, hxU, hρ, hne, hset⟩ := hΩ.smooth_boundary x hx
  have hxΩ : x ∉ Ω := by
    have := hx.2; rwa [hΩ.isOpen.interior_eq] at this
  have hρx : ρ x = 0 := by
    apply le_antisymm
    · by_contra hcon
      push Not at hcon
      have h1 : ∀ᶠ y in 𝓝 x, y ∈ U ∧ 0 < ρ y :=
        (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hxU).and (hρ.continuous.continuousAt.eventually (lt_mem_nhds hcon))
      obtain ⟨y, hyΩ, hy⟩ := (mem_closure_iff_frequently.1 hx.1).and_eventually h1 |>.exists
      have : y ∈ Ω ∩ U := ⟨hyΩ, hy.1⟩
      rw [hset] at this
      exact absurd this.2 (not_lt.2 hy.2.le)
    · by_contra hcon
      push Not at hcon
      have : x ∈ {y ∈ U | ρ y < 0} := ⟨hxU, hcon⟩
      rw [← hset] at this
      exact hxΩ this.1
  set L := fderiv ℝ ρ x with hL
  have hLpos : 0 < ‖L‖ := norm_pos_iff.2 hne
  set η := ‖L‖ / 2 with hη
  have hηpos : 0 < η := by positivity
  have hd : HasFDerivAt ρ L x := (hρ.differentiable (by simp) x).hasFDerivAt
  have hsmall : ∀ᶠ y in 𝓝 x, ‖ρ y - ρ x - L (y - x)‖ ≤ η * ‖y - x‖ :=
    hd.isLittleO.def hηpos
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hsmall.and (hU.mem_nhds hxU))
  -- the cone
  let K : Set E := {y | L (y - x) + η * ‖y - x‖ < 0} ∩ ball x r
  have hKΩ : K ⊆ Ω := by
    rintro y ⟨hy1, hy2⟩
    have h1 := (hball y hy2).1
    have h2 : y ∈ U := (hball y hy2).2
    have h3 : ρ y < 0 := by
      have := (Real.norm_eq_abs _ ▸ h1 : |ρ y - ρ x - L (y - x)| ≤ _)
      have h4 := (abs_le.1 this).2
      rw [hρx] at h4
      simp only [mem_ofPred_eq] at hy1
      linarith
    have : y ∈ {y ∈ U | ρ y < 0} := ⟨h2, h3⟩
    rw [← hset] at this
    exact this.1
  have hKconv : Convex ℝ K := by
    refine Convex.inter ?_ (convex_ball x r)
    have hc : ConvexOn ℝ univ (fun y : E => L (y - x) + η * ‖y - x‖) := by
      refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
      have h1 : a • y + b • z - x = a • (y - x) + b • (z - x) := by
        rw [smul_sub, smul_sub]
        have : x = a • x + b • x := by rw [← add_smul, hab, one_smul]
        nth_rewrite 1 [this]; abel
      have h2 : ‖a • (y - x) + b • (z - x)‖ ≤ a * ‖y - x‖ + b * ‖z - x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      simp only [smul_eq_mul]
      rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      nlinarith
    simpa using hc.convex_lt 0
  have hKopen : IsOpen K := by
    refine IsOpen.inter ?_ isOpen_ball
    exact isOpen_lt (by fun_prop) continuous_const
  -- a direction of descent
  obtain ⟨w, hw⟩ : ∃ w : E, L w + η * ‖w‖ < 0 := by
    by_contra hcon
    push Not at hcon
    have : ‖L‖ ≤ η := by
      refine L.opNorm_le_bound hηpos.le fun w => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [hcon w]
      · have := hcon (-w); rw [map_neg, norm_neg] at this; linarith
    linarith [half_lt_self hLpos]
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • w ∈ K := by
    have hc : Tendsto (fun s : ℝ => x + s • w) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous (fun s : ℝ => x + s • w) := by fun_prop
      have h := this.tendsto 0
      simp only [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually (ball_mem_nhds x hr), self_mem_nhdsWithin] with s hs hs0
    refine ⟨?_, hs⟩
    have hs0' : (0 : ℝ) < s := hs0
    simp only [mem_ofPred_eq, add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg hs0'.le]
    nlinarith
  have hxK : x ∈ closure K := by
    have hc : Tendsto (fun s : ℝ => x + s • w) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous (fun s : ℝ => x + s • w) := by fun_prop
      have h := this.tendsto 0
      simp only [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto hc hmem
  have hne' : (interior K).Nonempty := by
    rw [hKopen.interior_eq]
    obtain ⟨s, hs⟩ := hmem.exists
    exact ⟨_, hs⟩
  exact (uniqueDiffWithinAt_convex hKconv hne' hxK).mono (hKΩ.trans subset_closure)

/-- The closed domain has unique derivatives. -/
theorem wall_uniqueDiffOn_closure {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · exact (hΩ.isOpen.uniqueDiffWithinAt hxΩ).mono subset_closure
  · exact wall_uniqueDiffWithinAt hΩ ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩

/-- The closed cylinder over an open time interval has unique derivatives. -/
theorem wall_uniqueDiffOn_cyl {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) (a b : ℝ) :
    UniqueDiffOn ℝ (Ioo a b ×ˢ closure Ω) :=
  isOpen_Ioo.uniqueDiffOn.prod (wall_uniqueDiffOn_closure hΩ)

/-- The derivative in direction `v`, taken inside the closed cylinder. -/
def wall_D (a b : ℝ) (Ω : Set E) (g : ℝ × E → F) (v : ℝ × E) (z : ℝ × E) : F :=
  fderivWithin ℝ g (Ioo a b ×ˢ closure Ω) z v

theorem wall_D_contDiffOn {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b : ℝ}
    {g : ℝ × E → F} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω)) (v : ℝ × E) :
    ContDiffOn ℝ ∞ (wall_D a b Ω g v) (Ioo a b ×ˢ closure Ω) :=
  (hg.fderivWithin (wall_uniqueDiffOn_cyl hΩ a b) (by simp)).clm_apply contDiffOn_const

theorem wall_cyl_mem_nhds {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ} {x : E}
    (ht : t ∈ Ioo a b) (hx : x ∈ Ω) : Ioo a b ×ˢ closure Ω ∈ 𝓝 (t, x) :=
  prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)

theorem wall_differentiableAt {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ} {x : E}
    {g : ℝ × E → F} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) (hx : x ∈ Ω) : DifferentiableAt ℝ g (t, x) :=
  (hg.contDiffAt (wall_cyl_mem_nhds hΩ ht hx)).differentiableAt (by simp)

theorem wall_hasFDerivAt_slice {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ} {x : E}
    {g : ℝ × E → F} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) (hx : x ∈ Ω) :
    HasFDerivAt (fun y => g (t, y)) ((fderiv ℝ g (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
  (wall_differentiableAt hΩ hg ht hx).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)

theorem wall_D_space {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ} {x : E}
    {g : ℝ × E → F} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) (hx : x ∈ Ω) (v : E) :
    wall_D a b Ω g (0, v) (t, x) = fderiv ℝ (fun y => g (t, y)) x v := by
  rw [wall_D, fderivWithin_of_mem_nhds (wall_cyl_mem_nhds hΩ ht hx),
    (wall_hasFDerivAt_slice hΩ hg ht hx).fderiv]
  simp

theorem wall_D_time {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ} {x : E}
    {g : ℝ × E → F} (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) (hx : x ∈ Ω) :
    HasDerivAt (fun s => g (s, x)) (wall_D a b Ω g (1, 0) (t, x)) t := by
  rw [wall_D, fderivWithin_of_mem_nhds (wall_cyl_mem_nhds hΩ ht hx)]
  have h := (wall_differentiableAt hΩ hg ht hx).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h

end NoSlip
