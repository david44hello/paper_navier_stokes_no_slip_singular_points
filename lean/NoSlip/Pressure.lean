-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.Pressure.Potential

/-!
# The pressure

A field that is smooth up to the wall and orthogonal to all solenoidal test fields is the
gradient of a function that is smooth up to the wall, also jointly with time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The closed domain has unique derivatives, also at the wall. -/
theorem uniqueDiffOn_closure {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    UniqueDiffOn ℝ (closure Ω) :=
  pressure_uniqueDiffOn_closure hΩ

/-- The potential extended to the wall agrees near each point of the closed domain with the
local formula. -/
theorem pressure_extend_eq {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {b : ℝ}
    {g : ℝ → E → E} (hg : ContDiffOn ℝ ∞ (fun z : ℝ × E => g z.1 z.2) (Ioc 0 b ×ˢ closure Ω))
    {t : ℝ} (ht : t ∈ Ioc 0 b)
    (horth : ∀ φ, IsTestField Ω φ → ∫ x in Ω, inner ℝ (g t x) (φ x) = 0)
    {a x₀ x₁ : E} {r : ℝ} (ha : a ∈ Ω) (hx₀ : x₀ ∈ closure Ω) (h : pressure_Sees Ω x₀ x₁ r)
    {x : E} (hx : x ∈ closure Ω ∩ ball x₀ r) :
    extendFrom Ω (pressure_pot Ω g a t) x = pressure_pot Ω g a t x₁ + pressure_seg (g t) x₁ x := by
  have hslice : ContinuousOn (g t) (closure Ω) :=
    hg.continuousOn.comp (f := fun x => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
  have hloc : ContinuousOn (fun x => pressure_pot Ω g a t x₁ + pressure_seg (g t) x₁ x)
      (closure Ω ∩ ball x₀ r) :=
    (pressure_local_contDiffOn hΩ hg ha hx₀ h).continuousOn.comp (f := fun x => (t, x))
      (by fun_prop) fun x hx => ⟨ht, hx⟩
  refine extendFrom_eq hx.1 ?_
  have h1 : Tendsto (fun x => pressure_pot Ω g a t x₁ + pressure_seg (g t) x₁ x)
      (𝓝[Ω ∩ ball x₀ r] x) (𝓝 (pressure_pot Ω g a t x₁ + pressure_seg (g t) x₁ x)) :=
    (hloc x hx).mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ subset_closure))
  rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx.2))] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx.2)] with y hy hyb
  exact (pressure_pot_seg hΩ.isOpen hΩ.isConnected hΩ.isBounded hslice horth ha
    (pressure_sees_segment h ⟨hy, hyb⟩)).symm

/-- In the domain the extension is the potential itself. -/
theorem pressure_extend_eq_pot {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {b : ℝ}
    {g : ℝ → E → E} (hg : ContDiffOn ℝ ∞ (fun z : ℝ × E => g z.1 z.2) (Ioc 0 b ×ˢ closure Ω))
    {t : ℝ} (ht : t ∈ Ioc 0 b)
    (horth : ∀ φ, IsTestField Ω φ → ∫ x in Ω, inner ℝ (g t x) (φ x) = 0)
    {a x : E} (ha : a ∈ Ω) (hx : x ∈ Ω) :
    extendFrom Ω (pressure_pot Ω g a t) x = pressure_pot Ω g a t x := by
  have hslice : ContinuousOn (g t) (closure Ω) :=
    hg.continuousOn.comp (f := fun x => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
  obtain ⟨x₁, r, h⟩ := pressure_exists_sees hΩ (subset_closure hx)
  rw [pressure_extend_eq hΩ hg ht horth ha (subset_closure hx) h
    ⟨subset_closure hx, mem_ball_self h.1⟩]
  exact (pressure_pot_seg hΩ.isOpen hΩ.isConnected hΩ.isBounded hslice horth ha
    (pressure_sees_segment h ⟨hx, mem_ball_self h.1⟩)).symm

/-- A smooth field orthogonal to the solenoidal test fields at each time is the gradient of a
smooth pressure. -/
theorem exists_smooth_pressure {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {b : ℝ} (hb : 0 < b)
    {g : ℝ → E → E} (hg : ContDiffOn ℝ ∞ (fun z : ℝ × E => g z.1 z.2) (Ioc 0 b ×ˢ closure Ω))
    (horth : ∀ t ∈ Ioc 0 b, ∀ φ, IsTestField Ω φ → ∫ x in Ω, inner ℝ (g t x) (φ x) = 0) :
    ∃ p : ℝ → E → ℝ, ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioc 0 b ×ˢ closure Ω) ∧
      ∀ t ∈ Ioc 0 b, ∀ x ∈ Ω, gradient (p t) x = g t x := by
  have _ := hb
  obtain ⟨a, ha⟩ := hΩ.isConnected.nonempty
  refine ⟨fun t => extendFrom Ω (pressure_pot Ω g a t), ?_, ?_⟩
  · rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
    obtain ⟨x₁, r, h⟩ := pressure_exists_sees hΩ hx₀
    have h1 := pressure_local_contDiffOn hΩ hg ha hx₀ h (t₀, x₀)
      ⟨ht₀, hx₀, mem_ball_self h.1⟩
    have h2 : ContDiffWithinAt ℝ ∞ (fun z : ℝ × E => extendFrom Ω (pressure_pot Ω g a z.1) z.2)
        (Ioc 0 b ×ˢ (closure Ω ∩ ball x₀ r)) (t₀, x₀) :=
      h1.congr (fun z hz => pressure_extend_eq hΩ hg hz.1 (horth _ hz.1) ha hx₀ h hz.2)
        (pressure_extend_eq hΩ hg ht₀ (horth _ ht₀) ha hx₀ h ⟨hx₀, mem_ball_self h.1⟩)
    refine h2.mono_of_mem_nhdsWithin ?_
    have h3 : (univ : Set ℝ) ×ˢ ball x₀ r ∈ 𝓝 (t₀, x₀) :=
      prod_mem_nhds univ_mem (ball_mem_nhds x₀ h.1)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h3] with z hz hzb
    exact ⟨hz.1, hz.2, hzb.2⟩
  · intro t ht x hx
    have hslice : ContinuousOn (g t) (closure Ω) :=
      hg.continuousOn.comp (f := fun x => (t, x)) (by fun_prop) fun x hx => ⟨ht, hx⟩
    have hcont : ∀ᶠ y in 𝓝 x, ContinuousAt (g t) y := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact (hslice.mono subset_closure).continuousAt (hΩ.isOpen.mem_nhds hy)
    have h1 : HasGradientAt (fun y => pressure_pot Ω g a t x + pressure_seg (g t) x y) (g t x) x :=
      (pressure_seg_hasGradientAt hcont).const_add _
    refine HasGradientAt.gradient (h1.congr_of_eventuallyEq ?_)
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ.isOpen x hx
    filter_upwards [ball_mem_nhds x hr] with y hy
    rw [pressure_extend_eq_pot hΩ hg ht (horth t ht) ha (hrΩ hy)]
    exact pressure_pot_seg hΩ.isOpen hΩ.isConnected hΩ.isBounded hslice (horth t ht) ha
      (((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans hrΩ)

end NoSlip
