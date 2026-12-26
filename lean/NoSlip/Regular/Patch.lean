-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Gluing classical solutions on growing time intervals

Smooth solutions on `(0,b]` for every `b < 1` with the same velocity almost everywhere form
one smooth solution on `(0,1)`. The pressures are normalized at one point of the domain.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The gradient depends only on the values near the point. -/
theorem regular_grad_congr {u v : E → E} {x : E} (h : u =ᶠ[𝓝 x] v) : grad u x = grad v x := by
  simp only [grad, h.fderiv_eq]

/-- The divergence depends only on the values near the point. -/
theorem regular_divg_congr {u v : E → E} {x : E} (h : u =ᶠ[𝓝 x] v) : divg u x = divg v x := by
  simp only [divg, h.fderiv_eq]

/-- The transport term depends only on the values near the point. -/
theorem regular_adv_congr {u v : E → E} {x : E} (h : u =ᶠ[𝓝 x] v) : adv u u x = adv v v x := by
  simp only [adv, h.fderiv_eq, h.eq_of_nhds]

/-- The Laplacian depends only on the values near the point. -/
theorem regular_lap_congr {u v : E → E} {x : E} (h : u =ᶠ[𝓝 x] v) : lap u x = lap v x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun y => fderiv ℝ u y (ee i)) =ᶠ[𝓝 x] fun y => fderiv ℝ v y (ee i) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  rw [h1.fderiv_eq]

/-- A classical solution for the times `0 < t ≤ b` whose velocity is `v t` almost everywhere. -/
structure regular_Piece (Ω : Set E) (v : ℝ → E → E) (b : ℝ) (u : ℝ → E → E)
    (p : ℝ → E → ℝ) : Prop where
  smooth_u : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioc 0 b ×ˢ closure Ω)
  smooth_p : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioc 0 b ×ˢ closure Ω)
  momentum : ∀ t ∈ Ioo 0 b, ∀ x ∈ Ω,
    deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x + gradient (p t) x = 0
  div_free : ∀ t ∈ Ioc 0 b, ∀ x ∈ Ω, divg (u t) x = 0
  no_slip : ∀ t ∈ Ioc 0 b, ∀ x ∈ frontier Ω, u t x = 0
  ae_eq : ∀ t ∈ Ioc 0 b, v t =ᵐ[volume.restrict Ω] u t

/-- A function that is smooth in time and space is smooth in space. -/
theorem regular_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    {I : Set ℝ} {A : Set E} (hf : ContDiffOn ℝ ∞ (fun z : ℝ × E => f z.1 z.2) (I ×ˢ A)) {t : ℝ}
    (ht : t ∈ I) : ContDiffOn ℝ ∞ (f t) A :=
  hf.comp (f := fun x : E => (t, x)) (contDiff_prodMk_right t).contDiffOn
    fun _ hx => ⟨ht, hx⟩

/-- The velocities of two pieces agree on the closed domain. -/
theorem regular_velocity_eq {Ω : Set E} (hΩ : IsOpen Ω) {v : ℝ → E → E} {b b' : ℝ}
    {u u' : ℝ → E → E} {p p' : ℝ → E → ℝ} (h : regular_Piece Ω v b u p)
    (h' : regular_Piece Ω v b' u' p') {t : ℝ} (ht : t ∈ Ioc 0 b) (ht' : t ∈ Ioc 0 b') :
    EqOn (u t) (u' t) (closure Ω) := by
  have hc := (regular_slice h.smooth_u ht).continuousOn
  have hc' := (regular_slice h'.smooth_u ht').continuousOn
  have hin : EqOn (u t) (u' t) Ω :=
    Measure.eqOn_open_of_ae_eq ((h.ae_eq t ht).symm.trans (h'.ae_eq t ht')) hΩ
      (hc.mono subset_closure) (hc'.mono subset_closure)
  exact hin.of_subset_closure hc hc' subset_closure subset_rfl

/-- The pressures of two pieces have the same derivative in the domain. -/
theorem regular_fderiv_pressure_eq {Ω : Set E} (hΩ : IsOpen Ω) {v : ℝ → E → E} {b b' : ℝ}
    {u u' : ℝ → E → E} {p p' : ℝ → E → ℝ} (h : regular_Piece Ω v b u p)
    (h' : regular_Piece Ω v b' u' p') {t : ℝ} (ht : t ∈ Ioo 0 b) (ht' : t ∈ Ioo 0 b') {x : E}
    (hx : x ∈ Ω) : fderiv ℝ (p t) x = fderiv ℝ (p' t) x := by
  have hu : u t =ᶠ[𝓝 x] u' t := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact regular_velocity_eq hΩ h h' (Ioo_subset_Ioc_self ht) (Ioo_subset_Ioc_self ht')
      (subset_closure hy)
  have hs : (fun s => u s x) =ᶠ[𝓝 t] fun s => u' s x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, Ioo_mem_nhds ht'.1 ht'.2] with s h1 h2
    exact regular_velocity_eq hΩ h h' (Ioo_subset_Ioc_self h1) (Ioo_subset_Ioc_self h2)
      (subset_closure hx)
  have h1 := h.momentum t ht x hx
  have h2 := h'.momentum t ht' x hx
  rw [hs.deriv_eq, regular_adv_congr hu, regular_lap_congr hu] at h1
  have h3 : gradient (p t) x = gradient (p' t) x := add_left_cancel (h1.trans h2.symm)
  exact (InnerProductSpace.toDual ℝ E).symm.injective h3

/-- The pressures of two pieces agree on the closed domain up to a function of time. -/
theorem regular_pressure_eq {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {v : ℝ → E → E} {b b' : ℝ} {u u' : ℝ → E → E} {p p' : ℝ → E → ℝ}
    (h : regular_Piece Ω v b u p) (h' : regular_Piece Ω v b' u' p') {t : ℝ} (ht : t ∈ Ioo 0 b)
    (ht' : t ∈ Ioo 0 b') {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    EqOn (fun x => p t x - p t x₀) (fun x => p' t x - p' t x₀) (closure Ω) := by
  have hs := regular_slice h.smooth_p (Ioo_subset_Ioc_self ht)
  have hs' := regular_slice h'.smooth_p (Ioo_subset_Ioc_self ht')
  have hd : DifferentiableOn ℝ (p t) Ω := (hs.mono subset_closure).differentiableOn (by simp)
  have hd' : DifferentiableOn ℝ (p' t) Ω := (hs'.mono subset_closure).differentiableOn (by simp)
  have hin : EqOn (fun x => p t x - p t x₀) (fun x => p' t x - p' t x₀) Ω := by
    refine hΩ.eqOn_of_fderiv_eq (𝕜 := ℝ) hΩc (hd.sub_const _) (hd'.sub_const _) (fun x hx => ?_)
      hx₀ (by simp)
    rw [fderiv_sub_const, fderiv_sub_const]
    exact regular_fderiv_pressure_eq hΩ h h' ht ht' hx
  exact hin.of_subset_closure (hs.continuousOn.sub continuousOn_const)
    (hs'.continuousOn.sub continuousOn_const) subset_closure subset_rfl

/-- A function that agrees with a smooth function for the times before `b` is smooth there. -/
theorem regular_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℝ × E → F}
    {A : Set E} {b : ℝ} (hg : ContDiffOn ℝ ∞ g (Ioc 0 b ×ˢ A)) {z : ℝ × E}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ A) (hzb : z.1 < b)
    (he : ∀ t ∈ Ioo 0 b, ∀ x ∈ A, f (t, x) = g (t, x)) :
    ContDiffWithinAt ℝ ∞ f (Ioo (0 : ℝ) 1 ×ˢ A) z := by
  have hnhds : Iio b ×ˢ (univ : Set E) ∈ 𝓝 z := prod_mem_nhds (Iio_mem_nhds hzb) univ_mem
  have hmem : Ioc 0 b ×ˢ A ∈ 𝓝[Ioo (0 : ℝ) 1 ×ˢ A] z := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨_, hnhds, ?_⟩
    rintro ⟨t, x⟩ ⟨h1, h2⟩
    exact ⟨⟨h2.1.1, h1.1.le⟩, h2.2⟩
  refine ((hg z ⟨⟨hz.1.1, hzb.le⟩, hz.2⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
    ?_ (he z.1 ⟨hz.1.1, hzb⟩ z.2 hz.2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with y h1 h2
  exact he y.1 ⟨h2.1.1, h1.1⟩ y.2 h2.2

/-- Pieces on all intervals `(0,b]` with `b < 1` form one solution on `(0,1)`. -/
theorem regular_glue {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) {v : ℝ → E → E}
    (h : ∀ b ∈ Ioo (0 : ℝ) 1, ∃ u p, regular_Piece Ω v b u p) :
    ∃ (u : ℝ → E → E) (p : ℝ → E → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo 0 1 ×ˢ closure Ω) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo 0 1 ×ˢ closure Ω) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω,
        deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x + gradient (p t) x = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, divg (u t) x = 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ frontier Ω, u t x = 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, v t =ᵐ[volume.restrict Ω] u t := by
  obtain ⟨x₀, hx₀⟩ := hΩc.nonempty
  choose! u p hup using h
  have hB : ∀ t ∈ Ioo (0 : ℝ) 1, (1 + t) / 2 ∈ Ioo (0 : ℝ) 1 ∧ t < (1 + t) / 2 := by
    intro t ht
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.2]⟩
  have hU : ∀ b ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 b,
      EqOn (u ((1 + t) / 2) t) (u b t) (closure Ω) := by
    intro b hb t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hb.2⟩
    exact regular_velocity_eq hΩ (hup _ (hB t ht1).1) (hup b hb) ⟨ht.1, (hB t ht1).2.le⟩
      ⟨ht.1, ht.2.le⟩
  have hP : ∀ b ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 b,
      EqOn (fun x => p ((1 + t) / 2) t x - p ((1 + t) / 2) t x₀) (fun x => p b t x - p b t x₀)
        (closure Ω) := by
    intro b hb t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hb.2⟩
    exact regular_pressure_eq hΩ hΩc.isPreconnected (hup _ (hB t ht1).1) (hup b hb)
      ⟨ht.1, (hB t ht1).2⟩ ht hx₀
  refine ⟨fun t => u ((1 + t) / 2) t, fun t x => p ((1 + t) / 2) t x - p ((1 + t) / 2) t x₀,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hb, hzb⟩ := hB z.1 hz.1
    exact regular_local (hup _ hb).smooth_u hz hzb fun t ht x hx => hU _ hb t ht hx
  · intro z hz
    obtain ⟨hb, hzb⟩ := hB z.1 hz.1
    have hs : ContDiffOn ℝ ∞ (fun y : ℝ × E => p ((1 + z.1) / 2) y.1 y.2
        - p ((1 + z.1) / 2) y.1 x₀) (Ioc 0 ((1 + z.1) / 2) ×ˢ closure Ω) := by
      refine (hup _ hb).smooth_p.sub ?_
      exact (hup _ hb).smooth_p.comp (f := fun y : ℝ × E => (y.1, x₀))
        (contDiff_fst.prodMk contDiff_const).contDiffOn
        fun y hy => ⟨hy.1, subset_closure hx₀⟩
    exact regular_local hs hz hzb fun t ht x hx => hP _ hb t ht hx
  · intro t ht x hx
    obtain ⟨hb, htb⟩ := hB t ht
    have ht' : t ∈ Ioo 0 ((1 + t) / 2) := ⟨ht.1, htb⟩
    have hs : (fun s => u ((1 + s) / 2) s x) =ᶠ[𝓝 t] fun s => u ((1 + t) / 2) s x := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      exact hU _ hb s hs (subset_closure hx)
    have hg : gradient (fun x => p ((1 + t) / 2) t x - p ((1 + t) / 2) t x₀) x
        = gradient (p ((1 + t) / 2) t) x := by
      simp only [gradient, fderiv_sub_const]
    rw [hs.deriv_eq, hg]
    exact (hup _ hb).momentum t ht' x hx
  · intro t ht x hx
    obtain ⟨hb, htb⟩ := hB t ht
    exact (hup _ hb).div_free t ⟨ht.1, htb.le⟩ x hx
  · intro t ht x hx
    obtain ⟨hb, htb⟩ := hB t ht
    exact (hup _ hb).no_slip t ⟨ht.1, htb.le⟩ x hx
  · intro t ht
    obtain ⟨hb, htb⟩ := hB t ht
    exact (hup _ hb).ae_eq t ⟨ht.1, htb.le⟩

end NoSlip
