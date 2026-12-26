-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Smoothness.Space

/-!
# The weak gradient of a smooth velocity

If the velocity of an element of the energy space is smooth in the domain, then the element is
the classical gradient there, and the velocity is solenoidal.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The partial derivatives of a field that is smooth on an open set are continuous there. -/
theorem smoothness_continuousOn_partial {Ω : Set E} (hΩ : IsOpen Ω) {u : E → E}
    (hu : ContDiffOn ℝ ∞ u Ω) (e : E) : ContinuousOn (fun x => fderiv ℝ u x e) Ω :=
  (hu.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const

/-- Integration by parts in an open set against a smooth field with compact support there. -/
theorem smoothness_parts_open {Ω : Set E} (hΩ : IsOpen Ω) {u η : E → E} (hu : ContDiffOn ℝ ∞ u Ω)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ω) (e : E) :
    ∫ x, inner ℝ (fderiv ℝ u x e) (η x) = - ∫ x, inner ℝ (u x) (fderiv ℝ η x e) := by
  have hη' : HasCompactSupport fun x => fderiv ℝ η x e := hc.fderiv_apply ℝ e
  have hs' : tsupport (fun x => fderiv ℝ η x e) ⊆ Ω := (tsupport_fderiv_apply_subset ℝ e).trans hs
  -- replace `u` by zero off the domain, where nothing is assumed
  set v : E → E := Ω.indicator u with hv
  have hvu : ∀ x ∈ Ω, v =ᶠ[𝓝 x] u := by
    intro x hx
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [hv, indicator_of_mem hy]
  have hvc : ContDiffOn ℝ ∞ v Ω := hu.congr fun x hx => by rw [hv, indicator_of_mem hx]
  -- all points of the closed support of `η` lie in the domain
  have h := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E)) (f := v) (g := η) (f' := fderiv ℝ v) (g' := fderiv ℝ η) (v := e)
    (B := smoothness_inner)
    (smoothness_integrable_bilin hΩ _ (smoothness_continuousOn_partial hΩ hvc e) hη.continuous hc hs)
    (smoothness_integrable_bilin hΩ _ hvc.continuousOn
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const) hη' hs')
    (smoothness_integrable_bilin hΩ _ hvc.continuousOn hη.continuous hc hs)
    (fun x hx => ((hvc.contDiffAt (hΩ.mem_nhds (hs hx))).differentiableAt (by simp)).hasFDerivAt)
    (fun x _ => (hη.differentiable (by simp) x).hasFDerivAt)
  simp only [smoothness_inner_apply] at h
  have e1 : ∫ x, inner ℝ (u x) (fderiv ℝ η x e) = ∫ x, inner ℝ (v x) (fderiv ℝ η x e) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω
    · simp only [(hvu x hx).eq_of_nhds]
    · have : fderiv ℝ η x e = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ η x e) fun h => hx (hs' h)
      simp only [this, inner_zero_right]
  have e2 : ∫ x, inner ℝ (fderiv ℝ u x e) (η x) = ∫ x, inner ℝ (fderiv ℝ v x e) (η x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω
    · simp only [(hvu x hx).fderiv_eq]
    · have : η x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
      simp only [this, inner_zero_right]
  rw [e1, e2, h, neg_neg]

/-- An element of the energy space is the classical gradient where its velocity is smooth. -/
theorem smoothness_classical_grad {Ω : Set E} (hΩ : IsOpen Ω) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {g : L2G} (hg : g ∈ Xs Ω) {u : E → E} (hu : ContDiffOn ℝ ∞ u Ω)
    (hae : ⇑(vel g) =ᵐ[volume.restrict Ω] u) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → g x = grad u x := by
  have hae' := (ae_restrict_iff' hΩ.measurableSet).1 hae
  have hmain : ∀ i, ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → g x i - fderiv ℝ u x (ee i) = 0 := by
    intro i
    have hgi : LocallyIntegrable (fun x => g x i) (volume : Measure E) := by
      have h1 : MemLp (fun x => g x i) 2 (volume : Measure E) :=
        (PiLp.proj 2 (fun _ : Fin 3 => E) i : G →L[ℝ] E).comp_memLp' (Lp.memLp g)
      exact h1.locallyIntegrable (by norm_num)
    have hli : LocallyIntegrableOn (fun x => g x i - fderiv ℝ u x (ee i)) Ω
        (volume : Measure E) :=
      (hgi.locallyIntegrableOn Ω).sub
        ((smoothness_continuousOn_partial hΩ hu (ee i)).locallyIntegrableOn hΩ.measurableSet)
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hli fun ψ hψ hψc hψs => ?_
    have i1 : Integrable (fun x => ψ x • g x i) (volume : Measure E) :=
      hgi.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    have i2 : Integrable (fun x => ψ x • fderiv ℝ u x (ee i)) (volume : Measure E) :=
      smoothness_integrable_bilin hΩ (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
        (smoothness_continuousOn_partial hΩ hu (ee i)) hψ.continuous hψc hψs
    simp only [smul_sub]
    rw [integral_sub i1 i2, sub_eq_zero]
    refine ext_inner_left ℝ fun a => ?_
    rw [← integral_inner i1 a, ← integral_inner i2 a]
    set η : E → E := fun x => ψ x • a with hη
    have hηs : ContDiff ℝ ∞ η := hψ.smul contDiff_const
    have hηsub : tsupport η ⊆ tsupport ψ := tsupport_smul_subset_left ψ fun _ => a
    have hηc : HasCompactSupport η := hψc.smul_right
    have e1 : ∫ x, inner ℝ a (ψ x • g x i) = ∫ x, inner ℝ (g x i) (η x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hη, inner_smul_right, real_inner_comm a]
    have e2 : ∫ x, inner ℝ a (ψ x • fderiv ℝ u x (ee i))
        = ∫ x, inner ℝ (fderiv ℝ u x (ee i)) (η x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hη, inner_smul_right, real_inner_comm a]
    rw [e1, e2, smoothness_weak_grad hvel hg i hηs hηc,
      smoothness_parts_open hΩ hu hηs hηc (hηsub.trans hψs) (ee i)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae'] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx hxΩ]
    · have : fderiv ℝ η x (ee i) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun x => fderiv ℝ η x (ee i)) fun h =>
          hxΩ (hψs (hηsub (tsupport_fderiv_apply_subset ℝ (ee i) h)))
      rw [this, inner_zero_right, inner_zero_right]
  filter_upwards [ae_all_iff.2 hmain] with x hx hxΩ
  ext i : 1
  rw [smoothness_grad_apply]
  exact sub_eq_zero.1 (hx i hxΩ)

/-- A smooth velocity of an element of the energy space is solenoidal. -/
theorem smoothness_divg {Ω : Set E} (hΩ : IsOpen Ω) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {g : L2G} (hg : g ∈ Xs Ω) {u : E → E} (hu : ContDiffOn ℝ ∞ u Ω)
    (hae : ⇑(vel g) =ᵐ[volume.restrict Ω] u) : ∀ x ∈ Ω, divg u x = 0 := by
  have hc : ContinuousOn (divg u) Ω := by
    unfold divg
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (PiLp.continuous_apply 2 _ i).comp_continuousOn
      (smoothness_continuousOn_partial hΩ hu (ee i))
  have h0 : divg u =ᵐ[volume.restrict Ω] fun _ => 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [smoothness_classical_grad hΩ hvel hg hu hae, smoothness_trace hvel hg]
      with x h1 h2 hx
    rw [h1 hx] at h2
    exact h2
  exact fun x hx => Measure.eqOn_open_of_ae_eq h0 hΩ hc continuousOn_const hx

end NoSlip
