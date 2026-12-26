-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Parts.Basic

/-!
# Integration by parts on a smooth bounded domain

The class of functions with bounded values and bounded first derivatives in the open domain is
closed under products. For such functions, one of which tends to zero at the boundary, partial
integration has no boundary term.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Differentiable in the open set, with bounded values and a bounded derivative. -/
structure parts_Tame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set E)
    (f : E → F) : Prop where
  diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x
  bdd : ∃ M : ℝ, ∀ x ∈ Ω, ‖f x‖ ≤ M
  bdd' : ∃ M : ℝ, ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ M

/-- The function tends to zero at every boundary point. -/
def parts_Vanish {F : Type*} [NormedAddCommGroup F] (Ω : Set E) (f : E → F) : Prop :=
  ∀ x ∈ frontier Ω, Tendsto f (𝓝[Ω] x) (𝓝 0)

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E}

theorem parts_isCompact_closure (hΩ : IsSmoothBoundedDomain Ω) : IsCompact (closure Ω) :=
  hΩ.isBounded.isCompact_closure

theorem parts_volume_lt_top (hΩ : IsSmoothBoundedDomain Ω) : volume Ω < ⊤ :=
  hΩ.isBounded.measure_lt_top

/-- Functions that are `C^1` on the closed domain are tame. -/
theorem parts_tame_of_contDiffOn (hΩ : IsSmoothBoundedDomain Ω) {f : E → F}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) : parts_Tame Ω f := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · exact (hf.contDiffAt (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)).differentiableAt
      one_ne_zero
  · obtain ⟨M, hM⟩ := (parts_isCompact_closure hΩ).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun x hx => hM x (subset_closure hx)⟩
  · obtain ⟨M, hM⟩ := parts_bounded_iteratedFDeriv (n := 1) (parts_isCompact_closure hΩ) hΩ.isOpen
      subset_closure (by exact_mod_cast hf)
    refine ⟨M, fun x hx => ?_⟩
    rw [← norm_iteratedFDeriv_one]; exact hM x hx

/-- The partial derivatives of functions that are `C^2` on the closed domain are tame. -/
theorem parts_tame_partial (hΩ : IsSmoothBoundedDomain Ω) {f : E → F}
    (hf : ContDiffOn ℝ 2 f (closure Ω)) (v : E) : parts_Tame Ω (fun x => fderiv ℝ f x v) := by
  have h1 := parts_tame_of_contDiffOn hΩ (hf.of_le one_le_two)
  have hd : ∀ x ∈ Ω, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx =>
    ((hf.contDiffAt (mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  refine ⟨fun x hx => (hd x hx).clm_apply (differentiableAt_const v), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := h1.bdd'
    exact ⟨M * ‖v‖, fun x hx => ((fderiv ℝ f x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))⟩
  · obtain ⟨M, hM⟩ := parts_bounded_iteratedFDeriv (n := 2) (parts_isCompact_closure hΩ) hΩ.isOpen
      subset_closure (by exact_mod_cast hf)
    refine ⟨M * ‖v‖, fun x hx => ?_⟩
    have h2 : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hM x hx
    have hM0 : 0 ≤ M := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) h2
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 (norm_nonneg _)) fun w => ?_
    rw [fderiv_clm_apply (hd x hx) (differentiableAt_const v)]
    simp only [fderiv_fun_const, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    calc ‖fderiv ℝ (fderiv ℝ f) x w v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x w‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * ‖w‖) * ‖v‖ := by
          gcongr
          exact ((fderiv ℝ (fderiv ℝ f) x).le_opNorm w).trans (by gcongr)
      _ = M * ‖v‖ * ‖w‖ := by ring

omit [NormedSpace ℝ F] in
/-- A continuous function on the closed domain that is zero on the boundary tends to zero
there. -/
theorem parts_vanish_of_continuousOn {f : E → F} (hf : ContinuousOn f (closure Ω))
    (h0 : ∀ x ∈ frontier Ω, f x = 0) : parts_Vanish Ω f := fun x hx => by
  have h := (hf x (frontier_subset_closure hx)).mono subset_closure
  rw [ContinuousWithinAt, h0 x hx] at h
  exact h

omit [NormedSpace ℝ F] in
/-- Bounded measurable functions on the domain are integrable. -/
theorem parts_integrableOn (hΩ : IsSmoothBoundedDomain Ω) {f : E → F}
    (hm : AEStronglyMeasurable f (volume.restrict Ω)) (hb : ∃ M : ℝ, ∀ x ∈ Ω, ‖f x‖ ≤ M) :
    IntegrableOn f Ω := by
  obtain ⟨M, hM⟩ := hb
  exact IntegrableOn.of_bound (parts_volume_lt_top hΩ) hm M
    (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet hM)

namespace parts_Tame

theorem continuousOn {f : E → F} (hf : parts_Tame Ω f) : ContinuousOn f Ω :=
  fun x hx => (hf.diff x hx).continuousAt.continuousWithinAt

theorem integrableOn (hΩ : IsSmoothBoundedDomain Ω) {f : E → F} (hf : parts_Tame Ω f) :
    IntegrableOn f Ω :=
  parts_integrableOn hΩ (hf.continuousOn.aestronglyMeasurable hΩ.isOpen.measurableSet) hf.bdd

theorem bdd_partial {f : E → F} (hf : parts_Tame Ω f) (v : E) :
    ∃ M : ℝ, ∀ x ∈ Ω, ‖fderiv ℝ f x v‖ ≤ M := by
  obtain ⟨M, hM⟩ := hf.bdd'
  exact ⟨M * ‖v‖, fun x hx => ((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))⟩

theorem integrableOn_partial [CompleteSpace F] [SecondCountableTopology F]
    (hΩ : IsSmoothBoundedDomain Ω) {f : E → F} (hf : parts_Tame Ω f) (v : E) :
    IntegrableOn (fun x => fderiv ℝ f x v) Ω := by
  borelize F
  exact parts_integrableOn hΩ (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
    (hf.bdd_partial v)

/-- Inner products of tame functions are tame. -/
theorem inner_tame {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : E → H}
    (hf : parts_Tame Ω f) (hg : parts_Tame Ω g) :
    parts_Tame Ω (fun x => inner ℝ (f x) (g x)) := by
  obtain ⟨A, hA⟩ := hf.bdd
  obtain ⟨A', hA'⟩ := hf.bdd'
  obtain ⟨B, hB⟩ := hg.bdd
  obtain ⟨B', hB'⟩ := hg.bdd'
  refine ⟨fun x hx => (hf.diff x hx).inner ℝ (hg.diff x hx), ⟨A * B, fun x hx => ?_⟩,
    ⟨A * B' + A' * B, fun x hx => ?_⟩⟩
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul (hA x hx) (hB x hx) (norm_nonneg _)
      ((norm_nonneg _).trans (hA x hx)))
  · have hA0 := (norm_nonneg _).trans (hA x hx)
    have hA0' := (norm_nonneg _).trans (hA' x hx)
    have hB0 := (norm_nonneg _).trans (hB x hx)
    have hB0' := (norm_nonneg _).trans (hB' x hx)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_inner_apply ℝ (hf.diff x hx) (hg.diff x hx)]
    calc ‖inner ℝ (f x) (fderiv ℝ g x v) + inner ℝ (fderiv ℝ f x v) (g x)‖
        ≤ ‖f x‖ * ‖fderiv ℝ g x v‖ + ‖fderiv ℝ f x v‖ * ‖g x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      _ ≤ A * (B' * ‖v‖) + (A' * ‖v‖) * B := by
          have h1 := (fderiv ℝ g x).le_of_opNorm_le (hB' x hx) v
          have h2 := (fderiv ℝ f x).le_of_opNorm_le (hA' x hx) v
          exact add_le_add (mul_le_mul (hA x hx) h1 (norm_nonneg _) hA0)
            (mul_le_mul h2 (hB x hx) (norm_nonneg _) (by positivity))
      _ = (A * B' + A' * B) * ‖v‖ := by ring

/-- Products of tame real functions are tame. -/
theorem mul {f g : E → ℝ} (hf : parts_Tame Ω f) (hg : parts_Tame Ω g) :
    parts_Tame Ω (fun x => f x * g x) := by
  have h := hg.inner_tame hf
  simpa [mul_comm] using h

/-- Images of tame functions under continuous linear maps are tame. -/
theorem clm {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E → F}
    (hf : parts_Tame Ω f) (L : F →L[ℝ] F') : parts_Tame Ω (fun x => L (f x)) := by
  obtain ⟨A, hA⟩ := hf.bdd
  obtain ⟨A', hA'⟩ := hf.bdd'
  refine ⟨fun x hx => L.differentiableAt.comp x (hf.diff x hx), ⟨‖L‖ * A, fun x hx => ?_⟩,
    ⟨‖L‖ * A', fun x hx => ?_⟩⟩
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hA x hx) (norm_nonneg _))
  · have h : fderiv ℝ (fun x => L (f x)) x = L.comp (fderiv ℝ f x) :=
      (L.hasFDerivAt.comp x (hf.diff x hx).hasFDerivAt).fderiv
    rw [h]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hA' x hx) (norm_nonneg _))

end parts_Tame

/-- An inner product vanishes at the boundary if one factor does and the other is bounded. -/
theorem parts_Vanish.inner_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : E → H} (hf : parts_Vanish Ω f) (hg : ∃ M : ℝ, ∀ x ∈ Ω, ‖g x‖ ≤ M) :
    parts_Vanish Ω (fun x => inner ℝ (f x) (g x)) := fun x hx => by
  obtain ⟨M, hM⟩ := hg
  have h1 : Tendsto (fun y => ‖f y‖ * M) (𝓝[Ω] x) (𝓝 0) := by
    simpa using (hf x hx).norm.mul_const M
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM y hy) (norm_nonneg _))

end General

variable {Ω : Set E}

/-- The zero extension of a tame function that vanishes at the boundary is Lipschitz. -/
theorem parts_Tame.lipschitz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΩ : IsSmoothBoundedDomain Ω) {f : E → F} (hf : parts_Tame Ω f) (h0 : parts_Vanish Ω f) :
    ∃ K : ℝ≥0, LipschitzWith K (Ω.indicator f) := by
  obtain ⟨M, hM⟩ := hf.bdd'
  exact ⟨_, parts_lipschitz_extension hΩ.isOpen hf.diff hM h0⟩

/-- Almost everywhere, the line derivative of the zero extension is the zero extension of the
derivative. -/
theorem parts_lineDeriv_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hΩ : IsSmoothBoundedDomain Ω) {f : E → F} (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x) (v : E) :
    ∀ᵐ x, lineDeriv ℝ (Ω.indicator f) x v = Ω.indicator (fun x => fderiv ℝ f x v) x := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (parts_volume_frontier hΩ)] with x hx
  by_cases hxΩ : x ∈ Ω
  · have h : Ω.indicator f =ᶠ[𝓝 x] f := by
      filter_upwards [hΩ.isOpen.mem_nhds hxΩ] with y hy using indicator_of_mem hy f
    rw [h.lineDeriv_eq, (hf x hxΩ).lineDeriv_eq_fderiv, indicator_of_mem hxΩ]
  · have hxc : x ∉ closure Ω := fun hc => hx (by rw [hΩ.isOpen.frontier_eq]; exact ⟨hc, hxΩ⟩)
    have h : Ω.indicator f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
      exact indicator_of_notMem (fun hyΩ => hy (subset_closure hyΩ)) f
    rw [h.lineDeriv_eq, indicator_of_notMem hxΩ]
    simp [lineDeriv]

/-- The integral of a directional derivative of a tame function that vanishes at the boundary is
zero. -/
theorem parts_integral_partial (hΩ : IsSmoothBoundedDomain Ω) {f : E → ℝ} (hf : parts_Tame Ω f)
    (h0 : parts_Vanish Ω f) (v : E) : ∫ x in Ω, fderiv ℝ f x v = 0 := by
  obtain ⟨K, hK⟩ := hf.lipschitz hΩ h0
  have hc : HasCompactSupport (Ω.indicator f) :=
    HasCompactSupport.of_support_subset_isCompact (parts_isCompact_closure hΩ)
      (support_indicator_subset.trans subset_closure)
  have h1 := (LipschitzWith.const (α := E) (1 : ℝ)).integral_lineDeriv_mul_eq (μ := volume) hK hc
    (-v)
  have h2 : ∀ x : E, lineDeriv ℝ (fun _ : E => (1 : ℝ)) x (-v) = 0 := fun x => by simp [lineDeriv]
  simp only [h2, zero_mul, integral_zero, neg_neg, mul_one] at h1
  rw [integral_congr_ae (parts_lineDeriv_extension hΩ hf.diff v),
    integral_indicator hΩ.isOpen.measurableSet] at h1
  exact h1.symm

/-- Partial integration for inner products: no boundary term if one factor vanishes at the
boundary. -/
theorem parts_integral_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H] (hΩ : IsSmoothBoundedDomain Ω) {f g : E → H}
    (hf : parts_Tame Ω f) (hg : parts_Tame Ω g) (h0 : parts_Vanish Ω f) (v : E) :
    IntegrableOn (fun x => inner ℝ (fderiv ℝ f x v) (g x)) Ω ∧
    IntegrableOn (fun x => inner ℝ (f x) (fderiv ℝ g x v)) Ω ∧
    ∫ x in Ω, inner ℝ (fderiv ℝ f x v) (g x) = - ∫ x in Ω, inner ℝ (f x) (fderiv ℝ g x v) := by
  obtain ⟨A, hA⟩ := hf.bdd
  obtain ⟨A', hA'⟩ := hf.bdd_partial v
  obtain ⟨B, hB⟩ := hg.bdd
  obtain ⟨B', hB'⟩ := hg.bdd_partial v
  have hfm := (hf.integrableOn hΩ).aestronglyMeasurable
  have hgm := (hg.integrableOn hΩ).aestronglyMeasurable
  have hi1 : IntegrableOn (fun x => inner ℝ (fderiv ℝ f x v) (g x)) Ω :=
    parts_integrableOn hΩ ((hf.integrableOn_partial hΩ v).aestronglyMeasurable.inner hgm)
      ⟨A' * B, fun x hx => (norm_inner_le_norm _ _).trans (mul_le_mul (hA' x hx) (hB x hx)
        (norm_nonneg _) ((norm_nonneg _).trans (hA' x hx)))⟩
  have hi2 : IntegrableOn (fun x => inner ℝ (f x) (fderiv ℝ g x v)) Ω :=
    parts_integrableOn hΩ (hfm.inner (hg.integrableOn_partial hΩ v).aestronglyMeasurable)
      ⟨A * B', fun x hx => (norm_inner_le_norm _ _).trans (mul_le_mul (hA x hx) (hB' x hx)
        (norm_nonneg _) ((norm_nonneg _).trans (hA x hx)))⟩
  refine ⟨hi1, hi2, ?_⟩
  have h := parts_integral_partial hΩ (hf.inner_tame hg) (h0.inner_right hg.bdd) v
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet (fun x hx =>
    fderiv_inner_apply ℝ (hf.diff x hx) (hg.diff x hx) v), integral_add hi2 hi1] at h
  linarith

/-- Partial integration for real functions: no boundary term if one factor vanishes at the
boundary. -/
theorem parts_integral_mul (hΩ : IsSmoothBoundedDomain Ω) {f g : E → ℝ}
    (hf : parts_Tame Ω f) (hg : parts_Tame Ω g) (h0 : parts_Vanish Ω f) (v : E) :
    IntegrableOn (fun x => fderiv ℝ f x v * g x) Ω ∧
    IntegrableOn (fun x => f x * fderiv ℝ g x v) Ω ∧
    ∫ x in Ω, fderiv ℝ f x v * g x = - ∫ x in Ω, f x * fderiv ℝ g x v := by
  have h := parts_integral_inner hΩ hf hg h0 v
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

end NoSlip
