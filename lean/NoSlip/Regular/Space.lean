-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Elements of the energy space of a domain

They vanish almost everywhere off the domain, they are the weak gradients of their
velocities, and hence they are determined by their velocities. On a bounded domain the
square of the `H¹` norm is bounded by a multiple of the square of the norm of the energy space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- A test field of a set is a test field of three-space. -/
theorem regular_test_univ {D : Set E} {φ : E → E} (h : IsTestField D φ) : IsTestField univ φ :=
  ⟨h.smooth, h.compact, subset_univ _, h.div_free⟩

/-- A continuous linear map that vanishes on the gradients of the test fields vanishes on the
energy space. -/
theorem regular_xs_induction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E}
    (L : L2G →L[ℝ] F)
    (h : ∀ (φ : E → E) (g : L2G), IsTestField D φ → ⇑g =ᵐ[volume] grad φ → L g = 0) :
    ∀ g ∈ Xs D, L g = 0 := by
  have hle : Xs D ≤ LinearMap.ker (L : L2G →ₗ[ℝ] F) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) L.isClosed_ker
    rintro g ⟨φ, hφ, hg⟩
    exact h φ g hφ hg
  exact fun g hg => hle hg

/-- The gradient vanishes off the support. -/
theorem regular_grad_eq_zero {φ : E → E} {x : E} (hx : x ∉ tsupport φ) : grad φ x = 0 := by
  have h0 : fderiv ℝ φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
  ext i : 1
  simp [grad, h0]

/-- Elements of the energy space vanish almost everywhere off the domain. -/
theorem regular_vanish_gradient {D : Set E} (hD : MeasurableSet D) {g : L2G} (hg : g ∈ Xs D) :
    ∀ᵐ x ∂((volume : Measure E).restrict Dᶜ), g x = 0 := by
  have h0 := regular_xs_induction (D := D)
    (LpToLpRestrictCLM E G ℝ (volume : Measure E) 2 Dᶜ) ?_ g hg
  · have h1 := LpToLpRestrictCLM_coeFn ℝ Dᶜ g
    rw [h0] at h1
    filter_upwards [h1, Lp.coeFn_zero G 2 ((volume : Measure E).restrict Dᶜ)] with x h2 h3
    rw [← h2, h3]; rfl
  · intro φ g hφ hg
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ Dᶜ g, ae_restrict_of_ae hg,
      ae_restrict_mem hD.compl] with x h1 h2 h3
    rw [h1, h2, regular_grad_eq_zero (fun h => h3 (hφ.support h))]; rfl

/-- The velocities of elements of the energy space vanish almost everywhere off the domain. -/
theorem regular_vanish_velocity {D : Set E} (hD : MeasurableSet D) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {g : L2G} (hg : g ∈ Xs D) :
    ∀ᵐ x ∂((volume : Measure E).restrict Dᶜ), vel g x = 0 := by
  have h0 := regular_xs_induction (D := D)
    ((LpToLpRestrictCLM E E ℝ (volume : Measure E) 6 Dᶜ) ∘L vel) ?_ g hg
  · have h1 := LpToLpRestrictCLM_coeFn ℝ Dᶜ (vel g)
    rw [ContinuousLinearMap.comp_apply] at h0
    rw [h0] at h1
    filter_upwards [h1, Lp.coeFn_zero E 6 ((volume : Measure E).restrict Dᶜ)] with x h2 h3
    rw [← h2, h3]; rfl
  · intro φ g hφ hg
    rw [ContinuousLinearMap.comp_apply, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ Dᶜ (vel g),
      ae_restrict_of_ae (hvel.1 φ (regular_test_univ hφ) g hg),
      ae_restrict_mem hD.compl] with x h1 h2 h3
    rw [h1, h2, image_eq_zero_of_notMem_tsupport (fun h => h3 (hφ.support h))]; rfl

instance regular_holder_six : ENNReal.HolderConjugate (6 / 5) 6 where
  inv_add_inv_eq_inv := by
    rw [ENNReal.inv_div (by simp) (by simp), ← ENNReal.toReal_eq_toReal_iff' (by finiteness)
      (by simp), ENNReal.toReal_add (by finiteness) (by simp)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num

instance regular_fact_six_fifths : Fact ((1 : ℝ≥0∞) ≤ 6 / 5) :=
  ⟨by rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]; norm_num⟩

/-- An element of the energy space is the weak gradient of its velocity. -/
theorem regular_weak_gradient {D : Set E} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel)
    {g : L2G} (hg : g ∈ Xs D) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (i : Fin 3) :
    ∫ x, ψ x • g x i = - ∫ x, fderiv ℝ ψ x (ee i) • vel g x := by
  have hdψ : Continuous fun x => fderiv ℝ ψ x (ee i) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ ψ x (ee i) := hc.fderiv_apply ℝ (ee i)
  have hψ2 : MemLp ψ 2 (volume : Measure E) := hψ.continuous.memLp_of_hasCompactSupport hc
  have hdψ2 : MemLp (fun x => fderiv ℝ ψ x (ee i)) (6 / 5) (volume : Measure E) :=
    hdψ.memLp_of_hasCompactSupport hdc
  let B : ℝ →L[ℝ] G →L[ℝ] E :=
    ((ContinuousLinearMap.compL ℝ G E E).flip (PiLp.proj 2 (fun _ : Fin 3 => E) i)) ∘L
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
  have hB : ∀ (c : ℝ) (k : G), B c k = c • k i := fun c k => rfl
  let L₁ : L2G →L[ℝ] E := B.lpPairing volume 2 2 hψ2.toLp
  let L₂ : L6 →L[ℝ] E :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).lpPairing volume (6 / 5) 6 hdψ2.toLp
  have h₁ : ∀ k : L2G, L₁ k = ∫ x, ψ x • k x i := by
    intro k
    rw [show L₁ k = B.lpPairing volume 2 2 hψ2.toLp k from rfl,
      ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hψ2.coeFn_toLp] with x hx
    rw [hB, hx]
  have h₂ : ∀ k : L6, L₂ k = ∫ x, fderiv ℝ ψ x (ee i) • k x := by
    intro k
    rw [show L₂ k = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).lpPairing volume
      (6 / 5) 6 hdψ2.toLp k from rfl, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hdψ2.coeFn_toLp] with x hx
    rw [hx]; rfl
  have h0 := regular_xs_induction (D := D) (L₁ + L₂ ∘L vel) ?_ g hg
  · change L₁ g + L₂ (vel g) = 0 at h0
    rw [h₁, h₂] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro φ k hφ hk
    change L₁ k + L₂ (vel k) = 0
    rw [h₁, h₂]
    have e₁ : ∫ x, ψ x • k x i = ∫ x, ψ x • fderiv ℝ φ x (ee i) := by
      refine integral_congr_ae ?_
      filter_upwards [hk] with x hx
      rw [hx]; rfl
    have e₂ : ∫ x, fderiv ℝ ψ x (ee i) • vel k x = ∫ x, fderiv ℝ ψ x (ee i) • φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hvel.1 φ (regular_test_univ hφ) k hk] with x hx
      rw [hx]
    have hdφ : Continuous fun x => fderiv ℝ φ x (ee i) :=
      (hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [e₁, e₂, integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable, neg_add_cancel]
    · exact (hdψ.smul hφ.smooth.continuous).integrable_of_hasCompactSupport hdc.smul_right
    · exact (hψ.continuous.smul hdφ).integrable_of_hasCompactSupport hc.smul_right
    · exact (hψ.continuous.smul hφ.smooth.continuous).integrable_of_hasCompactSupport
        hc.smul_right
    · exact fun x _ => (hψ.differentiable (by simp)) x
    · exact fun x _ => (hφ.smooth.differentiable (by simp)) x

/-- An element of the energy space with zero velocity is zero. -/
theorem regular_eq_zero_of_velocity {D : Set E} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel)
    {g : L2G} (hg : g ∈ Xs D) (h0 : vel g = 0) : g = 0 := by
  have hcomp : ∀ i : Fin 3, ∀ᵐ x ∂(volume : Measure E), g x i = 0 := by
    intro i
    have hmem : MemLp (fun x => g x i) 2 (volume : Measure E) :=
      (PiLp.proj 2 (fun _ : Fin 3 => E) i : G →L[ℝ] E).comp_memLp' (Lp.memLp g)
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hmem.locallyIntegrable (by norm_num)) fun ψ hψ hc => ?_
    rw [regular_weak_gradient hvel hg hψ hc i, h0]
    have hz : ∫ x, fderiv ℝ ψ x (ee i) • (0 : L6) x = ∫ _ : E, (0 : E) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero E 6 (volume : Measure E)] with x hx
      rw [hx]; simp
    rw [hz]; simp
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [ae_all_iff.2 hcomp] with x hx
  ext i : 1
  exact hx i

/-- The velocity determines the element of the energy space. -/
theorem regular_velocity_injective {D : Set E} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel)
    {g h : Xs D} (hgh : vel g = vel h) : g = h := by
  have h0 := regular_eq_zero_of_velocity hvel (g - h).2
    (by rw [Submodule.coe_sub, map_sub, hgh, sub_self])
  exact sub_eq_zero.1 (Subtype.ext h0)

/-- On a bounded set the square of the `H¹` norm is bounded by a multiple of the square of the norm
of the energy space. -/
theorem regular_h1_bound {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (vel : L2G →L[ℝ] L6) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : L2G,
      ∫⁻ x in Ω, (‖vel g x‖ₑ ^ 2 + ‖g x‖ₑ ^ 2) ≤ C * ‖g‖ₑ ^ 2 := by
  have hsq : ∀ {F : Type} [NormedAddCommGroup F] (f : E → F) (μ : Measure E),
      AEStronglyMeasurable f μ → ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
    intro F _ f μ hf
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) (by norm_num) hf
    simpa using h.symm
  let m : ℝ≥0∞ := ((volume : Measure E).restrict Ω) univ ^
    (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)
  have hm : m ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [Measure.restrict_apply_univ]
    exact hΩ.measure_lt_top.ne
  refine ⟨(‖vel‖ₑ * m) ^ 2 + 1, by finiteness, fun g => ?_⟩
  have hmv : AEStronglyMeasurable (vel g) ((volume : Measure E).restrict Ω) :=
    (Lp.aestronglyMeasurable (vel g)).restrict
  have hmg : AEStronglyMeasurable g ((volume : Measure E).restrict Ω) :=
    (Lp.aestronglyMeasurable g).restrict
  rw [lintegral_add_left' (hmv.eNorm.pow_const 2), hsq _ _ hmv, hsq _ _ hmg, add_mul, one_mul]
  refine add_le_add ?_ ?_
  · rw [← mul_pow]
    refine pow_le_pow_left ?_ 2
    calc eLpNorm (vel g) 2 ((volume : Measure E).restrict Ω)
        ≤ eLpNorm (vel g) 6 ((volume : Measure E).restrict Ω) * m :=
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hmv
      _ ≤ (‖vel‖ₑ * ‖g‖ₑ) * m := by
          gcongr
          calc eLpNorm (vel g) 6 ((volume : Measure E).restrict Ω)
              ≤ eLpNorm (vel g) 6 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
            _ = ‖vel g‖ₑ := (Lp.eNorm_def _).symm
            _ ≤ ‖vel‖ₑ * ‖g‖ₑ := vel.le_opENorm g
      _ = ‖vel‖ₑ * m * ‖g‖ₑ := by ring
  · refine pow_le_pow_left ?_ 2
    rw [Lp.eNorm_def]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self

end NoSlip
