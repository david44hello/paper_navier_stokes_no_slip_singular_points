-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Parts.ByParts

/-!
# The energy identity of no-slip solutions

Testing the equation with the velocity: the transport term and the pressure drop out, and the
Laplacian gives minus the square integral of the gradient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {Ω : Set E}

/-- A vector is the sum of its coordinates times the coordinate vectors. -/
theorem parts_sum_ee (w : E) : ∑ i, w i • ee i = w := by
  ext j
  simp [ee, Finset.sum_apply, Pi.single_apply]

/-- The square of the norm of the gradient is the sum over the partial derivatives. -/
theorem parts_norm_grad_sq (u : E → E) (x : E) :
    ‖grad u x‖ ^ 2 = ∑ i, ‖fderiv ℝ u x (ee i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

/-- A tame solenoidal field that vanishes at the boundary is orthogonal to gradients. -/
theorem parts_integral_transport (hΩ : IsSmoothBoundedDomain Ω) {q : E → ℝ} {u : E → E}
    (hq : parts_Tame Ω q) (hu : parts_Tame Ω u) (h0 : parts_Vanish Ω u)
    (hdiv : ∀ x ∈ Ω, divg u x = 0) :
    IntegrableOn (fun x => fderiv ℝ q x (u x)) Ω ∧ ∫ x in Ω, fderiv ℝ q x (u x) = 0 := by
  have hui : ∀ i : Fin 3, parts_Tame Ω (fun x => u x i) := fun i =>
    hu.clm (EuclideanSpace.proj i : E →L[ℝ] ℝ)
  have hi0 : ∀ i : Fin 3, parts_Vanish Ω (fun x => u x i) := fun i x hx => by
    have := ((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.tendsto 0).comp (h0 x hx)
    simpa [Function.comp_def] using this
  have hd : ∀ i : Fin 3, ∀ x ∈ Ω, fderiv ℝ (fun y => u y i) x (ee i) = fderiv ℝ u x (ee i) i :=
    fun i x hx => by
      have h := ((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp x
        (hu.diff x hx).hasFDerivAt).fderiv
      exact congrArg (fun L => L (ee i)) h
  have hP := fun i => parts_integral_mul hΩ (hui i) hq (hi0 i) (ee i)
  have hsum : ∀ x, fderiv ℝ q x (u x) = ∑ i, u x i * fderiv ℝ q x (ee i) := fun x => by
    conv_lhs => rw [← parts_sum_ee (u x)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [hsum]
  refine ⟨integrable_finsetSum _ fun i _ => (hP i).2.1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hP i).2.1]
  have h1 : ∀ i : Fin 3, ∫ x in Ω, u x i * fderiv ℝ q x (ee i)
      = - ∫ x in Ω, fderiv ℝ (fun y => u y i) x (ee i) * q x := fun i => by
    rw [(hP i).2.2, neg_neg]
  simp only [h1, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => (hP i).1, neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  rw [← Finset.sum_mul, Finset.sum_congr rfl fun i _ => hd i x hx]
  have := hdiv x hx
  rw [divg] at this
  rw [this, zero_mul]

/-- The pairing of a field that is zero on the wall with its Laplacian. -/
theorem parts_integral_lap (hΩ : IsSmoothBoundedDomain Ω) {u : E → E}
    (hu : ContDiffOn ℝ 2 u (closure Ω)) (h0 : ∀ x ∈ frontier Ω, u x = 0) :
    IntegrableOn (fun x => inner ℝ (u x) (lap u x)) Ω ∧
    IntegrableOn (fun x => ‖grad u x‖ ^ 2) Ω ∧
    ∫ x in Ω, inner ℝ (u x) (lap u x) = - ∫ x in Ω, ‖grad u x‖ ^ 2 := by
  have hv : parts_Vanish Ω u := parts_vanish_of_continuousOn hu.continuousOn h0
  have hP := fun i => parts_integral_inner hΩ
    (parts_tame_of_contDiffOn hΩ (hu.of_le one_le_two)) (parts_tame_partial hΩ hu (ee i)) hv (ee i)
  simp only [parts_norm_grad_sq, lap, inner_sum]
  have h1 : ∀ i : Fin 3, IntegrableOn (fun x => ‖fderiv ℝ u x (ee i)‖ ^ 2) Ω := fun i => by
    simpa only [real_inner_self_eq_norm_sq] using (hP i).1
  refine ⟨integrable_finsetSum _ fun i _ => (hP i).2.1, integrable_finsetSum _ fun i _ => h1 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hP i).2.1, integral_finsetSum _ fun i _ => h1 i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (hP i).2.2
  simp only [real_inner_self_eq_norm_sq] at h2
  rw [h2, neg_neg]

/-- The pairing of a solenoidal field that is zero on the wall with the right side of the
Navier-Stokes equations. -/
theorem parts_energy_slice (hΩ : IsSmoothBoundedDomain Ω) {u : E → E} {q : E → ℝ}
    (hu : ContDiffOn ℝ 2 u (closure Ω)) (hq : ContDiffOn ℝ 1 q (closure Ω))
    (h0 : ∀ x ∈ frontier Ω, u x = 0) (hdiv : ∀ x ∈ Ω, divg u x = 0) :
    ∫ x in Ω, inner ℝ (u x) (lap u x - adv u u x - gradient q x)
      = - ∫ x in Ω, ‖grad u x‖ ^ 2 := by
  have hv : parts_Vanish Ω u := parts_vanish_of_continuousOn hu.continuousOn h0
  have hut := parts_tame_of_contDiffOn hΩ (hu.of_le one_le_two)
  have h1 := parts_integral_lap hΩ hu h0
  have h2 := parts_integral_transport hΩ (hut.inner_tame hut) hut hv hdiv
  have h3 := parts_integral_transport hΩ (parts_tame_of_contDiffOn hΩ hq) hut hv hdiv
  have h4 : ∀ x ∈ Ω, inner ℝ (u x) (lap u x - adv u u x - gradient q x)
      = inner ℝ (u x) (lap u x) - (1 / 2 : ℝ) * fderiv ℝ (fun y => inner ℝ (u y) (u y)) x (u x)
        - fderiv ℝ q x (u x) := fun x hx => by
    rw [inner_sub_right, inner_sub_right, fderiv_inner_apply ℝ (hut.diff x hx) (hut.diff x hx),
      real_inner_comm (u x) (fderiv ℝ u x (u x)), real_inner_comm (gradient q x) (u x), gradient,
      InnerProductSpace.toDual_symm_apply, adv]
    ring
  have h5 : IntegrableOn (fun x => inner ℝ (u x) (lap u x)
      - (1 / 2 : ℝ) * fderiv ℝ (fun y => inner ℝ (u y) (u y)) x (u x)) Ω :=
    h1.1.sub (h2.1.const_mul _)
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet h4, integral_sub h5 h3.1, integral_sub h1.1 (h2.1.const_mul _),
    integral_const_mul, h2.2, h3.2, h1.2.2]
  ring

/-- Time slices of functions that are smooth up to the wall. -/
theorem parts_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}
    {T : ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo 0 T ×ˢ closure Ω)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContDiffOn ℝ ∞ (fun x => f (t, x)) (closure Ω) :=
  hf.comp (contDiff_prodMk_right t).contDiffOn fun _ hx => ⟨ht, hx⟩

variable {u₀ : E → E} {u : ℝ → E → E} {p : ℝ → E → ℝ}

/-- The time derivative of the energy of a no-slip solution. -/
theorem parts_energy_hasDerivAt (hΩ : IsSmoothBoundedDomain Ω)
    (hu : IsNoSlipSolution 1 1 Ω u₀ u p) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => ∫ x in Ω, ‖u s x‖ ^ 2) (-(2 * ∫ x in Ω, ‖grad (u t) x‖ ^ 2)) t := by
  set U : ℝ × E → E := fun z => u z.1 z.2 with hU
  obtain ⟨a, ha0, hat⟩ := exists_between ht.1
  obtain ⟨b, htb, hb1⟩ := exists_between ht.2
  have hsub : Icc a b ×ˢ closure Ω ⊆ Ioo 0 1 ×ˢ closure Ω :=
    prod_mono (fun s hs => ⟨ha0.trans_le hs.1, hs.2.trans_lt hb1⟩) subset_rfl
  have hK : IsCompact (Icc a b ×ˢ closure Ω) := isCompact_Icc.prod (parts_isCompact_closure hΩ)
  have hUc := hu.smooth_u.mono hsub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hUc.continuousOn
  obtain ⟨M', hM'⟩ := parts_bounded_iteratedFDeriv (n := 1) hK (isOpen_Ioo.prod hΩ.isOpen)
    (prod_mono Ioo_subset_Icc_self subset_closure) (hUc.of_le (by exact_mod_cast le_top))
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ω) := isOpen_Ioo.prod hΩ.isOpen
  have hUO : ContDiffOn ℝ ∞ U (Ioo 0 1 ×ˢ Ω) :=
    hu.smooth_u.mono (prod_mono subset_rfl subset_closure)
  have hder : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω,
      HasDerivAt (fun r => u r x) (fderiv ℝ U (s, x) (1, 0)) s := fun s hs x hx => by
    have h1 : DifferentiableAt ℝ U (s, x) :=
      (hUO.contDiffAt (hO.mem_nhds ⟨hs, hx⟩)).differentiableAt (by simp)
    exact h1.hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, x)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hslice : ∀ s ∈ Ioo (0 : ℝ) 1, ContinuousOn (u s) Ω := fun s hs =>
    (parts_slice hu.smooth_u hs).continuousOn.mono subset_closure
  have hmeas := hΩ.isOpen.measurableSet
  have hMt : ∀ s ∈ Ioo a b, ∀ x ∈ Ω, ‖u s x‖ ≤ M := fun s hs x hx =>
    hM (s, x) ⟨Ioo_subset_Icc_self hs, subset_closure hx⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun s x => ‖u s x‖ ^ 2)
    (F' := fun s x => 2 * inner ℝ (u s x) (fderiv ℝ U (s, x) (1, 0))) (x₀ := t) (s := Ioo a b)
    (bound := fun _ => 2 * (M * (M' * ‖((1 : ℝ), (0 : E))‖)))
    (Ioo_mem_nhds hat htb) ?_ ?_ ?_ ?_ ?_ ?_
  · refine key.2.congr_deriv ?_
    rw [← mul_neg, ← parts_energy_slice hΩ
      (by exact_mod_cast contDiffOn_infty.1 (parts_slice hu.smooth_u ht) 2)
      ((parts_slice hu.smooth_p ht).of_le (by exact_mod_cast le_top))
      (hu.no_slip t ⟨ht.1.le, ht.2⟩) (hu.div_free t ht), integral_const_mul]
    congr 1
    refine setIntegral_congr_fun hmeas fun x hx => ?_
    have h1 := hu.momentum t ht x hx
    rw [(hder t ht x hx).deriv, one_smul] at h1
    have h2 : fderiv ℝ U (t, x) (1, 0) = lap (u t) x - adv (u t) (u t) x - gradient (p t) x := by
      calc fderiv ℝ U (t, x) (1, 0)
          = (fderiv ℝ U (t, x) (1, 0) + adv (u t) (u t) x - lap (u t) x + gradient (p t) x)
            + lap (u t) x - adv (u t) (u t) x - gradient (p t) x := by abel
        _ = lap (u t) x - adv (u t) (u t) x - gradient (p t) x := by rw [h1, zero_add]
    simp only [h2]
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((hslice s hs).norm.pow 2).aestronglyMeasurable hmeas
  · exact parts_integrableOn hΩ (((hslice t ht).norm.pow 2).aestronglyMeasurable hmeas)
      ⟨M ^ 2, fun x hx => by
        rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hMt t ⟨hat, htb⟩ x hx) 2⟩
  · refine ContinuousOn.aestronglyMeasurable ?_ hmeas
    have h1 : ContinuousOn (fun x => fderiv ℝ U (t, x)) Ω :=
      (hUO.continuousOn_fderiv_of_isOpen hO (by simp)).comp
        (Continuous.prodMk_right t).continuousOn fun x hx => ⟨ht, hx⟩
    exact continuousOn_const.mul (ContinuousOn.inner (𝕜 := ℝ) (hslice t ht)
      (h1.clm_apply continuousOn_const))
  · refine ae_restrict_of_forall_mem hmeas fun x hx s hs => ?_
    have h1 := hMt s hs x hx
    have h2 : ‖fderiv ℝ U (s, x) (1, 0)‖ ≤ M' * ‖((1 : ℝ), (0 : E))‖ := by
      refine (fderiv ℝ U (s, x)).le_of_opNorm_le ?_ _
      rw [← norm_iteratedFDeriv_one]; exact hM' (s, x) ⟨hs, hx⟩
    rw [norm_mul, Real.norm_two]
    have h3 := (norm_inner_le_norm (𝕜 := ℝ) (u s x) (fderiv ℝ U (s, x) (1, 0))).trans
      (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
    linarith
  · have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using parts_volume_lt_top hΩ⟩
    exact integrable_const _
  · refine ae_restrict_of_forall_mem hmeas fun x hx s hs => ?_
    exact (hder s ⟨ha0.trans hs.1, hs.2.trans hb1⟩ x hx).norm_sq

/-- **The energy identity** of a no-slip solution between two positive times. -/
theorem parts_energy_identity (hΩ : IsSmoothBoundedDomain Ω)
    (hu : IsNoSlipSolution 1 1 Ω u₀ u p) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    IntervalIntegrable (fun r => ∫ x in Ω, ‖grad (u r) x‖ ^ 2) volume s t ∧
    (∫ x in Ω, ‖u t x‖ ^ 2) + 2 * ∫ r in s..t, ∫ x in Ω, ‖grad (u r) x‖ ^ 2
      = ∫ x in Ω, ‖u s x‖ ^ 2 := by
  have hd : ∀ r ∈ uIcc s t, HasDerivAt (fun r => -∫ x in Ω, ‖u r x‖ ^ 2)
      (2 * ∫ x in Ω, ‖grad (u r) x‖ ^ 2) r := fun r hr => by
    rw [uIcc_of_le hst] at hr
    exact (parts_energy_hasDerivAt hΩ hu
      ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩).fun_neg.congr_deriv (neg_neg _)
  have hi : IntervalIntegrable (fun r => 2 * ∫ x in Ω, ‖grad (u r) x‖ ^ 2) volume s t :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      (fun r hr => hd r (Ioo_subset_Icc_self hr))
      (fun r _ => mul_nonneg zero_le_two (integral_nonneg fun x => by positivity))
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at h1
  refine ⟨by simpa using hi.const_mul (1 / 2), ?_⟩
  rw [h1]; ring

/-- The energy of a no-slip solution does not increase. -/
theorem parts_energy_antitone (hΩ : IsSmoothBoundedDomain Ω)
    (hu : IsNoSlipSolution 1 1 Ω u₀ u p) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    ∫ x in Ω, ‖u t x‖ ^ 2 ≤ ∫ x in Ω, ‖u s x‖ ^ 2 := by
  have h1 := (parts_energy_identity hΩ hu hs hst ht).2
  have h2 : 0 ≤ ∫ r in s..t, ∫ x in Ω, ‖grad (u r) x‖ ^ 2 :=
    intervalIntegral.integral_nonneg hst fun r _ => integral_nonneg fun x => by positivity
  linarith

/-- At positive times the square integral of the velocity in extended form is the real one. -/
theorem parts_lintegral_velocity (hΩ : IsSmoothBoundedDomain Ω)
    (hu : IsNoSlipSolution 1 1 Ω u₀ u p) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫⁻ x in Ω, ‖u t x‖ₑ ^ 2 = ENNReal.ofReal (∫ x in Ω, ‖u t x‖ ^ 2) := by
  have h1 := parts_tame_of_contDiffOn hΩ
    ((parts_slice hu.smooth_u ht).of_le (by exact_mod_cast le_top))
  have h2 : IntegrableOn (fun x => ‖u t x‖ ^ 2) Ω := by
    simpa only [real_inner_self_eq_norm_sq] using (h1.inner_tame h1).integrableOn hΩ
  rw [ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun x => by positivity)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- At positive times the square integral of the gradient in extended form is the real one. -/
theorem parts_gradSq_eq (hΩ : IsSmoothBoundedDomain Ω)
    (hu : IsNoSlipSolution 1 1 Ω u₀ u p) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    gradSq Ω (u t) = ENNReal.ofReal (∫ x in Ω, ‖grad (u t) x‖ ^ 2) := by
  have h2 := (parts_integral_lap hΩ
    (by exact_mod_cast contDiffOn_infty.1 (parts_slice hu.smooth_u ht) 2)
    (hu.no_slip t ⟨ht.1.le, ht.2⟩)).2.1
  rw [ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun x => by positivity), gradSq]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The energy identity with extended integrals. -/
theorem parts_energy_identity_lintegral (hΩ : IsSmoothBoundedDomain Ω)
    (hu : IsNoSlipSolution 1 1 Ω u₀ u p) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    (∫⁻ x in Ω, ‖u t x‖ₑ ^ 2) + 2 * ∫⁻ r in Ioo s t, gradSq Ω (u r)
      = ∫⁻ x in Ω, ‖u s x‖ₑ ^ 2 := by
  obtain ⟨hi, h1⟩ := parts_energy_identity hΩ hu hs hst ht
  have h2 : ∫⁻ r in Ioo s t, gradSq Ω (u r)
      = ENNReal.ofReal (∫ r in s..t, ∫ x in Ω, ‖grad (u r) x‖ ^ 2) := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 hi).mono_set Ioo_subset_Ioc_self)
        (Eventually.of_forall fun r => integral_nonneg fun x => by positivity)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun r hr =>
      parts_gradSq_eq hΩ hu ⟨hs.trans hr.1, hr.2.trans ht⟩
  have h3 : 0 ≤ ∫ r in s..t, ∫ x in Ω, ‖grad (u r) x‖ ^ 2 :=
    intervalIntegral.integral_nonneg hst fun r _ => integral_nonneg fun x => by positivity
  rw [parts_lintegral_velocity hΩ hu ⟨hs.trans_le hst, ht⟩,
    parts_lintegral_velocity hΩ hu ⟨hs, hst.trans_lt ht⟩, h2, ← h1,
    ENNReal.ofReal_add (integral_nonneg fun x => by positivity) (by positivity),
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

end NoSlip
