-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pressure.Param
public import NoSlip.Spaces

/-!
# Line integrals along polygons and solenoidal tubes

A segment in the domain is thickened to a smooth field with compact support whose divergence is
the difference of two smoothing kernels, one at each end of the segment. The pairing with a
continuous field tends to the line integral when the kernels shrink. Two polygons with the same
ends give fields whose difference is a solenoidal test field, so a field orthogonal to the test
fields has the same line integral along both.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace NoSlip

/-- The line integral of `G` along the segment from `x` to `y`. -/
def pressure_seg (G : E → E) (x y : E) : ℝ :=
  ∫ s in (0 : ℝ)..1, inner ℝ (G (x + s • (y - x))) (y - x)

/-- A smooth nonnegative kernel with integral one that vanishes outside the ball of radius
`r`. -/
structure pressure_Kernel (r : ℝ) (η : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  nonneg : ∀ z, 0 ≤ η z
  integral : ∫ z, η z = 1
  zero : ∀ z, r < ‖z‖ → η z = 0

theorem pressure_exists_kernel {r : ℝ} (hr : 0 < r) : ∃ η, pressure_Kernel r η := by
  let bump : ContDiffBump (0 : E) := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨bump.normed volume, bump.contDiff_normed, bump.nonneg_normed, bump.integral_normed, ?_⟩
  intro z hz
  have h1 : z ∉ Function.support (bump.normed volume) := by
    rw [bump.support_normed_eq, mem_ball, dist_zero_right, not_lt]
    exact hz.le
  simpa using h1

theorem pressure_point_mem {x y : E} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    x + s • (y - x) ∈ segment ℝ x y := by
  rw [segment_eq_image']
  exact ⟨s, hs, rfl⟩

/-- The kernel averaged along the segment from `x` to `y`. -/
def pressure_tube (η : E → ℝ) (x y z : E) : ℝ := ∫ s in (0 : ℝ)..1, η (z - (x + s • (y - x)))

theorem pressure_tube_contDiff {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (x y : E) :
    ContDiff ℝ ∞ (pressure_tube η x y) := by
  rw [← contDiffOn_univ]
  refine pressure_contDiffOn_integral (pressure_joined_of_convex convex_univ) uniqueDiffOn_univ
    (f := fun z s => η (z - (x + s • (y - x)))) (ContDiff.contDiffOn ?_)
  exact hη.comp (f := fun q : E × ℝ => q.1 - (x + q.2 • (y - x))) (by fun_prop)

theorem pressure_tube_fderiv {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (x y z : E) :
    fderiv ℝ (pressure_tube η x y) z (y - x) = η (z - x) - η (z - y) := by
  have hc : Continuous η := hη.continuous
  have hc' : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have hd : Differentiable ℝ η := hη.differentiable (by simp)
  have h1 : HasFDerivAt (pressure_tube η x y)
      (∫ s in (0 : ℝ)..1, fderiv ℝ η (z - (x + s • (y - x)))) z := by
    rw [← hasFDerivWithinAt_univ]
    refine pressure_hasFDerivWithinAt_integral (pressure_joined_of_convex convex_univ)
      (f := fun z s => η (z - (x + s • (y - x))))
      (f' := fun z s => fderiv ℝ η (z - (x + s • (y - x)))) ?_ ?_ ?_ (mem_univ z)
    · exact (hc.comp (f := fun q : E × ℝ => q.1 - (x + q.2 • (y - x)))
        (by fun_prop)).continuousOn
    · exact (hc'.comp (f := fun q : E × ℝ => q.1 - (x + q.2 • (y - x)))
        (by fun_prop)).continuousOn
    · intro s _ w _
      rw [hasFDerivWithinAt_univ]
      have h2 := (hd (w - (x + s • (y - x)))).hasFDerivAt.comp w
        ((hasFDerivAt_id w).sub_const (x + s • (y - x)))
      simpa [Function.comp_def] using h2
  have hγ : Continuous fun s : ℝ => z - (x + s • (y - x)) := by fun_prop
  have hi : IntervalIntegrable (fun s : ℝ => fderiv ℝ η (z - (x + s • (y - x)))) volume 0 1 :=
    (hc'.comp hγ).intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun s : ℝ => fderiv ℝ η (z - (x + s • (y - x))) (y - x))
      volume 0 1 := ((hc'.comp hγ).clm_apply continuous_const).intervalIntegrable _ _
  rw [h1.fderiv, ContinuousLinearMap.intervalIntegral_apply hi]
  have h3 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => -η (z - (x + s • (y - x))))
      (fderiv ℝ η (z - (x + s • (y - x))) (y - x)) s := by
    intro s _
    have h4 : HasDerivAt (fun s : ℝ => z - (x + s • (y - x))) (-(y - x)) s := by
      have := (((hasDerivAt_id s).smul_const (y - x)).const_add x).const_sub z
      simpa using this
    have h5 : HasDerivAt (fun s : ℝ => η (z - (x + s • (y - x))))
        (fderiv ℝ η (z - (x + s • (y - x))) (-(y - x))) s :=
      (hd (z - (x + s • (y - x)))).hasFDerivAt.comp_hasDerivAt s h4
    have h6 := h5.fun_neg
    rwa [map_neg, neg_neg] at h6
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h3 hi']
  simp
  ring

theorem pressure_tube_zero {r : ℝ} {η : E → ℝ} (hη : pressure_Kernel r η) {x y z : E}
    (hz : z ∉ cthickening r (segment ℝ x y)) : pressure_tube η x y z = 0 := by
  unfold pressure_tube
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  refine hη.zero _ ?_
  by_contra hcon
  exact hz (mem_cthickening_of_dist_le z _ r _ (pressure_point_mem hs)
    (by rw [dist_eq_norm]; exact not_lt.1 hcon))

theorem pressure_divg_smul {θ : E → ℝ} {z : E} (hθ : DifferentiableAt ℝ θ z) (c : E) :
    divg (fun z => θ z • c) z = fderiv ℝ θ z c := by
  have h1 : c = ∑ i, c i • ee i := by
    ext j
    fin_cases j <;> simp [ee, Fin.sum_univ_three]
  have h2 : fderiv ℝ (fun z => θ z • c) z = (fderiv ℝ θ z).smulRight c :=
    (hθ.hasFDerivAt.smul_const c).fderiv
  unfold divg
  rw [h2]
  conv_rhs => rw [h1, map_sum]
  simp [mul_comm]

theorem pressure_divg_add {φ ψ : E → E} {z : E} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) : divg (fun z => φ z + ψ z) z = divg φ z + divg ψ z := by
  unfold divg
  rw [fderiv_fun_add hφ hψ, ← Finset.sum_add_distrib]
  simp

theorem pressure_divg_sub {φ ψ : E → E} {z : E} (hφ : DifferentiableAt ℝ φ z)
    (hψ : DifferentiableAt ℝ ψ z) : divg (fun z => φ z - ψ z) z = divg φ z - divg ψ z := by
  unfold divg
  rw [fderiv_fun_sub hφ hψ, ← Finset.sum_sub_distrib]
  simp

/-- The pairing of a continuous function with the tube differs from the mean along the segment by at
most the oscillation of the function. -/
theorem pressure_tube_pairing {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {F : E → ℝ} (hF : ContinuousOn F (closure Ω)) {x y : E} {r e : ℝ}
    (hr : cthickening r (segment ℝ x y) ⊆ Ω)
    (hosc : ∀ u ∈ segment ℝ x y, ∀ z ∈ Ω, ‖z - u‖ ≤ r → |F z - F u| ≤ e) {η : E → ℝ}
    (hη : pressure_Kernel r η) :
    |(∫ z in Ω, pressure_tube η x y z * F z) - ∫ s in (0 : ℝ)..1, F (x + s • (y - x))| ≤ e := by
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  have hc : Continuous η := hη.smooth.continuous
  have hseg : segment ℝ x y ⊆ Ω := (self_subset_cthickening _).trans hr
  have hint : Integrable (Function.uncurry fun (s : ℝ) (z : E) => η (z - (x + s • (y - x))) * F z)
      ((volume.restrict (uIoc 0 1)).prod (volume.restrict Ω)) := by
    rw [Measure.prod_restrict]
    have h1 : ContinuousOn (Function.uncurry fun (s : ℝ) (z : E) =>
        η (z - (x + s • (y - x))) * F z) (Icc 0 1 ×ˢ closure Ω) := by
      refine ContinuousOn.mul ?_ (hF.comp continuousOn_snd fun q hq => hq.2)
      exact (hc.comp (f := fun q : ℝ × E => q.2 - (x + q.1 • (y - x)))
        (by fun_prop)).continuousOn
    refine (h1.integrableOn_compact (isCompact_Icc.prod hK)).mono_set ?_
    rw [uIoc_of_le zero_le_one]
    exact prod_mono Ioc_subset_Icc_self subset_closure
  have hswap : ∫ z in Ω, pressure_tube η x y z * F z
      = ∫ s in (0 : ℝ)..1, ∫ z in Ω, η (z - (x + s • (y - x))) * F z := by
    rw [intervalIntegral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact (intervalIntegral.integral_mul_const _ _).symm
  have hI1 : IntervalIntegrable (fun s : ℝ => ∫ z in Ω, η (z - (x + s • (y - x))) * F z)
      volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact hint.integral_prod_left
  have hI2 : IntervalIntegrable (fun s : ℝ => F (x + s • (y - x))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hF.comp (by fun_prop) fun s hs => subset_closure (hseg (pressure_point_mem hs))
  rw [hswap, ← intervalIntegral.integral_sub hI1 hI2, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e) ?_).trans (by simp)
  intro s hs
  rw [uIoc_of_le zero_le_one] at hs
  set u := x + s • (y - x) with hu
  have huK : u ∈ segment ℝ x y := pressure_point_mem (Ioc_subset_Icc_self hs)
  have hcu : Continuous fun z => η (z - u) := hc.comp (by fun_prop)
  have hout : ∀ z, z ∉ Ω → η (z - u) = 0 := by
    intro z hz
    refine hη.zero _ ?_
    by_contra hcon
    exact hz (hr (mem_cthickening_of_dist_le z _ r _ huK
      (by rw [dist_eq_norm]; exact not_lt.1 hcon)))
  have hone : ∫ z in Ω, η (z - u) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout,
      integral_sub_right_eq_self (fun z => η z) u, hη.integral]
  have hi1 : IntegrableOn (fun z => η (z - u) * F z) Ω :=
    ((hcu.continuousOn.mul hF).integrableOn_compact hK).mono_set subset_closure
  have hi2 : IntegrableOn (fun z => η (z - u)) Ω :=
    (hcu.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have heq : (∫ z in Ω, η (z - u) * F z) - F u = ∫ z in Ω, η (z - u) * (F z - F u) := by
    have h1 : F u = ∫ z in Ω, η (z - u) * F u := by rw [integral_mul_const, hone, one_mul]
    conv_lhs => rw [h1]
    rw [← integral_sub hi1 (hi2.mul_const _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    ring
  rw [heq]
  refine (norm_integral_le_of_norm_le (hi2.mul_const e) ?_).trans ?_
  · refine (ae_restrict_mem ho.measurableSet).mono fun z hz => ?_
    rw [norm_mul, Real.norm_of_nonneg (hη.nonneg _), Real.norm_eq_abs]
    by_cases hzr : ‖z - u‖ ≤ r
    · exact mul_le_mul_of_nonneg_left (hosc u huK z hz hzr) (hη.nonneg _)
    · rw [hη.zero _ (not_le.1 hzr)]; simp
  · rw [integral_mul_const, hone, one_mul]

/-- `v` is the limit of the pairings of `G` with smooth fields of compact support in `Ω` whose
divergence is the difference of a kernel at `a` and the same kernel at `x`. -/
def pressure_Carries (Ω : Set E) (G : E → E) (a x : E) (v : ℝ) : Prop :=
  ∀ e > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ η, pressure_Kernel r η → ∃ ψ : E → E,
    ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
    (∀ z, divg ψ z = η (z - a) - η (z - x)) ∧ |(∫ z in Ω, inner ℝ (G z) (ψ z)) - v| ≤ e

theorem pressure_carries_refl (Ω : Set E) (G : E → E) (a : E) : pressure_Carries Ω G a a 0 := by
  intro e he
  refine ⟨1, one_pos, fun r _ _ η _ => ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_,
    ?_, ?_⟩⟩
  · have : tsupport (fun _ : E => (0 : E)) = ∅ := tsupport_eq_empty_iff.2 rfl
    rw [this]; exact empty_subset _
  · intro z; simp [divg]
  · simpa using he.le

theorem pressure_integrableOn {Ω : Set E} (hb : Bornology.IsBounded Ω) {G ψ : E → E}
    (hG : ContinuousOn G (closure Ω)) (hψ : Continuous ψ) :
    IntegrableOn (fun z => (inner ℝ (G z) (ψ z) : ℝ)) Ω :=
  ((hG.inner hψ.continuousOn).integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem pressure_carries_trans {Ω : Set E} (hb : Bornology.IsBounded Ω) {G : E → E}
    (hG : ContinuousOn G (closure Ω)) {a x y : E} {v w : ℝ} (hv : pressure_Carries Ω G a x v)
    (hw : pressure_Carries Ω G x y w) : pressure_Carries Ω G a y (v + w) := by
  intro e he
  obtain ⟨r₁, hr₁, h₁⟩ := hv (e / 2) (by positivity)
  obtain ⟨r₂, hr₂, h₂⟩ := hw (e / 2) (by positivity)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr hrm η hη => ?_⟩
  obtain ⟨φ, a1, a2, a3, a4, a5⟩ := h₁ r hr (hrm.trans (min_le_left _ _)) η hη
  obtain ⟨ψ, b1, b2, b3, b4, b5⟩ := h₂ r hr (hrm.trans (min_le_right _ _)) η hη
  refine ⟨fun z => φ z + ψ z, a1.add b1, a2.add b2, ?_, ?_, ?_⟩
  · exact (tsupport_add φ ψ).trans (union_subset a3 b3)
  · intro z
    rw [pressure_divg_add ((a1.differentiable (by simp)) z) ((b1.differentiable (by simp)) z),
      a4, b4]
    ring
  · simp only [inner_add_right]
    rw [integral_add (pressure_integrableOn hb hG a1.continuous)
      (pressure_integrableOn hb hG b1.continuous)]
    rw [abs_le] at a5 b5 ⊢
    constructor <;> linarith [a5.1, a5.2, b5.1, b5.2]

theorem pressure_carries_seg {Ω : Set E} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {G : E → E} (hG : ContinuousOn G (closure Ω)) {x y : E} (hxy : segment ℝ x y ⊆ Ω) :
    pressure_Carries Ω G x y (pressure_seg G x y) := by
  intro e he
  have hF : ContinuousOn (fun z => (inner ℝ (G z) (y - x) : ℝ)) (closure Ω) :=
    hG.inner continuousOn_const
  have hKc : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r₁, hr₁, hr₁Ω⟩ := hKc.exists_cthickening_subset_open ho hxy
  obtain ⟨δ, hδ, hδb⟩ := Metric.uniformContinuousOn_iff_le.1
    (hb.isCompact_closure.uniformContinuousOn_of_continuous hF) e he
  refine ⟨min r₁ δ, lt_min hr₁ hδ, fun r hr hrm η hη => ?_⟩
  have hrΩ : cthickening r (segment ℝ x y) ⊆ Ω :=
    (cthickening_mono (hrm.trans (min_le_left _ _)) _).trans hr₁Ω
  have hθ := pressure_tube_contDiff hη.smooth x y
  have hsupp : tsupport (fun z => pressure_tube η x y z • (y - x))
      ⊆ cthickening r (segment ℝ x y) := by
    refine closure_minimal (fun z hz => ?_) isClosed_cthickening
    by_contra hcon
    exact hz (by simp [pressure_tube_zero hη hcon])
  refine ⟨fun z => pressure_tube η x y z • (y - x), hθ.smul contDiff_const, ?_, hsupp.trans hrΩ,
    ?_, ?_⟩
  · exact hKc.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp
  · intro z
    rw [pressure_divg_smul ((hθ.differentiable (by simp)) z), pressure_tube_fderiv hη.smooth]
  · simp only [inner_smul_right]
    refine pressure_tube_pairing ho hb hF hrΩ ?_ hη
    intro u hu z hz hzu
    have := hδb z (subset_closure hz) u (subset_closure (hxy hu))
      (by rw [dist_eq_norm]; exact hzu.trans (hrm.trans (min_le_right _ _)))
    rwa [Real.dist_eq] at this

/-- For a field orthogonal to the solenoidal test fields the value carried between two points is
unique. So line integrals along polygons with the same ends agree. -/
theorem pressure_carries_unique {Ω : Set E} (hb : Bornology.IsBounded Ω) {G : E → E}
    (hG : ContinuousOn G (closure Ω))
    (horth : ∀ φ, IsTestField Ω φ → ∫ x in Ω, inner ℝ (G x) (φ x) = 0) {a x : E} {v w : ℝ}
    (hv : pressure_Carries Ω G a x v) (hw : pressure_Carries Ω G a x w) : v = w := by
  by_contra hne
  have hpos : 0 < |v - w| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨r₁, hr₁, h₁⟩ := hv (|v - w| / 3) (by positivity)
  obtain ⟨r₂, hr₂, h₂⟩ := hw (|v - w| / 3) (by positivity)
  obtain ⟨η, hη⟩ := pressure_exists_kernel (lt_min hr₁ hr₂)
  obtain ⟨φ, a1, a2, a3, a4, a5⟩ := h₁ _ (lt_min hr₁ hr₂) (min_le_left _ _) η hη
  obtain ⟨ψ, b1, b2, b3, b4, b5⟩ := h₂ _ (lt_min hr₁ hr₂) (min_le_right _ _) η hη
  have htest : IsTestField Ω fun z => φ z - ψ z := by
    refine ⟨a1.sub b1, a2.sub b2, (tsupport_sub φ ψ).trans (union_subset a3 b3), fun z => ?_⟩
    rw [pressure_divg_sub ((a1.differentiable (by simp)) z) ((b1.differentiable (by simp)) z),
      a4, b4, sub_self]
  have h0 := horth _ htest
  simp only [inner_sub_right] at h0
  rw [integral_sub (pressure_integrableOn hb hG a1.continuous)
    (pressure_integrableOn hb hG b1.continuous)] at h0
  have h1 : |v - w| ≤ |v - w| / 3 + |v - w| / 3 := by
    rw [abs_le] at a5 b5
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [a5.1, a5.2, b5.1, b5.2]
  linarith

end NoSlip
