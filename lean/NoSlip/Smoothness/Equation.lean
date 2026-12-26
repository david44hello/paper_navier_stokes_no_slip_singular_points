-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Smoothness.Time
public import NoSlip.Smoothness.Gradient

/-!
# The equation in the domain

A smooth velocity that satisfies the weak formulation satisfies the equation in the weak sense
at each time: the residual is orthogonal to the solenoidal test fields. The residual is smooth
up to the wall and up to the final time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The closed cylinder without its bottom. -/
def smoothness_cyl (b : ℝ) (Ω : Set E) : Set (ℝ × E) := Ioc 0 b ×ˢ closure Ω

theorem smoothness_slice_contDiffOn {b : ℝ} {Ω : Set E} {u : ℝ → E → E}
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (smoothness_cyl b Ω)) {t : ℝ}
    (ht : t ∈ Ioc 0 b) : ContDiffOn ℝ ∞ (u t) (closure Ω) :=
  hu.comp (contDiff_prodMk_right t).contDiffOn fun _ hx => ⟨ht, hx⟩

theorem smoothness_open_subset (b : ℝ) (Ω : Set E) : Ioo 0 b ×ˢ Ω ⊆ smoothness_cyl b Ω :=
  prod_mono Ioo_subset_Ioc_self subset_closure

/-- Differentiation in time of the pairing of a smooth velocity with a test field. -/
theorem smoothness_deriv_pairing {b : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {u : ℝ → E → E}
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo 0 b ×ˢ Ω)) {φ : E → E}
    (hφ : IsTestField Ω φ) {t : ℝ} (ht : t ∈ Ioo 0 b) :
    HasDerivAt (fun s => ∫ x, inner ℝ (u s x) (φ x))
      (∫ x, inner ℝ (deriv (fun s => u s x) t) (φ x)) t := by
  set U : ℝ × E → E := fun z => u z.1 z.2 with hU
  have hO : IsOpen (Ioo 0 b ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have hdiff : ∀ z ∈ Ioo 0 b ×ˢ Ω, DifferentiableAt ℝ U z := fun z hz =>
    (hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hUt : ContinuousOn (fun z => fderiv ℝ U z (1, 0)) (Ioo 0 b ×ˢ Ω) :=
    (hu.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo (a := (0 : ℝ)) (b := b)) t ht
  have hsub : closedBall t (δ / 2) ⊆ Ioo 0 b :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hK : IsCompact (closedBall t (δ / 2) ×ˢ tsupport φ) :=
    (isCompact_closedBall t (δ / 2)).prod hφ.compact.isCompact
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hUt.mono (prod_mono hsub hφ.support))
  have hslice : ∀ s ∈ Ioo 0 b, ContinuousOn (u s) Ω := fun s hs =>
    hu.continuousOn.comp (by fun_prop : Continuous fun x : E => (s, x)).continuousOn
      fun x hx => ⟨hs, hx⟩
  have hslice' : ContinuousOn (fun x => fderiv ℝ U (t, x) (1, 0)) Ω :=
    hUt.comp (by fun_prop : Continuous fun x : E => (t, x)).continuousOn fun x hx => ⟨ht, hx⟩
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := fun s x => inner ℝ (u s x) (φ x))
    (F' := fun s x => inner ℝ (fderiv ℝ U (s, x) (1, 0)) (φ x)) (x₀ := t)
    (s := ball t (δ / 2)) (bound := fun x => C * ‖φ x‖) (ball_mem_nhds t (by positivity))
    (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact (smoothness_continuous_bilin hΩ smoothness_inner (hslice s hs) hφ.smooth.continuous
        hφ.support).aestronglyMeasurable)
    (smoothness_integrable_bilin hΩ smoothness_inner (hslice t ht) hφ.smooth.continuous
      hφ.compact hφ.support)
    (smoothness_continuous_bilin hΩ smoothness_inner hslice' hφ.smooth.continuous
      hφ.support).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => by
      by_cases hx : x ∈ tsupport φ
      · refine (norm_inner_le_norm _ _).trans ?_
        gcongr
        exact hC (s, x) ⟨ball_subset_closedBall hs, hx⟩
      · simp [image_eq_zero_of_notMem_tsupport hx])
    ((hφ.smooth.continuous.integrable_of_hasCompactSupport hφ.compact).norm.const_mul C)
    (Eventually.of_forall fun x s hs => by
      by_cases hx : x ∈ tsupport φ
      · have h1 := smoothness_partial_time
          (hdiff (s, x) ⟨hsub (ball_subset_closedBall hs), hφ.support hx⟩)
        have h2 := h1.inner ℝ (hasDerivAt_const s (φ x))
        simpa using h2
      · simp only [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]
        exact hasDerivAt_const s 0)).2
  refine h.congr_deriv ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · simp only [(smoothness_partial_time (hdiff (t, x) ⟨ht, hφ.support hx⟩)).deriv.symm]
    rfl
  · simp only [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]

/-- The quadratic source of a smooth velocity is minus the transport term. -/
theorem smoothness_source_eq {vel : L2G →L[ℝ] L6} {g : L2G} {u : E → E} {x : E}
    (h1 : vel g x = u x) (h2 : g x = grad u x) : pathSource vel g g x = -adv u u x := by
  have hv : u x = ∑ i, u x i • ee i := by
    ext j
    simp [ee, Finset.sum_apply, Pi.single_apply]
  unfold pathSource source adv
  conv_rhs => rw [hv]
  rw [map_sum, h1, h2, ← Finset.sum_neg_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smoothness_grad_apply]
  module

/-- Integration by parts for the Laplacian against a test field. -/
theorem smoothness_lap_parts {Ω : Set E} (hΩ : IsOpen Ω) {u φ : E → E} (hu : ContDiffOn ℝ ∞ u Ω)
    (hφ : IsTestField Ω φ) :
    ∫ x, inner ℝ (grad u x) (grad φ x) = - ∫ x, inner ℝ (lap u x) (φ x) := by
  have hpart : ∀ i, ContDiffOn ℝ ∞ (fun y => fderiv ℝ u y (ee i)) Ω := fun i =>
    (hu.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have i1 : ∀ i, Integrable (fun x => inner ℝ (fderiv ℝ u x (ee i)) (fderiv ℝ φ x (ee i)))
      (volume : Measure E) := fun i =>
    smoothness_integrable_bilin hΩ smoothness_inner (hpart i).continuousOn
      ((hφ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφ.compact.fderiv_apply ℝ (ee i))
      ((tsupport_fderiv_apply_subset ℝ (ee i)).trans hφ.support)
  have i2 : ∀ i, Integrable
      (fun x => inner ℝ (fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i)) (φ x))
      (volume : Measure E) := fun i =>
    smoothness_integrable_bilin hΩ smoothness_inner
      (smoothness_continuousOn_partial hΩ (hpart i) (ee i)) hφ.smooth.continuous hφ.compact
      hφ.support
  have e1 : ∀ x, (inner ℝ (grad u x) (grad φ x) : ℝ)
      = ∑ i, inner ℝ (fderiv ℝ u x (ee i)) (fderiv ℝ φ x (ee i)) := fun x => by
    rw [PiLp.inner_apply]
    rfl
  have e2 : ∀ x, (inner ℝ (lap u x) (φ x) : ℝ)
      = ∑ i, inner ℝ (fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i)) (φ x) := fun x => by
    rw [lap, sum_inner]
  simp only [e1, e2]
  rw [integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothness_parts_open hΩ (hpart i) hφ.smooth hφ.compact hφ.support (ee i), neg_neg]

/-- At interior times the equation holds against all solenoidal test fields. -/
theorem smoothness_weak_equation {Ω : Set E} (hΩ : IsOpen Ω) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {b : ℝ} {w : ℝ → Xs Ω} (hw : ContinuousOn w (Icc 0 b))
    (hweak : ∀ φ, IsTestField Ω φ → ∀ t ∈ Icc 0 b,
      (∫ x, inner ℝ (vel (w t) x) (φ x)) - ∫ x, inner ℝ (vel (w 0) x) (φ x)
        = ∫ s in (0 : ℝ)..t, ((∫ x, inner ℝ (pathSource vel (w s) (w s) x) (φ x))
            - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x)))
    {u : ℝ → E → E} (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (smoothness_cyl b Ω))
    (hae : ∀ t ∈ Ioc 0 b, ⇑(vel (w t)) =ᵐ[volume.restrict Ω] u t)
    {φ : E → E} (hφ : IsTestField Ω φ) {t : ℝ} (ht : t ∈ Ioo 0 b) :
    ∫ x, inner ℝ (deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x) (φ x) = 0 := by
  have ht' : t ∈ Ioc 0 b := Ioo_subset_Ioc_self ht
  have huO := hu.mono (smoothness_open_subset b Ω)
  have hO : IsOpen (Ioo 0 b ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have hut : ContDiffOn ℝ ∞ (u t) Ω := (smoothness_slice_contDiffOn hu ht').mono subset_closure
  have hzero : ∀ x ∉ Ω, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.support h)
  -- the two derivatives of the pairing
  have d1 := smoothness_weak_deriv hw hweak hφ ht
  have d2 := smoothness_deriv_pairing hΩ huO hφ ht
  have hEq : (fun s => ∫ x, inner ℝ (vel (w s) x) (φ x))
      =ᶠ[𝓝 t] fun s => ∫ x, inner ℝ (u s x) (φ x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).1 (hae s (Ioo_subset_Ioc_self hs))]
      with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [hx hxΩ]
    · rw [hzero x hxΩ, inner_zero_right, inner_zero_right]
  have hder := d1.unique (d2.congr_of_eventuallyEq hEq)
  have hvu := (ae_restrict_iff' hΩ.measurableSet).1 (hae t ht')
  have hgr := smoothness_classical_grad hΩ hvel (w t).2 hut (hae t ht')
  have e1 : ∫ x, inner ℝ (pathSource vel (w t) (w t) x) (φ x)
      = - ∫ x, inner ℝ (adv (u t) (u t) x) (φ x) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hvu, hgr] with x h1 h2
    by_cases hxΩ : x ∈ Ω
    · rw [smoothness_source_eq (h1 hxΩ) (h2 hxΩ), inner_neg_left]
    · rw [hzero x hxΩ, inner_zero_right, inner_zero_right, neg_zero]
  have e2 : ∫ x, inner ℝ ((w t : L2G) x) (grad φ x) = - ∫ x, inner ℝ (lap (u t) x) (φ x) := by
    rw [← smoothness_lap_parts hΩ hut hφ]
    refine integral_congr_ae ?_
    filter_upwards [hgr] with x h2
    by_cases hxΩ : x ∈ Ω
    · rw [h2 hxΩ]
    · rw [smoothness_grad_support fun h => hxΩ (hφ.support h), inner_zero_right, inner_zero_right]
  rw [e1, e2] at hder
  -- continuity of the three terms in the domain
  have c1 : ContinuousOn (fun x => deriv (fun s => u s x) t) Ω := by
    have h1 : ContinuousOn (fun x => fderiv ℝ (fun z : ℝ × E => u z.1 z.2) (t, x) (1, 0)) Ω :=
      ((huO.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const).comp
        (by fun_prop : Continuous fun x : E => (t, x)).continuousOn fun x hx => ⟨ht, hx⟩
    refine h1.congr fun x hx => ?_
    exact (smoothness_partial_time (f := fun z : ℝ × E => u z.1 z.2)
      ((huO.contDiffAt (hO.mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp))).deriv
  have c2 : ContinuousOn (fun x => adv (u t) (u t) x) Ω :=
    (hut.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply hut.continuousOn
  have c3 : ContinuousOn (fun x => lap (u t) x) Ω := by
    unfold lap
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact smoothness_continuousOn_partial hΩ
      ((hut.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const) (ee i)
  have i1 := smoothness_integrable_bilin hΩ smoothness_inner c1 hφ.smooth.continuous hφ.compact
    hφ.support
  have i2 := smoothness_integrable_bilin hΩ smoothness_inner c2 hφ.smooth.continuous hφ.compact
    hφ.support
  have i3 := smoothness_integrable_bilin hΩ smoothness_inner c3 hφ.smooth.continuous hφ.compact
    hφ.support
  simp only [smoothness_inner_apply] at i1 i2 i3
  have i12 : Integrable (fun x => (inner ℝ (deriv (fun s => u s x) t) (φ x) : ℝ)
      + inner ℝ (adv (u t) (u t) x) (φ x)) (volume : Measure E) := i1.add i2
  simp only [inner_sub_left, inner_add_left]
  rw [integral_sub i12 i3, integral_add i1 i2, ← hder]
  ring

/-! ### The residual up to the wall -/

/-- The derivative in space and time within the closed cylinder. -/
def smoothness_D (b : ℝ) (Ω : Set E) (u : ℝ → E → E) (z : ℝ × E) : ℝ × E →L[ℝ] E :=
  fderivWithin ℝ (fun z : ℝ × E => u z.1 z.2) (smoothness_cyl b Ω) z

/-- The pressure gradient that the equation prescribes, with derivatives within the closed
cylinder. -/
def smoothness_residual (b : ℝ) (Ω : Set E) (u : ℝ → E → E) (t : ℝ) (x : E) : E :=
  -(smoothness_D b Ω u (t, x) (1, 0) + smoothness_D b Ω u (t, x) (0, u t x)
    - ∑ i, fderivWithin ℝ (fun z => smoothness_D b Ω u z (0, ee i)) (smoothness_cyl b Ω) (t, x)
        (0, ee i))

theorem smoothness_residual_contDiffOn {b : ℝ} {Ω : Set E}
    (hΩ : IsSmoothBoundedDomain Ω) {u : ℝ → E → E}
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (smoothness_cyl b Ω)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => smoothness_residual b Ω u z.1 z.2) (smoothness_cyl b Ω) := by
  have hS : UniqueDiffOn ℝ (smoothness_cyl b Ω) :=
    (uniqueDiffOn_Ioc 0 b).prod (uniqueDiffOn_closure hΩ)
  have hD : ContDiffOn ℝ ∞ (smoothness_D b Ω u) (smoothness_cyl b Ω) :=
    hu.fderivWithin hS (by simp)
  unfold smoothness_residual
  refine ContDiffOn.neg (ContDiffOn.sub (ContDiffOn.add ?_ ?_) (ContDiffOn.sum fun i _ => ?_))
  · exact hD.clm_apply contDiffOn_const
  · exact hD.clm_apply (contDiffOn_const.prodMk hu)
  · exact ((hD.clm_apply contDiffOn_const).fderivWithin hS (by simp)).clm_apply contDiffOn_const

/-- At interior points the residual is the classical one. -/
theorem smoothness_residual_eq {b : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {u : ℝ → E → E}
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (smoothness_cyl b Ω)) {t : ℝ}
    (ht : t ∈ Ioo 0 b) {x : E} (hx : x ∈ Ω) : smoothness_residual b Ω u t x
      = -(deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x) := by
  set U : ℝ × E → E := fun z => u z.1 z.2 with hU
  have hO : IsOpen (Ioo 0 b ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have hz : (t, x) ∈ Ioo 0 b ×ˢ Ω := ⟨ht, hx⟩
  have huO : ContDiffOn ℝ ∞ U (Ioo 0 b ×ˢ Ω) := hu.mono (smoothness_open_subset b Ω)
  have hdiff : ∀ z ∈ Ioo 0 b ×ˢ Ω, DifferentiableAt ℝ U z := fun z hz =>
    (huO.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hnhds : ∀ z ∈ Ioo 0 b ×ˢ Ω, smoothness_cyl b Ω ∈ 𝓝 z := fun z hz =>
    mem_of_superset (hO.mem_nhds hz) (smoothness_open_subset b Ω)
  have hD : ∀ z ∈ Ioo 0 b ×ˢ Ω, smoothness_D b Ω u z = fderiv ℝ U z := fun z hz =>
    fderivWithin_of_mem_nhds (hnhds z hz)
  have e1 : fderiv ℝ U (t, x) (1, 0) = deriv (fun s => u s x) t :=
    (smoothness_partial_time (hdiff _ hz)).deriv.symm
  have e2 : fderiv ℝ U (t, x) (0, u t x) = adv (u t) (u t) x :=
    (smoothness_partial_space (hdiff _ hz) (u t x)).symm
  have e3 : ∀ i, fderivWithin ℝ (fun z => smoothness_D b Ω u z (0, ee i)) (smoothness_cyl b Ω)
      (t, x) (0, ee i) = fderiv ℝ (fun y => fderiv ℝ (u t) y (ee i)) x (ee i) := by
    intro i
    have h1 : (fun z => smoothness_D b Ω u z (0, ee i)) =ᶠ[𝓝 (t, x)]
        fun z => fderiv ℝ U z (0, ee i) := by
      filter_upwards [hO.mem_nhds hz] with z hz
      rw [hD z hz]
    have h2 : (fun y => fderiv ℝ (u t) y (ee i)) =ᶠ[𝓝 x] fun y => fderiv ℝ U (t, y) (0, ee i) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact smoothness_partial_space (hdiff (t, y) ⟨ht, hy⟩) (ee i)
    have h3 : DifferentiableAt ℝ (fun z => fderiv ℝ U z (0, ee i)) (t, x) := by
      have := (huO.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply
        (contDiffOn_const (c := ((0 : ℝ), ee i)))
      exact (this.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    rw [fderivWithin_of_mem_nhds (hnhds _ hz), h1.fderiv_eq, h2.fderiv_eq]
    exact (smoothness_partial_space h3 (ee i)).symm
  unfold smoothness_residual lap
  rw [hD _ hz, e1, e2]
  simp only [e3]

/-- The residual is orthogonal to the test fields at interior times. -/
theorem smoothness_residual_orth_interior {b : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {u : ℝ → E → E}
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (smoothness_cyl b Ω)) {t : ℝ}
    (ht : t ∈ Ioo 0 b) {φ : E → E} (hφ : IsTestField Ω φ)
    (heq : ∫ x, inner ℝ (deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x) (φ x) = 0) :
    ∫ x in Ω, inner ℝ (smoothness_residual b Ω u t x) (φ x) = 0 := by
  have h1 : ∫ x in Ω, inner ℝ (smoothness_residual b Ω u t x) (φ x)
      = ∫ x in Ω, -inner ℝ (deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x)
          (φ x) := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    simp only [smoothness_residual_eq hΩ hu ht hx, inner_neg_left]
  rw [h1, integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero, heq, neg_zero]
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.support h), inner_zero_right]

/-- A field that is continuous up to the final time and orthogonal to a test field before it is
orthogonal also at the final time. -/
theorem smoothness_orth_final {t : ℝ} (ht : 0 < t) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : ℝ → E → E} (hres : ContinuousOn (fun z : ℝ × E => g z.1 z.2) (smoothness_cyl t Ω))
    {φ : E → E} (hφ : IsTestField Ω φ)
    (hint : ∀ s ∈ Ioo 0 t, ∫ x in Ω, inner ℝ (g s x) (φ x) = 0) :
    ∫ x in Ω, inner ℝ (g t x) (φ x) = 0 := by
  have hK : IsCompact (Icc (t / 2) t ×ˢ tsupport φ) := isCompact_Icc.prod hφ.compact.isCompact
  have hKS : Icc (t / 2) t ×ˢ tsupport φ ⊆ smoothness_cyl t Ω := fun z hz =>
    ⟨⟨by have := hz.1.1; linarith, hz.1.2⟩, subset_closure (hφ.support hz.2)⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hres.mono hKS)
  have hslice : ∀ s ∈ Ioc 0 t, ContinuousOn (g s) Ω := fun s hs =>
    hres.comp (by fun_prop : Continuous fun x : E => (s, x)).continuousOn
      fun x hx => ⟨hs, subset_closure hx⟩
  have hmem : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo (t / 2) t :=
    Ioo_mem_nhdsLT (by linarith)
  have hlim : Tendsto (fun s => ∫ x in Ω, inner ℝ (g s x) (φ x)) (𝓝[<] t)
      (𝓝 (∫ x in Ω, inner ℝ (g t x) (φ x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C * ‖φ x‖) ?_ ?_ ?_ ?_
    · filter_upwards [hmem] with s hs
      exact (smoothness_continuous_bilin hΩ smoothness_inner
        (hslice s ⟨by linarith [hs.1], hs.2.le⟩) hφ.smooth.continuous
        hφ.support).aestronglyMeasurable
    · filter_upwards [hmem] with s hs
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ tsupport φ
      · refine (norm_inner_le_norm _ _).trans ?_
        gcongr
        exact hC (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · exact ((hφ.smooth.continuous.integrable_of_hasCompactSupport
        hφ.compact).norm.const_mul C).restrict
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ tsupport φ
      · have h1 : Tendsto (fun s : ℝ => (s, x)) (𝓝[<] t) (𝓝[smoothness_cyl t Ω] (t, x)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact ((by fun_prop : Continuous fun s : ℝ => (s, x)).tendsto t).mono_left
              nhdsWithin_le_nhds
          · filter_upwards [hmem] with s hs
            exact hKS ⟨⟨hs.1.le, hs.2.le⟩, hx⟩
        have h2 := (hres (t, x) (hKS ⟨⟨by linarith, le_rfl⟩, hx⟩)).tendsto.comp h1
        exact Filter.Tendsto.inner h2 tendsto_const_nhds
      · simp only [image_eq_zero_of_notMem_tsupport hx, inner_zero_right]
        exact tendsto_const_nhds
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hmem] with s hs
  exact (hint s ⟨by linarith [hs.1], hs.2⟩).symm

/-- The residual is orthogonal to the test fields, also at the final time. -/
theorem smoothness_residual_orth {b : ℝ} (hb : 0 < b) {Ω : Set E}
    (hΩ : IsSmoothBoundedDomain Ω) {u : ℝ → E → E}
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (smoothness_cyl b Ω))
    (heq : ∀ t ∈ Ioo 0 b, ∀ φ, IsTestField Ω φ →
      ∫ x, inner ℝ (deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x) (φ x) = 0) :
    ∀ t ∈ Ioc 0 b, ∀ φ, IsTestField Ω φ →
      ∫ x in Ω, inner ℝ (smoothness_residual b Ω u t x) (φ x) = 0 := by
  intro t ht φ hφ
  have hint : ∀ s ∈ Ioo 0 b, ∫ x in Ω, inner ℝ (smoothness_residual b Ω u s x) (φ x) = 0 :=
    fun s hs => smoothness_residual_orth_interior hΩ.isOpen hu hs hφ (heq s hs φ hφ)
  rcases ht.2.lt_or_eq with hlt | heqb
  · exact hint t ⟨ht.1, hlt⟩
  · rw [heqb]
    exact smoothness_orth_final hb hΩ.isOpen (smoothness_residual_contDiffOn hΩ hu).continuousOn
      hφ hint

end NoSlip
