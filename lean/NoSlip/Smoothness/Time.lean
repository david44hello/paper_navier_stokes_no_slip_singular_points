-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Smoothness.Space

/-!
# From stationary to time-dependent test fields

The weak formulation with a stationary test field says that the pairing of the velocity with
the field is differentiable in time. A product rule gives the formulation with test fields that
depend on time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-! ### The pairings are continuous -/

/-- The pairing of a velocity with a field in the dual space. -/
def smoothness_pair : L6 →L[ℝ] Lp E (6 / 5) (volume : Measure E) →L[ℝ] ℝ :=
  smoothness_inner.lpPairing volume 6 (6 / 5)

theorem smoothness_pair_eq (v : L6) (f : Lp E (6 / 5) (volume : Measure E)) :
    smoothness_pair v f = ∫ x, inner ℝ (v x) (f x) := by
  rw [smoothness_pair, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

/-- One coordinate of a field times another field. -/
def smoothness_coord (i : Fin 3) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).comp
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : E →L[ℝ] ℝ)

theorem smoothness_coord_apply (i : Fin 3) (a c : E) : smoothness_coord i a c = a i • c := rfl

/-- The pairing of the quadratic source with a field, for the velocity `v` and gradient `h`. -/
def smoothness_quad (v : L6) (h : L2G) (f : Lp E 3 (volume : Measure E)) : ℝ :=
  -∑ i, (smoothness_comp i).lpPairing volume 2 2 h
    ((smoothness_coord i).holderL volume 6 3 2 v f)

theorem smoothness_quad_continuousOn {A : Set ℝ} {v : ℝ → L6} {h : ℝ → L2G}
    {f : ℝ → Lp E 3 (volume : Measure E)} (hv : ContinuousOn v A) (hh : ContinuousOn h A)
    (hf : ContinuousOn f A) : ContinuousOn (fun t => smoothness_quad (v t) (h t) (f t)) A := by
  unfold smoothness_quad
  refine (continuousOn_finsetSum _ fun i _ => ?_).neg
  exact (((smoothness_comp i).lpPairing volume 2 2).continuous.comp_continuousOn hh).clm_apply
    ((((smoothness_coord i).holderL volume 6 3 2).continuous.comp_continuousOn hv).clm_apply hf)

theorem smoothness_quad_eq (vel : L2G →L[ℝ] L6) (h : L2G) (f : Lp E 3 (volume : Measure E)) :
    ∫ x, inner ℝ (pathSource vel h h x) (f x) = smoothness_quad (vel h) h f := by
  have hi : ∀ i, (smoothness_comp i).lpPairing volume 2 2 h
      ((smoothness_coord i).holderL volume 6 3 2 (vel h) f)
      = ∫ x, inner ℝ (h x i) (vel h x i • f x) := by
    intro i
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(smoothness_coord i).coeFn_holder (r := 2) (vel h) f] with x hx
    rw [ContinuousLinearMap.holderL_apply_apply, hx, smoothness_comp_apply, smoothness_coord_apply]
  have hint : ∀ i, Integrable (fun x => inner ℝ (h x i) (vel h x i • f x))
      (volume : Measure E) := by
    intro i
    have h1 := (smoothness_comp i).memLp_of_bilin (r := 1) (Lp.memLp h)
      (Lp.memLp ((smoothness_coord i).holderL volume 6 3 2 (vel h) f))
    refine (memLp_one_iff_integrable.1 h1).congr ?_
    filter_upwards [(smoothness_coord i).coeFn_holder (r := 2) (vel h) f] with x hx
    rw [ContinuousLinearMap.holderL_apply_apply, hx, smoothness_comp_apply, smoothness_coord_apply]
  unfold smoothness_quad
  simp only [hi]
  rw [← integral_finsetSum _ fun i _ => hint i, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [pathSource, source, inner_smul_left, inner_add_left, inner_smul_right,
    RCLike.conj_to_real, Fin.sum_univ_three]
  ring

/-! ### The frozen test field -/

/-- The weak formulation in the form of an integral of a continuous function of time. -/
theorem smoothness_weak_deriv {Ω : Set E} {vel : L2G →L[ℝ] L6} {b : ℝ} {w : ℝ → Xs Ω}
    (hw : ContinuousOn w (Icc 0 b))
    (hweak : ∀ φ, IsTestField Ω φ → ∀ t ∈ Icc 0 b,
      (∫ x, inner ℝ (vel (w t) x) (φ x)) - ∫ x, inner ℝ (vel (w 0) x) (φ x)
        = ∫ s in (0 : ℝ)..t, ((∫ x, inner ℝ (pathSource vel (w s) (w s) x) (φ x))
            - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x)))
    {φ : E → E} (hφ : IsTestField Ω φ) {t : ℝ} (ht : t ∈ Ioo 0 b) :
    HasDerivAt (fun s => ∫ x, inner ℝ (vel (w s) x) (φ x))
      ((∫ x, inner ℝ (pathSource vel (w t) (w t) x) (φ x))
        - ∫ x, inner ℝ ((w t : L2G) x) (grad φ x)) t := by
  set f : Lp E 3 (volume : Measure E) :=
    (hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact).toLp with hf
  have hf' : ⇑f =ᵐ[volume] φ := MemLp.coeFn_toLp _
  set k : L2G := ((smoothness_grad_continuous hφ.smooth).memLp_of_hasCompactSupport
    (smoothness_grad_hasCompactSupport hφ.compact)).toLp with hk
  have hk' : ⇑k =ᵐ[volume] grad φ := MemLp.coeFn_toLp _
  set H : ℝ → ℝ := fun s => (∫ x, inner ℝ (pathSource vel (w s) (w s) x) (φ x))
    - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x) with hH
  have hHeq : ∀ s, H s = smoothness_quad (vel (w s)) (w s) f - inner ℝ (w s : L2G) k := by
    intro s
    rw [← smoothness_quad_eq, L2.inner_def]
    simp only [hH]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hf'] with x hx
      rw [hx]
    · refine integral_congr_ae ?_
      filter_upwards [hk'] with x hx
      rw [hx]
  have hwc : ContinuousOn (fun s => (w s : L2G)) (Icc 0 b) :=
    continuous_subtypeVal.comp_continuousOn hw
  have hHc : ContinuousOn H (Icc 0 b) := by
    refine ContinuousOn.congr ?_ fun s _ => hHeq s
    exact (smoothness_quad_continuousOn (vel.continuous.comp_continuousOn hwc) hwc
      continuousOn_const).sub (ContinuousOn.inner (𝕜 := ℝ) hwc continuousOn_const)
  have hd : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, H r) (H t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · refine (hHc.mono ?_).intervalIntegrable
      rw [uIcc_of_le ht.1.le]
      exact Icc_subset_Icc_right ht.2.le
    · exact (hHc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    · exact hHc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  refine (hd.const_add (∫ x, inner ℝ (vel (w 0) x) (φ x))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [hH, ← hweak φ hφ s (Ioo_subset_Icc_self hs)]
  ring

/-- A product rule for a pairing in which the first factor is only continuous. -/
theorem smoothness_hasDerivAt_pair {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (B : X →L[ℝ] Y →L[ℝ] ℝ) {V : ℝ → X} {Φ : ℝ → Y}
    {Φ' : Y} {d t : ℝ} (hV : ContinuousAt V t) (hΦ : HasDerivAt Φ Φ' t)
    (hd : HasDerivAt (fun s => B (V s) (Φ t)) d t) :
    HasDerivAt (fun s => B (V s) (Φ s)) (d + B (V t) Φ') t := by
  rw [hasDerivAt_iff_tendsto_slope] at *
  have h0 : Tendsto (fun s => B (V s)) (𝓝[≠] t) (𝓝 (B (V t))) :=
    (B.continuous.tendsto _).comp (hV.tendsto.mono_left nhdsWithin_le_nhds)
  have h1 : Tendsto (fun s => B (V s) (slope Φ t s)) (𝓝[≠] t) (𝓝 (B (V t) Φ')) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (B (V t), Φ')).comp (h0.prodMk_nhds hΦ)
  refine (hd.add h1).congr fun s => ?_
  simp only [slope_def_module, map_smul, map_sub, smul_eq_mul]
  ring

/-! ### Partial derivatives of functions of time and space -/

theorem smoothness_partial_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {t : ℝ} {x : E} (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun s => f (s, x)) (fderiv ℝ f (t, x) (1, 0)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hf.hasFDerivAt.comp_hasDerivAt t h1

theorem smoothness_partial_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} {t : ℝ} {x : E} (hf : DifferentiableAt ℝ f (t, x)) (v : E) :
    fderiv ℝ (fun y => f (t, y)) x v = fderiv ℝ f (t, x) (0, v) := by
  have h1 : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hasFDerivAt_prodMk_right t x
  have h2 : HasFDerivAt (fun y => f (t, y)) _ x := hf.hasFDerivAt.comp x h1
  rw [h2.fderiv]
  rfl

/-! ### Test fields that depend on time -/

/-- The weak formulation with test fields that depend on time and vanish near the final time. -/
theorem smoothness_time_weak {Ω : Set E} {vel : L2G →L[ℝ] L6} {b : ℝ} (hb : 0 < b) {w : ℝ → Xs Ω}
    (hw : ContinuousOn w (Icc 0 b))
    (hweak : ∀ φ, IsTestField Ω φ → ∀ t ∈ Icc 0 b,
      (∫ x, inner ℝ (vel (w t) x) (φ x)) - ∫ x, inner ℝ (vel (w 0) x) (φ x)
        = ∫ s in (0 : ℝ)..t, ((∫ x, inner ℝ (pathSource vel (w s) (w s) x) (φ x))
            - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x)))
    {φ : ℝ → E → E} (hφ : ContDiff ℝ ∞ (fun z : ℝ × E => φ z.1 z.2))
    (hc : HasCompactSupport (fun z : ℝ × E => φ z.1 z.2))
    (hs : tsupport (fun z : ℝ × E => φ z.1 z.2) ⊆ Iio b ×ˢ Ω) (hdiv : ∀ t x, divg (φ t) x = 0) :
    ∫ t in (0 : ℝ)..b, ((∫ x, inner ℝ (vel (w t) x) (deriv (fun s => φ s x) t))
        - (∫ x, inner ℝ ((w t : L2G) x) (grad (φ t) x))
        + ∫ x, inner ℝ (pathSource vel (w t) (w t) x) (φ t x))
      = - ∫ x, inner ℝ (vel (w 0) x) (φ 0 x) := by
  set ψ : ℝ × E → E := fun z => φ z.1 z.2 with hψ
  have hdiff : Differentiable ℝ ψ := hφ.differentiable (by simp)
  have hfd : Continuous (fderiv ℝ ψ) := hφ.continuous_fderiv (by simp)
  -- the slices are test fields
  have htest : ∀ t, IsTestField Ω (φ t) := by
    intro t
    have hsub : ∀ x ∈ tsupport (φ t), (t, x) ∈ tsupport ψ := by
      have hcl : IsClosed {x : E | (t, x) ∈ tsupport ψ} :=
        (isClosed_tsupport ψ).preimage (by fun_prop : Continuous fun x : E => (t, x))
      have : tsupport (φ t) ⊆ {x : E | (t, x) ∈ tsupport ψ} :=
        closure_minimal (fun x hx => subset_tsupport ψ hx) hcl
      exact this
    exact ⟨hφ.comp (contDiff_prodMk_right t), smoothness_slice_hasCompactSupport hc t,
      fun x hx => (hs (hsub x hx)).2, hdiv t⟩
  -- the time derivative
  set ψt : ℝ × E → E := fun z => fderiv ℝ ψ z (1, 0) with hψt
  have hψtc : Continuous ψt := hfd.clm_apply continuous_const
  have hψts : HasCompactSupport ψt := hc.fderiv_apply ℝ (1, 0)
  have hdt : ∀ t x, HasDerivAt (fun s => ψ (s, x)) (ψt (t, x)) t := fun t x =>
    smoothness_partial_time (hdiff (t, x))
  -- the gradient
  set γ : ℝ × E → G := fun z => WithLp.toLp 2 fun i => fderiv ℝ ψ z (0, ee i) with hγ
  have hγc : Continuous γ :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => hfd.clm_apply continuous_const)
  have hγs : HasCompactSupport γ := by
    refine HasCompactSupport.intro hc.isCompact fun z hz => ?_
    have h0 : fderiv ℝ ψ z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)
    ext i : 1
    simp [hγ, h0]
  have hγeq : ∀ t x, γ (t, x) = grad (φ t) x := by
    intro t x
    ext i : 1
    rw [smoothness_grad_apply]
    exact (smoothness_partial_space (hdiff (t, x)) (ee i)).symm
  set V : ℝ → L6 := fun t => vel (w t) with hV
  have hwc : ContinuousOn (fun s => (w s : L2G)) (Icc 0 b) :=
    continuous_subtypeVal.comp_continuousOn hw
  have hVc : ContinuousOn V (Icc 0 b) := vel.continuous.comp_continuousOn hwc
  set Φ := smoothness_slice (6 / 5) hφ.continuous hc with hΦ
  set Φt := smoothness_slice (6 / 5) hψtc hψts with hΦt
  set Φ₃ := smoothness_slice 3 hφ.continuous hc with hΦ₃
  set Γ := smoothness_slice 2 hγc hγs with hΓ
  have e0 : ∀ s t, smoothness_pair (V s) (Φ t) = ∫ x, inner ℝ (vel (w s) x) (φ t x) := by
    intro s t
    rw [smoothness_pair_eq]
    refine integral_congr_ae ?_
    filter_upwards [smoothness_slice_coe (6 / 5) hφ.continuous hc t] with x hx
    rw [hΦ, hx]
  have e1 : ∀ t, smoothness_pair (V t) (Φt t)
      = ∫ x, inner ℝ (vel (w t) x) (deriv (fun s => φ s x) t) := by
    intro t
    rw [smoothness_pair_eq]
    refine integral_congr_ae ?_
    filter_upwards [smoothness_slice_coe (6 / 5) hψtc hψts t] with x hx
    rw [hΦt, hx, ← (hdt t x).deriv]
  have e2 : ∀ t, (inner ℝ (w t : L2G) (Γ t) : ℝ)
      = ∫ x, inner ℝ ((w t : L2G) x) (grad (φ t) x) := by
    intro t
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [smoothness_slice_coe 2 hγc hγs t] with x hx
    rw [hΓ, hx, hγeq]
  have e3 : ∀ t, smoothness_quad (V t) (w t) (Φ₃ t)
      = ∫ x, inner ℝ (pathSource vel (w t) (w t) x) (φ t x) := by
    intro t
    rw [hV, ← smoothness_quad_eq]
    refine integral_congr_ae ?_
    filter_upwards [smoothness_slice_coe 3 hφ.continuous hc t] with x hx
    rw [hΦ₃, hx]
  set m' : ℝ → ℝ := fun t => (∫ x, inner ℝ (vel (w t) x) (deriv (fun s => φ s x) t))
        - (∫ x, inner ℝ ((w t : L2G) x) (grad (φ t) x))
        + ∫ x, inner ℝ (pathSource vel (w t) (w t) x) (φ t x) with hm'
  have hm'c : ContinuousOn m' (Icc 0 b) := by
    have h1 : ContinuousOn (fun t => smoothness_pair (V t) (Φt t)
        - (inner ℝ (w t : L2G) (Γ t) : ℝ) + smoothness_quad (V t) (w t) (Φ₃ t)) (Icc 0 b) := by
      refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
      · exact (smoothness_pair.continuous.comp_continuousOn hVc).clm_apply
          (smoothness_slice_continuous _ _ _).continuousOn
      · exact ContinuousOn.inner (𝕜 := ℝ) hwc (smoothness_slice_continuous _ _ _).continuousOn
      · exact smoothness_quad_continuousOn hVc hwc (smoothness_slice_continuous _ _ _).continuousOn
    refine h1.congr fun t _ => ?_
    simp only [hm', e1, e2, e3]
  have hmc : ContinuousOn (fun t => smoothness_pair (V t) (Φ t)) (Icc 0 b) :=
    (smoothness_pair.continuous.comp_continuousOn hVc).clm_apply
      (smoothness_slice_continuous _ _ _).continuousOn
  have hmd : ∀ t ∈ Ioo 0 b, HasDerivAt (fun t => smoothness_pair (V t) (Φ t)) (m' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => smoothness_pair (V s) (Φ t))
        ((∫ x, inner ℝ (pathSource vel (w t) (w t) x) (φ t x))
          - ∫ x, inner ℝ ((w t : L2G) x) (grad (φ t) x)) t := by
      simp only [e0]
      exact smoothness_weak_deriv hw hweak (htest t) ht
    have h2 := smoothness_hasDerivAt_pair smoothness_pair
      (hVc.continuousAt (Icc_mem_nhds ht.1 ht.2))
      (smoothness_slice_hasDerivAt (6 / 5) hφ.continuous hc hψtc hψts hdt t) h1
    refine h2.congr_deriv ?_
    rw [← hΦt, e1, hm']
    ring
  have hfin := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hmc hmd
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hb.le]))
  rw [hfin, e0, e0]
  have hzero : ∀ x, φ b x = 0 := by
    intro x
    by_contra h
    have : (b, x) ∈ tsupport ψ := subset_tsupport ψ h
    exact lt_irrefl b (hs this).1
  simp only [hzero, inner_zero_right, integral_zero, zero_sub]

end NoSlip
