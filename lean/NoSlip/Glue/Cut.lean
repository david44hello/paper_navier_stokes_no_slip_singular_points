-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Glue.Fields

/-!
# The path of the cut off profile

The cutoff of the profile as a continuous path in the energy space, its distance to the
profile, its support, and its integral at time zero.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The norm of a bounded field that vanishes outside a ball. -/
theorem glue_norm_le_of_ball {f : L2G} {y : E} {r ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ᵐ x ∂(volume : Measure E), (x ∉ closedBall y r → f x = 0) ∧ ‖f x‖ ≤ ε) :
    ‖f‖ ≤ ε * volume.real (closedBall y r) ^ (1 / 2 : ℝ) := by
  have h1 := norm_indicatorConstLp (μ := (volume : Measure E)) (p := 2) (c := ε)
    (hs := measurableSet_closedBall (x := y) (ε := r)) (hμs := measure_closedBall_lt_top.ne)
    (by norm_num) (by norm_num)
  rw [Real.norm_of_nonneg hε] at h1
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at h1
  rw [← h1]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [h, indicatorConstLp_coeFn (μ := (volume : Measure E)) (p := 2) (c := ε)
    (hs := measurableSet_closedBall (x := y) (ε := r))
    (hμs := measure_closedBall_lt_top.ne)] with x hx hi
  rw [hi]
  by_cases hxy : x ∈ closedBall y r
  · rw [indicator_of_mem hxy, Real.norm_of_nonneg hε]
    exact hx.2
  · rw [indicator_of_notMem hxy, hx.1 hxy]
    simp

/-- The norm of a class from a bound of its square integral. -/
theorem glue_norm_le_of_lintegral {f : L2G} {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal c) : ‖f‖ ≤ √c := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable f)]
  refine ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg c) ?_
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hc (by norm_num)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  simpa using h

section Cutoff

variable {P : Profile} {C R : ℝ} {a : ℝ → E → E} {D : Set E} {y : E}

theorem glue_cutoff_mono {C' : ℝ} (ha : IsCutoff P C R a) (hR : 0 < R) (h : C ≤ C') :
    IsCutoff P C' R a where
  smooth := ha.smooth
  test := ha.test
  support := ha.support
  eq_U := ha.eq_U
  bound t ht x hx :=
    ⟨((ha.bound t ht x hx).1).trans (mul_le_mul_of_nonneg_right h (by positivity)),
      ((ha.bound t ht x hx).2).trans (mul_le_mul_of_nonneg_right h (by positivity))⟩
  close t ht := (ha.close t ht).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (by positivity)))

theorem glue_exists_path (ha : IsCutoff P C R a) (hD : ball y R ⊆ D) :
    ∃ α : ℝ → Xs D, ∀ t ∈ Ico (0 : ℝ) 1,
      ⇑(α t : L2G) =ᵐ[volume] fun x => grad (a t) (x - y) := by
  have h : ∀ t : ℝ, ∃ g : Xs D, t ∈ Ico (0 : ℝ) 1 →
      ⇑(g : L2G) =ᵐ[volume] fun x => grad (a t) (x - y) := by
    intro t
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · obtain ⟨g, hg⟩ := glue_exists_class
        (glue_testField_mono (glue_testField_ball (ha.test t ht.2) y) hD)
      refine ⟨g, fun _ => hg.trans (Eventually.of_forall fun x => ?_)⟩
      exact glue_grad_shift (a t) y x
    · exact ⟨0, fun h1 => absurd h1 ht⟩
  choose α hα using h
  exact ⟨α, hα⟩

/-- The space gradient of the cutoff is jointly continuous. -/
theorem glue_cutoff_grad_continuousOn (ha : IsCutoff P C R a) :
    ContinuousOn (fun z : ℝ × E => grad (a z.1) z.2) (Iio 1 ×ˢ univ) := by
  have ho : IsOpen (Iio (1 : ℝ) ×ˢ (univ : Set E)) := isOpen_Iio.prod isOpen_univ
  have hc := ha.smooth.continuousOn_fderiv_of_isOpen ho (by simp)
  have h1 : ∀ i : Fin 3, ContinuousOn
      (fun z : ℝ × E => fderiv ℝ (fun z : ℝ × E => a z.1 z.2) z ((0 : ℝ), ee i))
      (Iio 1 ×ˢ univ) := fun i => hc.clm_apply continuousOn_const
  have h2 : ContinuousOn (fun z : ℝ × E => (WithLp.toLp 2 fun i =>
      fderiv ℝ (fun z : ℝ × E => a z.1 z.2) z ((0 : ℝ), ee i) : G)) (Iio 1 ×ˢ univ) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 h1)
  refine h2.congr fun z hz => ?_
  have hd : HasFDerivAt (fun z : ℝ × E => a z.1 z.2)
      (fderiv ℝ (fun z : ℝ × E => a z.1 z.2) (z.1, z.2)) (z.1, z.2) :=
    ((ha.smooth.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h3 := (hd.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  unfold grad
  congr 1
  funext i
  have h4 : fderiv ℝ (a z.1) z.2 = (fderiv ℝ (fun z : ℝ × E => a z.1 z.2) (z.1, z.2)).comp
      (ContinuousLinearMap.inr ℝ ℝ E) := h3
  rw [h4]
  simp

theorem glue_path_continuousOn (ha : IsCutoff P C R a) {α : ℝ → Xs D}
    (hα : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(α t : L2G) =ᵐ[volume] fun x => grad (a t) (x - y)) :
    ContinuousOn α (Ico 0 1) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨r, -, hr⟩ := ha.support
  set m := volume.real (closedBall y r) ^ (1 / 2 : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hδ : 0 < ε / (m + 1) := by positivity
  have hgc := glue_cutoff_grad_continuousOn ha
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ z ∈ closedBall (0 : E) r,
      ‖grad (a t) z - grad (a t₀) z‖ < ε / (m + 1) := by
    refine (isCompact_closedBall (0 : E) r).eventually_forall_of_forall_eventually
      (P := fun t z => ‖grad (a t) z - grad (a t₀) z‖ < ε / (m + 1)) fun z _ => ?_
    have h1 : ContinuousAt (fun w : ℝ × E => grad (a w.1) w.2) (t₀, z) :=
      hgc.continuousAt ((isOpen_Iio.prod isOpen_univ).mem_nhds ⟨ht₀.2, mem_univ z⟩)
    have h2 : ContinuousAt (fun w : ℝ × E => grad (a t₀) w.2) (t₀, z) :=
      ((glue_grad_continuous (ha.test t₀ ht₀.2).smooth).comp continuous_snd).continuousAt
    have h3 := (h1.sub h2).norm
    refine h3.eventually_lt continuousAt_const ?_
    simpa using hδ
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with t ht htI
  have h1 : ‖(α t : L2G) - (α t₀ : L2G)‖ ≤ ε / (m + 1) * m := by
    refine glue_norm_le_of_ball hδ.le ?_
    filter_upwards [Lp.coeFn_sub (α t : L2G) (α t₀ : L2G), hα t htI, hα t₀ ht₀] with x e1 e2 e3
    have h4 : x ∉ closedBall y r → grad (a t) (x - y) = 0 ∧ grad (a t₀) (x - y) = 0 := by
      intro hx
      have h5 : x - y ∉ closedBall (0 : E) r := by
        simpa [mem_closedBall, dist_eq_norm] using hx
      exact ⟨glue_grad_eq_zero fun h6 => h5 (hr t htI.2 h6),
        glue_grad_eq_zero fun h6 => h5 (hr t₀ ht₀.2 h6)⟩
    rw [e1, Pi.sub_apply, e2, e3]
    refine ⟨fun hx => by rw [(h4 hx).1, (h4 hx).2, sub_zero], ?_⟩
    by_cases hx : x ∈ closedBall y r
    · refine (ht (x - y) ?_).le
      simpa [mem_closedBall, dist_eq_norm] using hx
    · rw [(h4 hx).1, (h4 hx).2, sub_zero, norm_zero]
      exact hδ.le
  have h2 : dist (α t) (α t₀) = ‖(α t : L2G) - (α t₀ : L2G)‖ := by
    rw [dist_eq_norm]; rfl
  rw [h2]
  refine h1.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

theorem glue_path_close (ha : IsCutoff P C R a) (hR : 0 < R) (hC : 0 ≤ C)
    {vel : L2G →L[ℝ] L6} {𝒰 : ℝ → Xs univ} (hU : IsProfilePath P vel 𝒰) {α : ℝ → Xs D}
    (hα : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(α t : L2G) =ᵐ[volume] fun x => grad (a t) (x - y)) :
    ∀ t ∈ Ico (0 : ℝ) 1, ‖(α t : L2G) - glue_shift y (𝒰 t : L2G)‖ ≤ √C * R ^ (-(1 / 2) : ℝ) := by
  intro t ht
  have h1 : √C * R ^ (-(1 / 2) : ℝ) = √(C * R⁻¹) := by
    rw [Real.sqrt_mul hC, Real.sqrt_inv, Real.rpow_neg hR.le, ← Real.sqrt_eq_rpow]
  rw [h1]
  refine glue_norm_le_of_lintegral (by positivity) ?_
  refine le_trans (le_of_eq ?_) (ha.close t ht.2)
  rw [← lintegral_sub_right_eq_self (fun x => ‖grad (a t) x - grad (P.U t) x‖ₑ ^ 2) y]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (α t : L2G) (glue_shift y (𝒰 t : L2G)), hα t ht,
    glue_shift_coe_of_ae y (hU.gradient_eq t ht)] with x e1 e2 e3
  rw [e1, Pi.sub_apply, e2, e3]

theorem glue_path_vanishes (ha : IsCutoff P C R a) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {α : ℝ → Xs D}
    (hα : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(α t : L2G) =ᵐ[volume] fun x => grad (a t) (x - y)) :
    ∀ t ∈ Ico (0 : ℝ) 1, VanishesOff (ball y R) (α t : L2G) ∧
      VanishesOff (ball y R) (vel (α t)) := by
  intro t ht
  refine glue_class_vanishes hvel (glue_testField_ball (ha.test t ht.2) y) ?_
  refine (hα t ht).trans (Eventually.of_forall fun x => ?_)
  exact (glue_grad_shift (a t) y x).symm

end Cutoff

/-- The estimate of the cutoff at time zero in `L¹`. -/
theorem glue_cutoff_integral : ∃ A : ℝ, 0 ≤ A ∧ ∀ (P : Profile) (C R : ℝ) (a : ℝ → E → E),
    0 ≤ C → 0 < R → IsCutoff P C R a → ∀ y : E, ∫ x, ‖a 0 (x - y)‖ ≤ A * C * R ^ 2 := by
  refine ⟨3 * volume.real (ball (0 : E) 1), by positivity, fun P C R a hC hR ha y => ?_⟩
  have hdim : Module.finrank ℝ E = 3 := by simp
  rw [integral_sub_right_eq_self (fun x => ‖a 0 x‖) y]
  set f : ℝ → ℝ := (Iio R).indicator fun s => C * s⁻¹ with hf
  have hval : ∀ s ∈ Ioi (0 : ℝ), s ^ (3 - 1) • f s = (Ioo 0 R).indicator (fun s => C * s) s := by
    intro s hs
    have hs0 : s ≠ 0 := (mem_Ioi.1 hs).ne'
    by_cases h : s < R
    · rw [hf, indicator_of_mem (show s ∈ Iio R from h),
        indicator_of_mem (show s ∈ Ioo 0 R from ⟨hs, h⟩)]
      simp only [smul_eq_mul]
      field_simp
      ring
    · rw [hf, indicator_of_notMem (show s ∉ Iio R from h),
        indicator_of_notMem (show s ∉ Ioo 0 R from fun h1 => h h1.2)]
      simp
  have hInt : IntegrableOn (fun s => C * s) (Ioo 0 R) :=
    ((continuous_const.mul continuous_id).integrableOn_Icc (a := (0 : ℝ)) (b := R)).mono_set
      Ioo_subset_Icc_self
  have hI : Integrable (fun x : E => f ‖x‖) := by
    rw [integrable_fun_norm_addHaar, hdim, integrableOn_congr_fun hval measurableSet_Ioi]
    exact ((integrable_indicator_iff measurableSet_Ioo).2 hInt).integrableOn
  have hle : ∫ x, ‖a 0 x‖ ≤ ∫ x : E, f ‖x‖ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hI ?_
    have h0 : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by
      simp [ae_iff]
    filter_upwards [h0] with x hx
    by_cases h : ‖x‖ < R
    · rw [hf, indicator_of_mem (show ‖x‖ ∈ Iio R from h)]
      exact (ha.bound 0 one_pos x hx).1
    · rw [hf, indicator_of_notMem (show ‖x‖ ∉ Iio R from h)]
      have h1 : x ∉ tsupport (a 0) := fun h2 => h (by
        simpa using (ha.test 0 one_pos).support h2)
      rw [image_eq_zero_of_notMem_tsupport h1, norm_zero]
  refine hle.trans ?_
  rw [integral_fun_norm_addHaar, hdim, setIntegral_congr_fun measurableSet_Ioi hval,
    setIntegral_indicator measurableSet_Ioo]
  have h2 : Ioi (0 : ℝ) ∩ Ioo 0 R = Ioo 0 R := inter_eq_right.2 Ioo_subset_Ioi_self
  rw [h2]
  have h3 : ‖∫ s in Ioo 0 R, C * s‖ ≤ C * R * volume.real (Ioo 0 R) := by
    refine norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun s hs => ?_
    rw [Real.norm_of_nonneg (mul_nonneg hC hs.1.le)]
    exact mul_le_mul_of_nonneg_left hs.2.le hC
  have h4 : volume.real (Ioo 0 R) = R := by simp [measureReal_def, hR.le]
  rw [h4] at h3
  have h5 := (le_abs_self _).trans h3
  simp only [smul_eq_mul, nsmul_eq_mul]
  have h6 : 0 ≤ volume.real (ball (0 : E) 1) := by positivity
  calc _ ≤ ((3 : ℕ) : ℝ) * (volume.real (ball (0 : E) 1) * (C * R * R)) := by gcongr
    _ = _ := by push_cast; ring

/-- The `L¹` norm of a test field in a fixed ball is bounded by its gradient norm. -/
theorem glue_testField_integral {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) (r : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ φ, IsTestField (ball 0 r) φ → ∀ g : L2G, ⇑g =ᵐ[volume] grad φ →
      ∀ y : E, ∫ x, ‖φ (x - y)‖ ≤ A * ‖g‖ := by
  set B := ball (0 : E) r with hB
  set μ : Measure E := volume.restrict B with hμ
  have hBfin : (volume B) ^ (1 - 1 / 6 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne
  refine ⟨‖vel‖ * ((volume B) ^ (1 - 1 / 6 : ℝ)).toReal, by positivity,
    fun φ hφ g hg y => ?_⟩
  rw [integral_sub_right_eq_self (fun x => ‖φ x‖) y]
  have hφm : AEStronglyMeasurable φ μ := hφ.smooth.continuous.aestronglyMeasurable
  have h1 : ∫ x, ‖φ x‖ = ∫ x in B, ‖φ x‖ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport fun h2 => hx (hφ.support h2), norm_zero]
  have h2 : eLpNorm φ 1 μ ≤ eLpNorm φ 6 μ * μ univ ^ (1 - 1 / 6 : ℝ) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 6) (by norm_num) hφm
    simpa using this
  have h3 : eLpNorm φ 6 μ ≤ ENNReal.ofReal (‖vel‖ * ‖g‖) := by
    refine (eLpNorm_mono_measure φ Measure.restrict_le_self).trans ?_
    rw [← eLpNorm_congr_ae (hvel.1 φ (glue_testField_mono hφ (subset_univ _)) g hg)]
    have h4 : eLpNorm (vel g) 6 volume = ENNReal.ofReal ‖vel g‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    rw [h4]
    exact ENNReal.ofReal_le_ofReal (vel.le_opNorm g)
  have h5 : ∫ x in B, ‖φ x‖ = (eLpNorm φ 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hφm, integral_norm_eq_lintegral_eNorm hφm]
  rw [h1, h5]
  have h6 : μ univ = volume B := by rw [hμ, Measure.restrict_apply_univ]
  rw [h6] at h2
  have h7 := h2.trans (mul_le_mul_left h3 _)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin) h7).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  exact le_of_eq (by ring)

end NoSlip
