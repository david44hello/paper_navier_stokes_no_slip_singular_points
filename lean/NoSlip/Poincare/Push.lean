-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FieldSpace.Geometry

/-!
# Pushing a smooth domain into a compact subset

A smooth map moves the domain into a compact subset of it, along short paths inside the domain.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- An antilipschitz map with constant `k` raises integrals over the space at most by the factor
`k ^ 3`. -/
theorem poincare_push_lintegral_comp_le {f : E → E} {k : ℝ≥0} (hf : AntilipschitzWith k f)
    (hfm : Measurable f) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (f x) ≤ (k : ℝ≥0∞) ^ (3 : ℝ) * ∫⁻ x, g x := by
  have hfin : Module.finrank ℝ E = 3 := by simp
  have hhaar : (volume : Measure E).map f ≤ ((k : ℝ≥0∞) ^ (3 : ℝ)) • (volume : Measure E) := by
    set ν : Measure E := μH[(Module.finrank ℝ E : ℝ)] with hν
    have h1 : (volume : Measure E) = Measure.addHaarScalarFactor volume ν • ν :=
      Measure.isAddLeftInvariant_eq_smul _ _
    set a := Measure.addHaarScalarFactor (volume : Measure E) ν with ha
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.map_apply hfm hs, h1]
    simp only [smul_apply]
    have h2 : ν (f ⁻¹' s) ≤ (k : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * ν s :=
      hf.hausdorffMeasure_preimage_le (by positivity) s
    rw [hfin] at h2
    simp only [ENNReal.smul_def, smul_eq_mul]
    calc (a : ℝ≥0∞) * ν (f ⁻¹' s) ≤ a * ((k : ℝ≥0∞) ^ (3 : ℝ) * ν s) := by
          gcongr
          exact_mod_cast h2
      _ = _ := by ring
  calc ∫⁻ x, g (f x) = ∫⁻ y, g y ∂((volume : Measure E).map f) := (lintegral_map hg hfm).symm
    _ ≤ ∫⁻ y, g y ∂(((k : ℝ≥0∞) ^ (3 : ℝ)) • (volume : Measure E)) :=
        lintegral_mono' hhaar le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- The same bound for a map from one measurable set into another. -/
theorem poincare_push_setLIntegral_comp_le {f : E → E} {k : ℝ≥0} (hf : AntilipschitzWith k f)
    (hfm : Measurable f) {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : MapsTo f A B) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in A, g (f x) ≤ (k : ℝ≥0∞) ^ (3 : ℝ) * ∫⁻ x in B, g x := by
  calc ∫⁻ x in A, g (f x) = ∫⁻ x in A, B.indicator g (f x) :=
        setLIntegral_congr_fun hA fun x hx => by simp [indicator_of_mem (hAB hx)]
    _ ≤ ∫⁻ x, B.indicator g (f x) := setLIntegral_le_lintegral _ _
    _ ≤ (k : ℝ≥0∞) ^ (3 : ℝ) * ∫⁻ x, B.indicator g x :=
        poincare_push_lintegral_comp_le hf hfm (hg.indicator hB)
    _ = _ := by rw [lintegral_indicator hB]

/-- A short step along a Lipschitz field is antilipschitz with constant two. -/
theorem poincare_push_antilipschitz {n : E → E} {L : ℝ≥0} (hn : LipschitzWith L n) {τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ * L ≤ 1 / 2) : AntilipschitzWith 2 fun x => x + τ • n x := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  have h2 : ‖τ • (n x - n y)‖ ≤ 1 / 2 * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    have h3 := hn.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at h3
    calc τ * ‖n x - n y‖ ≤ τ * (L * ‖x - y‖) := by gcongr
      _ = τ * L * ‖x - y‖ := by ring
      _ ≤ _ := by gcongr
  have h4 : ‖x - y‖ ≤ ‖x + τ • n x - (y + τ • n y)‖ + ‖τ • (n x - n y)‖ := by
    calc ‖x - y‖ = ‖(x + τ • n x - (y + τ • n y)) - τ • (n x - n y)‖ := by
          congr 1; rw [smul_sub]; abel
      _ ≤ _ := norm_sub_le _ _
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  linarith

/-- The change of a function along a straight path in an open set is bounded by the integral of
the size of its derivative on the path. -/
theorem poincare_push_path {Ω : Set E} (hΩ : IsOpen Ω) {q : E → ℝ} (hq : ContDiffOn ℝ 1 q Ω)
    {x v : E} {T : ℝ} (hT : 0 ≤ T) (hpath : ∀ τ ∈ Icc 0 T, x + τ • v ∈ Ω) :
    ‖q x - q (x + T • v)‖ₑ ≤ ∫⁻ τ in Ioc 0 T, ‖fderiv ℝ q (x + τ • v)‖ₑ * ‖v‖ₑ := by
  have hder : ∀ τ ∈ uIcc 0 T, HasDerivAt (fun τ : ℝ => q (x + τ • v))
      (fderiv ℝ q (x + τ • v) v) τ := by
    intro τ hτ
    rw [uIcc_of_le hT] at hτ
    have h1 : HasDerivAt (fun τ : ℝ => x + τ • v) v τ := by
      simpa using ((hasDerivAt_id τ).smul_const v).const_add x
    have h2 := (hq.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds (hpath τ hτ))
    exact h2.hasFDerivAt.comp_hasDerivAt τ h1
  have hcont : ContinuousOn (fun τ : ℝ => fderiv ℝ q (x + τ • v) v) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    refine ContinuousOn.clm_apply ?_ continuousOn_const
    exact (hq.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp
      (by fun_prop) hpath
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  simp only [zero_smul, add_zero] at hftc
  rw [eNorm_sub_rev, ← hftc, intervalIntegral.integral_of_le hT]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun τ => ?_)
  exact ContinuousLinearMap.le_opENorm _ _

/-- The power `3 / 2` of an integral over a finite measure space is bounded by the integral of
the power times the square root of the total measure. -/
theorem poincare_push_holder {α : Type*} [MeasurableSpace α] (μ : Measure α) {h : α → ℝ≥0∞}
    (hh : AEMeasurable h μ) :
    (∫⁻ a, h a ∂μ) ^ (3 / 2 : ℝ) ≤ μ univ ^ (1 / 2 : ℝ) * ∫⁻ a, h a ^ (3 / 2 : ℝ) ∂μ := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hh (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h1
  calc (∫⁻ a, h a ∂μ) ^ (3 / 2 : ℝ)
      ≤ ((∫⁻ a, h a ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2) : ℝ) * μ univ ^ (1 / 3 : ℝ))
          ^ (3 / 2 : ℝ) := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num
        rw [mul_comm]

/-- The integral bound for the change of a function under a short step along a bounded field. -/
theorem poincare_push_diff {Ω : Set E} (hΩ : IsOpen Ω) {n : E → E} (hn : Continuous n) {M T : ℝ≥0}
    (hM : ∀ x, ‖n x‖ₑ ≤ M) (hpath : ∀ x ∈ Ω, ∀ τ ∈ Icc (0 : ℝ) T, x + τ • n x ∈ Ω)
    (hanti : ∀ τ ∈ Icc (0 : ℝ) T, AntilipschitzWith 2 fun x => x + τ • n x)
    {q : E → ℝ} (hq : ContDiffOn ℝ 1 q Ω) :
    ∫⁻ x in Ω, ‖q x - q (x + (T : ℝ) • n x)‖ₑ ^ (3 / 2 : ℝ)
      ≤ (T : ℝ≥0∞) ^ (1 / 2 : ℝ) * (M : ℝ≥0∞) ^ (3 / 2 : ℝ) * (8 * T)
        * ∫⁻ x in Ω, ‖fderiv ℝ q x‖ₑ ^ (3 / 2 : ℝ) := by
  set H : E → ℝ≥0∞ := Ω.indicator fun w => ‖fderiv ℝ q w‖ₑ with hH
  have hHm : Measurable H := by
    have h1 := (hq.continuousOn_fderiv_of_isOpen hΩ le_rfl).eNorm
    classical
    rw [hH, ← piecewise_eq_indicator]
    exact h1.measurable_piecewise continuousOn_const hΩ.measurableSet
  have hT : (0 : ℝ) ≤ T := T.2
  have hvol : (volume.restrict (Ioc (0 : ℝ) T)) univ = T := by
    simp
  have hjoint : Continuous fun z : E × ℝ => z.1 + z.2 • n z.1 := by fun_prop
  have hstep : ∀ x ∈ Ω, ‖q x - q (x + (T : ℝ) • n x)‖ₑ ^ (3 / 2 : ℝ)
      ≤ (T : ℝ≥0∞) ^ (1 / 2 : ℝ) * (M : ℝ≥0∞) ^ (3 / 2 : ℝ)
        * ∫⁻ τ in Ioc (0 : ℝ) T, H (x + τ • n x) ^ (3 / 2 : ℝ) := by
    intro x hx
    have hmx : Measurable fun τ : ℝ => H (x + τ • n x) := hHm.comp (by fun_prop)
    have h1 : ‖q x - q (x + (T : ℝ) • n x)‖ₑ
        ≤ ∫⁻ τ in Ioc (0 : ℝ) T, H (x + τ • n x) * M := by
      refine (poincare_push_path hΩ hq hT (hpath x hx)).trans ?_
      refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
      rw [hH, indicator_of_mem (hpath x hx τ (Ioc_subset_Icc_self hτ))]
      gcongr
      exact hM x
    calc ‖q x - q (x + (T : ℝ) • n x)‖ₑ ^ (3 / 2 : ℝ)
        ≤ (∫⁻ τ in Ioc (0 : ℝ) T, H (x + τ • n x) * M) ^ (3 / 2 : ℝ) := by gcongr
      _ ≤ _ := poincare_push_holder _ (hmx.mul_const _).aemeasurable
      _ = _ := by
        rw [hvol]
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        rw [lintegral_mul_const _ (hmx.pow_const _)]
        ring
  have hslice : ∀ τ ∈ Ioc (0 : ℝ) T, ∫⁻ x in Ω, H (x + τ • n x) ^ (3 / 2 : ℝ)
      ≤ 8 * ∫⁻ x in Ω, H x ^ (3 / 2 : ℝ) := by
    intro τ hτ
    have hτ' := Ioc_subset_Icc_self hτ
    have h2 := poincare_push_setLIntegral_comp_le (hanti τ hτ') (by fun_prop) hΩ.measurableSet
      hΩ.measurableSet (fun x hx => hpath x hx τ hτ') (hHm.pow_const (3 / 2 : ℝ))
    refine h2.trans_eq ?_
    norm_num
  have hm2 : Measurable fun z : E × ℝ => H (z.1 + z.2 • n z.1) ^ (3 / 2 : ℝ) :=
    (hHm.comp hjoint.measurable).pow_const _
  calc ∫⁻ x in Ω, ‖q x - q (x + (T : ℝ) • n x)‖ₑ ^ (3 / 2 : ℝ)
      ≤ ∫⁻ x in Ω, (T : ℝ≥0∞) ^ (1 / 2 : ℝ) * (M : ℝ≥0∞) ^ (3 / 2 : ℝ)
        * ∫⁻ τ in Ioc (0 : ℝ) T, H (x + τ • n x) ^ (3 / 2 : ℝ) :=
        setLIntegral_mono' hΩ.measurableSet hstep
    _ = (T : ℝ≥0∞) ^ (1 / 2 : ℝ) * (M : ℝ≥0∞) ^ (3 / 2 : ℝ)
        * ∫⁻ x in Ω, ∫⁻ τ in Ioc (0 : ℝ) T, H (x + τ • n x) ^ (3 / 2 : ℝ) :=
        lintegral_const_mul _ hm2.lintegral_prod_right'
    _ = (T : ℝ≥0∞) ^ (1 / 2 : ℝ) * (M : ℝ≥0∞) ^ (3 / 2 : ℝ)
        * ∫⁻ τ in Ioc (0 : ℝ) T, ∫⁻ x in Ω, H (x + τ • n x) ^ (3 / 2 : ℝ) := by
        rw [lintegral_lintegral_swap hm2.aemeasurable]
    _ ≤ (T : ℝ≥0∞) ^ (1 / 2 : ℝ) * (M : ℝ≥0∞) ^ (3 / 2 : ℝ)
        * ∫⁻ _ in Ioc (0 : ℝ) T, 8 * ∫⁻ x in Ω, H x ^ (3 / 2 : ℝ) := by
        exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hslice) _
    _ = _ := by
        rw [lintegral_const, hvol, setLIntegral_congr_fun hΩ.measurableSet
          (g := fun x => ‖fderiv ℝ q x‖ₑ ^ (3 / 2 : ℝ))
          fun x hx => by simp only [hH, indicator_of_mem hx]]
        ring

/-- One map moves a smooth bounded domain into a compact subset. Composition with it is bounded on
integrals, and the change of a function is bounded by the integral of its gradient. -/
theorem poincare_push {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (Φ : E → E) (K : Set E) (C : ℝ≥0), IsCompact K ∧ K ⊆ Ω ∧ MapsTo Φ Ω K ∧ Measurable Φ ∧
      (∀ g : E → ℝ≥0∞, Measurable g → ∫⁻ x in Ω, g (Φ x) ≤ C * ∫⁻ x in K, g x) ∧
      ∀ q : E → ℝ, ContDiffOn ℝ 1 q Ω →
        ∫⁻ x in Ω, ‖q x - q (Φ x)‖ₑ ^ (3 / 2 : ℝ)
          ≤ C * ∫⁻ x in Ω, ‖gradient q x‖ₑ ^ (3 / 2 : ℝ) := by
  obtain ⟨n, c, hns, hnc, hc, hpush⟩ := fieldSpace_push hΩ
  have hn : Continuous n := hns.continuous
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hnc hns (by simp)
  obtain ⟨M, hM⟩ := hnc.exists_bound_of_continuous hn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM' : ∀ x, ‖n x‖ₑ ≤ (M.toNNReal : ℝ≥0∞) := fun x => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x)
  obtain ⟨T, hT0, hTc, hTL⟩ : ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ) ≤ c ∧ (T : ℝ) * L ≤ 1 / 2 := by
    have hpos : 0 < min c (1 / (2 * ((L : ℝ) + 1))) := by positivity
    refine ⟨⟨_, hpos.le⟩, hpos, min_le_left _ _, ?_⟩
    have h1 : min c (1 / (2 * ((L : ℝ) + 1))) ≤ 1 / (2 * ((L : ℝ) + 1)) := min_le_right _ _
    calc min c (1 / (2 * ((L : ℝ) + 1))) * L ≤ 1 / (2 * ((L : ℝ) + 1)) * (L + 1) := by
          gcongr; linarith
      _ = 1 / 2 := by field_simp
  have hanti : ∀ τ ∈ Icc (0 : ℝ) T, AntilipschitzWith 2 fun x => x + τ • n x := fun τ hτ =>
    poincare_push_antilipschitz hL hτ.1
      ((mul_le_mul_of_nonneg_right hτ.2 L.2).trans hTL)
  have hmove : ∀ x ∈ closure Ω, ∀ τ ∈ Ioc (0 : ℝ) T, x + τ • n x ∈ Ω := fun x hx τ hτ => by
    simpa using hpush x hx τ ⟨hτ.1, hτ.2.trans hTc⟩ 0 (by simpa using hc.le)
  have hpath : ∀ x ∈ Ω, ∀ τ ∈ Icc (0 : ℝ) T, x + τ • n x ∈ Ω := fun x hx τ hτ => by
    rcases hτ.1.eq_or_lt with h | h
    · simpa [← h] using hx
    · exact hmove x (subset_closure hx) τ ⟨h, hτ.2⟩
  have hTmem : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨T.2, le_rfl⟩
  have hΦ : Continuous fun x => x + (T : ℝ) • n x := by fun_prop
  have hK : IsCompact ((fun x => x + (T : ℝ) • n x) '' closure Ω) :=
    hΩ.isBounded.isCompact_closure.image hΦ
  have hmaps : MapsTo (fun x => x + (T : ℝ) • n x) Ω ((fun x => x + (T : ℝ) • n x) '' closure Ω) :=
    fun x hx => mem_image_of_mem _ (subset_closure hx)
  refine ⟨fun x => x + (T : ℝ) • n x, (fun x => x + (T : ℝ) • n x) '' closure Ω,
    8 + T ^ (1 / 2 : ℝ) * M.toNNReal ^ (3 / 2 : ℝ) * (8 * T), hK, ?_, hmaps, hΦ.measurable, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hmove x hx T ⟨hT0, le_rfl⟩
  · intro g hg
    refine (poincare_push_setLIntegral_comp_le (hanti T hTmem) hΦ.measurable
      hΩ.isOpen.measurableSet hK.measurableSet hmaps hg).trans ?_
    gcongr
    push_cast
    refine le_trans (le_of_eq ?_) le_self_add
    norm_num
  · intro q hq
    refine (poincare_push_diff hΩ.isOpen hn hM' hpath hanti hq).trans ?_
    have hgrad : ∀ x, ‖gradient q x‖ₑ = ‖fderiv ℝ q x‖ₑ := fun x => by
      simp [gradient]
    simp_rw [hgrad]
    gcongr
    push_cast
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    exact le_add_self

end NoSlip
