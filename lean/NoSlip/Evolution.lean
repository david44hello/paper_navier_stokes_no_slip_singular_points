-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Time integrals with a singular kernel

Continuity, weighted bounds and uniqueness for `∫₀ᵗ K(t-s) F(s) ds` in a Banach space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-! ### Integrals of the scalar kernel -/

lemma evolution_profile_integrable {p q : ℝ} (hp : p < 1) (_hq : 0 ≤ q) (hpq : 1 < p + q) :
    IntegrableOn (fun z : ℝ => z ^ (-p) * (1 + z) ^ (-q)) (Ioi 0) := by
  have hmeas : Measurable fun z : ℝ => z ^ (-p) * (1 + z) ^ (-q) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun z : ℝ => z ^ (-p)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -p) (by linarith)).1
    refine Integrable.mono' hi hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun z hz => ?_)
    have h1 : 0 ≤ z ^ (-p) := Real.rpow_nonneg hz.1.le _
    have h2 : (1 + z) ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hz.1]) (by linarith)
    have h3 : 0 ≤ (1 + z) ^ (-q) := Real.rpow_nonneg (by linarith [hz.1]) _
    rw [Real.norm_of_nonneg (mul_nonneg h1 h3)]
    exact mul_le_of_le_one_right h1 h2
  · have hi : IntegrableOn (fun z : ℝ => z ^ (-(p + q))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine Integrable.mono' hi hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => ?_)
    have hz0 : (0 : ℝ) < z := lt_trans one_pos hz
    have h1 : 0 ≤ z ^ (-p) := Real.rpow_nonneg hz0.le _
    have h2 : (1 + z) ^ (-q) ≤ z ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hz0 (by linarith) (by linarith)
    have h3 : 0 ≤ (1 + z) ^ (-q) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (mul_nonneg h1 h3), neg_add, Real.rpow_add hz0]
    exact mul_le_mul_of_nonneg_left h2 h1

/-- The integral of `r^(-p) (δ+r)^(-q)` over the half line scales like `δ^(1-p-q)`. -/
lemma evolution_kernel {p q : ℝ} (hp : p < 1) (hq : 0 ≤ q) (hpq : 1 < p + q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ : ℝ, 0 < δ →
      IntegrableOn (fun r : ℝ => r ^ (-p) * (δ + r) ^ (-q)) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ (-p) * (δ + r) ^ (-q) = A * δ ^ (1 - p - q) := by
  set ψ : ℝ → ℝ := fun z => z ^ (-p) * (1 + z) ^ (-q) with hψ
  refine ⟨∫ z in Ioi (0 : ℝ), ψ z, ?_, fun δ hδ => ?_⟩
  · refine setIntegral_nonneg measurableSet_Ioi fun z hz => ?_
    have hz0 : (0 : ℝ) < z := hz
    positivity
  have hscale : EqOn (fun r : ℝ => r ^ (-p) * (δ + r) ^ (-q))
      (fun r => δ ^ (-(p + q)) * ψ (δ⁻¹ * r)) (Ioi 0) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have h1 : δ + r = δ * (1 + δ⁻¹ * r) := by field_simp
    have h2 : r = δ * (δ⁻¹ * r) := by field_simp
    have h3 : 0 < δ⁻¹ * r := by positivity
    simp only [hψ]
    rw [h1, Real.mul_rpow hδ.le (by linarith)]
    nth_rewrite 1 [h2]
    rw [Real.mul_rpow hδ.le h3.le, neg_add, Real.rpow_add hδ]
    ring
  have hint : IntegrableOn (fun r => ψ (δ⁻¹ * r)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff ψ 0 (inv_pos.2 hδ), mul_zero]
    exact evolution_profile_integrable hp hq hpq
  refine ⟨(IntegrableOn.congr_fun (hint.const_mul _) hscale.symm measurableSet_Ioi), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul,
    integral_comp_mul_left_Ioi ψ 0 (inv_pos.2 hδ), mul_zero, inv_inv, smul_eq_mul]
  have : δ ^ (1 - p - q) = δ ^ (-(p + q)) * δ := by
    nth_rewrite 3 [← Real.rpow_one δ]
    rw [← Real.rpow_add hδ]
    congr 1
    ring
  rw [this]
  ring

omit [CompleteSpace X] in
/-- A convolution is bounded by the integral of a majorant over the half line. The integrand
need not be measurable. -/
lemma evolution_norm_integral_le {t : ℝ} (ht : 0 ≤ t) {f : ℝ → X} {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Ioi 0)) (h0 : ∀ r, 0 < r → 0 ≤ φ r)
    (h : ∀ s ∈ Ico (0 : ℝ) t, ‖f s‖ ≤ φ (t - s)) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ ∫ r in Ioi (0 : ℝ), φ r := by
  have hi : IntervalIntegrable φ volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2 (hφ.mono_set Ioc_subset_Ioi_self)
  have hi' : IntervalIntegrable (fun s => φ (t - s)) volume 0 t := by
    have := (hi.comp_sub_left t).symm
    simpa using this
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by simp [ae_iff, measure_singleton]
  calc ‖∫ s in (0 : ℝ)..t, f s‖ ≤ ∫ s in (0 : ℝ)..t, φ (t - s) := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ hi'
        filter_upwards [hne] with s hs hst
        exact h s ⟨hst.1.le, lt_of_le_of_ne hst.2 hs⟩
    _ = ∫ r in (0 : ℝ)..t, φ r := by
        rw [intervalIntegral.integral_comp_sub_left (fun r => φ r) t]
        simp
    _ = ∫ r in Ioc 0 t, φ r := intervalIntegral.integral_of_le ht
    _ ≤ ∫ r in Ioi (0 : ℝ), φ r := by
        refine setIntegral_mono_set hφ ?_ (Eventually.of_forall fun r hr => Ioc_subset_Ioi_self hr)
        exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => h0 r hr)

/-! ### Strongly continuous kernels -/

omit [CompleteSpace X] [CompleteSpace Z] in
/-- A strongly continuous, locally bounded operator family maps continuous paths to
continuous paths. -/
lemma evolution_apply_continuousOn {a C : ℝ} {K : ℝ → Z →L[ℝ] X}
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ‖K t‖ ≤ C * t ^ (-a))
    (hKc : ∀ z, ContinuousOn (fun t => K t z) (Ioc 0 1)) {S : Set ℝ} (hS : S ⊆ Ioc 0 1)
    {z : ℝ → Z} (hz : ContinuousOn z S) : ContinuousOn (fun r => K r (z r)) S := by
  intro r₀ hr₀
  have hr₀' := hS hr₀
  have h1 : Tendsto (fun r => K r (z r₀)) (𝓝[S] r₀) (𝓝 (K r₀ (z r₀))) :=
    ((hKc (z r₀)) r₀ hr₀').mono_left (nhdsWithin_mono _ hS)
  have h2 : Tendsto (fun r => K r (z r - z r₀)) (𝓝[S] r₀) (𝓝 0) := by
    have hrp : Tendsto (fun r : ℝ => C * r ^ (-a)) (𝓝[S] r₀) (𝓝 (C * r₀ ^ (-a))) :=
      ((Real.continuousAt_rpow_const r₀ (-a) (Or.inl hr₀'.1.ne')).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul C
    have hzz : Tendsto (fun r => ‖z r - z r₀‖) (𝓝[S] r₀) (𝓝 0) := by
      have := ((hz r₀ hr₀).tendsto.sub_const (z r₀)).norm
      simpa using this
    have hprod := hrp.mul hzz
    rw [mul_zero] at hprod
    refine squeeze_zero_norm' ?_ hprod
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (K r).le_of_opNorm_le (hK r (hS hr)) _
  have h3 := h2.add h1
  rw [zero_add] at h3
  refine h3.congr fun r => ?_
  rw [← map_add, sub_add_cancel]

omit [CompleteSpace X] [CompleteSpace Z] in
/-- The convolution integrand is integrable when the source is continuous up to time `t`. -/
lemma evolution_intervalIntegrable {a C : ℝ} (ha1 : a < 1) {K : ℝ → Z →L[ℝ] X}
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ‖K t‖ ≤ C * t ^ (-a))
    (hKc : ∀ z, ContinuousOn (fun t => K t z) (Ioc 0 1)) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {F : ℝ → Z} (hF : ContinuousOn F (Icc 0 t)) :
    IntervalIntegrable (fun s => K (t - s) (F s)) volume 0 t := by
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ht1
  have hF' : ContinuousOn (fun r => F (t - r)) (Icc 0 t) :=
    hF.comp (by fun_prop) fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'
  have key : IntervalIntegrable (fun r => K r (F (t - r))) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hi : IntegrableOn (fun r : ℝ => C * r ^ (-a) * M) (Ioc 0 t) :=
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := -a)
        (by linarith)).const_mul C).mul_const M).1
    refine Integrable.mono' hi ?_ ?_
    · exact (evolution_apply_continuousOn hK hKc hsub
        (hF'.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
      exact (K r).le_of_opNorm_le_of_le (hK r (hsub hr)) (hM r ⟨hr.1.le, hr.2⟩)
  have := (key.comp_sub_left t).symm
  simpa using this

/-! ### The exponentially weighted kernel -/

lemma evolution_gamma_integrable {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun r : ℝ => r ^ (-(3 / 4) : ℝ) * Real.exp (-(l * r))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(3 / 4)) (p := 1) (b := l)
    (by norm_num) one_pos hl
  simpa using h

/-- With a large exponential rate the weighted kernel has a small integral. -/
lemma evolution_exists_rate (D : ℝ) : ∃ l : ℝ, 0 < l ∧
    D * ∫ r in Ioi (0 : ℝ), r ^ (-(3 / 4) : ℝ) * Real.exp (-(l * r)) < 1 := by
  have hval : ∀ l : ℝ, 0 < l → ∫ r in Ioi (0 : ℝ), r ^ (-(3 / 4) : ℝ) * Real.exp (-(l * r))
      = (1 / l) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
    intro l hl
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 4) (r := l) (by norm_num) hl
    rwa [show (1 / 4 : ℝ) - 1 = -(3 / 4) by norm_num] at this
  have hlim : Tendsto (fun l : ℝ => D * ((1 / l) ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun l : ℝ => (1 / l) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun l : ℝ => 1 / l) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
      have h3 := h2.rpow_const (p := 1 / 4) (Or.inr (by norm_num))
      rwa [Real.zero_rpow (by norm_num)] at h3
    simpa using (h1.mul_const (Real.Gamma (1 / 4))).const_mul D
  obtain ⟨l, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨l, h2, by rw [hval l h2]; exact h1⟩

/-- The time integral is well defined and continuous on `[0,1)`. -/
theorem convolution_continuousOn {a C : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) {K : ℝ → Z →L[ℝ] X}
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ‖K t‖ ≤ C * t ^ (-a)) (hKc : ∀ z, ContinuousOn (fun t => K t z) (Ioc 0 1))
    {F : ℝ → Z} (hF : ContinuousOn F (Ico 0 1)) :
    (∀ t ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun s => K (t - s) (F s)) volume 0 t) ∧
      ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, K (t - s) (F s)) (Ico 0 1) := by
  refine ⟨fun t ht => evolution_intervalIntegrable ha1 hK hKc ht.1 ht.2.le
    (hF.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩), fun t₀ ht₀ => ?_⟩
  obtain ⟨b, hb0, hb1⟩ := exists_between ht₀.2
  have hb : 0 ≤ b := ht₀.1.trans hb0.le
  -- the source, frozen outside `[0, b]`
  set F' : ℝ → Z := fun s => F (max 0 (min s b)) with hF'
  have hmaps : ∀ s, max 0 (min s b) ∈ Icc 0 b := fun s =>
    ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩
  have hFb : ContinuousOn F (Icc 0 b) := hF.mono fun s hs => ⟨hs.1, hs.2.trans_lt hb1⟩
  have hF'c : Continuous F' := hFb.comp_continuous (by fun_prop) hmaps
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hFb
  have hF'M : ∀ s, ‖F' s‖ ≤ M := fun s => hM _ (hmaps s)
  set Φ : ℝ → ℝ → X := fun t => (Iic t).indicator fun r => K r (F' (t - r)) with hΦ
  have hcont : ContinuousAt (fun t => ∫ r in Ioc (0 : ℝ) 1, Φ t r) t₀ := by
    refine continuousAt_of_dominated (bound := fun r : ℝ => C * r ^ (-a) * M) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun t => ?_
      refine AEStronglyMeasurable.indicator ?_ measurableSet_Iic
      exact (evolution_apply_continuousOn hK hKc subset_rfl
        (hF'c.comp (by fun_prop)).continuousOn).aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun t => ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
      refine (norm_indicator_le_norm_self _ _).trans ?_
      exact (K r).le_of_opNorm_le_of_le (hK r hr) (hF'M _)
    · exact (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -a)
        (by linarith)).const_mul C).mul_const M).1
    · have hne : ∀ᵐ r : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), r ≠ t₀ :=
        ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
      filter_upwards [hne] with r hr
      rcases lt_or_gt_of_ne hr with h | h
      · have hc : ContinuousAt (fun t => K r (F' (t - r))) t₀ :=
          ((K r).continuous.comp (hF'c.comp (by fun_prop))).continuousAt
        refine hc.congr ?_
        filter_upwards [lt_mem_nhds h] with t ht
        simp only [hΦ]
        rw [indicator_of_mem (mem_Iic.2 (le_of_lt ht))]
      · refine (continuousAt_const (y := (0 : X))).congr ?_
        filter_upwards [gt_mem_nhds h] with t ht
        simp only [hΦ]
        rw [indicator_of_notMem (by simpa using ht)]
  have heq : ∀ t ∈ Icc 0 b,
      ∫ r in Ioc (0 : ℝ) 1, Φ t r = ∫ s in (0 : ℝ)..t, K (t - s) (F s) := by
    intro t ht
    have h1 : ∫ s in (0 : ℝ)..t, K (t - s) (F s) = ∫ r in (0 : ℝ)..t, K r (F (t - r)) := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
        (fun r => K r (F (t - r))) t
      simpa using this
    have h2 : Ioc (0 : ℝ) 1 ∩ Iic t = Ioc 0 t := by
      rw [Ioc_inter_Iic, min_eq_right (ht.2.trans hb1.le)]
    simp only [hΦ]
    rw [h1, setIntegral_indicator measurableSet_Iic, h2, intervalIntegral.integral_of_le ht.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have h3 : max 0 (min (t - r) b) = t - r := by
      rw [min_eq_left (by linarith [hr.1, ht.2]), max_eq_right (by linarith [hr.2])]
    simp only [hF', h3]
  refine (hcont.continuousWithinAt (s := Ico 0 1)).congr_of_eventuallyEq ?_
    (heq t₀ ⟨ht₀.1, hb0.le⟩).symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hb0)] with t ht htb
  exact (heq t ⟨ht.1, le_of_lt htb⟩).symm

/-- The weighted bound of Lemma 2.1 for the kernel `t^(-3/4)`. -/
theorem convolution_bound {α C : ℝ} (hα : 0 ≤ α) (hα1 : α < 1 / 4) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : ℝ → Z →L[ℝ] X) (F : ℝ → Z) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Ioc (0 : ℝ) 1, ‖K t‖ ≤ C * t ^ (-(3 / 4) : ℝ)) →
      (∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) + α)) →
      ∀ t ∈ Ico (0 : ℝ) 1, ‖∫ s in (0 : ℝ)..t, K (t - s) (F s)‖ ≤ A * M * (1 - t) ^ (α - 1 / 4) := by
  obtain ⟨A, hA, hker⟩ := evolution_kernel (p := 3 / 4) (q := 1 / 2 - α) (by norm_num)
    (by linarith) (by linarith)
  refine ⟨C * A, mul_nonneg hC hA, fun K F M hM hK hF t ht => ?_⟩
  have hδ : 0 < 1 - t := by linarith [ht.2]
  obtain ⟨hint, hval⟩ := hker (1 - t) hδ
  refine (evolution_norm_integral_le ht.1 (hint.const_mul (C * M)) ?_ ?_).trans ?_
  · intro r hr
    positivity
  · intro s hs
    have h1 := hK (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    have h2 := hF s ⟨hs.1, hs.2.trans ht.2⟩
    refine ((K (t - s)).le_of_opNorm_le_of_le h1 h2).trans_eq ?_
    rw [show (1 - t) + (t - s) = 1 - s by ring, show -(1 / 2 - α) = -(1 / 2) + α by ring]
    ring
  · rw [integral_const_mul, hval, show (1 : ℝ) - 3 / 4 - (1 / 2 - α) = α - 1 / 4 by ring]
    exact le_of_eq (by ring)

/-- The bound for the kernel `t^(-1/2)`, where the weight absorbs a logarithm. The map `K t`
need not be linear in what follows, only its size on the given path matters. -/
theorem convolution_bound_log {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℝ → X) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) t,
        ‖f t s‖ ≤ M * (t - s) ^ (-(1 / 2) : ℝ) * (1 - s) ^ (-(1 / 2) : ℝ)) →
      ∀ t ∈ Ico (0 : ℝ) 1, ‖∫ s in (0 : ℝ)..t, f t s‖ ≤ A * M * (1 - t) ^ (κ - 1 / 4) := by
  obtain ⟨A, hA, hker⟩ := evolution_kernel (p := 1 / 2) (q := 3 / 4 - κ) (by norm_num)
    (by linarith) (by linarith)
  refine ⟨A, hA, fun f M hM hf t ht => ?_⟩
  have hδ : 0 < 1 - t := by linarith [ht.2]
  obtain ⟨hint, hval⟩ := hker (1 - t) hδ
  refine (evolution_norm_integral_le ht.1 (hint.const_mul M) ?_ ?_).trans ?_
  · intro r hr
    positivity
  · intro s hs
    refine (hf t ht s hs).trans ?_
    have hs1 : 0 < 1 - s := by linarith [hs.2, ht.2]
    have h1 : (1 - s) ^ (-(1 / 2) : ℝ) ≤ (1 - s) ^ (-(3 / 4 - κ)) :=
      Real.rpow_le_rpow_of_exponent_ge hs1 (by linarith [hs.1]) (by linarith)
    have h2 : 0 ≤ (t - s) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith [hs.2]) _
    rw [show (1 - t) + (t - s) = 1 - s by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) hM
  · rw [integral_const_mul, hval, show (1 : ℝ) - 1 / 2 - (3 / 4 - κ) = κ - 1 / 4 by ring]
    exact le_of_eq (by ring)

/-- Uniqueness for the integral equation with a bounded bilinear source. -/
theorem mild_unique {C : ℝ} {K : ℝ → Z →L[ℝ] X}
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ‖K t‖ ≤ C * t ^ (-(3 / 4) : ℝ))
    (hKc : ∀ z, ContinuousOn (fun t => K t z) (Ioc 0 1)) (Q : X →L[ℝ] X →L[ℝ] Z) {b : ℝ}
    (hb : b ≤ 1) {g u v : ℝ → X} (hu : ContinuousOn u (Ico 0 b)) (hv : ContinuousOn v (Ico 0 b))
    (hu' : ∀ t ∈ Ico (0 : ℝ) b, u t = g t + ∫ s in (0 : ℝ)..t, K (t - s) (Q (u s) (u s)))
    (hv' : ∀ t ∈ Ico (0 : ℝ) b, v t = g t + ∫ s in (0 : ℝ)..t, K (t - s) (Q (v s) (v s))) :
    ∀ t ∈ Ico (0 : ℝ) b, u t = v t := by
  intro T hT
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hK 1 ⟨one_pos, le_rfl⟩)
    simpa using this
  have hsub : Icc 0 T ⊆ Ico 0 b := fun s hs => ⟨hs.1, hs.2.trans_lt hT.2⟩
  have huT := hu.mono hsub
  have hvT := hv.mono hsub
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn huT
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hvT
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.1⟩
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0T)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0T)
  set D : ℝ := C * (‖Q‖ * (M₁ + M₂)) with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨l, hl, hsmall⟩ := evolution_exists_rate D
  -- the weighted difference attains its maximum on `[0, T]`
  have hwc : ContinuousOn (fun t => Real.exp (-(l * t)) * ‖u t - v t‖) (Icc 0 T) :=
    ContinuousOn.mul (by fun_prop) (huT.sub hvT).norm
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0T⟩ hwc
  have hmax' : ∀ s ∈ Icc 0 T,
      ‖u s - v s‖ ≤ Real.exp (-(l * (t - s))) * ‖u t - v t‖ := by
    intro s hs
    have h1 : Real.exp (-(l * s)) * ‖u s - v s‖ ≤ Real.exp (-(l * t)) * ‖u t - v t‖ :=
      hmax hs
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (l * s)).le
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add] at h2
    simpa [show l * s + -(l * t) = -(l * (t - s)) by ring] using h2
  have htb := hsub ht
  have ht1 : t ≤ 1 := htb.2.le.trans hb
  have hsub' : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hQu : ContinuousOn (fun s => Q (u s) (u s)) (Icc 0 t) :=
    (Q.continuous.comp_continuousOn (huT.mono hsub')).clm_apply (huT.mono hsub')
  have hQv : ContinuousOn (fun s => Q (v s) (v s)) (Icc 0 t) :=
    (Q.continuous.comp_continuousOn (hvT.mono hsub')).clm_apply (hvT.mono hsub')
  have hdiff : u t - v t
      = ∫ s in (0 : ℝ)..t, (K (t - s) (Q (u s) (u s)) - K (t - s) (Q (v s) (v s))) := by
    rw [intervalIntegral.integral_sub
      (evolution_intervalIntegrable (by norm_num) hK hKc ht.1 ht1 hQu)
      (evolution_intervalIntegrable (by norm_num) hK hKc ht.1 ht1 hQv)]
    nth_rewrite 1 [hu' t htb, hv' t htb]
    abel
  have hint := evolution_gamma_integrable hl
  have hbound : ‖u t - v t‖ ≤ D * ‖u t - v t‖
      * ∫ r in Ioi (0 : ℝ), r ^ (-(3 / 4) : ℝ) * Real.exp (-(l * r)) := by
    nth_rewrite 1 [hdiff]
    rw [← integral_const_mul]
    refine evolution_norm_integral_le ht.1 (hint.const_mul _) ?_ ?_
    · intro r hr
      positivity
    · intro s hs
      have hsT : s ∈ Icc 0 T := hsub' ⟨hs.1, hs.2.le⟩
      have hts : 0 < t - s := by linarith [hs.2]
      have hQ : ‖Q (u s) (u s) - Q (v s) (v s)‖ ≤ ‖Q‖ * (M₁ + M₂) * ‖u s - v s‖ := by
        have e : Q (u s) (u s) - Q (v s) (v s)
            = Q (u s) (u s - v s) + Q (u s - v s) (v s) := by
          have e' : Q (u s - v s) (v s) = Q (u s) (v s) - Q (v s) (v s) := by
            rw [map_sub]
            rfl
          rw [e', map_sub]
          abel
        rw [e]
        calc _ ≤ ‖Q (u s) (u s - v s)‖ + ‖Q (u s - v s) (v s)‖ := norm_add_le _ _
          _ ≤ ‖Q‖ * ‖u s‖ * ‖u s - v s‖ + ‖Q‖ * ‖u s - v s‖ * ‖v s‖ :=
              add_le_add (Q.le_opNorm₂ _ _) (Q.le_opNorm₂ _ _)
          _ ≤ ‖Q‖ * M₁ * ‖u s - v s‖ + ‖Q‖ * ‖u s - v s‖ * M₂ := by
              gcongr
              · exact hM₁ s hsT
              · exact hM₂ s hsT
          _ = _ := by ring
      have hQ' := hQ.trans (mul_le_mul_of_nonneg_left (hmax' s hsT) (by positivity))
      rw [← map_sub]
      refine ((K (t - s)).le_of_opNorm_le_of_le
        (hK (t - s) ⟨hts, by linarith [hs.1]⟩) hQ').trans_eq ?_
      rw [hD]
      ring
  have hzero : ‖u t - v t‖ = 0 := by
    set J := ∫ r in Ioi (0 : ℝ), r ^ (-(3 / 4) : ℝ) * Real.exp (-(l * r))
    have h1 : ‖u t - v t‖ ≤ (D * J) * ‖u t - v t‖ := by
      calc _ ≤ _ := hbound
        _ = _ := by ring
    nlinarith [norm_nonneg (u t - v t)]
  have hfin := hmax' T ⟨hT.1, le_rfl⟩
  rw [hzero, mul_zero] at hfin
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hfin)

end NoSlip
