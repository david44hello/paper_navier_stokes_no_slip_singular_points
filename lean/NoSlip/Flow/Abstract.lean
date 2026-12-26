-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Strongly continuous families of operators

The product rule and the continuity of `r ↦ U r (a r)` for a family that is only strongly
continuous, and the equivalence of an integrated evolution equation with the variation of
constants formula.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics

noncomputable section

namespace NoSlip

section Families

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- Product rule for a strongly differentiable, locally bounded family of operators. -/
theorem flow_hasDerivAt_apply {U : ℝ → X →L[ℝ] Y} {a : ℝ → X} {a' : X} {d : Y} {s M : ℝ}
    (ha : HasDerivAt a a' s) (hd : HasDerivAt (fun r => U r (a s)) d s)
    (hM : ∀ᶠ r in 𝓝 s, ‖U r‖ ≤ M) (hc : ContinuousAt (fun r => U r a') s) :
    HasDerivAt (fun r => U r (a r)) (U s a' + d) s := by
  rw [hasDerivAt_iff_isLittleO] at ha hd ⊢
  have h1 : (fun r => U r (a r - a s - (r - s) • a')) =o[𝓝 s] fun r => r - s := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound M ?_) ha
    filter_upwards [hM] with r hr
    exact (U r).le_of_opNorm_le hr _
  have h2 : (fun r => (r - s) • (U r a' - U s a')) =o[𝓝 s] fun r => r - s := by
    have h3 : (fun r => U r a' - U s a') =o[𝓝 s] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      have := hc.tendsto.sub_const (U s a')
      rwa [sub_self] at this
    have h4 := (isBigO_refl (fun r : ℝ => r - s) (𝓝 s)).smul_isLittleO h3
    simpa using h4
  refine ((h1.add h2).add hd).congr_left fun r => ?_
  simp only [map_sub, map_smul, smul_sub, smul_add]
  abel

/-- Continuity of `r ↦ U r (a r)` for a strongly continuous, locally bounded family. -/
theorem flow_continuousWithinAt_apply {α : Type*} [TopologicalSpace α] {U : α → X →L[ℝ] Y}
    {a : α → X} {t : Set α} {s : α} {M : ℝ} (ha : ContinuousWithinAt a t s)
    (hU : ContinuousWithinAt (fun r => U r (a s)) t s) (hM : ∀ᶠ r in 𝓝[t] s, ‖U r‖ ≤ M) :
    ContinuousWithinAt (fun r => U r (a r)) t s := by
  have h1 : Tendsto (fun r => U r (a r - a s)) (𝓝[t] s) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun r => M * ‖a r - a s‖) ?_ ?_
    · filter_upwards [hM] with r hr using (U r).le_of_opNorm_le hr _
    · have h2 : Tendsto (fun r => a r - a s) (𝓝[t] s) (𝓝 0) := by
        have := ha.tendsto.sub_const (a s)
        rwa [sub_self] at this
      simpa using h2.norm.const_mul M
  have h3 := h1.add hU.tendsto
  rw [zero_add] at h3
  exact h3.congr fun r => by simp

end Families

section Mild

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {S : ℝ → X →L[ℝ] X}

/-- Joint continuity of `(τ, s) ↦ S (τ - s) (f s)` on a square, cut off at the diagonal. -/
theorem flow_continuousOn_square (S_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1)
    (S_cont : ∀ x, ContinuousOn (fun t => S t x) (Ici 0)) {f : ℝ → X} {t : ℝ}
    (hf : ContinuousOn f (Icc 0 t)) :
    ContinuousOn (fun z : ℝ × ℝ => S (max (z.1 - z.2) 0) (f z.2)) (Icc 0 t ×ˢ Icc 0 t) := by
  intro z hz
  refine flow_continuousWithinAt_apply (U := fun z : ℝ × ℝ => S (max (z.1 - z.2) 0))
    (a := fun z : ℝ × ℝ => f z.2) (M := 1) ?_ ?_ ?_
  · exact (hf z.2 hz.2).comp continuous_snd.continuousWithinAt fun y hy => hy.2
  · have h1 : Continuous fun z : ℝ × ℝ => max (z.1 - z.2) 0 := by fun_prop
    have h2 : Continuous fun y : ℝ × ℝ => S (max (y.1 - y.2) 0) (f z.2) :=
      (S_cont (f z.2)).comp_continuous h1 fun y => le_max_right _ _
    exact h2.continuousWithinAt
  · exact .of_forall fun y => S_norm _ (le_max_right _ _)

/-- Continuity in `s` of `S (t - s) (f s)`. -/
theorem flow_continuousOn_conv (S_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1)
    (S_cont : ∀ x, ContinuousOn (fun t => S t x) (Ici 0)) {f : ℝ → X} {t : ℝ}
    (hf : ContinuousOn f (Icc 0 t)) :
    ContinuousOn (fun s => S (t - s) (f s)) (Icc 0 t) := by
  have h1 := (flow_continuousOn_square S_norm S_cont hf).comp
    (f := fun s : ℝ => (t, s)) (s := Icc 0 t) (by fun_prop)
    (fun s hs => ⟨⟨hs.1.trans hs.2, le_rfl⟩, hs⟩)
  refine h1.congr fun s hs => ?_
  simp [max_eq_left (sub_nonneg.2 hs.2)]

/-- Exchange of the order of integration over a triangle. -/
theorem flow_triangle (S_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1)
    (S_cont : ∀ x, ContinuousOn (fun t => S t x) (Ici 0)) {f : ℝ → X} {t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc 0 t)) :
    ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, S (τ - s) (f s)
      = ∫ s in (0 : ℝ)..t, ∫ τ in s..t, S (τ - s) (f s) := by
  set F : ℝ → ℝ → X := fun τ s => if s ≤ τ then S (max (τ - s) 0) (f s) else 0 with hF
  have hint : IntegrableOn F.uncurry (Icc 0 t ×ˢ Icc 0 t) := by
    have h1 := (flow_continuousOn_square S_norm S_cont hf).integrableOn_compact
      (μ := volume) (isCompact_Icc.prod isCompact_Icc)
    have h2 := h1.indicator (measurableSet_le measurable_snd measurable_fst)
    refine h2.congr (.of_forall fun z => ?_)
    simp [hF, Function.uncurry, indicator_apply]
  have hint1 : ∀ τ ∈ Icc 0 t, ContinuousOn (fun s => S (max (τ - s) 0) (f s)) (Icc 0 t) :=
    fun τ hτ => (flow_continuousOn_square S_norm S_cont hf).comp
      (f := fun s : ℝ => (τ, s)) (by fun_prop) fun s hs => ⟨hτ, hs⟩
  have hint2 : ∀ s ∈ Icc 0 t, ContinuousOn (fun τ => S (max (τ - s) 0) (f s)) (Icc 0 t) :=
    fun s hs => (flow_continuousOn_square S_norm S_cont hf).comp
      (f := fun τ : ℝ => (τ, s)) (by fun_prop) fun τ hτ => ⟨hτ, hs⟩
  have hL : ∀ τ ∈ Icc 0 t, ∫ s in (0 : ℝ)..t, F τ s = ∫ s in (0 : ℝ)..τ, S (τ - s) (f s) := by
    intro τ hτ
    have e1 : EqOn (F τ) (fun s => S (max (τ - s) 0) (f s)) (uIcc 0 τ) := by
      intro s hs
      rw [uIcc_of_le hτ.1] at hs
      simp [hF, hs.2]
    have e2 : EqOn (F τ) (fun _ => 0) (uIoc τ t) := by
      intro s hs
      rw [uIoc_of_le hτ.2] at hs
      simp [hF, hs.1]
    have i1 : IntervalIntegrable (F τ) volume 0 τ := by
      refine IntervalIntegrable.congr (fun s hs => (e1 (uIoc_subset_uIcc hs)).symm) ?_
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hτ.1]
      exact (hint1 τ hτ).mono (Icc_subset_Icc_right hτ.2)
    have i2 : IntervalIntegrable (F τ) volume τ t :=
      IntervalIntegrable.congr (fun s hs => (e2 hs).symm) intervalIntegrable_const
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_zero_ae (.of_forall fun s hs => e2 hs), add_zero]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hτ.1] at hs
    simp [hF, hs.2]
  have hR : ∀ s ∈ Icc 0 t, ∫ τ in (0 : ℝ)..t, F τ s = ∫ τ in s..t, S (τ - s) (f s) := by
    intro s hs
    have e1 : ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ uIoc 0 s → F τ s = 0 := by
      have : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ s := by simp [ae_iff]
      filter_upwards [this] with τ h1 h2
      rw [uIoc_of_le hs.1] at h2
      simp [hF, lt_of_le_of_ne h2.2 h1]
    have e2 : EqOn (fun τ => F τ s) (fun τ => S (max (τ - s) 0) (f s)) (uIcc s t) := by
      intro τ hτ
      rw [uIcc_of_le hs.2] at hτ
      simp [hF, hτ.1]
    have i1 : IntervalIntegrable (fun τ => F τ s) volume 0 s := by
      refine IntervalIntegrable.congr_ae (f := fun _ => (0 : X)) intervalIntegrable_const ?_
      refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
      filter_upwards [e1] with τ h1 h2 using (h1 h2).symm
    have i2 : IntervalIntegrable (fun τ => F τ s) volume s t := by
      refine IntervalIntegrable.congr (fun τ hτ => (e2 (uIoc_subset_uIcc hτ)).symm) ?_
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs.2]
      exact (hint2 s hs).mono (Icc_subset_Icc_left hs.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_zero_ae e1, zero_add]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le hs.2] at hτ
    simp [hF, hτ.1]
  have hsw : ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..t, F τ s
      = ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..t, F τ s := by
    refine intervalIntegral_intervalIntegral_swap (hint.mono_set ?_)
    rw [uIoc_of_le ht]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  rw [← uIcc_of_le ht] at hL hR
  rw [← intervalIntegral.integral_congr hL, hsw, intervalIntegral.integral_congr hR]

/-- An evolution equation that is integrated once, by a bounded injective operator `B` which
inverts the generator, is equivalent to the variation of constants formula. -/
theorem flow_mild_iff (S_zero : S 0 = 1) (S_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1)
    (S_cont : ∀ x, ContinuousOn (fun t => S t x) (Ici 0)) {B : X →L[ℝ] X}
    (hB : ∀ x, B x = 0 → x = 0) (hBS : ∀ t, 0 ≤ t → ∀ x, S t (B x) = B (S t x))
    (hR : ∀ t, 0 ≤ t → ∀ x, S t (B x) = B x - ∫ s in (0 : ℝ)..t, S s x) {b : ℝ}
    {w f : ℝ → X} (hw : ContinuousOn w (Icc 0 b)) (hf : ContinuousOn f (Icc 0 b))
    {k : ℝ → ℝ → X} (hk : ∀ t ∈ Icc 0 b, IntervalIntegrable (k t) volume 0 t)
    (hBk : ∀ t ∈ Icc 0 b, ∀ s ∈ Ico 0 t, B (k t s) = S (t - s) (f s)) :
    (∀ t ∈ Icc 0 b, B (w t) - B (w 0) = ∫ s in (0 : ℝ)..t, (f s - w s)) ↔
      ∀ t ∈ Icc 0 b, w t = S t (w 0) + ∫ s in (0 : ℝ)..t, k t s := by
  have hBinj : Function.Injective B := (injective_iff_map_eq_zero B).2 hB
  have hBint : ∀ t ∈ Icc 0 b, B (∫ s in (0 : ℝ)..t, k t s)
      = ∫ s in (0 : ℝ)..t, S (t - s) (f s) := by
    intro t ht
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm B (hk t ht)]
    refine intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ t := by simp [ae_iff]
    filter_upwards [this] with s h1 h2
    rw [uIoc_of_le ht.1] at h2
    exact hBk t ht s ⟨h2.1.le, lt_of_le_of_ne h2.2 h1⟩
  have hmB : (∀ t ∈ Icc 0 b, w t = S t (w 0) + ∫ s in (0 : ℝ)..t, k t s) ↔
      ∀ t ∈ Icc 0 b, B (w t) = S t (B (w 0)) + ∫ s in (0 : ℝ)..t, S (t - s) (f s) := by
    refine forall₂_congr fun t ht => ?_
    rw [← hBint t ht, hBS t ht.1, ← map_add]
    exact hBinj.eq_iff.symm
  rw [hmB]
  have sub : ∀ {t}, t ∈ Icc 0 b → Icc 0 t ⊆ Icc 0 b := fun ht => Icc_subset_Icc_right ht.2
  have ii : ∀ {h : ℝ → X} {t}, ContinuousOn h (Icc 0 b) → t ∈ Icc 0 b →
      IntervalIntegrable h volume 0 t := fun hh ht =>
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hh.mono (sub ht))
  -- the derivative of `S r (B x)`
  have hder : ∀ r, 0 < r → ∀ x, HasDerivAt (fun r => S r (B x)) (- S r x) r := by
    intro r hr x
    have h1 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, S s x) (S r x) r := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hr.le]
        exact (S_cont x).mono Icc_subset_Ici_self
      · exact ((S_cont x).mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr
      · exact (S_cont x).continuousAt (Ici_mem_nhds hr)
    have h2 := (h1.const_sub (B x))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with u hu using hR u (le_of_lt hu) x
  constructor
  · intro h t ht
    have hfw := hf.sub hw
    have h1 : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r => S (t - r) (B (w r))) (S (t - s) (f s)) s := by
      intro s hs
      have hsb : Icc 0 b ∈ 𝓝 s := Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)
      have h2 : HasDerivAt (fun r => B (w r)) (f s - w s) s := by
        have h3 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, (f s - w s)) (f s - w s) s := by
          refine intervalIntegral.integral_hasDerivAt_right
            (ii hfw ⟨hs.1.le, hs.2.le.trans ht.2⟩) ?_ (hfw.continuousAt hsb)
          exact (hfw.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s
            ⟨hs.1, hs.2.trans_le ht.2⟩
        refine (h3.const_add (B (w 0))).congr_of_eventuallyEq ?_
        filter_upwards [hsb] with u hu
        rw [← h u hu]; abel
      have hts : 0 < t - s := sub_pos.2 hs.2
      have h4 : HasDerivAt (fun r => S (t - r) (B (w s))) (S (t - s) (w s)) s := by
        have := (hder (t - s) hts (w s)).scomp s ((hasDerivAt_id s).const_sub t)
        simpa using! this
      have h5 := flow_hasDerivAt_apply (U := fun r => S (t - r)) (M := 1) h2 h4 ?_ ?_
      · simpa using h5
      · filter_upwards [Iio_mem_nhds hs.2] with r hr using S_norm _ (sub_pos.2 hr).le
      · exact ((S_cont _).continuousAt (Ici_mem_nhds hts)).comp (f := fun r => t - r)
          (by fun_prop)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (flow_continuousOn_conv S_norm S_cont (B.continuous.comp_continuousOn (hw.mono (sub ht)))) h1
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]
        exact flow_continuousOn_conv S_norm S_cont (hf.mono (sub ht))))
    rw [h2]
    simp [S_zero]
  · intro h t ht
    have hconv : ∀ {u}, u ∈ Icc 0 b → IntervalIntegrable (fun s => S (u - s) (f s)) volume 0 u :=
      fun hu => ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hu.1]
        exact flow_continuousOn_conv S_norm S_cont (hf.mono (sub hu)))
    apply hBinj
    have h1 : B (∫ s in (0 : ℝ)..t, w s) = ∫ s in (0 : ℝ)..t, B (w s) :=
      (ContinuousLinearMap.intervalIntegral_comp_comm B (ii hw ht)).symm
    have iS : IntervalIntegrable (fun s => S s (B (w 0))) volume 0 t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]; exact (S_cont _).mono Icc_subset_Ici_self)
    have h2 : ∫ s in (0 : ℝ)..t, B (w s) = (∫ s in (0 : ℝ)..t, S s (B (w 0)))
        + ∫ τ in (0 : ℝ)..t, ∫ s in (0 : ℝ)..τ, S (τ - s) (f s) := by
      have h3 : EqOn (fun τ => ∫ s in (0 : ℝ)..τ, S (τ - s) (f s))
          (fun τ => B (w τ) - S τ (B (w 0))) (Icc 0 t) := fun τ hτ => by
        simp only [h τ (sub ht hτ)]; abel
      have h4 : IntervalIntegrable (fun τ => ∫ s in (0 : ℝ)..τ, S (τ - s) (f s)) volume 0 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1]
        refine ContinuousOn.congr ?_ h3
        exact (B.continuous.comp_continuousOn (hw.mono (sub ht))).sub
          ((S_cont _).mono Icc_subset_Ici_self)
      rw [← intervalIntegral.integral_add iS h4]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le ht.1] at hτ
      exact h τ (sub ht hτ)
    have h5 : ∫ s in (0 : ℝ)..t, S s (B (w 0)) = B (B (w 0)) - S t (B (B (w 0))) := by
      rw [hR t ht.1 (B (w 0))]; abel
    have h6 : ∀ s ∈ uIcc 0 t, ∫ τ in s..t, S (τ - s) (f s)
        = B (f s) - B (S (t - s) (f s)) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      rw [intervalIntegral.integral_comp_sub_right (fun r => S r (f s)) s, sub_self,
        ← hBS _ (sub_nonneg.2 hs.2), hR _ (sub_nonneg.2 hs.2)]
      abel
    have h7 : ∫ s in (0 : ℝ)..t, (B (f s) - B (S (t - s) (f s)))
        = B (∫ s in (0 : ℝ)..t, f s) - B (∫ s in (0 : ℝ)..t, S (t - s) (f s)) := by
      rw [intervalIntegral.integral_sub, ContinuousLinearMap.intervalIntegral_comp_comm B (ii hf ht),
        ContinuousLinearMap.intervalIntegral_comp_comm B (hconv ht)]
      · exact ii (B.continuous.comp_continuousOn hf) ht
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1]
        exact B.continuous.comp_continuousOn
          (flow_continuousOn_conv S_norm S_cont (hf.mono (sub ht)))
    rw [flow_triangle S_norm S_cont ht.1 (hf.mono (sub ht)),
      intervalIntegral.integral_congr h6, h7, h5, hBS t ht.1] at h2
    rw [intervalIntegral.integral_sub (ii hf ht) (ii hw ht)]
    simp only [map_sub, map_add, h1, h2, h t ht]
    abel

end Mild

end NoSlip
