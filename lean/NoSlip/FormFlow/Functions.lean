-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FormFlow.Calculus

/-!
# The functions of the flows

With `a = 1/r - 1` for `r` in `(0,1]`, the flows are `f_t(r) = exp(-t a)`, and the gradient
flow uses `g_t(r) = f_t(r) / r`. Both are zero at `r = 0`. This file proves that they are
continuous on `[0,1]`, the semigroup rules, the bounds and the derivative in time, in the
supremum norm.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

noncomputable section

namespace NoSlip

/-- The function `g_t(r) = r⁻¹ exp(-t (r⁻¹ - 1))`; it is zero at `r = 0`. -/
def formFlow_gfun (t r : ℝ) : ℝ := r⁻¹ * Real.exp (-t * (r⁻¹ - 1))

theorem formFlow_gfun_zero (t : ℝ) : formFlow_gfun t 0 = 0 := by simp [formFlow_gfun]

theorem formFlow_gfun_nonneg (t : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ formFlow_gfun t r := by
  unfold formFlow_gfun; positivity

theorem formFlow_gfun_le {c t r : ℝ} (hc : 0 < c) (ht : c ≤ t) (hr : r ∈ formFlow_I) :
    formFlow_gfun t r ≤ Real.exp c * (2 / c ^ 2) * r := by
  rcases hr.1.eq_or_lt with h0 | h0
  · rw [← h0, formFlow_gfun_zero]; simp
  have h1 : 0 ≤ r⁻¹ - 1 := by
    have := (one_le_inv₀ h0).mpr hr.2
    linarith
  have h2 : formFlow_gfun t r ≤ r⁻¹ * Real.exp (-c * (r⁻¹ - 1)) := by
    unfold formFlow_gfun
    have : -t * (r⁻¹ - 1) ≤ -c * (r⁻¹ - 1) := by nlinarith
    gcongr
  refine h2.trans ?_
  have h3 : Real.exp (-c * (r⁻¹ - 1)) = Real.exp c * (Real.exp (c * r⁻¹))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  have h4 : (c * r⁻¹) ^ 2 / 2 ≤ Real.exp (c * r⁻¹) := by
    have h5 : 0 ≤ c * r⁻¹ := by positivity
    have := Real.quadratic_le_exp_of_nonneg h5
    linarith
  have h6 : (Real.exp (c * r⁻¹))⁻¹ ≤ ((c * r⁻¹) ^ 2 / 2)⁻¹ := by
    have : 0 < (c * r⁻¹) ^ 2 / 2 := by positivity
    gcongr
  rw [h3]
  calc r⁻¹ * (Real.exp c * (Real.exp (c * r⁻¹))⁻¹)
      ≤ r⁻¹ * (Real.exp c * ((c * r⁻¹) ^ 2 / 2)⁻¹) := by gcongr
    _ = Real.exp c * (2 / c ^ 2) * r := by field_simp

/-- Joint continuity in time and space, also at `r = 0`. -/
theorem formFlow_gfun_cont :
    ContinuousOn (fun z : ℝ × ℝ => formFlow_gfun z.1 z.2) (Ioi 0 ×ˢ formFlow_I) := by
  rintro ⟨t, r⟩ ⟨ht, hr⟩
  simp only [mem_Ioi] at ht hr
  rcases hr.1.eq_or_lt with h0 | h0
  · subst h0
    have ht2 : 0 < t / 2 := by positivity
    rw [ContinuousWithinAt]
    simp only [formFlow_gfun_zero]
    have hev : ∀ᶠ z : ℝ × ℝ in 𝓝[Ioi 0 ×ˢ formFlow_I] (t, 0),
        z ∈ Ioi (0 : ℝ) ×ˢ formFlow_I ∧ t / 2 ≤ z.1 := by
      refine eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds ?_)
      have : Tendsto (fun z : ℝ × ℝ => z.1) (𝓝 (t, 0)) (𝓝 t) := continuous_fst.tendsto _
      exact this.eventually (Ici_mem_nhds (by linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun z : ℝ × ℝ => Real.exp (t / 2) * (2 / (t / 2) ^ 2) * z.2) ?_ ?_ ?_
    · have : Tendsto (fun z : ℝ × ℝ => Real.exp (t / 2) * (2 / (t / 2) ^ 2) * z.2) (𝓝 (t, 0))
          (𝓝 (Real.exp (t / 2) * (2 / (t / 2) ^ 2) * 0)) :=
        (continuous_const.mul continuous_snd).tendsto _
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with z hz
      exact formFlow_gfun_nonneg _ hz.1.2.1
    · filter_upwards [hev] with z hz
      exact formFlow_gfun_le ht2 hz.2 hz.1.2
  · refine ContinuousAt.continuousWithinAt ?_
    unfold formFlow_gfun
    have : ContinuousAt (fun z : ℝ × ℝ => z.2⁻¹) (t, r) :=
      continuous_snd.continuousAt.inv₀ h0.ne'
    fun_prop

/-- `g_t` as a continuous function on `[0,1]`. For `t ≤ 0` it is set to zero. -/
def formFlow_g (t : ℝ) : C(formFlow_I, ℝ) :=
  if ht : 0 < t then ⟨fun r => formFlow_gfun t r, by
    have h : ContinuousOn (fun r => formFlow_gfun t r) formFlow_I :=
      formFlow_gfun_cont.comp (f := fun r : ℝ => (t, r)) (by fun_prop) fun r hr => ⟨ht, hr⟩
    exact continuousOn_iff_continuous_domRestrict.mp h⟩ else 0

theorem formFlow_g_apply {t : ℝ} (ht : 0 < t) (r : formFlow_I) :
    formFlow_g t r = formFlow_gfun t r := by
  simp [formFlow_g, ht]

/-- `f_t(r) = r g_t(r)`, which is `exp(-t (1/r - 1))` for `t > 0` and `r ≠ 0`. -/
def formFlow_f (t : ℝ) : C(formFlow_I, ℝ) := formFlow_id * formFlow_g t

theorem formFlow_g_cont : ContinuousOn formFlow_g (Ioi 0) := by
  refine ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_
  have h : ContinuousOn (fun z : ℝ × formFlow_I => formFlow_gfun z.1 z.2) (Ioi 0 ×ˢ univ) :=
    formFlow_gfun_cont.comp (f := fun z : ℝ × formFlow_I => (z.1, (z.2 : ℝ))) (by fun_prop)
      fun z hz => ⟨hz.1, z.2.2⟩
  refine h.congr fun z hz => ?_
  exact formFlow_g_apply hz.1 z.2

theorem formFlow_f_cont : ContinuousOn formFlow_f (Ioi 0) :=
  continuousOn_const.mul formFlow_g_cont

theorem formFlow_f_apply_zero (t : ℝ) (r : formFlow_I) (hr : (r : ℝ) = 0) :
    formFlow_f t r = 0 := by
  simp [formFlow_f, formFlow_id, hr]

theorem formFlow_f_apply {t : ℝ} (ht : 0 < t) (r : formFlow_I) (hr : (r : ℝ) ≠ 0) :
    formFlow_f t r = Real.exp (-t * ((r : ℝ)⁻¹ - 1)) := by
  simp only [formFlow_f, mul_apply, formFlow_g_apply ht, formFlow_gfun]
  simp [formFlow_id, mul_inv_cancel_left₀ hr]

theorem formFlow_f_mul_g {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    formFlow_f s * formFlow_g t = formFlow_g (s + t) := by
  ext r
  rw [mul_apply, formFlow_g_apply ht, formFlow_g_apply (add_pos hs ht)]
  by_cases hr : (r : ℝ) = 0
  · rw [hr, formFlow_gfun_zero, formFlow_gfun_zero, mul_zero]
  · rw [formFlow_f_apply hs r hr, formFlow_gfun, formFlow_gfun, mul_left_comm, ← Real.exp_add]
    ring_nf

theorem formFlow_f_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    formFlow_f s * formFlow_f t = formFlow_f (s + t) := by
  rw [formFlow_f, formFlow_f, formFlow_f, ← formFlow_f_mul_g hs ht, formFlow_f]
  ring

theorem formFlow_inv_sub_nonneg (r : formFlow_I) (hr : (r : ℝ) ≠ 0) : 0 ≤ (r : ℝ)⁻¹ - 1 := by
  have := (one_le_inv₀ (lt_of_le_of_ne r.2.1 (Ne.symm hr))).mpr r.2.2
  linarith

theorem formFlow_f_norm {t : ℝ} (ht : 0 < t) : ‖formFlow_f t‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro r
  by_cases hr : (r : ℝ) = 0
  · rw [formFlow_f_apply_zero t r hr]; simp
  · rw [formFlow_f_apply ht r hr, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    nlinarith [formFlow_inv_sub_nonneg r hr]

/-- The elementary bound `a e^{-t a} ≤ 1/t`. -/
theorem formFlow_exp_bound {t a : ℝ} (ht : 0 < t) : a * Real.exp (-t * a) ≤ t⁻¹ := by
  have h1 : t * a ≤ Real.exp (t * a) := by linarith [Real.add_one_le_exp (t * a)]
  have h2 : Real.exp (-t * a) = (Real.exp (t * a))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), inv_mul_eq_div, le_div_iff₀ ht]
  linarith

/-- The bound `(1/r - 1) f_t(r) ≤ 1/t`. -/
theorem formFlow_g_bound {t : ℝ} (ht : 0 < t) : ‖(1 - formFlow_id) * formFlow_g t‖ ≤ t⁻¹ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro r
  simp only [mul_apply, sub_apply, one_apply,
    formFlow_g_apply ht]
  by_cases hr : (r : ℝ) = 0
  · rw [hr, formFlow_gfun_zero]; simp [ht.le]
  · have h0 := formFlow_inv_sub_nonneg r hr
    have h1 : (1 - formFlow_id r) * formFlow_gfun t r
        = ((r : ℝ)⁻¹ - 1) * Real.exp (-t * ((r : ℝ)⁻¹ - 1)) := by
      simp only [formFlow_id, formFlow_gfun, ContinuousMap.coe_mk]
      rw [← mul_assoc, sub_mul, one_mul, mul_inv_cancel₀ hr]
    rw [h1, Real.norm_of_nonneg (by positivity)]
    exact formFlow_exp_bound ht

/-- The bound `(1/r - 1) f_t(r)^2 ≤ 1/t`. -/
theorem formFlow_gg_bound {t : ℝ} (ht : 0 < t) :
    ‖formFlow_f t * ((1 - formFlow_id) * formFlow_g t)‖ ≤ t⁻¹ :=
  (norm_mul_le _ _).trans <| by
    simpa using mul_le_mul (formFlow_f_norm ht) (formFlow_g_bound ht) (norm_nonneg _) zero_le_one

/-- `r f_t(r)` tends to `r` as `t` tends to zero. -/
theorem formFlow_f_zero_bound {t : ℝ} (ht : 0 < t) :
    ‖formFlow_f t * formFlow_id - formFlow_id‖ ≤ t := by
  rw [ContinuousMap.norm_le _ ht.le]
  intro r
  simp only [mul_apply, sub_apply]
  by_cases hr : (r : ℝ) = 0
  · simp [formFlow_id, hr, ht.le]
  · have h0 := formFlow_inv_sub_nonneg r hr
    have hr0 : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hr)
    rw [formFlow_f_apply ht r hr]
    simp only [formFlow_id, ContinuousMap.coe_mk]
    have h1 : Real.exp (-t * ((r : ℝ)⁻¹ - 1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have h2 := Real.add_one_le_exp (-t * ((r : ℝ)⁻¹ - 1))
    have h3 : (r : ℝ) * (t * ((r : ℝ)⁻¹ - 1)) = t * (1 - r) := by field_simp
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · nlinarith [mul_pos ht hr0]
    · nlinarith

/-- The time derivative of `f_t` in the supremum norm. -/
theorem formFlow_f_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt formFlow_f (-((1 - formFlow_id) * formFlow_g t)) t := by
  set F : ℝ → C(formFlow_I, ℝ) := fun u => -((1 - formFlow_id) * formFlow_g u) with hF
  have hFc : ContinuousOn F (Ioi 0) := (continuousOn_const.mul formFlow_g_cont).neg
  have ht2 : 0 < t / 2 := by positivity
  have hsub : ∀ u, 0 < u → uIcc (t / 2) u ⊆ Ioi 0 := fun u hu v hv =>
    lt_of_lt_of_le (lt_min ht2 hu) hv.1
  have hint : ∀ u, 0 < u → IntervalIntegrable F volume (t / 2) u := fun u hu =>
    (hFc.mono (hsub u hu)).intervalIntegrable
  have hpt : ∀ u, 0 < u → formFlow_f u = formFlow_f (t / 2) + ∫ v in (t / 2)..u, F v := by
    intro u hu
    ext r
    have h1 : (∫ v in (t / 2)..u, F v) r = ∫ v in (t / 2)..u, F v r :=
      ((ContinuousMap.evalCLM ℝ r).intervalIntegral_comp_comm (hint u hu)).symm
    have h2 : ∀ v ∈ uIcc (t / 2) u, HasDerivAt (fun w => formFlow_f w r) (F v r) v := by
      intro v hv
      have hv0 : 0 < v := hsub u hu hv
      by_cases hr : (r : ℝ) = 0
      · have h3 : F v r = 0 := by
          simp [hF, formFlow_g_apply hv0, hr, formFlow_gfun_zero]
        have h4 : (fun w => formFlow_f w r) = fun _ => 0 :=
          funext fun w => formFlow_f_apply_zero w r hr
        rw [h3, h4]
        exact hasDerivAt_const _ _
      · have h3 : F v r
            = Real.exp (-v * ((r : ℝ)⁻¹ - 1)) * (-1 * ((r : ℝ)⁻¹ - 1)) := by
          simp only [hF, neg_apply, mul_apply,
            sub_apply, one_apply, formFlow_g_apply hv0,
            formFlow_gfun, formFlow_id, ContinuousMap.coe_mk]
          field_simp
        have h4 : (fun w => formFlow_f w r) =ᶠ[𝓝 v]
            fun w => Real.exp (-w * ((r : ℝ)⁻¹ - 1)) := by
          filter_upwards [Ioi_mem_nhds hv0] with w hw
          exact formFlow_f_apply hw r hr
        rw [h3]
        refine HasDerivAt.congr_of_eventuallyEq ?_ h4
        exact (((hasDerivAt_id v).neg).mul_const _).exp
    have h5 : IntervalIntegrable (fun v => F v r) volume (t / 2) u :=
      (((ContinuousMap.evalCLM ℝ r).continuous.comp_continuousOn hFc).mono
        (hsub u hu)).intervalIntegrable
    rw [add_apply, h1, intervalIntegral.integral_eq_sub_of_hasDerivAt h2 h5]
    ring
  have hd : HasDerivAt (fun u => formFlow_f (t / 2) + ∫ v in (t / 2)..u, F v) (F t) t := by
    refine HasDerivAt.const_add _ ?_
    refine intervalIntegral.integral_hasDerivAt_right (hint t ht) ?_
      (hFc.continuousAt (Ioi_mem_nhds ht))
    exact hFc.stronglyMeasurableAtFilter isOpen_Ioi _ ht
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact hpt u hu

end NoSlip
