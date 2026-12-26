-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.Evolution

/-!
# Localized responses (Section 3.2)

The response to a datum and a source in one ball: the localized field agrees with the
whole-space response near the ball, and it is close to both evolutions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The bound of the response integral at one time by a power of `1-t`. The constant depends on the
weight exponent only. -/
theorem response_log_bound {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ℝ → ℝ) (M t : ℝ), 0 ≤ M → t ∈ Ico (0 : ℝ) 1 →
      (∀ s ∈ Ico (0 : ℝ) t, ‖f s‖ ≤ M * (t - s) ^ (-(1 / 2) : ℝ) * (1 - s) ^ (-(1 / 2) : ℝ)) →
      ‖∫ s in (0 : ℝ)..t, f s‖ ≤ A * M * (1 - t) ^ (κ - 1 / 4) := by
  obtain ⟨A, hA, h⟩ := convolution_bound_log (X := ℝ) hκ hκ1
  refine ⟨A, hA, fun f M t hM ht hf => ?_⟩
  have key := h (fun t' s => if t' = t then f s else 0) M hM ?_ t ht
  · simpa using key
  · intro t' ht' s hs
    by_cases htt : t' = t
    · subst htt
      simpa using hf s hs
    · have h1 : 0 ≤ (t' - s) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith [hs.2]) _
      have h2 : 0 ≤ (1 - s) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_nonneg (by linarith [hs.2, ht'.2]) _
      simp only [htt, ite_false, norm_zero]
      positivity

/-- Two bounded linear maps that agree along two Duhamel formulas agree on the results. -/
theorem response_transfer (T : X →L[ℝ] Y) (T' : X' →L[ℝ] Y) {f : ℝ → X} {f' : ℝ → X'} {a : X}
    {a' : X'} {t : ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t)
    (hf' : IntervalIntegrable f' volume 0 t) (ha : T a = T' a')
    (h : ∀ s ∈ Ioo 0 t, T (f s) = T' (f' s)) :
    T (a + ∫ s in (0 : ℝ)..t, f s) = T' (a' + ∫ s in (0 : ℝ)..t, f' s) := by
  rw [map_add, map_add, ha, ← T.intervalIntegral_comp_comm hf, ← T'.intervalIntegral_comp_comm hf',
    intervalIntegral.integral_congr_Ioo_of_le ht h]

/-- The difference of two Duhamel formulas, seen through two bounded linear maps. -/
theorem response_diff_bound (T : X →L[ℝ] Y) (T' : X' →L[ℝ] Y) {f : ℝ → X} {f' : ℝ → X'} {a : X}
    {a' : X'} {t : ℝ} (ht : 0 ≤ t) (hf : IntervalIntegrable f volume 0 t)
    (hf' : IntervalIntegrable f' volume 0 t) :
    ‖T (a + ∫ s in (0 : ℝ)..t, f s) - T' (a' + ∫ s in (0 : ℝ)..t, f' s)‖
      ≤ ‖T a - T' a'‖ + ‖∫ s in (0 : ℝ)..t, ‖T (f s) - T' (f' s)‖‖ := by
  have h1 : IntervalIntegrable (fun s => T (f s)) volume 0 t := ⟨T.integrable_comp hf.1, T.integrable_comp hf.2⟩
  have h2 : IntervalIntegrable (fun s => T' (f' s)) volume 0 t :=
    ⟨T'.integrable_comp hf'.1, T'.integrable_comp hf'.2⟩
  have h3 : T (a + ∫ s in (0 : ℝ)..t, f s) - T' (a' + ∫ s in (0 : ℝ)..t, f' s)
      = (T a - T' a') + ∫ s in (0 : ℝ)..t, (T (f s) - T' (f' s)) := by
    rw [intervalIntegral.integral_sub h1 h2, T.intervalIntegral_comp_comm hf,
      T'.intervalIntegral_comp_comm hf', map_add, map_add]
    abel
  rw [h3]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  exact (intervalIntegral.norm_integral_le_integral_norm ht).trans (le_abs_self _)

section Restriction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Two classes agree on a set exactly when their restrictions are equal. -/
theorem response_agree_iff {A : Set E} (hA : MeasurableSet A) (f g : Lp F p (volume : Measure E)) :
    LpToLpRestrictCLM E F ℝ volume p A f = LpToLpRestrictCLM E F ℝ volume p A g ↔
      ∀ᵐ x ∂(volume : Measure E), x ∈ A → f x = g x := by
  rw [← ae_restrict_iff' hA, Lp.ext_iff]
  have h1 := LpToLpRestrictCLM_coeFn ℝ A f
  have h2 := LpToLpRestrictCLM_coeFn ℝ A g
  constructor
  · intro h
    filter_upwards [h, h1, h2] with x e e1 e2
    rw [← e1, ← e2, e]
  · intro h
    filter_upwards [h, h1, h2] with x e e1 e2
    rw [e1, e2, e]

/-- A class vanishes off a set exactly when its restriction to the complement is zero. -/
theorem response_vanishes_iff {A : Set E} (hA : MeasurableSet A)
    (f : Lp F p (volume : Measure E)) :
    LpToLpRestrictCLM E F ℝ volume p Aᶜ f = 0 ↔ VanishesOff A f := by
  rw [← map_zero (LpToLpRestrictCLM E F ℝ volume p Aᶜ), response_agree_iff hA.compl, VanishesOff]
  have h0 := Lp.coeFn_zero F p (volume : Measure E)
  constructor
  · intro h
    filter_upwards [h, h0] with x e e0 hx
    rw [e hx, e0, Pi.zero_apply]
  · intro h
    filter_upwards [h, h0] with x e e0 hx
    rw [e hx, e0, Pi.zero_apply]

variable [CompleteSpace F]

/-- Agreement on a set passes through the time integral. -/
theorem response_agree_integral {A : Set E} (hA : MeasurableSet A)
    (T : X →L[ℝ] Lp F p (volume : Measure E)) (T' : X' →L[ℝ] Lp F p (volume : Measure E))
    {f : ℝ → X} {f' : ℝ → X'} {a : X} {a' : X'} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hf' : IntervalIntegrable f' volume 0 t)
    (ha : ∀ᵐ x ∂(volume : Measure E), x ∈ A → T a x = T' a' x)
    (h : ∀ s ∈ Ioo 0 t, ∀ᵐ x ∂(volume : Measure E), x ∈ A → T (f s) x = T' (f' s) x) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ A →
      T (a + ∫ s in (0 : ℝ)..t, f s) x = T' (a' + ∫ s in (0 : ℝ)..t, f' s) x :=
  (response_agree_iff hA _ _).1 <|
    response_transfer ((LpToLpRestrictCLM E F ℝ volume p A).comp T)
      ((LpToLpRestrictCLM E F ℝ volume p A).comp T') ht hf hf' ((response_agree_iff hA _ _).2 ha)
      fun s hs => (response_agree_iff hA _ _).2 (h s hs)

/-- Vanishing off a set passes through the time integral. -/
theorem response_vanishes_integral {A : Set E} (hA : MeasurableSet A)
    (T : X →L[ℝ] Lp F p (volume : Measure E)) {f : ℝ → X} {a : X} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (ha : VanishesOff A (T a))
    (h : ∀ s ∈ Ioo 0 t, VanishesOff A (T (f s))) :
    VanishesOff A (T (a + ∫ s in (0 : ℝ)..t, f s)) := by
  rw [← response_vanishes_iff hA]
  have key := response_transfer ((LpToLpRestrictCLM E F ℝ volume p Aᶜ).comp T)
    (0 : X →L[ℝ] Lp F p ((volume : Measure E).restrict Aᶜ)) (a' := a) ht hf hf
    ((response_vanishes_iff hA _).2 ha) fun s hs => (response_vanishes_iff hA _).2 (h s hs)
  exact key

end Restriction

/-- Multiplication by the indicator of a measurable set, as a bounded map on sources. -/
def response_cut (A : Set E) (hA : MeasurableSet A) : L32 →L[ℝ] L32 :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator hA.nullMeasurableSet).toLp
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        by_cases hxA : x ∈ A
        · simp only [Pi.add_apply, indicator_of_mem hxA]
          exact hx
        · simp [hxA]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        by_cases hxA : x ∈ A <;> simp [hxA, hx] }
    1 fun f => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [((Lp.memLp f).indicator hA.nullMeasurableSet).coeFn_toLp] with x hx
      refine (congrArg norm hx).trans_le ?_
      exact norm_indicator_le_norm_self _ _

theorem response_cut_coe (A : Set E) (hA : MeasurableSet A) (f : L32) :
    ⇑(response_cut A hA f) =ᵐ[volume] A.indicator f :=
  ((Lp.memLp f).indicator hA.nullMeasurableSet).coeFn_toLp

theorem response_cut_norm (A : Set E) (hA : MeasurableSet A) (f : L32) :
    ‖response_cut A hA f‖ ≤ ‖f‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [response_cut_coe A hA f] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self _ _

theorem response_cut_vanishes (A : Set E) (hA : MeasurableSet A) (f : L32) :
    VanishesOff A (response_cut A hA f) := by
  filter_upwards [response_cut_coe A hA f] with x hx hxA
  rw [hx, indicator_of_notMem hxA]

theorem response_cut_eq (A : Set E) (hA : MeasurableSet A) {f : L32} (hf : VanishesOff A f) :
    response_cut A hA f = f := by
  refine Lp.ext ?_
  filter_upwards [response_cut_coe A hA f, hf] with x hx hfx
  rw [hx]
  by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA]
  · rw [indicator_of_notMem hxA, hfx hxA]

/-- The localized operator has the size of the Stokes operator on sources in the ball. -/
theorem response_pulse_norm {Cp R CS : ℝ} {D : Set E} {y : E} {vel : L2G →L[ℝ] L6}
    {S : ℝ → Xs D →L[ℝ] Xs D} {N : ℝ → L2 →L[ℝ] Xs D} {K : ℝ → L32 →L[ℝ] Xs D}
    {S' : ℝ → Xs univ →L[ℝ] Xs univ} {K' : ℝ → L32 →L[ℝ] Xs univ} {V : ℝ → L32 →L[ℝ] Xs D}
    {V₀ : ℝ → (E → E) → Xs D} (hCp : 0 ≤ Cp) (hR : 1 ≤ R) (hD : IsStokesFlow CS D vel S N K)
    (hP : IsPulse Cp R D y vel S K S' K' V V₀) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {f : L32}
    (hf : VanishesOff (ball y R) f) :
    ‖V t f‖ ≤ (CS + Cp * R ^ (-(1 / 2) : ℝ)) * t ^ (-(3 / 4) : ℝ) * ‖f‖ := by
  have h1 : ‖K t f‖ ≤ CS * t ^ (-(3 / 4) : ℝ) * ‖f‖ :=
    (K t).le_of_opNorm_le (hD.K_norm t ht.1) f
  have h2 : ‖V t f - K t f‖ ≤ Cp * R ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) * ‖f‖ :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hP.source_bound t ht f hf)
  have h3 : t ^ (-(1 / 2) : ℝ) ≤ t ^ (-(3 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)
  have hR0 : 0 ≤ R ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
  calc ‖V t f‖ = ‖K t f + (V t f - K t f)‖ := by rw [add_sub_cancel]
    _ ≤ ‖K t f‖ + ‖V t f - K t f‖ := norm_add_le _ _
    _ ≤ CS * t ^ (-(3 / 4) : ℝ) * ‖f‖
        + Cp * R ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 4) : ℝ) * ‖f‖ :=
      add_le_add h1 (h2.trans (by gcongr))
    _ = _ := by ring

/-- The time integral of the localized operator is well defined and continuous. -/
theorem response_pulse_continuousOn {Cp R CS : ℝ} {D : Set E} {y : E} {vel : L2G →L[ℝ] L6}
    {S : ℝ → Xs D →L[ℝ] Xs D} {N : ℝ → L2 →L[ℝ] Xs D} {K : ℝ → L32 →L[ℝ] Xs D}
    {S' : ℝ → Xs univ →L[ℝ] Xs univ} {K' : ℝ → L32 →L[ℝ] Xs univ} {V : ℝ → L32 →L[ℝ] Xs D}
    {V₀ : ℝ → (E → E) → Xs D} (hCp : 0 ≤ Cp) (hR : 1 ≤ R) (hD : IsStokesFlow CS D vel S N K)
    (hP : IsPulse Cp R D y vel S K S' K' V V₀) {F : ℝ → L32} (hF : ContinuousOn F (Ico 0 1))
    (hFs : ∀ s ∈ Ico (0 : ℝ) 1, VanishesOff (ball y R) (F s)) :
    (∀ t ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun s => V (t - s) (F s)) volume 0 t) ∧
      ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, V (t - s) (F s)) (Ico 0 1) := by
  let c : L32 →L[ℝ] L32 := response_cut (ball y R) measurableSet_ball
  have hCS : 0 ≤ CS := by
    have h := (norm_nonneg (K 1)).trans (hD.K_norm 1 one_pos)
    simpa using h
  have hC : 0 ≤ CS + Cp * R ^ (-(1 / 2) : ℝ) :=
    add_nonneg hCS (mul_nonneg hCp (Real.rpow_nonneg (by linarith) _))
  have key := convolution_continuousOn (a := 3 / 4) (C := CS + Cp * R ^ (-(1 / 2) : ℝ))
    (K := fun r => (V r).comp c) (F := F) (by norm_num) (by norm_num) ?_ ?_ hF
  · have hcF : ∀ s ∈ Ico (0 : ℝ) 1, c (F s) = F s := fun s hs =>
      response_cut_eq _ measurableSet_ball (hFs s hs)
    have hsub : ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ uIcc 0 t, s ∈ Ico (0 : ℝ) 1 := fun t ht s hs => by
      rw [uIcc_of_le ht.1] at hs
      exact ⟨hs.1, hs.2.trans_lt ht.2⟩
    constructor
    · intro t ht
      refine (key.1 t ht).congr fun s hs => ?_
      simp only [ContinuousLinearMap.comp_apply, hcF s (hsub t ht s (uIoc_subset_uIcc hs))]
    · refine key.2.congr fun t ht => ?_
      refine intervalIntegral.integral_congr fun s hs => ?_
      simp only [ContinuousLinearMap.comp_apply, hcF s (hsub t ht s hs)]
  · intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC (Real.rpow_nonneg ht.1.le _)) fun f => ?_
    refine (response_pulse_norm hCp hR hD hP ht
      (response_cut_vanishes _ measurableSet_ball f)).trans ?_
    exact mul_le_mul_of_nonneg_left (response_cut_norm _ measurableSet_ball f)
      (mul_nonneg hC (Real.rpow_nonneg ht.1.le _))
  · intro f
    exact hP.source_cont (c f) (response_cut_vanishes _ measurableSet_ball f)

/-- The time integral of the Stokes operator is well defined. -/
theorem response_stokes_integrable {CS : ℝ} {D : Set E} {vel : L2G →L[ℝ] L6}
    {S : ℝ → Xs D →L[ℝ] Xs D} {N : ℝ → L2 →L[ℝ] Xs D} {K : ℝ → L32 →L[ℝ] Xs D}
    (hD : IsStokesFlow CS D vel S N K) {F : ℝ → L32} (hF : ContinuousOn F (Ico 0 1)) :
    ∀ t ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun s => K (t - s) (F s)) volume 0 t :=
  (convolution_continuousOn (a := 3 / 4) (C := CS) (by norm_num) (by norm_num)
    (fun t ht => hD.K_norm t ht.1) (fun f => (hD.K_cont f).mono fun _ hs => hs.1) hF).1

/-- The final arithmetic: a datum error and a source error, each counted twice. -/
theorem response_final_arith {Cp A I J W n₁ n₂ e₁ e₂ i₁ i₂ : ℝ} (hCp : 0 ≤ Cp) (hA : 0 ≤ A)
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hW : 1 ≤ W) (he : e₁ + e₂ ≤ Cp * I) (h1 : n₁ ≤ e₁ + i₁)
    (h2 : n₂ ≤ e₂ + i₂) (hi1 : i₁ ≤ A * Cp * J * W) (hi2 : i₂ ≤ A * Cp * J * W) :
    n₁ + n₂ ≤ (2 * Cp * (1 + A) + 1) * (I + J) * W := by
  have hW0 : 0 ≤ W := by linarith
  have k1 : Cp * I ≤ Cp * I * W := le_mul_of_one_le_right (by positivity) hW
  have k2 : 0 ≤ Cp * I * W := by positivity
  have k3 : 0 ≤ Cp * J * W := by positivity
  have k4 : 0 ≤ A * Cp * I * W := by positivity
  have k5 : 0 ≤ (I + J) * W := by positivity
  have k6 : (2 * Cp * (1 + A) + 1) * (I + J) * W = 2 * (Cp * I * W) + 2 * (Cp * J * W)
      + 2 * (A * Cp * I * W) + 2 * (A * Cp * J * W) + (I + J) * W := by ring
  linarith

/-- The comparison of the three responses, estimate (3.4) of the paper. -/
theorem exists_response {κ Cp : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 4) (hCp : 0 ≤ Cp) :
    ∃ A : ℝ, 0 < A ∧ ∀ (R CS : ℝ) (D : Set E) (y : E) (vel : L2G →L[ℝ] L6) S N K S' N' K' V V₀,
      1 ≤ R → IsStokesFlow CS D vel S N K → IsStokesFlow CS univ vel S' N' K' →
      IsPulse Cp R D y vel S K S' K' V V₀ →
      ∀ (d : E → E) (g : Xs univ) (k : Xs D) (F : ℝ → L32) (M : ℝ), IsTestField (ball y R) d →
      ⇑(g : L2G) =ᵐ[volume] grad d → ⇑(k : L2G) =ᵐ[volume] grad d → ContinuousOn F (Ico 0 1) →
      (∀ s ∈ Ico (0 : ℝ) 1, VanishesOff (ball y R) (F s)) → 0 ≤ M →
      (∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) : ℝ)) →
      (∀ t ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun s => V (t - s) (F s)) volume 0 t) ∧
      ContinuousOn (fun t => V₀ t d + ∫ s in (0 : ℝ)..t, V (t - s) (F s)) (Ico 0 1) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ∀ c : Xs D, c = V₀ t d + ∫ s in (0 : ℝ)..t, V (t - s) (F s) →
        ∀ w : Xs univ, w = S' t g + ∫ s in (0 : ℝ)..t, K' (t - s) (F s) →
        VanishesOff (ball y (3 * R)) (c : L2G) ∧ VanishesOff (ball y (3 * R)) (vel c) ∧
        (∀ᵐ x ∂(volume : Measure E), x ∈ ball y (2 * R) →
          (c : L2G) x = (w : L2G) x ∧ vel c x = vel w x) ∧
        ‖(c : L2G) - w‖ + ‖c - (S t k + ∫ s in (0 : ℝ)..t, K (t - s) (F s))‖
          ≤ A * (R ^ (-(5 / 2) : ℝ) * (∫ x, ‖d x‖) + R ^ (-(1 / 2) : ℝ) * M)
            * (1 - t) ^ (κ - 1 / 4) := by
  obtain ⟨A₀, hA₀, hlog⟩ := response_log_bound hκ hκ1
  refine ⟨2 * Cp * (1 + A₀) + 1, by positivity, ?_⟩
  intro R CS D y vel S N K S' N' K' V V₀ hR hD hE hP d g k F M hd hg hk hF hFs hM hFM
  have hVint := response_pulse_continuousOn hCp hR hD hP hF hFs
  have hKint := response_stokes_integrable hD hF
  have hKint' := response_stokes_integrable hE hF
  have hR0 : (0 : ℝ) < R := by linarith
  refine ⟨hVint.1, ((hP.data_cont d hd).mono Ico_subset_Icc_self).add hVint.2, ?_⟩
  rintro t ht c rfl w rfl
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hts : ∀ s ∈ Ico (0 : ℝ) t, t - s ∈ Ioc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
  have hs1 : ∀ s ∈ Ico (0 : ℝ) t, s ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hds := hP.data_support t htI d hd
  have hda := hP.data_agree t htI d hd g hg
  have hdb := hP.data_bound t htI d hd g k hg hk
  have hss := fun s (hs : s ∈ Ico (0 : ℝ) t) =>
    hP.source_support (t - s) (hts s hs) (F s) (hFs s (hs1 s hs))
  have hsa := fun s (hs : s ∈ Ico (0 : ℝ) t) =>
    hP.source_agree (t - s) (hts s hs) (F s) (hFs s (hs1 s hs))
  have hsb : ∀ s ∈ Ico (0 : ℝ) t,
      ‖(V (t - s) (F s) : L2G) - K' (t - s) (F s)‖ + ‖V (t - s) (F s) - K (t - s) (F s)‖
        ≤ (Cp * R ^ (-(1 / 2) : ℝ) * M) * (t - s) ^ (-(1 / 2) : ℝ) * (1 - s) ^ (-(1 / 2) : ℝ) := by
    intro s hs
    have h1 := hP.source_bound (t - s) (hts s hs) (F s) (hFs s (hs1 s hs))
    have h2 : 0 ≤ (t - s) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (hts s hs).1.le _
    have h3 : 0 ≤ R ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hR0.le _
    calc _ ≤ _ := h1
      _ ≤ Cp * R ^ (-(1 / 2) : ℝ) * (t - s) ^ (-(1 / 2) : ℝ) * (M * (1 - s) ^ (-(1 / 2) : ℝ)) := by
          gcongr
          exact hFM s (hs1 s hs)
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact response_vanishes_integral measurableSet_ball (Xs D).subtypeL ht.1 (hVint.1 t ht)
      hds.1 fun s hs => (hss s (Ioo_subset_Ico_self hs)).1
  · exact response_vanishes_integral measurableSet_ball (vel.comp (Xs D).subtypeL) ht.1
      (hVint.1 t ht) hds.2 fun s hs => (hss s (Ioo_subset_Ico_self hs)).2
  · have e1 := response_agree_integral (A := ball y (2 * R)) measurableSet_ball (Xs D).subtypeL
      (Xs univ).subtypeL ht.1 (hVint.1 t ht) (hKint' t ht)
      (hda.mono fun x hx hxA => (hx hxA).1)
      (fun s hs => (hsa s (Ioo_subset_Ico_self hs)).mono fun x hx hxA => (hx hxA).1)
    have e2 := response_agree_integral (A := ball y (2 * R)) measurableSet_ball
      (vel.comp (Xs D).subtypeL) (vel.comp (Xs univ).subtypeL) ht.1 (hVint.1 t ht) (hKint' t ht)
      (hda.mono fun x hx hxA => (hx hxA).2)
      (fun s hs => (hsa s (Ioo_subset_Ico_self hs)).mono fun x hx hxA => (hx hxA).2)
    filter_upwards [e1, e2] with x h1 h2 hxA
    exact ⟨h1 hxA, h2 hxA⟩
  · have hM' : 0 ≤ Cp * R ^ (-(1 / 2) : ℝ) * M :=
      mul_nonneg (mul_nonneg hCp (Real.rpow_nonneg hR0.le _)) hM
    have b1 := response_diff_bound (Xs D).subtypeL (Xs univ).subtypeL (a := V₀ t d) (a' := S' t g)
      ht.1 (hVint.1 t ht) (hKint' t ht)
    have b2 := response_diff_bound (ContinuousLinearMap.id ℝ (Xs D))
      (ContinuousLinearMap.id ℝ (Xs D)) (a := V₀ t d) (a' := S t k)
      ht.1 (hVint.1 t ht) (hKint t ht)
    have c1 := hlog (fun s => ‖(V (t - s) (F s) : L2G) - K' (t - s) (F s)‖) _ t hM' ht
      (fun s hs => by
        rw [norm_norm]
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hsb s hs))
    have c2 := hlog (fun s => ‖V (t - s) (F s) - K (t - s) (F s)‖) _ t hM' ht
      (fun s hs => by
        rw [norm_norm]
        exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hsb s hs))
    have hW : 1 ≤ (1 - t) ^ (κ - 1 / 4) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [ht.2]) (by linarith [ht.1])
        (by linarith)
    have hI : 0 ≤ R ^ (-(5 / 2) : ℝ) * ∫ x, ‖d x‖ :=
      mul_nonneg (Real.rpow_nonneg hR0.le _) (integral_nonneg fun _ => norm_nonneg _)
    have hJ : 0 ≤ R ^ (-(1 / 2) : ℝ) * M := mul_nonneg (Real.rpow_nonneg hR0.le _) hM
    refine response_final_arith hCp hA₀ hI hJ hW (hdb.trans_eq (mul_assoc _ _ _)) b1 b2
      (c1.trans_eq (by ring)) (c2.trans_eq (by ring))

end NoSlip
