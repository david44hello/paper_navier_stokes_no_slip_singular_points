-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FieldSpace.Approx

/-!
# Uniform bounds for the approximation

The approximation is bounded and Lipschitz with constants that do not depend on `τ`, its
support stays inside the domain, and it tends to the field as `τ → 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The product of two bounded Lipschitz functions is Lipschitz. -/
theorem fieldSpace_smul_sub_le {f : E → ℝ} {g : E → E} {a b a' b' : ℝ} {x y : E}
    (hf : ∀ x, ‖f x‖ ≤ a) (hg : ∀ x, ‖g x‖ ≤ b) (hf' : ‖f x - f y‖ ≤ a' * ‖x - y‖)
    (hg' : ‖g x - g y‖ ≤ b' * ‖x - y‖) :
    ‖f x • g x - f y • g y‖ ≤ (a * b' + a' * b) * ‖x - y‖ := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hf x)
  have h1 : f x • g x - f y • g y = f x • (g x - g y) + (f x - f y) • g y := by
    rw [smul_sub, sub_smul]; abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h2 : ‖f x‖ * ‖g x - g y‖ ≤ a * (b' * ‖x - y‖) :=
    mul_le_mul (hf x) hg' (norm_nonneg _) ha
  have h3 : ‖f x - f y‖ * ‖g y‖ ≤ (a' * ‖x - y‖) * b :=
    mul_le_mul hf' (hg y) (norm_nonneg _) ((norm_nonneg _).trans hf')
  linarith

variable {κ : E → ℝ} {n h : E → E}

/-- The integrand of the approximation is bounded and Lipschitz, uniformly in the scale and in
the variable of integration. -/
theorem fieldSpace_integrand_bound (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hn : ContDiff ℝ ∞ n) (hnc : HasCompactSupport n) {C : ℝ≥0} (hh : LipschitzWith C h)
    (hhc : HasCompactSupport h) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ z x x' : E,
      ‖κ (z - n x) • fieldSpace_weight n h τ x‖ ≤ Q ∧
      ‖κ (z - n x) • fieldSpace_weight n h τ x - κ (z - n x') • fieldSpace_weight n h τ x'‖
        ≤ Q * ‖x - x'‖ := by
  obtain ⟨A, hA⟩ := hκc.exists_bound_of_continuous hκ.continuous
  obtain ⟨A', hA'⟩ := hκ.lipschitzWith_of_hasCompactSupport hκc (by simp)
  obtain ⟨N', hN'⟩ := hn.lipschitzWith_of_hasCompactSupport hnc (by simp)
  have hnd : ContDiff ℝ ∞ (fderiv ℝ n) := hn.fderiv_right (by simp)
  obtain ⟨P, hP⟩ := (hnc.fderiv ℝ).exists_bound_of_continuous hnd.continuous
  obtain ⟨P', hP'⟩ := hnd.lipschitzWith_of_hasCompactSupport (hnc.fderiv ℝ) (by simp)
  obtain ⟨B, hB⟩ := hhc.exists_bound_of_continuous hh.continuous
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have hτn : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ v : E, ‖τ • v‖ ≤ ‖v‖ := by
    intro τ hτ v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hτ.2
  have hw : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x, ‖fieldSpace_weight n h τ x‖ ≤ B + P * B := by
    intro τ hτ x
    refine (norm_add_le _ _).trans (add_le_add (hB x) ((hτn τ hτ _).trans ?_))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hP x) (hB x) (norm_nonneg _) hP0)
  have hw' : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ x x', ‖fieldSpace_weight n h τ x - fieldSpace_weight n h τ x'‖
      ≤ (C + (P * C + P' * B)) * ‖x - x'‖ := by
    intro τ hτ x x'
    have h1 : fieldSpace_weight n h τ x - fieldSpace_weight n h τ x' = (h x - h x') +
        τ • (fderiv ℝ n x (h x - h x') + (fderiv ℝ n x - fderiv ℝ n x') (h x')) := by
      have h0 : (fderiv ℝ n x - fderiv ℝ n x') (h x') =
          fderiv ℝ n x (h x') - fderiv ℝ n x' (h x') := rfl
      rw [h0]
      simp only [fieldSpace_weight, map_sub, smul_add, smul_sub]
      abel
    have h2 : ‖h x - h x'‖ ≤ C * ‖x - x'‖ := hh.norm_sub_le x x'
    have h3 : ‖fderiv ℝ n x (h x - h x')‖ ≤ P * (C * ‖x - x'‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hP x) h2 (norm_nonneg _) hP0)
    have h4 : ‖(fderiv ℝ n x - fderiv ℝ n x') (h x')‖ ≤ (P' * ‖x - x'‖) * B :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hP'.norm_sub_le x x') (hB x') (norm_nonneg _) (by positivity))
    rw [h1]
    have h5 := norm_add_le (h x - h x')
      (τ • (fderiv ℝ n x (h x - h x') + (fderiv ℝ n x - fderiv ℝ n x') (h x')))
    have h6 := hτn τ hτ (fderiv ℝ n x (h x - h x') + (fderiv ℝ n x - fderiv ℝ n x') (h x'))
    have h7 := norm_add_le (fderiv ℝ n x (h x - h x')) ((fderiv ℝ n x - fderiv ℝ n x') (h x'))
    linarith
  set Q1 : ℝ := A * (B + P * B) with hQ1
  set Q2 : ℝ := A * (C + (P * C + P' * B)) + A' * N' * (B + P * B) with hQ2
  have hQ10 : 0 ≤ Q1 := by positivity
  have hQ20 : 0 ≤ Q2 := by positivity
  refine ⟨Q1 + Q2, add_nonneg hQ10 hQ20, fun τ hτ z x x' => ⟨?_, ?_⟩⟩
  · rw [norm_smul]
    have := mul_le_mul (hA (z - n x)) (hw τ hτ x) (norm_nonneg _) hA0
    linarith
  · have hκ' : ‖κ (z - n x) - κ (z - n x')‖ ≤ A' * N' * ‖x - x'‖ := by
      have h1 := hA'.norm_sub_le (z - n x) (z - n x')
      have h2 : ‖z - n x - (z - n x')‖ ≤ N' * ‖x - x'‖ := by
        rw [sub_sub_sub_cancel_left, norm_sub_rev]
        exact hN'.norm_sub_le x x'
      calc _ ≤ A' * ‖z - n x - (z - n x')‖ := h1
        _ ≤ A' * (N' * ‖x - x'‖) := mul_le_mul_of_nonneg_left h2 A'.2
        _ = _ := by ring
    have h1 := fieldSpace_smul_sub_le (f := fun x => κ (z - n x)) (fun x => hA (z - n x))
      (hw τ hτ) hκ' (hw' τ hτ x x')
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith

/-- The integrand of the approximation vanishes outside a fixed ball. -/
theorem fieldSpace_integrand_zero {c N : ℝ} (hκs : ∀ v, κ v ≠ 0 → ‖v‖ ≤ c)
    (hN : ∀ x, ‖n x‖ ≤ N) (τ : ℝ) {z : E} (x : E) (hz : z ∉ closedBall (0 : E) (c + N)) :
    κ (z - n x) • fieldSpace_weight n h τ x = 0 := by
  have h1 : κ (z - n x) = 0 := by
    by_contra h0
    refine hz ?_
    rw [mem_closedBall, dist_zero_right]
    calc ‖z‖ = ‖(z - n x) + n x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - n x‖ + ‖n x‖ := norm_add_le _ _
      _ ≤ c + N := add_le_add (hκs _ h0) (hN x)
  rw [h1, zero_smul]

/-- The integrand is continuous in the variable of integration. -/
theorem fieldSpace_integrand_continuous (hκ : ContDiff ℝ ∞ κ) (hn : ContDiff ℝ ∞ n)
    (hh : Continuous h) (τ : ℝ) (y : E) :
    Continuous fun z => κ (z - n (y - τ • z)) • fieldSpace_weight n h τ (y - τ • z) := by
  have h1 : Continuous fun z : E => y - τ • z := by fun_prop
  exact (hκ.continuous.comp (continuous_id.sub (hn.continuous.comp h1))).smul
    ((fieldSpace_weight_continuous hn hh τ).comp h1)

/-- A constant on a ball is integrable. -/
theorem fieldSpace_integrable_const (R Q : ℝ) :
    Integrable ((closedBall (0 : E) R).indicator fun _ => Q) :=
  (integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)

/-- The approximation is bounded and Lipschitz, uniformly in the scale. -/
theorem fieldSpace_approx_bound (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hn : ContDiff ℝ ∞ n) (hnc : HasCompactSupport n) {C : ℝ≥0} (hh : LipschitzWith C h)
    (hhc : HasCompactSupport h) {c : ℝ} (hκs : ∀ v, κ v ≠ 0 → ‖v‖ ≤ c) :
    ∃ L : ℝ≥0, ∀ τ ∈ Ioc (0 : ℝ) 1, (∀ y, ‖fieldSpace_approx κ n h τ y‖ ≤ L) ∧
      LipschitzWith L (fieldSpace_approx κ n h τ) := by
  obtain ⟨Q, hQ0, hQ⟩ := fieldSpace_integrand_bound hκ hκc hn hnc hh hhc
  obtain ⟨N, hN⟩ := hnc.exists_bound_of_continuous hn.continuous
  set V : ℝ := volume.real (closedBall (0 : E) (c + N)) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hint : ∀ q : ℝ, ∫ z, (closedBall (0 : E) (c + N)).indicator (fun _ => q) z = V * q := by
    intro q
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  have hVQ : ((V * Q).toNNReal : ℝ) = V * Q := Real.coe_toNNReal _ (by positivity)
  refine ⟨(V * Q).toNNReal, fun τ hτ => ⟨fun y => ?_, ?_⟩⟩
  · rw [hVQ, ← hint Q]
    refine norm_integral_le_of_norm_le (fieldSpace_integrable_const _ _)
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ closedBall (0 : E) (c + N)
    · rw [indicator_of_mem hz]
      exact (hQ τ hτ z (y - τ • z) 0).1
    · rw [indicator_of_notMem hz, fieldSpace_integrand_zero hκs hN τ _ hz, norm_zero]
  · refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    have hI : ∀ y, Integrable fun z =>
        κ (z - n (y - τ • z)) • fieldSpace_weight n h τ (y - τ • z) := fun y =>
      (fieldSpace_integrand_continuous hκ hn hh.continuous τ y).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : E) (c + N)) fun z hz =>
          fieldSpace_integrand_zero hκs hN τ _ hz)
    rw [dist_eq_norm, dist_eq_norm, fieldSpace_approx, fieldSpace_approx,
      ← integral_sub (hI y) (hI y'), hVQ, mul_assoc, ← hint]
    refine norm_integral_le_of_norm_le (fieldSpace_integrable_const _ _)
      (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ closedBall (0 : E) (c + N)
    · rw [indicator_of_mem hz]
      have := (hQ τ hτ z (y - τ • z) (y' - τ • z)).2
      rwa [sub_sub_sub_cancel_right] at this
    · rw [indicator_of_notMem hz, fieldSpace_integrand_zero hκs hN τ _ hz,
        fieldSpace_integrand_zero hκs hN τ _ hz, sub_zero, norm_zero]

/-- The approximation tends to the field at every point. -/
theorem fieldSpace_approx_tendsto (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκ1 : ∫ v, κ v = 1) (hn : ContDiff ℝ ∞ n) (hnc : HasCompactSupport n) {C : ℝ≥0}
    (hh : LipschitzWith C h) (hhc : HasCompactSupport h) {c : ℝ}
    (hκs : ∀ v, κ v ≠ 0 → ‖v‖ ≤ c) (y : E) :
    Tendsto (fun τ => fieldSpace_approx κ n h τ y) (𝓝[>] 0) (𝓝 (h y)) := by
  obtain ⟨Q, hQ0, hQ⟩ := fieldSpace_integrand_bound hκ hκc hn hnc hh hhc
  obtain ⟨N, hN⟩ := hnc.exists_bound_of_continuous hn.continuous
  have hlim : ∫ z, κ (z - n y) • h y = h y := by
    rw [integral_smul_const, integral_sub_right_eq_self κ (n y), hκ1, one_smul]
  have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0, τ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  rw [← hlim]
  refine tendsto_integral_filter_of_dominated_convergence
    ((closedBall (0 : E) (c + N)).indicator fun _ => Q)
    (Eventually.of_forall fun τ =>
      (fieldSpace_integrand_continuous hκ hn hh.continuous τ y).aestronglyMeasurable)
    ?_ (fieldSpace_integrable_const _ _) (Eventually.of_forall fun z => ?_)
  · filter_upwards [hev] with τ hτ
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ closedBall (0 : E) (c + N)
    · rw [indicator_of_mem hz]
      exact (hQ τ hτ z (y - τ • z) 0).1
    · rw [indicator_of_notMem hz, fieldSpace_integrand_zero hκs hN τ _ hz, norm_zero]
  · have h1 : Continuous fun τ : ℝ => y - τ • z := by fun_prop
    have h2 : Continuous fun τ : ℝ =>
        κ (z - n (y - τ • z)) • fieldSpace_weight n h τ (y - τ • z) := by
      refine (hκ.continuous.comp (continuous_const.sub (hn.continuous.comp h1))).smul ?_
      exact (hh.continuous.comp h1).add (continuous_id.smul
        (((hn.continuous_fderiv (by simp)).comp h1).clm_apply (hh.continuous.comp h1)))
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [fieldSpace_weight] using h3

/-- The support of the approximation is a compact subset of the domain. -/
theorem fieldSpace_approx_support {Ω : Set E} (hΩ : IsCompact (closure Ω))
    (hn : Continuous n) {c : ℝ} (hκs : ∀ v, κ v ≠ 0 → ‖v‖ ≤ c) (hhΩ : ∀ x, x ∉ Ω → h x = 0) {τ : ℝ}
    (hpush : ∀ x ∈ closure Ω, ∀ e : E, ‖e‖ ≤ c → x + τ • (n x + e) ∈ Ω) :
    HasCompactSupport (fieldSpace_approx κ n h τ) ∧ tsupport (fieldSpace_approx κ n h τ) ⊆ Ω := by
  set g : E × E → E := fun q => q.1 + τ • (n q.1 + q.2) with hg
  have hgc : Continuous g := by fun_prop
  set K : Set E := g '' (closure Ω ×ˢ closedBall 0 c) with hK
  have hKc : IsCompact K := (hΩ.prod (isCompact_closedBall 0 c)).image hgc
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨q, hq, rfl⟩
    exact hpush q.1 hq.1 q.2 (by simpa using hq.2)
  have hsub : Function.support (fieldSpace_approx κ n h τ) ⊆ K := by
    intro y hy
    by_contra hyK
    refine hy ?_
    rw [fieldSpace_approx]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    by_contra hne
    rw [Pi.zero_apply, smul_eq_zero, not_or] at hne
    refine hyK ⟨(y - τ • z, z - n (y - τ • z)), ⟨subset_closure ?_, ?_⟩, ?_⟩
    · by_contra hx
      exact hne.2 (fieldSpace_weight_eq_zero (hhΩ _ hx) τ)
    · simpa using hκs _ hne.1
    · simp only [hg]
      rw [add_sub_cancel, sub_add_cancel]
  have hts : tsupport (fieldSpace_approx κ n h τ) ⊆ K := closure_minimal hsub hKc.isClosed
  exact ⟨hKc.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKΩ⟩

end NoSlip
