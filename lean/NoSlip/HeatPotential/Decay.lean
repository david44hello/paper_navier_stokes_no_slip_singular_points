-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatPotential.Newton

/-!
# Decay of the time integral of the flow away from the support

Away from the support of the field the derivatives are moved to the heat kernel, whose
derivatives are integrable in time there.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

attribute [local instance] heatPot_completeSpace_clm

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem heatPot_Test.iterated {g : E → F} (hg : heatPot_Test g) (k : ℕ) :
    heatPot_Test (iteratedFDeriv ℝ k g) :=
  ⟨hg.smooth.iteratedFDeriv_right (by simp), hg.compact.iteratedFDeriv k⟩

/-- The norm of evaluation at a vector. -/
theorem heatPot_norm_apply_le (v : E) : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => by
    simpa [mul_comm] using L.le_opNorm v

theorem heatPot_conv_integrable {K : E → ℝ} (hK : Continuous K) {g : E → F}
    (hg : heatPot_Test g) (x : E) :
    Integrable (fun y => K (x - y) • g y) (volume : Measure E) := by
  have hc := hg.continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hg.compact.smul_left

theorem heatPot_conv_norm_integrable {K : E → ℝ} (hK : ContDiff ℝ ∞ K) (k : ℕ) {g : E → F}
    (hg : heatPot_Test g) (x : E) :
    Integrable (fun y => ‖iteratedFDeriv ℝ k K (x - y)‖ * ‖g y‖) (volume : Measure E) := by
  have hc := hg.continuous
  have hk : Continuous (iteratedFDeriv ℝ k K) := hK.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hg.compact.norm.mul_left

/-- Derivatives of the field are moved to the kernel. -/
theorem heatPot_conv_parts (k : ℕ) : ∀ {K : E → ℝ} (_ : ContDiff ℝ ∞ K) {g : E → F}
    (_ : heatPot_Test g) (x : E) (m : Fin k → E),
    ‖∫ y, K (x - y) • iteratedFDeriv ℝ k g y m‖ ≤
      (∏ i, ‖m i‖) * ∫ y, ‖iteratedFDeriv ℝ k K (x - y)‖ * ‖g y‖ := by
  induction k with
  | zero =>
    intro K hK g hg x m
    simp only [iteratedFDeriv_zero_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      norm_iteratedFDeriv_zero]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_smul]
  | succ k ih =>
    intro K hK g hg x m
    set h : E → F := fun y => iteratedFDeriv ℝ k g y (Fin.tail m) with hh
    have hT : heatPot_Test h := (hg.iterated k).clm
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F (Fin.tail m))
    have hder : ∀ y, iteratedFDeriv ℝ (k + 1) g y m = fderiv ℝ h y (m 0) := by
      intro y
      have h1 := ((hg.iterated k).smooth.differentiable (by simp) y).hasFDerivAt
      have h2 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F
        (Fin.tail m)).hasFDerivAt.comp y h1
      have h3 : HasFDerivAt h _ y := h2
      rw [iteratedFDeriv_succ_apply_left, h3.fderiv]
      rfl
    have hKd : ContDiff ℝ ∞ (fun z => fderiv ℝ K z (m 0)) :=
      (hK.fderiv_right (by simp)).clm_apply contDiff_const
    have hKy : ∀ y, fderiv ℝ (fun y => K (x - y)) y (m 0) = -fderiv ℝ K (x - y) (m 0) := by
      intro y
      have h1 := (hK.differentiable (by simp) (x - y)).hasFDerivAt
      have h2 : HasFDerivAt (fun y : E => x - y) (-(ContinuousLinearMap.id ℝ E)) y :=
        (hasFDerivAt_id y).const_sub x
      rw [show (fun y => K (x - y)) = K ∘ (fun y : E => x - y) from rfl, (h1.comp y h2).fderiv]
      simp
    have hparts := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := (volume : Measure E)) (f := fun y => K (x - y)) (g := h) (v := m 0)
      (by
        simp only [hKy, neg_smul]
        exact (heatPot_conv_integrable hKd.continuous hT x).neg)
      (heatPot_conv_integrable hK.continuous (hT.pderiv (m 0)) x)
      (heatPot_conv_integrable hK.continuous hT x)
      (fun y _ => ((hK.comp (by fun_prop : ContDiff ℝ ∞ fun y : E => x - y)).differentiable
        (by simp)) y)
      (fun y _ => hT.smooth.differentiable (by simp) y)
    simp only [hKy, neg_smul, integral_neg, neg_neg] at hparts
    simp only [hder]
    rw [hparts]
    refine (ih hKd hg x (Fin.tail m)).trans ?_
    have hle : ∀ z, ‖iteratedFDeriv ℝ k (fun z => fderiv ℝ K z (m 0)) z‖ ≤
        ‖m 0‖ * ‖iteratedFDeriv ℝ (k + 1) K z‖ := by
      intro z
      rw [← norm_iteratedFDeriv_fderiv]
      refine ((ContinuousLinearMap.apply ℝ ℝ (m 0)).norm_iteratedFDeriv_comp_left
        (hK.fderiv_right (m := ∞) (by simp)).contDiffAt (by exact_mod_cast le_top)).trans ?_
      gcongr
      exact heatPot_norm_apply_le _
    calc (∏ i, ‖Fin.tail m i‖) *
          ∫ y, ‖iteratedFDeriv ℝ k (fun z => fderiv ℝ K z (m 0)) (x - y)‖ * ‖g y‖
        ≤ (∏ i, ‖Fin.tail m i‖) *
          ∫ y, ‖m 0‖ * (‖iteratedFDeriv ℝ (k + 1) K (x - y)‖ * ‖g y‖) := by
          gcongr ?_ * ?_
          refine integral_mono (heatPot_conv_norm_integrable hKd k hg x)
            ((heatPot_conv_norm_integrable hK (k + 1) hg x).const_mul _) fun y => ?_
          simp only [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hle _) (norm_nonneg _)
      _ = _ := by
          rw [integral_const_mul, Fin.prod_univ_succ]
          simp only [Fin.tail]
          ring

theorem heatPot_conv_iterated_le [CompleteSpace F] (k : ℕ) {K : E → ℝ} (hK : ContDiff ℝ ∞ K)
    {g : E → F} (hg : heatPot_Test g) (x : E) :
    ‖∫ y, K (x - y) • iteratedFDeriv ℝ k g y‖ ≤
      ∫ y, ‖iteratedFDeriv ℝ k K (x - y)‖ * ‖g y‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (integral_nonneg fun y => by positivity) fun m => ?_
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F m).integral_comp_comm
    (heatPot_conv_integrable hK.continuous (hg.iterated k) x)
  have h2 := heatPot_conv_parts k hK hg x m
  rw [mul_comm]
  refine le_trans (le_of_eq ?_) h2
  exact congrArg norm h.symm

/-- All space derivatives fall on the field. -/
theorem heatPot_newton_iterated [CompleteSpace F] {g : E → F} (hg : heatPot_Test g) {t : ℝ}
    (ht : 0 ≤ t) (k : ℕ) :
    iteratedFDeriv ℝ k (heatPot_newton g t) = heatPot_newton (iteratedFDeriv ℝ k g) t := by
  induction k with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (heatPot_newton_clm hg
      (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      ht x).symm
  | succ k ih =>
    funext x
    simp only [iteratedFDeriv_succ_eq_comp_left, ih]
    rw [heatPot_newton_fderiv (hg.iterated k) ht]
    exact (heatPot_newton_clm (hg.iterated k).fderiv
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      ht x).symm

/-- The time integral of the bound of the kernel. -/
theorem heatPot_time_integral {p m : ℝ} (hp : 1 < p) (hm : 0 < m) :
    ∫ s in Ioi (0 : ℝ), (s + m) ^ (-p) = m ^ (1 - p) / (p - 1) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) m).setIntegral_preimage_emb
    (measurableEmbedding_addRight m) (fun s => s ^ (-p)) (Ioi m)
  rw [integral_Ioi_rpow_of_lt (by linarith) hm] at h
  simp only [preimage_add_const_Ioi, sub_self] at h
  rw [h, show -p + 1 = -(p - 1) by ring, show 1 - p = -(p - 1) by ring, neg_div_neg_eq]

/-- **Decay away from the support**, for the function and its derivatives. -/
theorem heatPot_newton_decay [CompleteSpace F] (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ g : E → F, heatPot_Test g → ∀ (y : E) (R : ℝ), 0 < R → tsupport g ⊆ closedBall y R →
      ∀ t, 0 ≤ t → ∀ x, 2 * R ≤ ‖x - y‖ →
        ‖iteratedFDeriv ℝ k (heatPot_newton g t) x‖ ≤ C * ‖x - y‖⁻¹ ^ (k + 1) * ∫ z, ‖g z‖ := by
  obtain ⟨C, hC0, hC⟩ := heatPot_gaussian_deriv_bound k
  refine ⟨C * (2 ^ (k + 1) * (2 / (1 + k))), by positivity, fun g hg y R hR hsupp t ht x hx => ?_⟩
  set d := ‖x - y‖ with hd
  have hd0 : 0 < d := by linarith
  set p : ℝ := (3 + k) / 2 with hp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hp1 : 1 < p := by rw [hp]; linarith
  set m : ℝ := (d / 2) ^ 2 with hm
  have hm0 : 0 < m := by positivity
  have hI : 0 ≤ ∫ z, ‖g z‖ := integral_nonneg fun z => norm_nonneg _
  have hflow : ∀ s, 0 < s → ‖heatPot_flow (t + s) (iteratedFDeriv ℝ k g) x‖ ≤
      (C * ∫ z, ‖g z‖) * (s + m) ^ (-p) := by
    intro s hs
    have hts : 0 < t + s := by positivity
    rw [heatPot_flow_eq_conv hts]
    refine (heatPot_conv_iterated_le k (heatPot_gaussian_contDiff _) hg x).trans ?_
    calc ∫ z, ‖iteratedFDeriv ℝ k (gaussian (t + s)) (x - z)‖ * ‖g z‖
        ≤ ∫ z, C * (s + m) ^ (-p) * ‖g z‖ := by
          refine integral_mono (heatPot_conv_norm_integrable (heatPot_gaussian_contDiff _) k hg x)
            (hg.integrable.norm.const_mul _) fun z => ?_
          by_cases hz : g z = 0
          · simp [hz]
          · have hzR : ‖z - y‖ ≤ R := by
              simpa [dist_eq_norm] using hsupp (subset_tsupport g hz)
            have hxz : d / 2 ≤ ‖x - z‖ := by
              have := norm_sub_le_norm_sub_add_norm_sub x z y
              linarith
            refine mul_le_mul_of_nonneg_right ((hC _ hts _).trans ?_) (norm_nonneg _)
            gcongr C * ?_
            refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
            have : m ≤ ‖x - z‖ ^ 2 := by rw [hm]; gcongr
            linarith
      _ = _ := by rw [integral_const_mul]; ring
  rw [heatPot_newton_iterated hg ht k]
  calc ‖heatPot_newton (iteratedFDeriv ℝ k g) t x‖
      ≤ ∫ s in Ioi (0 : ℝ), (C * ∫ z, ‖g z‖) * (s + m) ^ (-p) := by
        refine norm_integral_le_of_norm_le
          ((integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)).const_mul _) ?_
        exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => hflow s hs
    _ = (C * ∫ z, ‖g z‖) * (m ^ (1 - p) / (p - 1)) := by
        rw [integral_const_mul, heatPot_time_integral hp1 hm0]
    _ = _ := by
        have h1 : m ^ (1 - p) = 2 ^ (k + 1) * d⁻¹ ^ (k + 1) := by
          rw [hm, ← Real.rpow_natCast (d / 2) 2, ← Real.rpow_mul (by positivity), ← mul_pow,
            show (2 : ℝ) * d⁻¹ = (d / 2)⁻¹ by field_simp, inv_pow, ← Real.rpow_natCast,
            ← Real.rpow_neg (by positivity)]
          congr 1
          rw [hp]; push_cast; ring
        have h2 : p - 1 = (1 + k) / 2 := by rw [hp]; ring
        rw [h1, h2]
        field_simp

end NoSlip
