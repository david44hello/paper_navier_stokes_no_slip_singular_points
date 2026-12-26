-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatBridge.Ops

/-!
# Product rules for `curl (χ u)`

For a smooth function `χ` and a smooth field `u`: bounds of the derivatives of `curl (χ u)`,
and the residual `curl (χ Δu) - Δ curl (χ u)`, which contains only terms with at least one
derivative on `χ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

set_option maxSynthPendingDepth 5

noncomputable section

namespace NoSlip

/-- The curl of a smooth field with compact support is a solenoidal test field. -/
theorem bridge_curl_test {w : E → E} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    {D : Set E} (hD : tsupport w ⊆ D) : IsTestField D (curl w) := by
  have hs : tsupport (curl w) ⊆ tsupport w := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport w)
    by_contra h
    refine hx ?_
    rw [bridge_curl_eq, image_eq_zero_of_notMem_tsupport
      (fun h' => h (tsupport_fderiv_subset ℝ h')), map_zero]
  exact ⟨bridge_curl_smooth hw, hc.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hD,
    bridge_divg_curl hw⟩

/-- The field `curl (χ u)` is a solenoidal test field. -/
theorem bridge_cut_test {χ : E → ℝ} {u : E → E} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport χ) {D : Set E} (hD : tsupport χ ⊆ D) :
    IsTestField D (curl fun y => χ y • u y) :=
  bridge_curl_test (hχ.smul hu) (hc.smul_right)
    ((closure_mono (Function.support_smul_subset_left χ u)).trans hD)

/-! ### Pointwise bounds -/

theorem bridge_norm_fderiv2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E → F)
    (x : E) : ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖iteratedFDeriv ℝ 2 u x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

theorem bridge_norm_curl_le (w : E → E) (x : E) :
    ‖curl w x‖ ≤ ‖bridge_curlL‖ * ‖iteratedFDeriv ℝ 1 w x‖ := by
  rw [norm_iteratedFDeriv_one]; exact bridge_curlL.le_opNorm _

theorem bridge_norm_grad_curl_le {w : E → E} (hw : ContDiff ℝ ∞ w) (x : E) :
    ‖grad (curl w) x‖ ≤ ‖bridge_gradL‖ * ‖bridge_curlL‖ * ‖iteratedFDeriv ℝ 2 w x‖ := by
  have h1 : fderiv ℝ (curl w) x = bridge_curlL ∘L fderiv ℝ (fderiv ℝ w) x :=
    (bridge_curlL.hasFDerivAt.comp x
      (bridge_smooth_diff (bridge_smooth_fderiv hw) x).hasFDerivAt).fderiv
  rw [bridge_grad_eq, h1, ← bridge_norm_fderiv2, mul_assoc]
  exact (bridge_gradL.le_opNorm _).trans (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)

/-- The product rule for one derivative of `φ u`, as a bound. -/
theorem bridge_norm_smul_one {φ : E → ℝ} {u : E → E} (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (x : E) : ‖iteratedFDeriv ℝ 1 (fun y => φ y • u y) x‖
      ≤ |φ x| * ‖iteratedFDeriv ℝ 1 u x‖ + ‖iteratedFDeriv ℝ 1 φ x‖ * ‖u x‖ := by
  have h := norm_iteratedFDeriv_smul_le hφ hu x (n := 1) (by simp)
  simpa [Finset.sum_range_succ] using h

/-- The product rule for two derivatives of `φ u`, as a bound. -/
theorem bridge_norm_smul_two {φ : E → ℝ} {u : E → E} (hφ : ContDiff ℝ ∞ φ)
    (hu : ContDiff ℝ ∞ u) (x : E) : ‖iteratedFDeriv ℝ 2 (fun y => φ y • u y) x‖
      ≤ |φ x| * ‖iteratedFDeriv ℝ 2 u x‖
        + 2 * ‖iteratedFDeriv ℝ 1 φ x‖ * ‖iteratedFDeriv ℝ 1 u x‖
        + ‖iteratedFDeriv ℝ 2 φ x‖ * ‖u x‖ := by
  have h := norm_iteratedFDeriv_smul_le hφ hu x (n := 2) (by simp)
  simpa [Finset.sum_range_succ] using h

/-- The bilinear form `∑ ∂ᵢχ ∂ᵢu` of the two first derivatives. -/
def bridge_crossL : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E) →L[ℝ] E :=
  ∑ i, ((ContinuousLinearMap.lsmul ℝ ℝ).bilinearComp (ContinuousLinearMap.apply ℝ ℝ (ee i))
    (ContinuousLinearMap.apply ℝ E (ee i)))

theorem bridge_crossL_apply (a : E →L[ℝ] ℝ) (L : E →L[ℝ] E) :
    bridge_crossL a L = ∑ i, a (ee i) • L (ee i) := by
  simp [bridge_crossL]

/-- The Laplacian of a scalar function, as a linear function of the second derivative. -/
def bridge_lapS : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (ee i)) ∘L (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (ee i))

theorem bridge_lapS_apply (L : E →L[ℝ] E →L[ℝ] ℝ) : bridge_lapS L = ∑ i, L (ee i) (ee i) := by
  simp [bridge_lapS]

/-- The product rule for the Laplacian. -/
theorem bridge_lap_smul {χ : E → ℝ} {u : E → E} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (x : E) : lap (fun y => χ y • u y) x = χ x • lap u x
      + ((2 : ℝ) • bridge_crossL (fderiv ℝ χ x) (fderiv ℝ u x)
        + bridge_lapS (fderiv ℝ (fderiv ℝ χ) x) • u x) := by
  have h1 : ∀ i y, fderiv ℝ (fun y => χ y • u y) y (ee i)
      = χ y • fderiv ℝ u y (ee i) + fderiv ℝ χ y (ee i) • u y := fun i y => by
    rw [fderiv_fun_smul (bridge_smooth_diff hχ y) (bridge_smooth_diff hu y)]
    simp
  have h2 : ∀ i, fderiv ℝ (fun y => χ y • fderiv ℝ u y (ee i) + fderiv ℝ χ y (ee i) • u y) x (ee i)
      = χ x • fderiv ℝ (fun y => fderiv ℝ u y (ee i)) x (ee i)
        + (2 : ℝ) • fderiv ℝ χ x (ee i) • fderiv ℝ u x (ee i)
        + fderiv ℝ (fderiv ℝ χ) x (ee i) (ee i) • u x := fun i => by
    have d1 := bridge_smooth_diff hχ x
    have d2 := bridge_smooth_diff hu x
    have d3 := bridge_smooth_diff (bridge_smooth_partial hu (ee i)) x
    have d4 := bridge_smooth_diff (bridge_smooth_partial hχ (ee i)) x
    have h3 := (d1.hasFDerivAt.fun_smul d3.hasFDerivAt).fun_add
      (d4.hasFDerivAt.fun_smul d2.hasFDerivAt)
    rw [h3.fderiv]
    simp only [bridge_partial_partial hχ, two_smul, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  rw [bridge_crossL_apply, bridge_lapS_apply]
  simp only [lap, h1, h2, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul]
  abel

/-- The residual of the cutoff field is the curl of terms with derivatives on `χ`. -/
theorem bridge_residual_eq {χ : E → ℝ} {u : E → E} (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u)
    (x : E) : curl (fun y => χ y • lap u y) x - lap (curl fun y => χ y • u y) x
      = - curl (fun y => (2 : ℝ) • bridge_crossL (fderiv ℝ χ y) (fderiv ℝ u y)
        + bridge_lapS (fderiv ℝ (fderiv ℝ χ) y) • u y) x := by
  have h1 : ContDiff ℝ ∞ (fun y => χ y • lap u y) := hχ.smul (bridge_lap_smooth hu)
  have h2 : ContDiff ℝ ∞ (fun y => χ y • u y) := hχ.smul hu
  rw [bridge_lap_curl h2, ← bridge_curl_sub h1 (bridge_lap_smooth h2),
    show (fun y => χ y • lap u y - lap (fun y => χ y • u y) y)
      = fun y => -((2 : ℝ) • bridge_crossL (fderiv ℝ χ y) (fderiv ℝ u y)
        + bridge_lapS (fderiv ℝ (fderiv ℝ χ) y) • u y) from funext fun y => by
      rw [bridge_lap_smul hχ hu]; abel,
    bridge_curl_eq, bridge_curl_eq, fderiv_fun_neg, map_neg]

/-- **The bound of the residual.** Every term carries at least one derivative on `χ`. -/
theorem bridge_residual_le : ∃ c : ℝ, 0 ≤ c ∧ ∀ (χ : E → ℝ) (u : E → E), ContDiff ℝ ∞ χ →
    ContDiff ℝ ∞ u → ∀ x,
    ‖curl (fun y => χ y • lap u y) x - lap (curl fun y => χ y • u y) x‖
      ≤ c * (‖iteratedFDeriv ℝ 1 χ x‖ * ‖iteratedFDeriv ℝ 2 u x‖
        + ‖iteratedFDeriv ℝ 2 χ x‖ * ‖iteratedFDeriv ℝ 1 u x‖
        + ‖iteratedFDeriv ℝ 3 χ x‖ * ‖u x‖) := by
  refine ⟨‖bridge_curlL‖ * (2 * ‖bridge_crossL‖ + ‖bridge_lapS‖), by positivity,
    fun χ u hχ hu x => ?_⟩
  have hχ1 := bridge_smooth_fderiv hχ
  have hu1 := bridge_smooth_fderiv hu
  have hχ2 := bridge_smooth_fderiv hχ1
  have d1 := bridge_crossL.hasFDerivAt_of_bilinear (bridge_smooth_diff hχ1 x).hasFDerivAt
    (bridge_smooth_diff hu1 x).hasFDerivAt
  have d2 : HasFDerivAt (fun y => bridge_lapS (fderiv ℝ (fderiv ℝ χ) y))
      (bridge_lapS ∘L fderiv ℝ (fderiv ℝ (fderiv ℝ χ)) x) x :=
    bridge_lapS.hasFDerivAt.comp x (bridge_smooth_diff hχ2 x).hasFDerivAt
  have d3 := (d1.fun_const_smul (2 : ℝ)).fun_add
    (d2.fun_smul (bridge_smooth_diff hu x).hasFDerivAt)
  rw [bridge_residual_eq hχ hu, norm_neg, bridge_curl_eq]
  refine (bridge_curlL.le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [d3.fderiv]
  have e1 : ‖fderiv ℝ χ x‖ = ‖iteratedFDeriv ℝ 1 χ x‖ := (norm_iteratedFDeriv_one χ).symm
  have e2 : ‖fderiv ℝ (fderiv ℝ χ) x‖ = ‖iteratedFDeriv ℝ 2 χ x‖ := bridge_norm_fderiv2 χ x
  have e3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ χ)) x‖ = ‖iteratedFDeriv ℝ 3 χ x‖ := by
    rw [bridge_norm_fderiv2, norm_iteratedFDeriv_fderiv]
  have e4 : ‖fderiv ℝ u x‖ = ‖iteratedFDeriv ℝ 1 u x‖ := (norm_iteratedFDeriv_one u).symm
  have e5 : ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖iteratedFDeriv ℝ 2 u x‖ := bridge_norm_fderiv2 u x
  set a1 := ‖iteratedFDeriv ℝ 1 χ x‖
  set a2 := ‖iteratedFDeriv ℝ 2 χ x‖
  set a3 := ‖iteratedFDeriv ℝ 3 χ x‖
  set b1 := ‖iteratedFDeriv ℝ 1 u x‖
  set b2 := ‖iteratedFDeriv ℝ 2 u x‖
  have f1 : ‖(bridge_crossL.precompR E) (fderiv ℝ χ x) (fderiv ℝ (fderiv ℝ u) x)‖
      ≤ ‖bridge_crossL‖ * a1 * b2 := by
    rw [← e1, ← e5]
    exact ((bridge_crossL.precompR E).le_opNorm₂ _ _).trans
      (by gcongr; exact ContinuousLinearMap.norm_precompR_le E bridge_crossL)
  have f2 : ‖(bridge_crossL.precompL E) (fderiv ℝ (fderiv ℝ χ) x) (fderiv ℝ u x)‖
      ≤ ‖bridge_crossL‖ * a2 * b1 := by
    rw [← e2, ← e4]
    exact ((bridge_crossL.precompL E).le_opNorm₂ _ _).trans
      (by gcongr; exact ContinuousLinearMap.norm_precompL_le E bridge_crossL)
  have f3 : ‖bridge_lapS (fderiv ℝ (fderiv ℝ χ) x) • fderiv ℝ u x‖ ≤ ‖bridge_lapS‖ * a2 * b1 := by
    rw [norm_smul, e4, ← e2]
    gcongr; exact bridge_lapS.le_opNorm _
  have f4 : ‖(bridge_lapS ∘L fderiv ℝ (fderiv ℝ (fderiv ℝ χ)) x).smulRight (u x)‖
      ≤ ‖bridge_lapS‖ * a3 * ‖u x‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, ← e3]
    gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
  refine (norm_add_le _ _).trans ((add_le_add ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add f1 f2)) (norm_nonneg _)))
    ((norm_add_le _ _).trans (add_le_add f3 f4))).trans ?_)
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have p1 : 0 ≤ ‖bridge_crossL‖ * a3 * ‖u x‖ := by positivity
  have p2 : 0 ≤ ‖bridge_lapS‖ * a1 * b2 := by positivity
  linarith

end NoSlip
