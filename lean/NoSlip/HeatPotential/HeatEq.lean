-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatPotential.Flow

/-!
# The heat equation for the rescaled flow
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem heatPot_sum_ee (w : E) : ∑ i, w i • ee i = w := by
  ext j
  fin_cases j <;> simp [ee, Fin.sum_univ_three]

theorem heatPot_apply_sum (L : E →L[ℝ] F) (w : E) : L w = ∑ i, w i • L (ee i) := by
  have h := congrArg L (heatPot_sum_ee w)
  rw [← h, map_sum]
  simp only [map_smul]

theorem heatPot_gaussian_fderiv (w : E) (i : Fin 3) :
    fderiv ℝ (gaussian 1) w (ee i) = -(1 / 2) * (gaussian 1 w * w i) := by
  have h1 : HasFDerivAt (fun x : E => -‖x‖ ^ 2 / (4 * 1)) ((-(1 / 4) : ℝ) • (2 • innerSL ℝ w)) w := by
    have := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (-(1 / 4) : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change -‖y‖ ^ 2 / (4 * 1) = -(1 / 4) * ‖y‖ ^ 2
    ring
  have h2 := h1.exp.const_mul ((4 * Real.pi * 1) ^ (-(3 / 2) : ℝ))
  have h3 : HasFDerivAt (gaussian 1) _ w := h2
  have h4 : inner ℝ w (ee i) = w i := by simp [ee, EuclideanSpace.inner_single_right]
  rw [h3.fderiv]
  simp only [smul_apply, innerSL_apply_apply, h4, smul_eq_mul, nsmul_eq_mul,
    gaussian]
  push_cast
  ring

theorem heatPot_moment_integrable {g : E → F} (hg : heatPot_Test g) (s : ℝ) (x : E) (i : Fin 3) :
    Integrable (fun w => (gaussian 1 w * w i) • g (x - √s • w)) (volume : Measure E) := by
  have hc := hg.continuous
  have hγ := heatPot_gaussian_continuous 1
  obtain ⟨M, hM0, hM⟩ := hg.bound
  refine (heatPot_gaussian_moment.mul_const M).mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [norm_smul, norm_mul, Real.norm_of_nonneg (heatPot_gaussian_nonneg zero_le_one w),
      mul_comm (gaussian 1 w)]
    have := heatPot_gaussian_nonneg zero_le_one w
    gcongr
    · exact PiLp.norm_apply_le w i
    · exact hM _

/-- One integration by parts against the Gaussian. -/
theorem heatPot_flow_parts {g : E → F} (hg : heatPot_Test g) (s : ℝ) (x : E)
    (i : Fin 3) :
    √s • heatPot_flow s (fun y => fderiv ℝ g y (ee i)) x =
      -((1 / 2 : ℝ) • ∫ w, (gaussian 1 w * w i) • g (x - √s • w)) := by
  have hfd : ∀ w, fderiv ℝ (fun w => g (x - √s • w)) w (ee i) =
      -(√s • fderiv ℝ g (x - √s • w) (ee i)) := by
    intro w
    have h := (hg.smooth.differentiable (by simp) (x - √s • w)).hasFDerivAt
    have h2 : HasFDerivAt (fun w : E => x - √s • w) (-(√s • ContinuousLinearMap.id ℝ E)) w :=
      ((hasFDerivAt_id w).const_smul (√s)).const_sub x
    rw [show (fun w => g (x - √s • w)) = g ∘ (fun w : E => x - √s • w) from rfl,
      (h.comp w h2).fderiv]
    simp
  have hint1 := heatPot_moment_integrable hg s x i
  have hint2 := heatPot_flow_integrable (hg.pderiv (ee i)) s x
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure E))
    (f := gaussian 1) (g := fun w => g (x - √s • w)) (v := ee i) ?_ ?_
    (heatPot_flow_integrable hg s x)
    (fun w _ => (heatPot_gaussian_contDiff 1).differentiable (by simp) w)
    (fun w _ => ((hg.smooth.comp (by fun_prop : ContDiff ℝ ∞ fun w : E => x - √s • w)).differentiable
      (by simp)) w)
  · simp only [hfd, heatPot_gaussian_fderiv, smul_neg, integral_neg, mul_smul (-(1 / 2 : ℝ))] at h
    simp only [smul_comm (gaussian 1 _) (√s)] at h
    rw [integral_smul, integral_smul, neg_inj, neg_smul] at h
    exact h
  · simp only [heatPot_gaussian_fderiv, mul_smul (-(1 / 2 : ℝ))]
    exact hint1.smul (-(1 / 2 : ℝ))
  · simp only [hfd, smul_neg, smul_comm (gaussian 1 _) (√s)]
    exact (hint2.smul (√s)).neg

/-- **The heat equation** for the flow of a test function, at positive times. -/
theorem heatPot_flow_heat_eq {g : E → F} (hg : heatPot_Test g) {s : ℝ} (hs : 0 < s) (x : E) :
    HasDerivAt (fun r => heatPot_flow r g x) (heatPot_flow s (heatPot_lap g) x) s := by
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have hγ := heatPot_gaussian_continuous 1
  have hc := hg.fderiv.continuous
  obtain ⟨M, hM0, hM⟩ := hg.fderiv.bound
  have hnh : Ioi (s / 4) ∈ 𝓝 s := Ioi_mem_nhds (by linarith)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := fun r w => gaussian 1 w • g (x - √r • w))
    (F' := fun r w => gaussian 1 w • fderiv ℝ g (x - √r • w) (-((1 / (2 * √r)) • w)))
    (bound := fun w => ‖w‖ * gaussian 1 w * (M * (1 / √s))) hnh
    (Eventually.of_forall fun r => (heatPot_flow_integrable hg r x).aestronglyMeasurable)
    (heatPot_flow_integrable hg s x) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun w r hr => ?_) (heatPot_gaussian_moment.mul_const _)
    (Eventually.of_forall fun w r hr => ?_)).2
  · refine HasDerivAt.congr_deriv (f := fun r => heatPot_flow r g x) key ?_
    symm
    have hexp : ∀ w, gaussian 1 w • fderiv ℝ g (x - √s • w) (-((1 / (2 * √s)) • w)) =
        ∑ i, (-(1 / (2 * √s))) • ((gaussian 1 w * w i) • fderiv ℝ g (x - √s • w) (ee i)) := by
      intro w
      rw [map_neg, map_smul, heatPot_apply_sum (fderiv ℝ g (x - √s • w)) w, ← Finset.smul_sum, neg_smul, smul_neg, smul_comm (gaussian 1 w),
        Finset.smul_sum (r := gaussian 1 w)]
      simp only [mul_smul]
    simp only [hexp]
    refine Eq.trans ?_ (integral_finsetSum Finset.univ
      (f := fun i w => (-(1 / (2 * √s))) •
        ((gaussian 1 w * w i) • fderiv ℝ g (x - √s • w) (ee i))) fun i _ =>
      (heatPot_moment_integrable (hg.pderiv (ee i)) s x i).smul (-(1 / (2 * √s)))).symm
    unfold heatPot_flow heatPot_lap
    simp only [Finset.smul_sum]
    refine (integral_finsetSum Finset.univ
      (f := fun i w => gaussian 1 w •
        fderiv ℝ (fun y => fderiv ℝ g y (ee i)) (x - √s • w) (ee i)) fun i _ =>
      heatPot_flow_integrable ((hg.pderiv (ee i)).pderiv (ee i)) s x).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := heatPot_flow_parts (hg.pderiv (ee i)) s x i
    rw [integral_smul]
    refine (inv_smul_smul₀ hsq.ne' (heatPot_flow s
      (fun y => fderiv ℝ (fun y => fderiv ℝ g y (ee i)) y (ee i)) x)).symm.trans ?_
    rw [h, smul_neg, smul_smul, neg_smul]
    congr 2
    field_simp
  · have hr0 : 0 < r := lt_trans (by positivity) hr
    have hr2 : √s ≤ 2 * √r := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by have := mem_Ioi.1 hr; linarith)
    have := heatPot_gaussian_nonneg zero_le_one w
    rw [norm_smul, Real.norm_of_nonneg this]
    calc gaussian 1 w * ‖fderiv ℝ g (x - √r • w) (-((1 / (2 * √r)) • w))‖
        ≤ gaussian 1 w * (M * (1 / √s * ‖w‖)) := by
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
          exact hM _
      _ = _ := by ring
  · have hr0 : 0 < r := lt_trans (by positivity) hr
    have h := (hg.smooth.differentiable (by simp) (x - √r • w)).hasFDerivAt
    have h2 : HasDerivAt (fun r : ℝ => x - √r • w) (-((1 / (2 * √r)) • w)) r :=
      ((Real.hasDerivAt_sqrt hr0.ne').smul_const w).const_sub x
    exact (h.comp_hasDerivAt r h2).const_smul (gaussian 1 w)

end NoSlip
