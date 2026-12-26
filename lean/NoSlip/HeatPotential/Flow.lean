-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatPotential.Gaussian

/-!
# The heat flow in rescaled form

`heatPot_flow s g x = ∫ γ(w) g(x - √s w) dw` with the Gaussian `γ` at time one. This form is
continuous up to time zero. For smooth compactly supported fields the space derivatives fall on
the field, the flow solves the heat equation, and it decays in time like the power `-3/2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Smooth functions with compact support. -/
structure heatPot_Test (g : E → F) : Prop where
  smooth : ContDiff ℝ ∞ g
  compact : HasCompactSupport g

/-- The sum of the second partial derivatives, for values in any space. -/
def heatPot_lap (g : E → F) (x : E) : F :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (ee i)) x (ee i)

/-- The heat flow in rescaled form. -/
def heatPot_flow (s : ℝ) (g : E → F) (x : E) : F := ∫ w, gaussian 1 w • g (x - √s • w)

namespace heatPot_Test

variable {g : E → F}

theorem continuous (hg : heatPot_Test g) : Continuous g := hg.smooth.continuous

theorem fderiv (hg : heatPot_Test g) : heatPot_Test (fderiv ℝ g) :=
  ⟨hg.smooth.fderiv_right (by simp), hg.compact.fderiv ℝ⟩

theorem clm (hg : heatPot_Test g) (L : F →L[ℝ] F') : heatPot_Test (fun x => L (g x)) :=
  ⟨L.contDiff.comp hg.smooth, hg.compact.comp_left (map_zero L)⟩

theorem pderiv (hg : heatPot_Test g) (v : E) : heatPot_Test (fun x => _root_.fderiv ℝ g x v) :=
  hg.fderiv.clm (ContinuousLinearMap.apply ℝ F v)

theorem add {h : E → F} (hg : heatPot_Test g) (hh : heatPot_Test h) :
    heatPot_Test (fun x => g x + h x) :=
  ⟨hg.smooth.add hh.smooth, hg.compact.add hh.compact⟩

theorem const_smul (hg : heatPot_Test g) (c : ℝ) : heatPot_Test (fun x => c • g x) :=
  hg.clm (c • ContinuousLinearMap.id ℝ F)

theorem sum {ι : Type*} {s : Finset ι} {h : ι → E → F} (hh : ∀ i ∈ s, heatPot_Test (h i)) :
    heatPot_Test (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨contDiff_const, HasCompactSupport.zero⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hh a (by simp)).add (ih fun i hi => hh i (by simp [hi]))

theorem lap (hg : heatPot_Test g) : heatPot_Test (heatPot_lap g) :=
  sum fun i _ => (hg.pderiv (ee i)).pderiv (ee i)

theorem bound (hg : heatPot_Test g) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hg.compact.exists_bound_of_continuous hg.continuous
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem integrable (hg : heatPot_Test g) : Integrable g (volume : Measure E) :=
  hg.continuous.integrable_of_hasCompactSupport hg.compact

end heatPot_Test

/-- A bounded continuous function against the Gaussian. -/
theorem heatPot_integrable_smul {h : E → F} (hh : Continuous h) {M : ℝ} (hM : ∀ x, ‖h x‖ ≤ M) :
    Integrable (fun w => gaussian 1 w • h w) (volume : Measure E) := by
  refine (heatPot_gaussian_integrable.mul_const M).mono'
    ((heatPot_gaussian_continuous 1).smul hh).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [norm_smul, Real.norm_of_nonneg (heatPot_gaussian_nonneg zero_le_one w)]
  exact mul_le_mul_of_nonneg_left (hM w) (heatPot_gaussian_nonneg zero_le_one w)

theorem heatPot_flow_integrable {g : E → F} (hg : heatPot_Test g) (s : ℝ) (x : E) :
    Integrable (fun w => gaussian 1 w • g (x - √s • w)) (volume : Measure E) := by
  obtain ⟨M, -, hM⟩ := hg.bound
  exact heatPot_integrable_smul (hg.continuous.comp (by fun_prop)) fun w => hM _

theorem heatPot_flow_norm_le {g : E → F} {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (s : ℝ) (x : E) :
    ‖heatPot_flow s g x‖ ≤ M := by
  calc ‖heatPot_flow s g x‖ ≤ ∫ w : E, gaussian 1 w * M := by
        refine norm_integral_le_of_norm_le (heatPot_gaussian_integrable.mul_const M)
          (Eventually.of_forall fun w => ?_)
        rw [norm_smul, Real.norm_of_nonneg (heatPot_gaussian_nonneg zero_le_one w)]
        exact mul_le_mul_of_nonneg_left (hM _) (heatPot_gaussian_nonneg zero_le_one w)
    _ = M := by rw [integral_mul_const, heatPot_gaussian_integral, one_mul]

/-- The flow is jointly continuous in time and space, time zero included. -/
theorem heatPot_flow_continuous {g : E → F} (hg : heatPot_Test g) :
    Continuous (fun z : ℝ × E => heatPot_flow z.1 g z.2) := by
  obtain ⟨M, -, hM⟩ := hg.bound
  have hc := hg.continuous
  have hγ := heatPot_gaussian_continuous 1
  refine continuous_of_dominated (bound := fun w => gaussian 1 w * M) (fun z => ?_) (fun z => ?_)
    (heatPot_gaussian_integrable.mul_const M) (Eventually.of_forall fun w => ?_)
  · exact (heatPot_flow_integrable hg z.1 z.2).aestronglyMeasurable
  · refine Eventually.of_forall fun w => ?_
    rw [norm_smul, Real.norm_of_nonneg (heatPot_gaussian_nonneg zero_le_one w)]
    exact mul_le_mul_of_nonneg_left (hM _) (heatPot_gaussian_nonneg zero_le_one w)
  · fun_prop

theorem heatPot_flow_continuous_time {g : E → F} (hg : heatPot_Test g) (x : E) :
    Continuous (fun s => heatPot_flow s g x) :=
  (heatPot_flow_continuous hg).comp (by fun_prop : Continuous fun s : ℝ => (s, x))

theorem heatPot_flow_zero [CompleteSpace F] (g : E → F) (x : E) : heatPot_flow 0 g x = g x := by
  simp only [heatPot_flow, Real.sqrt_zero, zero_smul, sub_zero]
  rw [integral_smul_const, heatPot_gaussian_integral, one_smul]

/-- For positive times the flow is the convolution with the heat kernel. -/
theorem heatPot_flow_eq_conv {s : ℝ} (hs : 0 < s) (g : E → F) (x : E) :
    heatPot_flow s g x = ∫ y, gaussian s (x - y) • g y := by
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have h1 : ∫ y, gaussian s (x - y) • g y = ∫ y, gaussian s y • g (x - y) := by
    rw [← integral_sub_left_eq_self (fun y => gaussian s y • g (x - y)) volume x]
    simp
  have h2 := Measure.integral_comp_smul (volume : Measure E)
    (fun y => gaussian s y • g (x - y)) (√s)
  have h3 : ∀ w : E, gaussian s (√s • w) = ((√s) ^ 3)⁻¹ * gaussian 1 w := by
    intro w
    have hsc : ((√s) ^ 3)⁻¹ = s ^ (-(3 / 2) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_neg hs.le]
      norm_num
    unfold gaussian
    rw [hsc, norm_smul, Real.norm_of_nonneg hsq.le, mul_pow, Real.sq_sqrt hs.le,
      Real.mul_rpow (by positivity) hs.le]
    rw [show -(s * ‖w‖ ^ 2) / (4 * s) = -‖w‖ ^ 2 / (4 * 1) by field_simp]
    simp only [mul_one]
    ring
  have h4 : (√s ^ 3) ≠ 0 := by positivity
  rw [h1]
  simp only [finrank_euclideanSpace, Fintype.card_fin, h3, mul_smul] at h2
  rw [integral_smul, abs_of_nonneg (by positivity)] at h2
  exact smul_right_injective F (inv_ne_zero h4) h2

/-- The rescaled form agrees with the heat flow of the paper. -/
theorem heatPot_flow_eq_heat {s : ℝ} (hs : 0 ≤ s) (g : E → E) (x : E) :
    heatPot_flow s g x = heat s g x := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [heatPot_flow_zero, heat, ite_eq_left le_rfl]
  · rw [heatPot_flow_eq_conv hs, heat, ite_eq_right (not_le.2 hs)]

/-- The flow of a test function decays in time like the power `-3/2`. -/
theorem heatPot_flow_decay {g : E → F} (hg : heatPot_Test g) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ s, 0 ≤ s → ∀ x, ‖heatPot_flow s g x‖ ≤ K * (s + 1) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨M, hM0, hM⟩ := hg.bound
  have hI : 0 ≤ ∫ y, ‖g y‖ := integral_nonneg fun y => norm_nonneg _
  set c : ℝ := (2 : ℝ)⁻¹ ^ (-(3 / 2) : ℝ) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c * (M + ∫ y, ‖g y‖), by positivity, fun s hs x => ?_⟩
  have hsplit : ((2 : ℝ)⁻¹ * (s + 1)) ^ (-(3 / 2) : ℝ) = c * (s + 1) ^ (-(3 / 2) : ℝ) :=
    Real.mul_rpow (by positivity) (by positivity)
  rcases le_total s 1 with h1 | h1
  · have h2 : (1 : ℝ) ≤ c * (s + 1) ^ (-(3 / 2) : ℝ) := by
      rw [← hsplit]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) (by linarith)
        (by norm_num)
    calc ‖heatPot_flow s g x‖ ≤ M * 1 := by rw [mul_one]; exact heatPot_flow_norm_le hM s x
      _ ≤ (M + ∫ y, ‖g y‖) * (c * (s + 1) ^ (-(3 / 2) : ℝ)) := by
        gcongr; linarith
      _ = _ := by ring
  · have hs0 : 0 < s := by linarith
    have h2 : (4 * Real.pi * s) ^ (-(3 / 2) : ℝ) ≤ c * (s + 1) ^ (-(3 / 2) : ℝ) := by
      rw [← hsplit]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      nlinarith [Real.pi_gt_three]
    rw [heatPot_flow_eq_conv hs0]
    calc ‖∫ y, gaussian s (x - y) • g y‖
        ≤ ∫ y, (4 * Real.pi * s) ^ (-(3 / 2) : ℝ) * ‖g y‖ := by
          refine norm_integral_le_of_norm_le (hg.integrable.norm.const_mul _)
            (Eventually.of_forall fun y => ?_)
          rw [norm_smul, Real.norm_of_nonneg (heatPot_gaussian_nonneg hs _)]
          exact mul_le_mul_of_nonneg_right (heatPot_gaussian_le hs0 _) (norm_nonneg _)
      _ = (4 * Real.pi * s) ^ (-(3 / 2) : ℝ) * ∫ y, ‖g y‖ := integral_const_mul _ _
      _ ≤ (c * (s + 1) ^ (-(3 / 2) : ℝ)) * (M + ∫ y, ‖g y‖) := by
          gcongr; linarith
      _ = _ := by ring

theorem heatPot_flow_hasFDerivAt {g : E → F} (hg : heatPot_Test g) (s : ℝ) (x : E) :
    HasFDerivAt (heatPot_flow s g) (heatPot_flow s (fderiv ℝ g) x) x := by
  obtain ⟨M, -, hM⟩ := hg.fderiv.bound
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (F := fun x w => gaussian 1 w • g (x - √s • w))
    (F' := fun x w => gaussian 1 w • fderiv ℝ g (x - √s • w))
    (bound := fun w => gaussian 1 w * M) univ_mem
    (Eventually.of_forall fun y => (heatPot_flow_integrable hg s y).aestronglyMeasurable)
    (heatPot_flow_integrable hg s x)
    (heatPot_flow_integrable hg.fderiv s x).aestronglyMeasurable
    (Eventually.of_forall fun w y _ => ?_) (heatPot_gaussian_integrable.mul_const M)
    (Eventually.of_forall fun w y _ => ?_)
  · rw [norm_smul, Real.norm_of_nonneg (heatPot_gaussian_nonneg zero_le_one w)]
    exact mul_le_mul_of_nonneg_left (hM _) (heatPot_gaussian_nonneg zero_le_one w)
  · have h := (hg.smooth.differentiable (by simp) (y - √s • w)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : E => y - √s • w) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const _
    exact (h.comp y h2).const_smul (gaussian 1 w)

theorem heatPot_flow_clm [CompleteSpace F] [CompleteSpace F'] {g : E → F} (hg : heatPot_Test g)
    (L : F →L[ℝ] F') (s : ℝ) (x : E) :
    heatPot_flow s (fun y => L (g y)) x = L (heatPot_flow s g x) := by
  unfold heatPot_flow
  rw [← L.integral_comp_comm (heatPot_flow_integrable hg s x)]
  simp

theorem heatPot_flow_add {g h : E → F} (hg : heatPot_Test g) (hh : heatPot_Test h)
    (s : ℝ) (x : E) :
    heatPot_flow s (fun y => g y + h y) x = heatPot_flow s g x + heatPot_flow s h x := by
  unfold heatPot_flow
  rw [← integral_add (heatPot_flow_integrable hg s x) (heatPot_flow_integrable hh s x)]
  simp only [smul_add]

end NoSlip
