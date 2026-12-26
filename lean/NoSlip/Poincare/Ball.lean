-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Defs

/-!
# Mean oscillation on a ball

The difference of two values of a function on a ball is the integral of its gradient along the
segment between the two points.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- Jensen's inequality for the power `3 / 2` on a probability space. -/
lemma poincare_ball_jensen {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ a, f a ∂μ) ^ (3 / 2 : ℝ) ≤ ∫⁻ a, f a ^ (3 / 2 : ℝ) ∂μ := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  calc (∫⁻ a, f a ∂μ) ^ (3 / 2 : ℝ)
      ≤ ((∫⁻ a, f a ^ (3 / 2 : ℝ) ∂μ) ^ (1 / (3 / 2) : ℝ)) ^ (3 / 2 : ℝ) := by gcongr
    _ = ∫⁻ a, f a ^ (3 / 2 : ℝ) ∂μ := by
      rw [← ENNReal.rpow_mul]; norm_num

/-- An affine change of variables with factor at least one half costs at most a factor `8`. -/
lemma poincare_ball_subst {g : E → ℝ≥0∞} (hg : Measurable g) (a : E) {c : ℝ}
    (hc : 1 / 2 ≤ c) : ∫⁻ y, g (a + c • y) ≤ 8 * ∫⁻ w, g w := by
  have hc0 : 0 < c := by linarith
  have h1 : ∫⁻ y, g (a + c • y) = ∫⁻ w, g (a + w) ∂(Measure.map (c • ·) (volume : Measure E)) :=
    (lintegral_map (f := fun w => g (a + w)) (g := (c • ·)) (by fun_prop) (by fun_prop)).symm
  rw [h1, Measure.map_addHaar_smul _ hc0.ne', lintegral_smul_measure,
    lintegral_add_left_eq_self (fun w => g w) a, finrank_euclideanSpace_fin, smul_eq_mul]
  gcongr
  rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
  apply ENNReal.ofReal_le_ofReal
  rw [abs_of_pos (by positivity)]
  apply inv_le_of_inv_le₀ (by norm_num)
  calc (8 : ℝ)⁻¹ = (1 / 2) ^ 3 := by norm_num
    _ ≤ c ^ 3 := by gcongr

/-- The difference of two values is bounded by the mean of the derivative on the segment. -/
lemma poincare_ball_segment {x : E} {r : ℝ} {q : E → ℝ} (hq : ContDiffOn ℝ 1 q (ball x r))
    {y z : E} (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    ‖q y - q z‖ₑ ^ (3 / 2 : ℝ) ≤ ENNReal.ofReal (2 * r) ^ (3 / 2 : ℝ) *
      ∫⁻ t in Icc (0 : ℝ) 1,
        (ball x r).indicator (fun w => ‖fderiv ℝ q w‖ₑ ^ (3 / 2 : ℝ)) ((1 - t) • z + t • y) := by
  set γ : ℝ → E := fun t => (1 - t) • z + t • y with hγ
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball x r := fun t ht =>
    convex_ball x r hz hy (by linarith [ht.2]) ht.1 (by ring)
  have hγd : ∀ t, HasDerivAt γ (y - z) t := fun t => by
    have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const z).add
      ((hasDerivAt_id t).smul_const y)
    have he : y - z = (0 - 1 : ℝ) • z + (1 : ℝ) • y := by
      rw [zero_sub, neg_smul, one_smul, one_smul]
      abel
    rw [he]
    exact h
  have hγc : ContDiff ℝ 1 γ := by fun_prop
  have h1 : ‖q y - q z‖ₑ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv (q ∘ γ) t‖ₑ := by
    have h := eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
      (hq.comp hγc.contDiffOn hmem) zero_le_one
    simpa [hγ] using h
  have hyz : ‖y - z‖ₑ ≤ ENNReal.ofReal (2 * r) := by
    rw [← ofReal_norm, ← dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    have h2 := dist_triangle_right y z x
    rw [mem_ball] at hy hz
    linarith
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (q ∘ γ) t‖ₑ ≤ ENNReal.ofReal (2 * r) * ‖fderiv ℝ q (γ t)‖ₑ := fun t ht => by
    have hd : DifferentiableAt ℝ q (γ t) :=
      (hq.contDiffAt (isOpen_ball.mem_nhds (hmem t ht))).differentiableAt one_ne_zero
    rw [(hd.hasFDerivAt.comp_hasDerivAt t (hγd t)).deriv, mul_comm]
    exact ((fderiv ℝ q (γ t)).le_opENorm (y - z)).trans (by gcongr)
  have hm : Measurable fun t => ‖fderiv ℝ q (γ t)‖ₑ :=
    ((measurable_fderiv ℝ q).comp hγc.continuous.measurable).eNorm
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  calc ‖q y - q z‖ₑ ^ (3 / 2 : ℝ)
      ≤ (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (2 * r) * ‖fderiv ℝ q (γ t)‖ₑ) ^ (3 / 2 : ℝ) := by
        gcongr
        exact h1.trans (setLIntegral_mono' measurableSet_Icc h2)
    _ = ENNReal.ofReal (2 * r) ^ (3 / 2 : ℝ) *
          (∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ q (γ t)‖ₑ) ^ (3 / 2 : ℝ) := by
        rw [lintegral_const_mul _ hm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    _ ≤ ENNReal.ofReal (2 * r) ^ (3 / 2 : ℝ) *
          ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ q (γ t)‖ₑ ^ (3 / 2 : ℝ) := by
        gcongr
        exact poincare_ball_jensen _ hm.aemeasurable
    _ = _ := by
        congr 1
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        exact (indicator_of_mem (hmem t ht) fun w => ‖fderiv ℝ q w‖ₑ ^ (3 / 2 : ℝ)).symm

/-- For a fixed parameter on the segment the double integral over a set is at most eight times
the volume of the set times the integral over the whole space: substitute in the variable whose
factor is at least one half. -/
lemma poincare_ball_slice {g : E → ℝ≥0∞} (hg : Measurable g) (B : Set E) (t : ℝ) :
    ∫⁻ y in B, ∫⁻ z in B, g ((1 - t) • z + t • y) ≤ 8 * (∫⁻ w, g w) * volume B := by
  have key : ∀ c d : ℝ, 1 / 2 ≤ c →
      ∫⁻ y in B, ∫⁻ z in B, g (d • y + c • z) ≤ 8 * (∫⁻ w, g w) * volume B := by
    intro c d hc
    calc ∫⁻ y in B, ∫⁻ z in B, g (d • y + c • z)
        ≤ ∫⁻ _ in B, 8 * ∫⁻ w, g w := by
          refine lintegral_mono fun y => ?_
          exact (setLIntegral_le_lintegral _ _).trans (poincare_ball_subst hg _ hc)
      _ = _ := by simp
  rcases le_total t (1 / 2) with ht | ht
  · simpa only [add_comm] using key (1 - t) t (by linarith)
  · rw [lintegral_lintegral_swap (by fun_prop)]
    exact key t (1 - t) ht

/-- The double integral of the oscillation of a function over a ball is bounded by the integral of
its gradient, with a constant that depends only on the ball. -/
theorem poincare_ball (x : E) {r : ℝ} (hr : 0 < r) : ∃ C : ℝ≥0, ∀ q : E → ℝ,
    ContDiffOn ℝ 1 q (ball x r) →
    ∫⁻ y in ball x r, ∫⁻ z in ball x r, ‖q y - q z‖ₑ ^ (3 / 2 : ℝ)
      ≤ C * ∫⁻ y in ball x r, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ) := by
  set K : ℝ≥0∞ := ENNReal.ofReal (2 * r) ^ (3 / 2 : ℝ) * (8 * volume (ball x r)) with hK
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (by norm_num) measure_ball_lt_top.ne)
  refine ⟨K.toNNReal, fun q hq => ?_⟩
  rw [ENNReal.coe_toNNReal hKt]
  set g : E → ℝ≥0∞ := (ball x r).indicator fun w => ‖fderiv ℝ q w‖ₑ ^ (3 / 2 : ℝ) with hgdef
  have hg : Measurable g :=
    ((measurable_fderiv ℝ q).eNorm.pow_const _).indicator measurableSet_ball
  have hgint : ∫⁻ y in ball x r, ‖gradient q y‖ₑ ^ (3 / 2 : ℝ) = ∫⁻ w, g w := by
    rw [hgdef, lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun w => ?_
    rw [gradient, LinearIsometryEquiv.eNorm_map]
  rw [hgint]
  calc ∫⁻ y in ball x r, ∫⁻ z in ball x r, ‖q y - q z‖ₑ ^ (3 / 2 : ℝ)
      ≤ ∫⁻ y in ball x r, ∫⁻ z in ball x r, ENNReal.ofReal (2 * r) ^ (3 / 2 : ℝ) *
          ∫⁻ t in Icc (0 : ℝ) 1, g ((1 - t) • z + t • y) :=
        setLIntegral_mono' measurableSet_ball fun y hy =>
          setLIntegral_mono' measurableSet_ball fun z hz => poincare_ball_segment hq hy hz
    _ = ENNReal.ofReal (2 * r) ^ (3 / 2 : ℝ) * ∫⁻ y in ball x r, ∫⁻ z in ball x r,
          ∫⁻ t in Icc (0 : ℝ) 1, g ((1 - t) • z + t • y) := by
        have hc : ENNReal.ofReal (2 * r) ^ (3 / 2 : ℝ) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
        simp_rw [lintegral_const_mul' _ _ hc]
    _ = ENNReal.ofReal (2 * r) ^ (3 / 2 : ℝ) * ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ y in ball x r,
          ∫⁻ z in ball x r, g ((1 - t) • z + t • y) := by
        congr 1
        refine (lintegral_congr fun y => lintegral_lintegral_swap (by fun_prop)).trans ?_
        exact lintegral_lintegral_swap (Measurable.lintegral_prod_right'
          (f := fun p : (E × ℝ) × E => g ((1 - p.1.2) • p.2 + p.1.2 • p.1.1))
          (by fun_prop)).aemeasurable
    _ ≤ ENNReal.ofReal (2 * r) ^ (3 / 2 : ℝ) * ∫⁻ _ in Icc (0 : ℝ) 1,
          8 * (∫⁻ w, g w) * volume (ball x r) := by
        gcongr with t
        exact poincare_ball_slice hg _ t
    _ = K * ∫⁻ w, g w := by
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
          ENNReal.ofReal_one, mul_one, hK]
        ring

end NoSlip
