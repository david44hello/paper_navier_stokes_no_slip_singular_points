-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# The Gagliardo double integral by translations

Bounds for the square integral of a translation difference, and the radial integral that
appears after the substitution `y = x + h` in the Gagliardo double integral.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The derivative is bounded by the Euclidean norm of the gradient. -/
lemma norms_fderiv_apply_le (f : E → E) (x v : E) : ‖fderiv ℝ f x v‖ ≤ ‖v‖ * ‖grad f x‖ := by
  have hv : v = ∑ i, v i • ee i := by
    ext j
    simp [ee, Pi.single_apply]
  have h1 : fderiv ℝ f x v = ∑ i, v i • fderiv ℝ f x (ee i) := by
    conv_lhs => rw [hv]
    simp
  have h2 : ‖grad f x‖ = √(∑ i, ‖fderiv ℝ f x (ee i)‖ ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    rfl
  rw [h1, h2, EuclideanSpace.norm_eq v]
  calc ‖∑ i, v i • fderiv ℝ f x (ee i)‖ ≤ ∑ i, ‖v i‖ * ‖fderiv ℝ f x (ee i)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_smul _ _).le)
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The gradient of a `C¹` field is continuous. -/
lemma norms_continuous_grad {f : E → E} (hf : ContDiff ℝ 1 f) : Continuous (grad f) := by
  have h := hf.continuous_fderiv one_ne_zero
  unfold grad
  fun_prop

/-- The gradient of a field with compact support has compact support. -/
lemma norms_hasCompactSupport_grad {f : E → E} (hc : HasCompactSupport f) :
    HasCompactSupport (grad f) :=
  (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E => (WithLp.toLp 2 fun i => L (ee i) : G))
    (by ext; simp)

/-- The square root of the square integral is the `L²` seminorm. -/
lemma norms_sqrt_eq {F : Type*} [NormedAddCommGroup F] {f : E → F} {μ : Measure E}
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) = eLpNorm f 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp

/-- The Cauchy-Schwarz inequality on a probability space. -/
lemma norms_sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {u : α → ℝ≥0∞} (hu : AEMeasurable u μ) :
    (∫⁻ t, u t ∂μ) ^ 2 ≤ ∫⁻ t, u t ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hu
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  calc (∫⁻ t, u t ∂μ) ^ 2 ≤ ((∫⁻ t, u t ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ t, u t ^ 2 ∂μ := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      simp

/-- The square of a translation difference is bounded by the squared length of the translation times
the mean of the squared gradient along the segment. -/
lemma norms_diff_sq_le {f : E → E} (hf : ContDiff ℝ 1 f) (x h : E) :
    ‖f (x + h) - f x‖ₑ ^ 2 ≤ ‖h‖ₑ ^ 2 * ∫⁻ t in Ioc (0 : ℝ) 1, ‖grad f (x + t • h)‖ₑ ^ 2 := by
  have hgc := norms_continuous_grad hf
  have hdc := hf.continuous_fderiv one_ne_zero
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • h)) (fderiv ℝ f (x + t • h) h) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    exact ((hf.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1
  have hc : Continuous fun t : ℝ => fderiv ℝ f (x + t • h) h := by fun_prop
  have hint : f (x + h) - f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _)]
    simp
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have h1 : ‖f (x + h) - f x‖ₑ ≤ ‖h‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖grad f (x + t • h)‖ₑ := by
    rw [hint, intervalIntegral.integral_of_le zero_le_one,
      ← lintegral_const_mul _ (Continuous.measurable (by fun_prop))]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norms_fderiv_apply_le f (x + t • h) h)
  calc ‖f (x + h) - f x‖ₑ ^ 2
      ≤ (‖h‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖grad f (x + t • h)‖ₑ) ^ 2 := by gcongr
    _ ≤ _ := by
      rw [mul_pow]
      gcongr
      exact norms_sq_lintegral_le _ (Continuous.aemeasurable (by fun_prop))

/-- A translation difference in `L²` is bounded by the length of the shift and the gradient. -/
lemma norms_diff_le_grad {f : E → E} (hf : ContDiff ℝ 1 f) (h : E) :
    ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2 ≤ ‖h‖ₑ ^ 2 * ∫⁻ x, ‖grad f x‖ₑ ^ 2 := by
  have hgc := norms_continuous_grad hf
  calc ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2
      ≤ ∫⁻ x, ‖h‖ₑ ^ 2 * ∫⁻ t in Ioc (0 : ℝ) 1, ‖grad f (x + t • h)‖ₑ ^ 2 :=
        lintegral_mono fun x => norms_diff_sq_le hf x h
    _ = ‖h‖ₑ ^ 2 * ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, ‖grad f (x + t • h)‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ (by simp)
    _ = ‖h‖ₑ ^ 2 * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, ‖grad f (x + t • h)‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap]
        exact Continuous.aemeasurable (by fun_prop)
    _ = ‖h‖ₑ ^ 2 * ∫⁻ x, ‖grad f x‖ₑ ^ 2 := by
        congr 1
        have : ∀ t : ℝ, ∫⁻ x, ‖grad f (x + t • h)‖ₑ ^ 2 = ∫⁻ x, ‖grad f x‖ₑ ^ 2 := fun t =>
          lintegral_add_right_eq_self (fun x => ‖grad f x‖ₑ ^ 2) (t • h)
        simp [this]

/-- The parallelogram bound for the square of a difference. -/
lemma norms_sub_sq_le (a b : E) : ‖a - b‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖b‖ₑ ^ 2 := by
  have h1 : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [norm_sub_le a b, sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b), norm_nonneg a,
      norm_nonneg b]
  have h2 := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by simp),
    ENNReal.ofReal_mul (by simp), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)] at h2
  simpa using h2

/-- A translation difference in `L²` is bounded by twice the norm. -/
lemma norms_diff_le_self {f : E → E} (hf : ContDiff ℝ 1 f) (h : E) :
    ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2 ≤ 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hc := hf.continuous
  have hm : Measurable fun x => ‖f (x + h)‖ₑ ^ 2 := Continuous.measurable (by fun_prop)
  calc ∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2 ≤ ∫⁻ x, (2 * ‖f (x + h)‖ₑ ^ 2 + 2 * ‖f x‖ₑ ^ 2) :=
        lintegral_mono fun x => norms_sub_sq_le _ _
    _ = 2 * (∫⁻ x, ‖f (x + h)‖ₑ ^ 2) + 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
        rw [lintegral_add_left (hm.const_mul 2), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
    _ = 4 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
        rw [lintegral_add_right_eq_self (fun x => ‖f x‖ₑ ^ 2) h, ← add_mul]
        norm_num

/-- The radial integral of the interpolation bound, for normalized norms. -/
def norms_const (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ k : E, ENNReal.ofReal (min 4 (‖k‖ ^ 2) / ‖k‖ ^ (3 + 2 * s))

lemma norms_const_lt_top {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : norms_const s < ⊤ := by
  have hm : Measurable fun y : ℝ => y ^ 2 * (min 4 (y ^ 2) / y ^ (3 + 2 * s)) := by fun_prop
  have key : Integrable (fun k : E => (fun y : ℝ => min 4 (y ^ 2) / y ^ (3 + 2 * s)) ‖k‖) := by
    refine (integrable_fun_norm_addHaar (volume : Measure E)
      (f := fun y : ℝ => min 4 (y ^ 2) / y ^ (3 + 2 * s))).2 ?_
    simp only [finrank_euclideanSpace_fin, Nat.add_one_sub_one, smul_eq_mul]
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    refine IntegrableOn.union ?_ ?_
    · have h1 : IntegrableOn (fun y : ℝ => y ^ (1 - 2 * s)) (Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine Integrable.mono' h1 hm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => ?_)
      have hy0 : 0 < y := hy.1
      have hp : 0 < y ^ (3 + 2 * s) := Real.rpow_pos_of_pos hy0 _
      rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, div_le_iff₀ hp,
        ← Real.rpow_add hy0]
      calc y ^ 2 * min 4 (y ^ 2) ≤ y ^ 2 * y ^ 2 := by gcongr; exact min_le_right _ _
        _ = y ^ (1 - 2 * s + (3 + 2 * s)) := by
          rw [show 1 - 2 * s + (3 + 2 * s) = ((4 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          ring
    · have h1 : IntegrableOn (fun y : ℝ => 4 * y ^ (-1 - 2 * s)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul 4
      refine Integrable.mono' h1 hm.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
      have hy0 : 0 < y := lt_trans one_pos hy
      have hp : 0 < y ^ (3 + 2 * s) := Real.rpow_pos_of_pos hy0 _
      rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, div_le_iff₀ hp, mul_assoc,
        ← Real.rpow_add hy0]
      calc y ^ 2 * min 4 (y ^ 2) ≤ y ^ 2 * 4 := by gcongr; exact min_le_left _ _
        _ = 4 * y ^ (-1 - 2 * s + (3 + 2 * s)) := by
          rw [show -1 - 2 * s + (3 + 2 * s) = ((2 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
          ring
  exact key.lintegral_lt_top

/-- The radial integral for general norms, by scaling. -/
lemma norms_radial_eq {s a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ h : E, ENNReal.ofReal (min (4 * a ^ 2) (‖h‖ ^ 2 * b ^ 2) / ‖h‖ ^ (3 + 2 * s))
      = ENNReal.ofReal (a ^ (2 - 2 * s) * b ^ (2 * s)) * norms_const s := by
  set F : E → ℝ≥0∞ := fun h =>
    ENNReal.ofReal (min (4 * a ^ 2) (‖h‖ ^ 2 * b ^ 2) / ‖h‖ ^ (3 + 2 * s)) with hF
  have hFm : Measurable F := by fun_prop
  set r : ℝ := a / b with hr
  have hr0 : 0 < r := by positivity
  have h1 : ∫⁻ k : E, F (r • k) = ENNReal.ofReal ((r ^ 3)⁻¹) * ∫⁻ h : E, F h := by
    rw [← lintegral_map hFm (measurable_const_smul r),
      Measure.map_addHaar_smul (volume : Measure E) hr0.ne', lintegral_smul_measure,
      finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]
  have h2 : ∀ k : E, F (r • k) = ENNReal.ofReal (a ^ 2 / r ^ (3 + 2 * s)) *
      ENNReal.ofReal (min 4 (‖k‖ ^ 2) / ‖k‖ ^ (3 + 2 * s)) := by
    intro k
    rw [hF, ← ENNReal.ofReal_mul (by positivity)]
    have h3 : ‖r • k‖ = r * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hr0.le]
    have h4 : min (4 * a ^ 2) ((r * ‖k‖) ^ 2 * b ^ 2) = a ^ 2 * min 4 (‖k‖ ^ 2) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      congr 1
      · ring
      · rw [hr]; field_simp
    simp only [h3, h4]
    rw [Real.mul_rpow hr0.le (norm_nonneg k), mul_div_mul_comm]
  have h5 : ∫⁻ k : E, F (r • k) = ENNReal.ofReal (a ^ 2 / r ^ (3 + 2 * s)) * norms_const s := by
    simp_rw [h2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, norms_const]
  have h6 : ∫⁻ h : E, F h = ENNReal.ofReal (r ^ 3) * ∫⁻ k : E, F (r • k) := by
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  rw [h6, h5, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have h7 : r ^ (3 + 2 * s) = r ^ 3 * (a ^ (2 * s) / b ^ (2 * s)) := by
    rw [Real.rpow_add hr0, hr, Real.div_rpow ha.le hb.le (2 * s)]
    norm_cast
  have h8 : a ^ (2 - 2 * s) = a ^ 2 / a ^ (2 * s) := by
    rw [Real.rpow_sub ha]
    norm_cast
  have hap : 0 < a ^ (2 * s) := Real.rpow_pos_of_pos ha _
  have hbp : 0 < b ^ (2 * s) := Real.rpow_pos_of_pos hb _
  rw [h7, h8]
  field_simp

/-- The Gagliardo double integral in terms of the `L²` norm and the gradient norm. -/
lemma norms_gagliardo_le {f : E → E} (hf : ContDiff ℝ 1 f) {s a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hfa : ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (a ^ 2))
    (hfb : ∫⁻ x, ‖grad f x‖ₑ ^ 2 ≤ ENNReal.ofReal (b ^ 2)) :
    ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 / ENNReal.ofReal (‖x - y‖ ^ (3 + 2 * s))
      ≤ ENNReal.ofReal (a ^ (2 - 2 * s) * b ^ (2 * s)) * norms_const s := by
  have hc := hf.continuous
  have h1 : ∀ x, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 / ENNReal.ofReal (‖x - y‖ ^ (3 + 2 * s))
      = ∫⁻ h, ‖f (x + h) - f x‖ₑ ^ 2 / ENNReal.ofReal (‖h‖ ^ (3 + 2 * s)) := by
    intro x
    rw [← lintegral_add_left_eq_self _ x]
    refine lintegral_congr fun h => ?_
    rw [← eNorm_neg (f x - f (x + h))]
    simp
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by
    refine Measurable.aemeasurable ?_
    refine Measurable.div ?_ ?_
    · exact Continuous.measurable (by fun_prop)
    · fun_prop), ← norms_radial_eq ha hb]
  refine lintegral_mono fun h => ?_
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hp : 0 < ‖h‖ ^ (3 + 2 * s) := Real.rpow_pos_of_pos (norm_pos_iff.2 hh) _
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (Continuous.measurable (by fun_prop)), ← div_eq_mul_inv,
    ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hp]
  gcongr
  rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · refine (norms_diff_le_self hf h).trans ?_
    rw [ENNReal.ofReal_mul (by simp)]
    gcongr
    simp
  · refine (norms_diff_le_grad hf h).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    gcongr

end NoSlip
