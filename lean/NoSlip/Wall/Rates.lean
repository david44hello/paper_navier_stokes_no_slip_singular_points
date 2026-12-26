-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Wall.Flow

/-!
# Integrals of powers of the remaining time, and Hölder bounds on the domain
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace NoSlip

/-- The integral of a power of the remaining time. -/
theorem wall_lintegral_rate {r : ℝ} (hr : -1 < r) {d : ℝ} (hd : 0 ≤ d) (T : ℝ) :
    ∫⁻ t in Ioo (T - d) T, ENNReal.ofReal ((T - t) ^ r)
      = ENNReal.ofReal (d ^ (r + 1) / (r + 1)) := by
  have hle : T - d ≤ T := by linarith
  have hint : IntervalIntegrable (fun t => (T - t) ^ r) volume (T - d) T := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := d) (b := 0) hr).comp_sub_left T
    simpa using h
  have hval : ∫ t in (T - d)..T, (T - t) ^ r = d ^ (r + 1) / (r + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun s => s ^ r) T, integral_rpow (Or.inl hr)]
    simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]
  have hint' : IntegrableOn (fun t => (T - t) ^ r) (Ioo (T - d) T) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hint).mono_set Ioo_subset_Ioc_self
  rw [← hval, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hint']
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
  exact Real.rpow_nonneg (by linarith [ht.2]) _

theorem wall_lintegral_rate_mul {r : ℝ} (hr : -1 < r) {d : ℝ} (hd : 0 ≤ d) (T C : ℝ) :
    ∫⁻ t in Ioo (T - d) T, ENNReal.ofReal (C * (T - t) ^ r)
      = ENNReal.ofReal C * ENNReal.ofReal (d ^ (r + 1) / (r + 1)) := by
  rw [← wall_lintegral_rate hr hd T, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  exact ENNReal.ofReal_mul' (Real.rpow_nonneg (by linarith [ht.2]) _)

theorem wall_lintegral_rate_lt_top {r : ℝ} (hr : -1 < r) {T : ℝ} (hT : 0 < T) (C : ℝ) :
    ∫⁻ t in Ioo 0 T, ENNReal.ofReal (C * (T - t) ^ r) < ⊤ := by
  have h := wall_lintegral_rate_mul hr hT.le T C
  rw [sub_self] at h
  rw [h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- The product of the two rates in the bound for the transport term. -/
theorem wall_rate_product {C s : ℝ} (hC : 0 ≤ C) (hs : 0 < s) :
    ENNReal.ofReal (C * s ^ (-(3 / 2) : ℝ)) ^ (1 / 4 : ℝ)
      * ENNReal.ofReal (C * s ^ (-(1 / 2) : ℝ)) ^ (3 / 4 : ℝ)
      = ENNReal.ofReal (C * s ^ (-(3 / 4) : ℝ)) := by
  have h1 : 0 ≤ s ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hs.le _
  have h2 : 0 ≤ s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hs.le _
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC h1) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC h2) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hC h1) _)]
  congr 1
  rw [Real.mul_rpow hC h1, Real.mul_rpow hC h2, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le]
  have h3 : C ^ (1 / 4 : ℝ) * C ^ (3 / 4 : ℝ) = C := by
    rw [← Real.rpow_add_of_nonneg hC (by norm_num) (by norm_num)]; norm_num
  have h4 : s ^ (-(3 / 2) * (1 / 4) : ℝ) * s ^ (-(1 / 2) * (3 / 4) : ℝ) = s ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_add hs]; norm_num
  calc _ = (C ^ (1 / 4 : ℝ) * C ^ (3 / 4 : ℝ))
        * (s ^ (-(3 / 2) * (1 / 4) : ℝ) * s ^ (-(1 / 2) * (3 / 4) : ℝ)) := by ring
    _ = _ := by rw [h3, h4]

/-- The pointwise bound of the transport term. -/
theorem wall_enorm_adv (U : E → E) (x : E) : ‖adv U U x‖ₑ ≤ ‖U x‖ₑ * ‖grad U x‖ₑ := by
  have h : ‖adv U U x‖ ≤ ‖U x‖ * ‖grad U x‖ := by
    rw [adv, wall_map_eq_sum]
    have h1 : ‖∑ i, U x i • fderiv ℝ U x (ee i)‖ ≤ ∑ i, |U x i| * ‖fderiv ℝ U x (ee i)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
    refine h1.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, wall_norm_grad_sq, EuclideanSpace.norm_sq_eq]
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |U x i|)
      (fun i => ‖fderiv ℝ U x (ee i)‖)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- Hölder's inequality for the transport term, with exponents six and two. -/
theorem wall_lintegral_adv {Ω : Set E} {U : E → E}
    (hU : AEMeasurable (fun x => ‖U x‖ₑ) (volume.restrict Ω))
    (hG : AEMeasurable (fun x => ‖grad U x‖ₑ) (volume.restrict Ω)) :
    ∫⁻ x in Ω, ‖adv U U x‖ₑ ^ (3 / 2 : ℝ)
      ≤ (∫⁻ x in Ω, ‖U x‖ₑ ^ 6) ^ (1 / 4 : ℝ) * (gradSq Ω U) ^ (3 / 4 : ℝ) := by
  refine le_trans (lintegral_mono fun x => ?_)
    (ENNReal.lintegral_mul_norm_pow_le (hU.pow_const 6) (hG.pow_const 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num))
  refine (ENNReal.rpow_le_rpow (wall_enorm_adv U x) (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- Hölder's inequality on a set of finite measure, exponents `9/8` and `3/2`. -/
theorem wall_mixed_le {Ω : Set E} {g : E → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict Ω)) :
    (∫⁻ x in Ω, g x ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
      ≤ (volume Ω) ^ (1 / 3 : ℝ) * ∫⁻ x in Ω, g x ^ (3 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict Ω)
    (f := fun _ => 1) (g := fun x => g x ^ (3 / 2 : ℝ)) aemeasurable_const (hg.pow_const _)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
  have h2 : ∫⁻ x in Ω, g x ^ (9 / 8 : ℝ)
      ≤ (volume Ω) ^ (1 / 4 : ℝ) * (∫⁻ x in Ω, g x ^ (3 / 2 : ℝ)) ^ (3 / 4 : ℝ) := by
    refine le_trans (lintegral_mono fun x => ?_) (h.trans (le_of_eq ?_))
    · simp only [ENNReal.one_rpow, one_mul]
      rw [← ENNReal.rpow_mul]; norm_num
    · simp
  refine (ENNReal.rpow_le_rpow h2 (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- Convexity of the power `3/2`, with a simple constant. -/
theorem wall_add_rpow_le (a b : ℝ≥0∞) :
    (a + b) ^ (3 / 2 : ℝ) ≤ 2 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := by
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow a b (by norm_num)).trans ?_
  gcongr
  calc (2 : ℝ≥0∞) ^ (3 / 2 - 1 : ℝ) ≤ 2 ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := by simp

theorem wall_rpow_le_one_add_sq (a : ℝ≥0∞) : a ^ (3 / 2 : ℝ) ≤ 1 + a ^ 2 := by
  rcases le_total a 1 with h | h
  · exact (ENNReal.rpow_le_one h (by norm_num)).trans le_self_add
  · refine le_trans ?_ le_add_self
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_le h (by norm_num)

/-- A common bound of the integrals over all shorter time intervals also bounds the integral over
the open interval. -/
theorem wall_lintegral_exhaust {T : ℝ} (hT : 0 < T) (f : ℝ → ℝ≥0∞) {K : ℝ≥0∞}
    (h : ∀ b ∈ Ioo 0 T, ∫⁻ t in Ioo 0 b, f t ≤ K) : ∫⁻ t in Ioo 0 T, f t ≤ K := by
  obtain ⟨b, hmono, hb, hlim⟩ := exists_seq_strictMono_tendsto' hT
  have hU : Ioo 0 T = ⋃ n, Ioo 0 (b n) := by
    ext t
    simp only [mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨h0, h1⟩
      obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds h1)).exists
      exact ⟨n, h0, hn⟩
    · rintro ⟨n, h0, h1⟩
      exact ⟨h0, h1.trans (hb n).2⟩
  rw [hU, setLIntegral_iUnion_of_directed]
  · exact iSup_le fun n => h (b n) (hb n)
  · exact Monotone.directed_le fun m n hmn => Ioo_subset_Ioo_right (hmono.monotone hmn)

end NoSlip
