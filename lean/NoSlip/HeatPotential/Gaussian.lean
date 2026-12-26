-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# The Gaussian at time one

The Gaussian heat kernel at time one is a Schwartz function with integral one, and the kernel at
time `s` is a rescaled copy of it. This gives the bounds of all space derivatives of the kernel.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction SchwartzMap

noncomputable section

namespace NoSlip

/- The next three proofs are adapted from `one_add_pow_mul_exp_neg_sq_div_two_le`,
`decay_exp_neg_normSq_div_two` and `gaussianSchwartz` in the library `ClassicalAnalysis`
(file `ClassicalAnalysis/Gaussian/GaussianSchwartz.lean`), copyright (c) 2026 Michael Brackx,
Apache License 2.0. Changed here: the exponent is `-|x|²` in place of `-|x|²/2`. -/
/-- A power is dominated by the Gaussian. -/
theorem heatPot_pow_mul_exp_le {r : ℝ} (hr : 0 ≤ r) (N : ℕ) :
    (1 + r) ^ N * Real.exp (-r ^ 2) ≤ Real.exp 2 * N.factorial := by
  have h1 : Real.exp (-r ^ 2) ≤ Real.exp 2 * Real.exp (-(1 + r)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (r - 1 / 2)])
  have h2 : (1 + r) ^ N ≤ N.factorial * Real.exp (1 + r) := by
    have := Real.pow_div_factorial_le_exp (1 + r) (by linarith) N
    rwa [div_le_iff₀ (by exact_mod_cast N.factorial_pos), mul_comm] at this
  calc (1 + r) ^ N * Real.exp (-r ^ 2)
      ≤ (N.factorial * Real.exp (1 + r)) * (Real.exp 2 * Real.exp (-(1 + r))) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = Real.exp 2 * N.factorial * (Real.exp (1 + r) * Real.exp (-(1 + r))) := by ring
    _ = Real.exp 2 * N.factorial := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- All derivatives of `exp (-|x|²)` decay faster than every power. -/
theorem heatPot_gaussian_rapid_decay (k n : ℕ) : ∃ C, ∀ x : E,
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E => Real.exp (-‖x‖ ^ 2)) x‖ ≤ C := by
  have hq : (fun x : E => -‖x‖ ^ 2).HasTemperateGrowth :=
    (Function.hasTemperateGrowth_norm_sq E).neg
  obtain ⟨l, C, hC, hb⟩ := hq.norm_iteratedFDeriv_le_uniform n
  refine ⟨n.factorial * max C 1 ^ n * (Real.exp 2 * (k + l * n).factorial), fun x => ?_⟩
  set D := max C 1 * (1 + ‖x‖) ^ l
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_right _ _)
    (one_le_pow₀ (by linarith [norm_nonneg x]))
  have hcomp : ‖iteratedFDeriv ℝ n (Real.exp ∘ fun x : E => -‖x‖ ^ 2) x‖ ≤
      n.factorial * Real.exp (-‖x‖ ^ 2) * D ^ n := by
    refine norm_iteratedFDeriv_comp_le Real.contDiff_exp hq.1 (by exact_mod_cast le_top) x
      (fun i _ => ?_) (fun i hi hin => ?_)
    · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    · calc ‖iteratedFDeriv ℝ i (fun x : E => -‖x‖ ^ 2) x‖ ≤ C * (1 + ‖x‖) ^ l := hb i hin x
        _ ≤ D := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ D ^ i := by simpa using pow_le_pow_right₀ hD1 hi
  have hx : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := by gcongr; linarith
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun x : E => Real.exp (-‖x‖ ^ 2)) x‖
      ≤ (1 + ‖x‖) ^ k * (n.factorial * Real.exp (-‖x‖ ^ 2) * D ^ n) :=
        mul_le_mul hx hcomp (norm_nonneg _) (by positivity)
    _ = n.factorial * max C 1 ^ n * ((1 + ‖x‖) ^ (k + l * n) * Real.exp (-‖x‖ ^ 2)) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ n.factorial * max C 1 ^ n * (Real.exp 2 * (k + l * n).factorial) :=
        mul_le_mul_of_nonneg_left (heatPot_pow_mul_exp_le (norm_nonneg x) _) (by positivity)

/-- The Gaussian `exp (-|x|²)` is a Schwartz function. -/
theorem heatPot_gaussian_mem_schwartz :
    ∃ g : 𝓢(E, ℝ), ∀ x, g x = Real.exp (-‖x‖ ^ 2) :=
  ⟨⟨fun x => Real.exp (-‖x‖ ^ 2), Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg,
    heatPot_gaussian_rapid_decay⟩, fun _ => rfl⟩

/-- The kernel at time `s` in terms of the standard Gaussian. -/
theorem heatPot_gaussian_scale {s : ℝ} (hs : 0 < s) (x : E) :
    gaussian s x = (4 * Real.pi * s) ^ (-(3 / 2) : ℝ) *
      Real.exp (-‖(2 * √s)⁻¹ • x‖ ^ 2) := by
  have h4 : (2 * √s) ^ 2 = 4 * s := by rw [mul_pow, Real.sq_sqrt hs.le]; norm_num
  rw [gaussian, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, h4]
  congr 2
  field_simp

theorem heatPot_gaussian_nonneg {s : ℝ} (hs : 0 ≤ s) (x : E) : 0 ≤ gaussian s x := by
  unfold gaussian; positivity

theorem heatPot_gaussian_le {s : ℝ} (hs : 0 < s) (x : E) :
    gaussian s x ≤ (4 * Real.pi * s) ^ (-(3 / 2) : ℝ) := by
  unfold gaussian
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

theorem heatPot_gaussian_contDiff (s : ℝ) : ContDiff ℝ ∞ (gaussian s) := by
  unfold gaussian
  exact contDiff_const.mul (Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).neg).div_const _))

theorem heatPot_gaussian_continuous (s : ℝ) : Continuous (gaussian s) :=
  (heatPot_gaussian_contDiff s).continuous

/-- The Gaussian at time one as a Schwartz function. -/
theorem heatPot_gaussian_schwartz : ∃ g : 𝓢(E, ℝ), ∀ x, g x = gaussian 1 x := by
  obtain ⟨g, hg⟩ := heatPot_gaussian_mem_schwartz
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 ((2 * √1)⁻¹ : ℝ) (by simp))
  refine ⟨((4 * Real.pi * 1) ^ (-(3 / 2) : ℝ) : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ L g, fun x => ?_⟩
  rw [heatPot_gaussian_scale one_pos]
  simp only [smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hg]
  rfl

theorem heatPot_gaussian_integrable : Integrable (gaussian 1) (volume : Measure E) := by
  obtain ⟨g, hg⟩ := heatPot_gaussian_schwartz
  exact g.integrable.congr (Eventually.of_forall hg)

theorem heatPot_gaussian_moment :
    Integrable (fun w => ‖w‖ * gaussian 1 w) (volume : Measure E) := by
  obtain ⟨g, hg⟩ := heatPot_gaussian_schwartz
  refine (g.integrable_pow_mul volume 1).congr (Eventually.of_forall fun w => ?_)
  simp only [hg, pow_one, Real.norm_of_nonneg (heatPot_gaussian_nonneg zero_le_one w)]

theorem heatPot_gaussian_integral : ∫ w : E, gaussian 1 w = 1 := by
  have h : ∀ w : E, gaussian 1 w =
      (4 * Real.pi) ^ (-(3 / 2) : ℝ) * Real.exp (-(1 / 4 : ℝ) * ‖w‖ ^ 2) := by
    intro w
    unfold gaussian
    congr 2 <;> ring
  simp_rw [h]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  rw [show Real.pi / (1 / 4) = 4 * Real.pi by ring, ← Real.rpow_add (by positivity)]
  simp

/-- All space derivatives of the heat kernel, with one constant for each order. -/
theorem heatPot_gaussian_deriv_bound (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ x : E,
    ‖iteratedFDeriv ℝ k (gaussian s) x‖ ≤ C * (s + ‖x‖ ^ 2) ^ (-((3 + k) / 2) : ℝ) := by
  obtain ⟨g, hg⟩ := heatPot_gaussian_mem_schwartz
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, (1 + ‖x‖) ^ (3 + k) * ‖iteratedFDeriv ℝ k g x‖ ≤ C :=
    ⟨_, fun x => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (3 + k, k))
      le_rfl le_rfl g x⟩
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
  refine ⟨8 * C, by positivity, fun s hs x => ?_⟩
  set a : ℝ := (2 * √s)⁻¹ with ha
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have ha0 : 0 < a := by positivity
  have hfun : gaussian s = fun x => (4 * Real.pi * s) ^ (-(3 / 2) : ℝ) • g (a • x) := by
    funext x
    rw [heatPot_gaussian_scale hs, hg, smul_eq_mul]
  have hc : ((4 * Real.pi * s) ^ (-(3 / 2) : ℝ) : ℝ) ≤ 8 * a ^ 3 := by
    have h1 : s ^ (-(3 / 2) : ℝ) = 8 * a ^ 3 := by
      rw [ha, Real.sqrt_eq_rpow, mul_inv, mul_pow, ← Real.rpow_neg hs.le, ← Real.rpow_natCast,
        ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs.le]
      norm_num
      ring
    rw [← h1]
    refine Real.rpow_le_rpow_of_nonpos hs ?_ (by norm_num)
    nlinarith [Real.pi_gt_three]
  have hsmooth : ContDiff ℝ k (fun x => g (a • x)) :=
    (g.smooth k).comp (contDiff_const_smul a)
  rw [hfun, iteratedFDeriv_const_smul_apply' hsmooth.contDiffAt,
    iteratedFDeriv_comp_const_smul _ (g.smooth k), norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hax : ‖a • x‖ = a * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg ha0.le]
  have h2 := hC (a • x)
  rw [hax] at h2
  have hpos : 0 < 1 + a * ‖x‖ := by positivity
  have hcomp : a ^ (3 + k) * ((1 + a * ‖x‖) ^ (3 + k))⁻¹ ≤
      (s + ‖x‖ ^ 2) ^ (-((3 + k) / 2) : ℝ) := by
    have hb : a * (1 + a * ‖x‖)⁻¹ = (2 * √s + ‖x‖)⁻¹ := by
      rw [ha]; field_simp
    rw [← inv_pow, ← mul_pow, hb]
    have hle : s + ‖x‖ ^ 2 ≤ (2 * √s + ‖x‖) ^ 2 := by
      nlinarith [Real.sq_sqrt hs.le, norm_nonneg x, mul_nonneg hsq.le (norm_nonneg x)]
    have hq : 0 < 2 * √s + ‖x‖ := by positivity
    calc ((2 * √s + ‖x‖)⁻¹) ^ (3 + k)
        = ((2 * √s + ‖x‖) ^ 2) ^ (-((3 + k) / 2) : ℝ) := by
          rw [← Real.rpow_natCast (2 * √s + ‖x‖) 2, ← Real.rpow_mul hq.le, inv_pow,
            ← Real.rpow_natCast, ← Real.rpow_neg hq.le]
          congr 1
          push_cast
          ring
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by
          rw [neg_nonpos]; positivity)
  calc (4 * Real.pi * s) ^ (-(3 / 2) : ℝ) * (a ^ k * ‖iteratedFDeriv ℝ k g (a • x)‖)
      ≤ 8 * a ^ 3 * (a ^ k * (((1 + a * ‖x‖) ^ (3 + k))⁻¹ * C)) := by
        gcongr
        rwa [← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    _ = 8 * C * (a ^ (3 + k) * ((1 + a * ‖x‖) ^ (3 + k))⁻¹) := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

end NoSlip
