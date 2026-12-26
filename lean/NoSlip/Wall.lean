-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Wall.Suitable

/-!
# Boundary points (Section 4)

The scaled gradient integral vanishes at the wall, and the cited boundary regularity
criterion applies at the final time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Local boundedness up to the final time at a point of the wall. -/
theorem wall_bounded (hSol : Solonnikov_1_1) (hSSS : SereginShilkinSolonnikov_1_2) {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {u₀ : E → E}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : IsNoSlipSolution 1 1 Ω u₀ u p) {C κ r₀ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ < 1 / 4) (hr₀ : 0 < r₀)
    (hgrad : ∀ t ∈ Ioo (0 : ℝ) 1, gradSq Ω (u t) ≤ ENNReal.ofReal (C * (1 - t) ^ (-(1 / 2) : ℝ)))
    (h6 : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω, ‖u t x‖ₑ ^ 6
      ≤ ENNReal.ofReal (C * (1 - t) ^ (-(3 / 2) : ℝ)))
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω)
    (hloc : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Ω ∩ ball x₀ r₀, ‖grad (u t) x‖ₑ ^ 2
      ≤ ENNReal.ofReal (C * (1 - t) ^ (-(1 / 2) + 2 * κ))) :
    ∃ r M : ℝ, 0 < r ∧ r < 1 ∧ ∀ t ∈ Ioo (1 - r ^ 2) 1, ∀ x ∈ Ω ∩ ball x₀ r, ‖u t x‖ ≤ M := by
  obtain ⟨ε₀, hε₀, hreg⟩ := hSSS
  have hflow := (wall_flow_of_solution hΩ h).shift (1 / 2)
  rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    at hflow
  have hmem : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), t + 1 / 2 ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- rates in the shifted time, with a nonnegative constant
  have hrate : ∀ (r : ℝ), ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (C * (1 - (t + 1 / 2)) ^ r)
      ≤ ENNReal.ofReal (max C 0 * (1 / 2 - t) ^ r) := by
    intro r t ht
    rw [show 1 - (t + 1 / 2) = 1 / 2 - t by ring]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith [ht.2]) _))
  have hsuit := wall_suitable hSol hΩ (by norm_num) (by norm_num) hflow
    (fun t ht => wall_sub_mean_integral hΩ h.smooth_p (hmem t ht)) (le_max_right C 0)
    (fun t ht => (hgrad _ (hmem t ht)).trans (hrate _ t ht))
    (fun t ht => (h6 _ (hmem t ht)).trans (hrate _ t ht))
  have hlim := wall_limsup (Ω := Ω) (T := 1 / 2) (C := max C 0) (by norm_num) hκ hr₀
    (v := fun t => u (t + 1 / 2)) (x₀ := x₀)
    (fun t ht => (hloc _ (hmem t ht)).trans (hrate _ t ht))
  obtain ⟨ρ, α, K, hρ, hρT, hα, hhol⟩ := hreg Ω (1 / 2) _ _ hΩ (by norm_num) hsuit x₀ hx₀
    (by rw [hlim]; exact_mod_cast hε₀)
  have hρ1 : ρ < 1 := by nlinarith
  obtain ⟨y₀, hy₀Ω, hy₀⟩ := Metric.mem_closure_iff.1 hx₀.1 ρ hρ
  have hy₀b : y₀ ∈ Ω ∩ ball x₀ ρ := ⟨hy₀Ω, by rwa [mem_ball, dist_comm]⟩
  -- compare with one fixed point
  set s₀ : ℝ := 1 / 2 - ρ ^ 2 / 2 with hs₀
  have hs₀m : s₀ ∈ Ioo (1 / 2 - ρ ^ 2) (1 / 2) := by
    have : 0 < ρ ^ 2 := by positivity
    constructor <;> linarith
  refine ⟨ρ, ‖u (s₀ + 1 / 2) y₀‖ + |K| * (2 * ρ + 1) ^ α, hρ, hρ1, fun t ht x hx => ?_⟩
  have htm : t - 1 / 2 ∈ Ioo (1 / 2 - ρ ^ 2) (1 / 2) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := hhol (t - 1 / 2) htm s₀ hs₀m x hx y₀ hy₀b
  rw [sub_add_cancel] at hb
  have hxy : ‖x - y₀‖ ≤ 2 * ρ := by
    have h1 : dist x x₀ < ρ := hx.2
    have h2 : dist y₀ x₀ < ρ := hy₀b.2
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x y₀ x₀]
  have hst : √|t - 1 / 2 - s₀| ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [abs_le]
    have : ρ ^ 2 < 1 / 2 := hρT
    constructor <;> linarith [htm.1, htm.2, hs₀m.1, hs₀m.2]
  have hpow : K * (‖x - y₀‖ + √|t - 1 / 2 - s₀|) ^ α ≤ |K| * (2 * ρ + 1) ^ α := by
    have h1 : (‖x - y₀‖ + √|t - 1 / 2 - s₀|) ^ α ≤ (2 * ρ + 1) ^ α :=
      Real.rpow_le_rpow (by positivity) (add_le_add hxy hst) hα.le
    exact mul_le_mul (le_abs_self K) h1 (by positivity) (abs_nonneg K)
  calc ‖u t x‖ = ‖u (s₀ + 1 / 2) y₀ + (u t x - u (s₀ + 1 / 2) y₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖u (s₀ + 1 / 2) y₀‖ + ‖u t x - u (s₀ + 1 / 2) y₀‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end NoSlip
