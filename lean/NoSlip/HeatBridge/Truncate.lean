-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatBridge.Product

/-!
# The cutoff field `curl (χ u)` at radius `ρ`

`χ` is one on the ball of radius `2ρ` and zero outside the ball of radius `3ρ`. For a smooth
vector potential `u` the field `curl (χ u)` is a solenoidal test field
(`bridge_IsCutoff.test`). If `u` and its first two derivatives decay like the powers `-2`,
`-3`, `-4` of the distance, then `curl (χ u)` is close to `curl u`, also in the gradient, and
the residual `curl (χ Δu) - Δ curl (χ u)` is of order `-5` and vanishes outside the annulus
`2ρ ≤ |x| ≤ 3ρ` (`bridge_cut_bounds`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- `χ` is a smooth cutoff function at radius `ρ` about the origin, with constant `C` in the
bounds of the derivatives up to order three. -/
structure bridge_IsCutoff (C ρ : ℝ) (χ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  mem_Icc : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  eq_one : ∀ x, ‖x‖ ≤ 2 * ρ → χ x = 1
  support : tsupport χ ⊆ closedBall 0 (5 / 2 * ρ)
  bound : ∀ k ≤ 3, ∀ x, ‖iteratedFDeriv ℝ k χ x‖ ≤ C * ρ⁻¹ ^ k

/-- Cutoff functions exist at every radius, with one constant. -/
theorem bridge_exists_cutoff : ∃ C : ℝ, 0 < C ∧ ∀ ρ, 0 < ρ → ∃ χ, bridge_IsCutoff C ρ χ := by
  let β : ContDiffBump (0 : E) := ⟨2, 5 / 2, by norm_num, by norm_num⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  have hb : ∀ k : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k β x‖ ≤ C := fun k =>
    (β.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous
      (hβ.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))
  choose B hB using hb
  have hB0 : ∀ k, 0 ≤ B k := fun k => (norm_nonneg _).trans (hB k 0)
  refine ⟨B 0 + B 1 + B 2 + B 3 + 1, by linarith [hB0 0, hB0 1, hB0 2, hB0 3], fun ρ hρ =>
    ⟨fun x => β (ρ⁻¹ • x), ?_, fun x => ⟨β.nonneg, β.le_one⟩, fun x hx => ?_, ?_, ?_⟩⟩
  · exact hβ.comp (contDiff_const_smul _)
  · refine β.one_of_mem_closedBall ?_
    have : ρ⁻¹ * ‖x‖ ≤ 2 := by rw [inv_mul_le_iff₀ hρ]; linarith
    simpa [β, norm_smul, abs_of_pos hρ] using this
  · refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    have h1 : ρ⁻¹ • x ∈ ball (0 : E) (5 / 2) := by
      have := β.support_eq
      rw [← this]; exact hx
    have h2 : ρ⁻¹ * ‖x‖ < 5 / 2 := by simpa [norm_smul, abs_of_pos hρ] using h1
    rw [inv_mul_lt_iff₀ hρ] at h2
    rw [mem_closedBall_zero_iff]; linarith
  · intro k hk x
    rw [iteratedFDeriv_comp_const_smul ρ⁻¹ (hβ.of_le (by exact_mod_cast le_top)), norm_smul,
      norm_pow, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), mul_comm]
    gcongr
    refine (hB k _).trans ?_
    interval_cases k <;> linarith [hB0 0, hB0 1, hB0 2, hB0 3]

namespace bridge_IsCutoff

variable {C ρ : ℝ} {χ : E → ℝ}

theorem hasCompactSupport (h : bridge_IsCutoff C ρ χ) : HasCompactSupport χ :=
  (isCompact_closedBall 0 _).of_isClosed_subset (isClosed_tsupport _) h.support

/-- The derivatives of the cutoff function vanish outside its support. -/
theorem deriv_zero_outside (h : bridge_IsCutoff C ρ χ) (k : ℕ) {x : E} (hx : 5 / 2 * ρ < ‖x‖) :
    iteratedFDeriv ℝ k χ x = 0 := by
  by_contra hc
  have := h.support (support_iteratedFDeriv_subset (𝕜 := ℝ) k hc)
  rw [mem_closedBall_zero_iff] at this
  linarith

/-- The derivatives of the cutoff function vanish in the inner ball. -/
theorem deriv_zero_inside (h : bridge_IsCutoff C ρ χ) {k : ℕ} (hk : k ≠ 0) {x : E}
    (hx : ‖x‖ < 2 * ρ) : iteratedFDeriv ℝ k χ x = 0 := by
  have h1 : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
    exact h.eq_one y (mem_ball_zero_iff.1 hy).le
  rw [(h1.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_of_ne hk]
  rfl

/-- The derivatives of the cutoff function in terms of the distance from the origin. -/
theorem deriv_le (h : bridge_IsCutoff C ρ χ) (hρ : 0 < ρ) {k : ℕ} (hk : k ≠ 0) (hk3 : k ≤ 3)
    (x : E) : ‖iteratedFDeriv ℝ k χ x‖ ≤ 27 * C * ‖x‖⁻¹ ^ k := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h.bound 0 (by norm_num) 0)
  by_cases h1 : ‖x‖ < 2 * ρ
  · rw [h.deriv_zero_inside hk h1, norm_zero]; positivity
  by_cases h2 : 5 / 2 * ρ < ‖x‖
  · rw [h.deriv_zero_outside k h2, norm_zero]; positivity
  have hx : 0 < ‖x‖ := by linarith
  have h3 : ρ⁻¹ ≤ 3 * ‖x‖⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hρ hx]; linarith
  calc ‖iteratedFDeriv ℝ k χ x‖ ≤ C * ρ⁻¹ ^ k := h.bound k hk3 x
    _ ≤ C * (3 * ‖x‖⁻¹) ^ k := by gcongr
    _ = C * 3 ^ k * ‖x‖⁻¹ ^ k := by rw [mul_pow]; ring
    _ ≤ C * 3 ^ 3 * ‖x‖⁻¹ ^ k := by gcongr; norm_num
    _ = 27 * C * ‖x‖⁻¹ ^ k := by ring

/-- The cutoff field is a solenoidal test field, in every set that contains the support of
the cutoff function. -/
theorem test (h : bridge_IsCutoff C ρ χ) {u : E → E} (hu : ContDiff ℝ ∞ u) {D : Set E}
    (hD : closedBall 0 (5 / 2 * ρ) ⊆ D) : IsTestField D (curl fun y => χ y • u y) :=
  bridge_cut_test h.smooth hu h.hasCompactSupport (h.support.trans hD)

/-- The cutoff field vanishes outside the support of the cutoff function. -/
theorem curl_zero_outside (h : bridge_IsCutoff C ρ χ) (u : E → E) {x : E}
    (hx : 5 / 2 * ρ < ‖x‖) : curl (fun y => χ y • u y) x = 0 := by
  have h1 : x ∉ tsupport (fun y => χ y • u y) := fun hc => by
    have := h.support (closure_mono (Function.support_smul_subset_left χ u) hc)
    rw [mem_closedBall_zero_iff] at this
    linarith
  rw [bridge_curl_eq, image_eq_zero_of_notMem_tsupport
    (fun h' => h1 (tsupport_fderiv_subset ℝ h')), map_zero]

end bridge_IsCutoff

theorem bridge_norm_deriv_sub_one (χ : E → ℝ) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ (k + 1) (fun y => χ y - 1) x‖ = ‖iteratedFDeriv ℝ (k + 1) χ x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv,
    show fderiv ℝ (fun y => χ y - 1) = fderiv ℝ χ from funext fun y => fderiv_sub_const 1]

/-- **The cutoff field is close to the full field.** The three parts compare the field, its
gradient, and the equation. The constant is universal. In the ball of radius `2ρ` there is no
difference. -/
theorem bridge_cut_bounds : ∃ c : ℝ, 0 ≤ c ∧ ∀ (C ρ M : ℝ) (χ : E → ℝ) (u : E → E), 0 < ρ →
    0 ≤ M → bridge_IsCutoff C ρ χ → ContDiff ℝ ∞ u →
    (∀ x, 2 * ρ ≤ ‖x‖ → ‖u x‖ ≤ M * ‖x‖⁻¹ ^ 2 ∧ ‖iteratedFDeriv ℝ 1 u x‖ ≤ M * ‖x‖⁻¹ ^ 3 ∧
      ‖iteratedFDeriv ℝ 2 u x‖ ≤ M * ‖x‖⁻¹ ^ 4) →
    (∀ x, ‖x‖ < 2 * ρ → curl (fun y => χ y • u y) x - curl u x = 0 ∧
      grad (curl fun y => χ y • u y) x - grad (curl u) x = 0 ∧
      curl (fun y => χ y • lap u y) x - lap (curl fun y => χ y • u y) x = 0) ∧
    (∀ x, 2 * ρ ≤ ‖x‖ →
      ‖curl (fun y => χ y • u y) x - curl u x‖ ≤ c * (1 + C) * M * ‖x‖⁻¹ ^ 3 ∧
      ‖grad (curl fun y => χ y • u y) x - grad (curl u) x‖ ≤ c * (1 + C) * M * ‖x‖⁻¹ ^ 4 ∧
      ‖curl (fun y => χ y • lap u y) x - lap (curl fun y => χ y • u y) x‖
        ≤ c * (1 + C) * M * ‖x‖⁻¹ ^ 5) ∧
    ∀ x, 5 / 2 * ρ < ‖x‖ →
      curl (fun y => χ y • lap u y) x - lap (curl fun y => χ y • u y) x = 0 := by
  obtain ⟨c₀, hc₀, hres⟩ := bridge_residual_le
  set k₁ := ‖bridge_curlL‖ with hk₁
  set k₂ := ‖bridge_gradL‖ * ‖bridge_curlL‖ with hk₂
  have hk₁0 : 0 ≤ k₁ := by positivity
  have hk₂0 : 0 ≤ k₂ := by positivity
  refine ⟨81 * (k₁ + k₂ + c₀), by positivity, fun C ρ M χ u hρ hM hχ hu hd => ?_⟩
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hχ.bound 0 (by norm_num) 0)
  have hφ : ContDiff ℝ ∞ (fun y => χ y - 1) := hχ.smooth.sub contDiff_const
  have hχu : ContDiff ℝ ∞ (fun y => χ y • u y) := hχ.smooth.smul hu
  have hφu : ContDiff ℝ ∞ (fun y => (χ y - 1) • u y) := hφ.smul hu
  have heq : (fun y => χ y • u y - u y) = fun y => (χ y - 1) • u y := by
    funext y; rw [sub_smul, one_smul]
  have e1 : ∀ x, curl (fun y => χ y • u y) x - curl u x = curl (fun y => (χ y - 1) • u y) x :=
    fun x => by rw [← heq, bridge_curl_sub hχu hu]
  have e2 : ∀ x, grad (curl fun y => χ y • u y) x - grad (curl u) x
      = grad (curl fun y => (χ y - 1) • u y) x := fun x => by
    rw [← bridge_grad_sub (bridge_curl_smooth hχu) (bridge_curl_smooth hu)]
    congr 1
    exact funext e1
  have b1 : ∀ x, ‖curl (fun y => χ y • u y) x - curl u x‖ ≤ k₁ * (|χ x - 1| *
      ‖iteratedFDeriv ℝ 1 u x‖ + ‖iteratedFDeriv ℝ 1 χ x‖ * ‖u x‖) := fun x => by
    rw [e1, ← bridge_norm_deriv_sub_one χ 0]
    exact (bridge_norm_curl_le _ x).trans (by gcongr; exact bridge_norm_smul_one hφ hu x)
  have b2 : ∀ x, ‖grad (curl fun y => χ y • u y) x - grad (curl u) x‖ ≤ k₂ * (|χ x - 1| *
      ‖iteratedFDeriv ℝ 2 u x‖ + 2 * ‖iteratedFDeriv ℝ 1 χ x‖ * ‖iteratedFDeriv ℝ 1 u x‖
        + ‖iteratedFDeriv ℝ 2 χ x‖ * ‖u x‖) := fun x => by
    rw [e2, ← bridge_norm_deriv_sub_one χ 0, ← bridge_norm_deriv_sub_one χ 1]
    exact (bridge_norm_grad_curl_le hφu x).trans (by gcongr; exact bridge_norm_smul_two hφ hu x)
  have b3 := hres χ u hχ.smooth hu
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have z0 : |χ x - 1| = 0 := by rw [hχ.eq_one x hx.le]; simp
    have z : ∀ k ≠ 0, ‖iteratedFDeriv ℝ k χ x‖ = 0 := fun k hk => by
      rw [hχ.deriv_zero_inside hk hx, norm_zero]
    have c1 := b1 x
    have c2 := b2 x
    have c3 := b3 x
    rw [z0, z 1 one_ne_zero] at c1 c2
    rw [z 2 two_ne_zero] at c2
    rw [z 1 one_ne_zero, z 2 two_ne_zero, z 3 three_ne_zero] at c3
    refine ⟨norm_le_zero_iff.1 (by simpa using c1), norm_le_zero_iff.1 (by simpa using c2),
      norm_le_zero_iff.1 (by simpa using c3)⟩
  · obtain ⟨d0, d1, d2⟩ := hd x hx
    have z0 : |χ x - 1| ≤ 1 := by
      have := hχ.mem_Icc x
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have t1 := hχ.deriv_le hρ one_ne_zero (by norm_num) x
    have t2 := hχ.deriv_le hρ two_ne_zero (by norm_num) x
    have t3 := hχ.deriv_le hρ three_ne_zero (by norm_num) x
    set q := ‖x‖⁻¹ with hq
    have hq0 : 0 ≤ q := by positivity
    refine ⟨(b1 x).trans ?_, (b2 x).trans ?_, (b3 x).trans ?_⟩
    · calc k₁ * (|χ x - 1| * ‖iteratedFDeriv ℝ 1 u x‖ + ‖iteratedFDeriv ℝ 1 χ x‖ * ‖u x‖)
          ≤ k₁ * (1 * (M * q ^ 3) + (27 * C * q ^ 1) * (M * q ^ 2)) := by gcongr
        _ = (1 + 27 * C) * k₁ * (M * q ^ 3) := by ring
        _ ≤ (81 * (1 + C)) * (k₁ + k₂ + c₀) * (M * q ^ 3) := by
            gcongr
            · linarith
            · linarith
        _ = _ := by ring
    · calc k₂ * (|χ x - 1| * ‖iteratedFDeriv ℝ 2 u x‖
            + 2 * ‖iteratedFDeriv ℝ 1 χ x‖ * ‖iteratedFDeriv ℝ 1 u x‖
            + ‖iteratedFDeriv ℝ 2 χ x‖ * ‖u x‖)
          ≤ k₂ * (1 * (M * q ^ 4) + 2 * (27 * C * q ^ 1) * (M * q ^ 3)
            + (27 * C * q ^ 2) * (M * q ^ 2)) := by gcongr
        _ = (1 + 81 * C) * k₂ * (M * q ^ 4) := by ring
        _ ≤ (81 * (1 + C)) * (k₁ + k₂ + c₀) * (M * q ^ 4) := by
            gcongr
            · linarith
            · linarith
        _ = _ := by ring
    · calc c₀ * (‖iteratedFDeriv ℝ 1 χ x‖ * ‖iteratedFDeriv ℝ 2 u x‖
            + ‖iteratedFDeriv ℝ 2 χ x‖ * ‖iteratedFDeriv ℝ 1 u x‖
            + ‖iteratedFDeriv ℝ 3 χ x‖ * ‖u x‖)
          ≤ c₀ * ((27 * C * q ^ 1) * (M * q ^ 4) + (27 * C * q ^ 2) * (M * q ^ 3)
            + (27 * C * q ^ 3) * (M * q ^ 2)) := by gcongr
        _ = (81 * C) * c₀ * (M * q ^ 5) := by ring
        _ ≤ (81 * (1 + C)) * (k₁ + k₂ + c₀) * (M * q ^ 5) := by
            gcongr
            · linarith
            · linarith
        _ = _ := by ring
  · have z : ∀ k, ‖iteratedFDeriv ℝ k χ x‖ = 0 := fun k => by
      rw [hχ.deriv_zero_outside k hx, norm_zero]
    have c3 := b3 x
    rw [z 1, z 2, z 3] at c3
    exact norm_le_zero_iff.1 (by simpa using c3)

end NoSlip
