-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Growth of the profile at its center (Section 4)

The sixth power integral of the field of a profile concentrates in balls of radius
proportional to `√(1-t)`.

The proof bounds the profile from below by one constant on a ball of one fixed radius, whose
center may depend on the logarithmic time but stays in a bounded set. For the times in one
period this is a compactness argument, and the orthogonal map of the profile carries it to all
later times.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The profile does not vanish identically at any nonnegative logarithmic time, because the
gradient norm of its field is positive. -/
theorem growth_exists_ne_zero (hAB1 : AlpogeBuckmaster_4_1_and_4_2) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) (P : Profile) {σ : ℝ} (hσ : 0 ≤ σ) : ∃ y, P.W σ y ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨𝒰, hpath, -, c, C, hc, hbound⟩ := hAB1 P vel hvel
  have hexp : 0 < Real.exp (-σ) := Real.exp_pos _
  have ht : 1 - Real.exp (-σ) ∈ Ico (0 : ℝ) 1 := by
    refine ⟨?_, by linarith⟩
    have : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hU : P.U (1 - Real.exp (-σ)) = fun _ => 0 := by
    funext x
    simp [Profile.U, hcon]
  have hgrad : grad (P.U (1 - Real.exp (-σ))) = fun _ => 0 := by
    funext x
    rw [hU]
    ext i j
    simp [grad]
  have hae := hpath.gradient_eq _ ht
  rw [hgrad] at hae
  have hzero : 𝒰 (1 - Real.exp (-σ)) = 0 := by
    apply Subtype.ext
    exact (Lp.eq_zero_iff_ae_eq_zero).2 hae
  have hlow := (hbound _ ht).1
  rw [hzero, norm_zero] at hlow
  have hpos : 0 < c * (1 - (1 - Real.exp (-σ))) ^ (-(1 / 4) : ℝ) :=
    mul_pos hc (Real.rpow_pos_of_pos (by linarith) _)
  linarith

/-- At logarithmic time `σ` the profile has size at least `ε` on some ball of radius `r` that
lies in the ball of radius `b` about the origin. -/
def GrowthLowerBall (P : Profile) (b ε r σ : ℝ) : Prop :=
  ∃ y₀ : E, ‖y₀‖ + r ≤ b ∧ ∀ y ∈ ball y₀ r, ε ≤ ‖P.W σ y‖

theorem growth_lowerBall_mono (P : Profile) {b b' ε ε' r r' σ : ℝ} (hb : b ≤ b') (hε : ε' ≤ ε)
    (hr : r' ≤ r) (h : GrowthLowerBall P b ε r σ) : GrowthLowerBall P b' ε' r' σ := by
  obtain ⟨y₀, hy₀, hlow⟩ := h
  exact ⟨y₀, by linarith, fun y hy => hε.trans (hlow y (ball_subset_ball hr hy))⟩

/-- Near a time at which the profile is not identically zero, one lower bound holds. -/
theorem growth_lowerBall_local (P : Profile) {σ₀ : ℝ} (hne : ∃ y, P.W σ₀ y ≠ 0) :
    ∃ b ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ᶠ σ in 𝓝 σ₀, GrowthLowerBall P b ε r σ := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hnorm : 0 < ‖P.W σ₀ y₀‖ := norm_pos_iff.2 hy₀
  have hcont : Continuous fun z : ℝ × E => ‖P.W z.1 z.2‖ := P.smooth_W.continuous.norm
  have hev : ∀ᶠ z : ℝ × E in 𝓝 (σ₀, y₀), ‖P.W σ₀ y₀‖ / 2 < ‖P.W z.1 z.2‖ :=
    hcont.continuousAt.eventually_const_lt (by simpa using half_lt_self hnorm)
  rw [Metric.eventually_nhds_iff_ball] at hev
  obtain ⟨r, hr, hball⟩ := hev
  refine ⟨‖y₀‖ + r, ‖P.W σ₀ y₀‖ / 2, r, half_pos hnorm, hr, ?_⟩
  filter_upwards [ball_mem_nhds σ₀ hr] with σ hσ
  refine ⟨y₀, le_rfl, fun y hy => (hball (σ, y) ?_).le⟩
  rw [← ball_prod_same]
  exact ⟨hσ, hy⟩

/-- One lower bound holds for all times of a compact set on which the profile is never
identically zero. -/
theorem growth_lowerBall_compact (P : Profile) {K : Set ℝ} (hK : IsCompact K)
    (hne : ∀ σ ∈ K, ∃ y, P.W σ y ≠ 0) :
    ∃ b ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ σ ∈ K, GrowthLowerBall P b ε r σ := by
  refine hK.induction_on (p := fun S => ∃ b ε r : ℝ, 0 < ε ∧ 0 < r ∧
    ∀ σ ∈ S, GrowthLowerBall P b ε r σ) ⟨1, 1, 1, one_pos, one_pos, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨b, ε, r, hε, hr, h⟩
    exact ⟨b, ε, r, hε, hr, fun σ hσ => h σ (hST hσ)⟩
  · rintro S T ⟨b, ε, r, hε, hr, h⟩ ⟨b', ε', r', hε', hr', h'⟩
    refine ⟨max b b', min ε ε', min r r', lt_min hε hε', lt_min hr hr', ?_⟩
    rintro σ (hσ | hσ)
    · exact growth_lowerBall_mono P (le_max_left _ _) (min_le_left _ _) (min_le_left _ _) (h σ hσ)
    · exact growth_lowerBall_mono P (le_max_right _ _) (min_le_right _ _) (min_le_right _ _)
        (h' σ hσ)
  · intro σ hσ
    obtain ⟨b, ε, r, hε, hr, h⟩ := growth_lowerBall_local P (hne σ hσ)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds h, b, ε, r, hε, hr, fun σ' hσ' => hσ'⟩

/-- The lower bound is carried over one period by the orthogonal map. -/
theorem growth_lowerBall_period (P : Profile) {b ε r σ : ℝ} (h : GrowthLowerBall P b ε r σ) :
    GrowthLowerBall P b ε r (σ + P.s₀) := by
  obtain ⟨y₀, hy₀, hlow⟩ := h
  refine ⟨P.O y₀, by simpa using hy₀, fun y hy => ?_⟩
  rw [P.periodic, LinearIsometryEquiv.norm_map]
  refine hlow _ ?_
  rw [mem_ball, ← P.O.dist_map, P.O.apply_symm_apply]
  exact hy

/-- One lower bound holds for all nonnegative logarithmic times. -/
theorem growth_lowerBall_all (hAB1 : AlpogeBuckmaster_4_1_and_4_2) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) (P : Profile) :
    ∃ b ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ σ, 0 ≤ σ → GrowthLowerBall P b ε r σ := by
  obtain ⟨b, ε, r, hε, hr, h⟩ := growth_lowerBall_compact P (isCompact_Icc (a := 0) (b := P.s₀))
    fun σ hσ => growth_exists_ne_zero hAB1 hvel P hσ.1
  refine ⟨b, ε, r, hε, hr, fun σ hσ => ?_⟩
  have hstep : ∀ n : ℕ, ∀ τ ∈ Icc 0 P.s₀, GrowthLowerBall P b ε r (τ + n * P.s₀) := by
    intro n
    induction n with
    | zero => intro τ hτ; simpa using h τ hτ
    | succ n ih =>
      intro τ hτ
      have := growth_lowerBall_period P (ih τ hτ)
      convert this using 1
      push_cast
      ring
  have hs := P.s₀_pos
  have hfloor : (⌊σ / P.s₀⌋₊ : ℝ) * P.s₀ ≤ σ :=
    (le_div_iff₀ hs).1 (Nat.floor_le (div_nonneg hσ hs.le))
  have hlt : σ < (⌊σ / P.s₀⌋₊ + 1 : ℝ) * P.s₀ := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one _)
  have := hstep ⌊σ / P.s₀⌋₊ (σ - ⌊σ / P.s₀⌋₊ * P.s₀) ⟨by linarith, by linarith⟩
  simpa using this

/-- The sixth power integral of the field over a ball of radius `b s`, where `s = √(1-t)`, is at
least the integral of a constant over the rescaled small ball. -/
theorem growth_lintegral_lower (P : Profile) {b ε r t : ℝ} (hε : 0 < ε) (hr : 0 < r) (ht : t < 1)
    (h : GrowthLowerBall P b ε r (-Real.log (1 - t))) :
    ENNReal.ofReal (((√(1 - t))⁻¹ * ε) ^ 6 *
        ((√(1 - t) * r) ^ 3 * (volume (ball (0 : E) 1)).toReal)) ≤
      ∫⁻ x in ball 0 (b * √(1 - t)), ‖P.U t x‖ₑ ^ 6 := by
  obtain ⟨y₀, hy₀, hlow⟩ := h
  have hs : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  set s := √(1 - t) with hsdef
  have hsub : ball (s • y₀) (s * r) ⊆ ball (0 : E) (b * s) := by
    apply ball_subset_ball'
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith
  have hpoint : ∀ x ∈ ball (s • y₀) (s * r),
      ENNReal.ofReal ((s⁻¹ * ε) ^ 6) ≤ ‖P.U t x‖ₑ ^ 6 := by
    intro x hx
    have hmem : s⁻¹ • x ∈ ball y₀ r := by
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have : s⁻¹ • x - y₀ = s⁻¹ • (x - s • y₀) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_lt_iff₀ hs]
      exact hx
    rw [ENNReal.ofReal_pow (by positivity), ← ofReal_norm]
    gcongr
    rw [Profile.U, norm_smul, ← hsdef, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    gcongr
    exact hlow _ hmem
  have hvol : volume (ball (s • y₀) (s * r)) =
      ENNReal.ofReal ((s * r) ^ 3 * (volume (ball (0 : E) 1)).toReal) := by
    rw [Measure.addHaar_ball_of_pos _ _ (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    simp
  calc ENNReal.ofReal ((s⁻¹ * ε) ^ 6 * ((s * r) ^ 3 * (volume (ball (0 : E) 1)).toReal))
      = ∫⁻ _ in ball (s • y₀) (s * r), ENNReal.ofReal ((s⁻¹ * ε) ^ 6) := by
        rw [setLIntegral_const, hvol, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ x in ball (s • y₀) (s * r), ‖P.U t x‖ₑ ^ 6 :=
        setLIntegral_mono' measurableSet_ball hpoint
    _ ≤ ∫⁻ x in ball 0 (b * s), ‖P.U t x‖ₑ ^ 6 := lintegral_mono_set hsub

/-- The powers of `1 - t` in the rescaled integral combine to the rate `(1-t)^(-1/4)`. -/
theorem growth_power_identity {δ ε m : ℝ} (hδ : 0 < δ) (hm : 0 ≤ m) (r : ℝ) (hr : 0 < r) :
    (ε * (r ^ 3 * m) ^ (1 / 6 : ℝ) * δ ^ (-(1 / 4) : ℝ)) ^ 6 =
      ((√δ)⁻¹ * ε) ^ 6 * ((√δ * r) ^ 3 * m) := by
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hroot : ((r ^ 3 * m) ^ (1 / 6 : ℝ)) ^ 6 = r ^ 3 * m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hrate : (δ ^ (-(1 / 4) : ℝ)) ^ 6 = ((√δ)⁻¹) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hδ.le, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hδ.le, ← Real.rpow_mul hδ.le]
    norm_num
  rw [mul_pow, mul_pow, hroot, hrate]
  field_simp

/-- The `L⁶` norm of the field in a ball of radius `b₀ √(1-t)` has the full rate. -/
theorem profile_concentration (hAB1 : AlpogeBuckmaster_4_1_and_4_2) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) (P : Profile) : ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ENNReal.ofReal (c * (1 - t) ^ (-(1 / 4) : ℝ)) ≤
        (∫⁻ x in ball 0 (b₀ * √(1 - t)), ‖P.U t x‖ₑ ^ 6) ^ (1 / 6 : ℝ) := by
  obtain ⟨b, ε, r, hε, hr, h⟩ := growth_lowerBall_all hAB1 hvel P
  have hm : 0 < (volume (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hb : 0 < b := by
    obtain ⟨y₀, hy₀, -⟩ := h 0 le_rfl
    have := norm_nonneg y₀
    linarith
  refine ⟨b, ε * (r ^ 3 * (volume (ball (0 : E) 1)).toReal) ^ (1 / 6 : ℝ), hb, by positivity, ?_⟩
  intro t ht
  have hδ : 0 < 1 - t := by linarith [ht.2]
  have hlog : 0 ≤ -Real.log (1 - t) :=
    neg_nonneg.2 (Real.log_nonpos hδ.le (by linarith [ht.1]))
  have hlow := growth_lintegral_lower P hε hr ht.2 (h _ hlog)
  rw [← growth_power_identity hδ hm.le r hr, ENNReal.ofReal_pow (by positivity)] at hlow
  have hroot := ENNReal.rpow_le_rpow hlow (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((6 : ℕ) : ℝ) * (1 / 6) = 1 by norm_num, ENNReal.rpow_one] at hroot

end NoSlip
