-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Scaled.Path

/-!
# The gradient rate and the singular centers

Two-sided bounds for the gradient norm, and unboundedness of the velocity at every center.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Powers of `1 - t` with smaller exponents are larger. -/
theorem scaled_rpow_le {t a b : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hab : a ≤ b) :
    (1 - t) ^ b ≤ (1 - t) ^ a :=
  Real.rpow_le_rpow_of_exponent_ge (by linarith [ht.2]) (by linarith [ht.1]) hab

theorem scaled_one_le_rpow {t a : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ha : a ≤ 0) :
    1 ≤ (1 - t) ^ a := by
  simpa using scaled_rpow_le ht ha

section Translate

variable {F : Type*} [NormedAddCommGroup F] {f : E → F}

theorem scaled_eLpNorm_translate_le (hf : Continuous f) (y : E) (q : ℝ≥0∞) (s : Set E) :
    eLpNorm (fun x => f (x - y)) q (volume.restrict s) ≤ eLpNorm f q volume := by
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  exact (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    (measurePreserving_sub_right volume y)).le

theorem scaled_eLpNorm_translate_ball (hf : Continuous f) (y : E) (q : ℝ≥0∞) (ρ : ℝ) :
    eLpNorm (fun x => f (x - y)) q (volume.restrict (ball y ρ))
      = eLpNorm f q (volume.restrict (ball 0 ρ)) := by
  have h1 := (measurePreserving_sub_right (volume : Measure E) y).restrict_preimage
    (measurableSet_ball (x := (0 : E)) (ε := ρ))
  have h2 : (fun x => x - y) ⁻¹' ball (0 : E) ρ = ball y ρ := by
    ext x; simp [dist_eq_norm]
  rw [h2] at h1
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable h1

end Translate

/-- The gradient norm of the cut off profile is close to that of the profile. -/
theorem scaled_cut_norm {P : Profile} {C R : ℝ} {a : ℝ → E → E} (hcut : IsCutoff P C R a)
    {t : ℝ} (ht : t < 1) {g : L2G} (hg : ⇑g =ᵐ[volume] grad (P.U t)) :
    eLpNorm (grad (a t)) 2 volume ≤ ENNReal.ofReal (‖g‖ + √(C * R⁻¹)) ∧
      ENNReal.ofReal ‖g‖ ≤ eLpNorm (grad (a t)) 2 volume + ENNReal.ofReal √(C * R⁻¹) := by
  have hm : AEStronglyMeasurable (grad (P.U t)) volume :=
    (Lp.aestronglyMeasurable g).congr hg
  have hma : AEStronglyMeasurable (grad (a t)) volume :=
    (scaled_grad_continuous (hcut.test t ht).smooth).aestronglyMeasurable
  have hgn : ENNReal.ofReal ‖g‖ = eLpNorm (grad (P.U t)) 2 volume := by
    rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hg]
  have hd : eLpNorm (grad (a t) - grad (P.U t)) 2 volume ≤ ENNReal.ofReal √(C * R⁻¹) := by
    rw [scaled_eLpNorm_two (hma.sub hm), Real.sqrt_eq_rpow]
    refine (ENNReal.rpow_le_rpow (hcut.close t ht) (by norm_num)).trans ?_
    rcases le_total 0 (C * R⁻¹) with h0 | h0
    · rw [ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num)]
    · rw [ENNReal.ofReal_of_nonpos h0, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact bot_le
  constructor
  · rw [ENNReal.ofReal_add (norm_nonneg _) (Real.sqrt_nonneg _), hgn]
    have h1 := eLpNorm_add_le (p := 2) (μ := volume) (f := grad (P.U t))
      (g := grad (a t) - grad (P.U t)) one_le_two
    rw [add_sub_cancel] at h1
    exact h1.trans (add_le_add le_rfl hd)
  · rw [hgn]
    have h1 := eLpNorm_sub_le (p := 2) (μ := volume) (f := grad (a t))
      (g := grad (a t) - grad (P.U t)) one_le_two
    rw [sub_sub_cancel] at h1
    exact h1.trans (add_le_add le_rfl hd)

theorem scaled_half {X : ℝ≥0∞} {m e : ℝ} (hm : 0 ≤ m) (he : e ≤ m / 2)
    (h : ENNReal.ofReal m ≤ X + ENNReal.ofReal e) : ENNReal.ofReal (m / 2) ≤ X := by
  have h1 : ENNReal.ofReal (m / 2) + ENNReal.ofReal (m / 2) ≤ X + ENNReal.ofReal (m / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact h.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal he))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1

namespace scaled_IsSum

variable {N : ℕ} {P : Profile} {C R κ B : ℝ} {D : Set E} {y : Fin N → E}
  {vel : L2G →L[ℝ] L6} {a u : ℝ → E → E} {w v : ℝ → L2G}

theorem scaled_grad_cont (h : scaled_IsSum P C R κ B D y vel a u w v) {t : ℝ} (ht : t < 1) :
    Continuous (grad (a t)) :=
  scaled_grad_continuous (h.cut.test t ht).smooth

/-- The upper rate of the gradient norm. -/
theorem scaled_rate_upper (h : scaled_IsSum P C R κ B D y vel a u w v) {𝒰 : ℝ → Xs univ}
    (hU : IsProfilePath P vel 𝒰) {A : ℝ} (hA : 0 ≤ A)
    (hUA : ∀ t ∈ Ico (0 : ℝ) 1, ‖𝒰 t‖ ≤ A * (1 - t) ^ (-(1 / 4) : ℝ)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : eLpNorm (grad (u t)) 2 (volume.restrict D)
      ≤ ENNReal.ofReal ((N * (A + √(C * R⁻¹)) + B) * (1 - t) ^ (-(1 / 4) : ℝ)) := by
  have hB := h.B_nonneg
  have h1 (j : Fin N) : eLpNorm (fun x => grad (a t) (x - y j)) 2 (volume.restrict D)
      ≤ ENNReal.ofReal ((A + √(C * R⁻¹)) * (1 - t) ^ (-(1 / 4) : ℝ)) := by
    refine (scaled_eLpNorm_translate_le (h.scaled_grad_cont ht.2) _ _ _).trans ?_
    refine (scaled_cut_norm h.cut ht.2 (hU.gradient_eq t ht)).1.trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    rw [add_mul]
    refine add_le_add (hUA t ht) ?_
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (scaled_one_le_rpow ht (by norm_num))
  have hp : 0 ≤ (1 - t) ^ (-(1 / 4) : ℝ) := by
    have := ht.2; exact Real.rpow_nonneg (by linarith) _
  refine (h.scaled_grad_le ht h.isOpen.measurableSet subset_rfl).trans ?_
  refine (add_le_add (Finset.sum_le_sum fun j _ => h1 j) le_rfl).trans ?_
  have hq : 0 ≤ (1 - t) ^ (κ - 1 / 4) := by
    have := ht.2; exact Real.rpow_nonneg (by linarith) _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (1 - t) ^ (κ - 1 / 4) ≤ (1 - t) ^ (-(1 / 4) : ℝ) :=
    scaled_rpow_le ht (by linarith [h.κ_pos])
  have h3 := mul_le_mul_of_nonneg_left h2 hB
  linarith

/-- The lower rate of the gradient norm. -/
theorem scaled_rate_lower (h : scaled_IsSum P C R κ B D y vel a u w v) {𝒰 : ℝ → Xs univ}
    (hU : IsProfilePath P vel 𝒰) {c : ℝ} (hc : 0 < c) (j : Fin N) {t : ℝ}
    (hUc : c * (1 - t) ^ (-(1 / 4) : ℝ) ≤ ‖𝒰 t‖)
    (ht : t ∈ Ico (0 : ℝ) 1)
    (hsmall : B * (1 - t) ^ (κ - 1 / 4) + √(C * R⁻¹) ≤ c / 2 * (1 - t) ^ (-(1 / 4) : ℝ)) :
    ENNReal.ofReal (c / 2 * (1 - t) ^ (-(1 / 4) : ℝ))
      ≤ eLpNorm (grad (u t)) 2 (volume.restrict D) := by
  have hB := h.B_nonneg
  have hd : 0 < 1 - t := by linarith [ht.2]
  have h1 := h.scaled_le_grad ht j measurableSet_ball subset_rfl
  rw [scaled_eLpNorm_translate_ball (h.scaled_grad_cont ht.2)] at h1
  have h2 : eLpNorm (grad (a t)) 2 (volume.restrict (ball 0 R)) = eLpNorm (grad (a t)) 2 volume := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
      indicator_eq_self.2]
    intro x hx
    by_contra hxR
    exact hx (scaled_grad_eq_zero fun hmem => hxR ((h.cut.test t ht.2).support hmem))
  rw [h2] at h1
  have h3 := (scaled_cut_norm h.cut ht.2 (hU.gradient_eq t ht)).2
  have h4 : ENNReal.ofReal (c * (1 - t) ^ (-(1 / 4) : ℝ))
      ≤ eLpNorm (grad (u t)) 2 (volume.restrict D)
        + ENNReal.ofReal (B * (1 - t) ^ (κ - 1 / 4) + √(C * R⁻¹)) := by
    refine (ENNReal.ofReal_le_ofReal hUc).trans (h3.trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (Real.sqrt_nonneg _), ← add_assoc]
    refine add_le_add (h1.trans (add_le_add ?_ le_rfl)) le_rfl
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (h.scaled_ball_subset j) le_rfl)
  have h5 := scaled_half (by positivity) (by linarith) h4
  rwa [mul_div_right_comm] at h5

/-- The velocity is unbounded in every backward cylinder at a center. -/
theorem scaled_singular (h : scaled_IsSum P C R κ B D y vel a u w v) {b₀ c : ℝ} (hb₀ : 0 < b₀)
    (hc : 0 < c) (hconc : ∀ t ∈ Ico (0 : ℝ) 1, ENNReal.ofReal (c * (1 - t) ^ (-(1 / 4) : ℝ)) ≤
      (∫⁻ x in ball 0 (b₀ * √(1 - t)), ‖P.U t x‖ₑ ^ 6) ^ (1 / 6 : ℝ)) (j : Fin N) :
    IsSingularAt D 1 u (y j) := by
  rintro r hr - ⟨M, hM⟩
  have hR := h.R_pos
  set V : ℝ≥0∞ := volume (ball (y j) R) ^ (1 / 6 : ℝ) * ENNReal.ofReal M with hV
  have hVtop : V ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)
      ENNReal.ofReal_ne_top
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := scaled_threshold h.κ_pos (by positivity : 0 < c / 4) (‖vel‖ * B)
    V.toReal
  set m : ℝ := min r (R / 2) with hm
  have hm0 : 0 < m := lt_min hr (by positivity)
  set t : ℝ := max θ (max (1 - r ^ 2 / 2) (1 - (m / b₀) ^ 2)) with ht
  have ht1 : t < 1 := by
    rw [ht, max_lt_iff, max_lt_iff]
    refine ⟨hθ1, ?_, ?_⟩
    · have : 0 < r ^ 2 := by positivity
      linarith
    · have : 0 < (m / b₀) ^ 2 := by positivity
      linarith
  have htθ : θ ≤ t := le_max_left _ _
  have ht0 : t ∈ Ico (0 : ℝ) 1 := ⟨hθ0.le.trans htθ, ht1⟩
  have htr : 1 - r ^ 2 / 2 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have htm : 1 - (m / b₀) ^ 2 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have hd : 0 < 1 - t := by linarith
  have hrad : b₀ * √(1 - t) ≤ m := by
    have h1 : √(1 - t) ≤ m / b₀ := by
      rw [Real.sqrt_le_left (by positivity)]
      linarith
    calc b₀ * √(1 - t) ≤ b₀ * (m / b₀) := by gcongr
      _ = m := by field_simp
  have hsub : ball (y j) (b₀ * √(1 - t)) ⊆ ball (y j) R :=
    ball_subset_ball (hrad.trans ((min_le_right _ _).trans (by linarith)))
  have h1 := h.scaled_le_vel ht0 j measurableSet_ball hsub
  have h2 : eLpNorm (u t) 6 (volume.restrict (ball (y j) (b₀ * √(1 - t)))) ≤ V := by
    by_cases hmeas : AEStronglyMeasurable (u t) (volume.restrict (ball (y j) (b₀ * √(1 - t))))
    · refine (eLpNorm_le_of_ae_bound (C := M) hmeas ?_).trans ?_
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        refine hM t ⟨by nlinarith, ht1⟩ x ⟨h.scaled_ball_subset j (hsub hx), ?_⟩
        exact ball_subset_ball (hrad.trans (min_le_left _ _)) hx
      · have h6 : (6 : ℝ≥0∞).toReal⁻¹ = 1 / 6 := by norm_num
        rw [Measure.restrict_apply_univ, hV, h6]
        exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono hsub) (by norm_num)) le_rfl
    · exfalso
      refine hmeas ?_
      have h3 := h.scaled_vel_ae ht0 measurableSet_ball (hsub.trans (h.scaled_ball_subset j))
      refine AEStronglyMeasurable.congr ?_ h3.symm
      refine AEStronglyMeasurable.add ?_ (Lp.aestronglyMeasurable _).restrict
      refine Continuous.aestronglyMeasurable ?_
      exact continuous_finsetSum _ fun i _ =>
        (h.cut.test t ht1).smooth.continuous.comp (continuous_id.sub continuous_const)
  have h3 : ENNReal.ofReal (c * (1 - t) ^ (-(1 / 4) : ℝ))
      ≤ eLpNorm (fun x => a t (x - y j)) 6 (volume.restrict (ball (y j) (b₀ * √(1 - t)))) := by
    rw [scaled_eLpNorm_translate_ball (h.cut.test t ht1).smooth.continuous]
    refine (hconc t ht0).trans (le_trans (le_of_eq ?_) scaled_lintegral_six_le)
    congr 1
    refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [h.cut.eq_U t ht1 x]
    refine ball_subset_closedBall (ball_subset_ball ?_ hx)
    exact hrad.trans (min_le_right _ _)
  have h4 : ENNReal.ofReal (c * (1 - t) ^ (-(1 / 4) : ℝ))
      ≤ ENNReal.ofReal (c / 4 * (1 - t) ^ (-(1 / 4) : ℝ)) := by
    refine h3.trans (h1.trans ((add_le_add h2 le_rfl).trans ?_))
    rw [← ENNReal.ofReal_toReal hVtop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by have := h.B_nonneg; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hθ t ⟨htθ, ht1⟩
    linarith
  have hp : 0 < (1 - t) ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos hd _
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  nlinarith

end scaled_IsSum

end NoSlip
