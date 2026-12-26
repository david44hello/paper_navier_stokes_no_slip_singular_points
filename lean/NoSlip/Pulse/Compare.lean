-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pulse.Core

/-!
# The localized response for smooth data

The bounds of Lemma 2.2 for one smooth field, and the agreement with the flow of three-space
near the center.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- At time zero and for solenoidal data the truncation error is small in the gradient norm. -/
theorem pulse_init_grad : ∃ C : ℝ, 0 < C ∧ ∀ {CA : ℝ} {f : E → E} {A : ℝ → E → E} (_ : 0 ≤ CA)
    (_ : IsHeatPotential CA f A) (_ : ∀ x, divg f x = 0) {y : E} {ρ : ℝ} (_ : 0 < ρ)
    (_ : tsupport f ⊆ closedBall y ρ) (v₀ k : L2G),
    ⇑v₀ =ᵐ[volume] grad (pulse_V (A 0) y ρ) → ⇑k =ᵐ[volume] grad f →
    ‖v₀ - k‖ ≤ C * ρ ^ (-(5 / 2) : ℝ) * (CA * ∫ z, ‖f z‖) := by
  obtain ⟨C, hC, herr⟩ := pulse_errors
  refine ⟨C, hC, ?_⟩
  intro CA f A hCA hA hdiv y ρ hρ hf v₀ k hv₀ hk
  have hM : 0 ≤ CA * ∫ z, ‖f z‖ := mul_nonneg hCA (integral_nonneg fun _ => norm_nonneg _)
  have hcurl : curl (A 0) = f := by
    funext x
    rw [hA.solenoidal hdiv 0 le_rfl x, heat]
    simp
  have h1 := (herr (A 0) y ρ _ (hA.smooth 0 le_rfl) hρ hM
    fun x hx => pulse_pot_dec hA hρ hf le_rfl hx).2.1
  rw [hcurl] at h1
  refine pulse_norm_of_eLpNorm ?_ (by positivity) h1
  filter_upwards [Lp.coeFn_sub v₀ k, hv₀, hk] with x h2 h3 h4
  rw [h2, Pi.sub_apply, h3, h4]

theorem pulse_inner_integrable {u φ : E → E} (hu : Continuous u) (hφ : Continuous φ)
    (hs : HasCompactSupport φ) : Integrable (fun x => inner ℝ (u x) (φ x)) (volume : Measure E) := by
  refine (hu.inner hφ).integrable_of_hasCompactSupport ?_
  exact hs.mono fun x hx h => hx (by simp [h])

/-- The smoothing flow of the truncated potential at time zero is close to that of `f`: the curl
of the potential differs from `f` by a field that is orthogonal to the test fields. -/
theorem pulse_init_L2 : ∃ C : ℝ, 0 < C ∧ ∀ {CS : ℝ} {D : Set E} {vel S N K}
    (_ : IsStokesFlow CS D vel S N K) {CA : ℝ} {f : E → E} {A : ℝ → E → E} (_ : 0 ≤ CA)
    (_ : ContDiff ℝ ∞ f) (_ : IsHeatPotential CA f A) {y : E} {ρ : ℝ} (_ : 0 < ρ)
    (_ : tsupport f ⊆ closedBall y ρ) {t : ℝ} (_ : 0 < t) (a a₀ : L2),
    ⇑a =ᵐ[volume] pulse_V (A 0) y ρ → ⇑a₀ =ᵐ[volume] f →
    ‖N t a - N t a₀‖ ≤ t ^ (-(1 / 2) : ℝ) * (C * ρ ^ (-(3 / 2) : ℝ) * (CA * ∫ z, ‖f z‖)) := by
  obtain ⟨C, hC, herr⟩ := pulse_errors
  refine ⟨C, hC, ?_⟩
  intro CS D vel S N K h CA f A hCA hfs hA y ρ hρ hf t ht a a₀ ha ha₀
  have hM : 0 ≤ CA * ∫ z, ‖f z‖ := mul_nonneg hCA (integral_nonneg fun _ => norm_nonneg _)
  have hA0 := hA.smooth 0 le_rfl
  have h1 := (herr (A 0) y ρ _ hA0 hρ hM fun x hx => pulse_pot_dec hA hρ hf le_rfl hx).1
  have hmem : MemLp (fun x => pulse_V (A 0) y ρ x - curl (A 0) x) 2 (volume : Measure E) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (h1.trans_lt ENNReal.ofReal_lt_top)
  set d : L2 := hmem.toLp _
  have hd : ⇑d =ᵐ[volume] fun x => pulse_V (A 0) y ρ x - curl (A 0) x := hmem.coeFn_toLp
  have hz : N t (a - d - a₀) = 0 := by
    refine h.N_perp t ht _ fun φ hφ => ?_
    have h2 : (fun x => inner ℝ ((a - d - a₀ : L2) x) (φ x))
        =ᵐ[volume] fun x => inner ℝ (curl (A 0) x) (φ x) - inner ℝ (f x) (φ x) := by
      filter_upwards [Lp.coeFn_sub (a - d) a₀, Lp.coeFn_sub a d, ha, ha₀, hd] with x h2 h3 h4 h5 h6
      rw [h2, Pi.sub_apply, h3, Pi.sub_apply, h4, h5, h6, sub_sub_cancel, inner_sub_left]
    rw [integral_congr_ae h2, integral_sub
      (pulse_inner_integrable (pulse_contDiff_curl hA0).continuous hφ.smooth.continuous hφ.compact)
      (pulse_inner_integrable hfs.continuous hφ.smooth.continuous hφ.compact),
      hA.initial φ ⟨hφ.smooth, hφ.compact, subset_univ _, hφ.div_free⟩, sub_self]
  have h3 : N t a - N t a₀ = N t d := by
    rw [map_sub, map_sub] at hz
    rw [← sub_eq_zero, ← hz]; abel
  rw [h3]
  refine ((N t).le_opNorm d).trans ?_
  gcongr
  · exact h.N_norm t ht
  · exact pulse_norm_of_eLpNorm hd (by positivity) h1

/-- The source bound for one smooth field. -/
theorem pulse_source_smooth : ∃ C : ℝ, 0 < C ∧ ∀ {CS : ℝ} {D : Set E} {vel S N K}
    (_ : IsStokesFlow CS D vel S N K) {CA : ℝ} {f : E → E} {A : ℝ → E → E} (_ : 0 ≤ CA)
    (_ : ContDiff ℝ ∞ f) (_ : HasCompactSupport f) (_ : IsHeatPotential CA f A) {y : E} {ρ : ℝ}
    (_ : 0 < ρ) (_ : closedBall y (3 * ρ) ⊆ D) (_ : tsupport f ⊆ closedBall y ρ) {t : ℝ}
    (_ : t ∈ Ioc (0 : ℝ) 1) (v : Xs D) (F : L32), ⇑F =ᵐ[volume] f →
    ⇑(v : L2G) =ᵐ[volume] grad (pulse_V (A t) y ρ) →
    ‖v - K t F‖ ≤ C * (ρ ^ (-(7 / 2) : ℝ) + t ^ (-(1 / 2) : ℝ) * ρ ^ (-(3 / 2) : ℝ))
      * (CA * ∫ z, ‖f z‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := pulse_path
  obtain ⟨C₂, hC₂, h₂⟩ := pulse_init_L2
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro CS D vel S N K h CA f A hCA hfs hfc hA y ρ hρ hD hf t ht v F hF hv
  have hM : 0 ≤ CA * ∫ z, ‖f z‖ := mul_nonneg hCA (integral_nonneg fun _ => norm_nonneg _)
  have hV := pulse_V_test (hA.smooth 0 le_rfl) hρ hD
  obtain ⟨v₀, hv₀⟩ := pulse_exists_Xs hV
  obtain ⟨a, ha⟩ := pulse_exists_L2 hV.smooth.continuous hV.compact
  obtain ⟨a₀, ha₀⟩ := pulse_exists_L2 hfs.continuous hfc
  have e1 := h₁ h hCA hA hρ hD hf ⟨ht.1.le, ht.2⟩ v₀ v hv₀ hv
  have e2 := h₂ h hCA hfs hA hρ hf ht.1 a a₀ ha ha₀
  have e3 : K t F = N t a₀ := h.K_eq_N t ht.1 a₀ F (ha₀.trans hF.symm)
  have e4 : N t a = S t v₀ := h.N_test t ht.1 _ hV a v₀ ha hv₀
  rw [e4] at e2
  have p1 : 0 ≤ ρ ^ (-(7 / 2) : ℝ) := by positivity
  have p2 : 0 ≤ t ^ (-(1 / 2) : ℝ) * ρ ^ (-(3 / 2) : ℝ) :=
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (by positivity)
  rw [e3, ← sub_add_sub_cancel v (S t v₀)]
  refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
  have q1 := mul_nonneg (mul_nonneg hC₂.le p1) hM
  have q2 := mul_nonneg (mul_nonneg hC₁.le p2) hM
  linear_combination q1 + q2

/-- The bound for one smooth solenoidal field, time zero included. -/
theorem pulse_data_smooth : ∃ C : ℝ, 0 < C ∧ ∀ {CS : ℝ} {D : Set E} {vel S N K}
    (_ : IsStokesFlow CS D vel S N K) {CA : ℝ} {f : E → E} {A : ℝ → E → E} (_ : 0 ≤ CA)
    (_ : ∀ x, divg f x = 0) (_ : IsHeatPotential CA f A) {y : E} {ρ : ℝ}
    (_ : 0 < ρ) (_ : closedBall y (3 * ρ) ⊆ D) (_ : tsupport f ⊆ closedBall y ρ) {t : ℝ}
    (_ : t ∈ Icc (0 : ℝ) 1) (v k : Xs D), ⇑(k : L2G) =ᵐ[volume] grad f →
    ⇑(v : L2G) =ᵐ[volume] grad (pulse_V (A t) y ρ) →
    ‖v - S t k‖ ≤ C * (ρ ^ (-(7 / 2) : ℝ) + ρ ^ (-(5 / 2) : ℝ)) * (CA * ∫ z, ‖f z‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := pulse_path
  obtain ⟨C₂, hC₂, h₂⟩ := pulse_init_grad
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro CS D vel S N K h CA f A hCA hdiv hA y ρ hρ hD hf t ht v k hk hv
  have hM : 0 ≤ CA * ∫ z, ‖f z‖ := mul_nonneg hCA (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨v₀, hv₀⟩ := pulse_exists_Xs (pulse_V_test (hA.smooth 0 le_rfl) hρ hD)
  have e1 := h₁ h hCA hA hρ hD hf ht v₀ v hv₀ hv
  have e2 := h₂ hCA hA hdiv hρ hf v₀ k hv₀ hk
  have e3 : ‖S t v₀ - S t k‖ ≤ ‖(v₀ : L2G) - k‖ := by
    rw [← map_sub]
    refine ((S t).le_opNorm _).trans ?_
    calc _ ≤ 1 * ‖v₀ - k‖ := by gcongr; exact h.S_norm t ht.1
      _ = _ := by rw [one_mul]; rfl
  have p1 : 0 ≤ ρ ^ (-(7 / 2) : ℝ) := by positivity
  have p2 : 0 ≤ ρ ^ (-(5 / 2) : ℝ) := by positivity
  rw [← sub_add_sub_cancel v (S t v₀)]
  refine (norm_add_le _ _).trans ((add_le_add e1 (e3.trans e2)).trans ?_)
  have q1 := mul_nonneg (mul_nonneg hC₂.le p1) hM
  have q2 := mul_nonneg (mul_nonneg hC₁.le p2) hM
  linear_combination q1 + q2

theorem pulse_test_univ {D : Set E} {φ : E → E} (h : IsTestField D φ) : IsTestField univ φ :=
  ⟨h.smooth, h.compact, subset_univ _, h.div_free⟩

/-- If the fields localized at large radii approach an element `w` of the energy space, then `w`
agrees almost everywhere with the field localized at radius `R` on the ball of radius `2R`. -/
theorem pulse_agree {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {D : Set E} {u : E → E}
    (hu : ContDiff ℝ ∞ u) {y : E} {R : ℝ} (hR : 0 < R) (hD : closedBall y (3 * R) ⊆ D) (w : Xs univ)
    (hw : ∀ ε > 0, ∃ ρ, R ≤ ρ ∧ ∀ v : Xs univ, ⇑(v : L2G) =ᵐ[volume] grad (pulse_V u y ρ) →
      ‖v - w‖ ≤ ε) (v : Xs D) (hv : ⇑(v : L2G) =ᵐ[volume] grad (pulse_V u y R)) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ ball y (2 * R) →
      (v : L2G) x = (w : L2G) x ∧ vel v x = vel w x := by
  set B := ball y (2 * R)
  have hB : MeasurableSet B := measurableSet_ball
  have hres : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
      (g : Lp F p (volume : Measure E)), ‖pulse_res p B g‖ ≤ ‖g‖ :=
    fun g => norm_Lp_toLp_restrict_le B g
  have hvv : ⇑(vel v) =ᵐ[volume] pulse_V u y R :=
    hvel.1 _ (pulse_test_univ (pulse_V_test hu hR hD)) _ hv
  have key : ∀ ε > 0, ‖pulse_res 2 B (v : L2G) - pulse_res 2 B (w : L2G)‖ ≤ ε ∧
      ‖pulse_res 6 B (vel v) - pulse_res 6 B (vel w)‖ ≤ ‖vel‖ * ε := by
    intro ε hε
    obtain ⟨ρ, hρR, hρ⟩ := hw ε hε
    have hρ0 : 0 < ρ := hR.trans_le hρR
    have ht := pulse_V_test hu hρ0 (subset_univ (closedBall y (3 * ρ)))
    obtain ⟨z, hz⟩ := pulse_exists_Xs ht
    have hzw : ‖(z : L2G) - w‖ ≤ ε := hρ z hz
    have hloc : ∀ x ∈ B, pulse_V u y R =ᶠ[𝓝 x] pulse_V u y ρ := by
      intro x hx
      have hx' : ‖x - y‖ < 2 * R := by rw [← dist_eq_norm]; exact hx
      exact (pulse_V_inner u hx').trans (pulse_V_inner u (hx'.trans_le (by linarith))).symm
    have e1 : pulse_res 2 B (v : L2G) = pulse_res 2 B (z : L2G) := by
      rw [pulse_res_eq hB]
      filter_upwards [hv, hz] with x h1 h2 hx
      rw [h1, h2, pulse_grad_congr (hloc x hx)]
    have e2 : pulse_res 6 B (vel v) = pulse_res 6 B (vel z) := by
      rw [pulse_res_eq hB]
      filter_upwards [hvv, hvel.1 _ ht _ hz] with x h1 h2 hx
      rw [h1, h2, (hloc x hx).eq_of_nhds]
    constructor
    · rw [e1, ← map_sub]
      exact (hres _).trans hzw
    · rw [e2, ← map_sub, ← map_sub]
      refine (hres _).trans ((vel.le_opNorm _).trans ?_)
      gcongr
  have k1 : pulse_res 2 B (v : L2G) = pulse_res 2 B (w : L2G) := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    rw [dist_eq_norm]
    exact (key ε hε).1
  have k2 : pulse_res 6 B (vel v) = pulse_res 6 B (vel w) := by
    refine eq_of_forall_dist_le fun ε hε => ?_
    rw [dist_eq_norm]
    refine (key (ε / (‖vel‖ + 1)) (by positivity)).2.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg vel]
  rw [pulse_res_eq hB] at k1 k2
  filter_upwards [k1, k2] with x h1 h2 hx
  exact ⟨h1 hx, h2 hx⟩

end NoSlip
