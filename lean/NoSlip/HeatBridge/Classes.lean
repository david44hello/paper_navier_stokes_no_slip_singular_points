-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatPotential

/-!
# Classes of continuous fields in the Lebesgue spaces

Norm bounds for classes of fields with bounded support or with decay, and continuity and
differentiability in time of the class of a field that is jointly continuous and supported in
a fixed ball.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

section general

variable {F : Type} [NormedAddCommGroup F]

/-- The square root of the volume of the ball of radius `r`. -/
def bridge_volK (r : ℝ) : ℝ := ((volume (closedBall (0 : E) r)) ^ (1 / 2 : ℝ)).toReal

theorem bridge_volK_nonneg (r : ℝ) : 0 ≤ bridge_volK r := ENNReal.toReal_nonneg

/-- The norm of the class of a bounded field with support in a ball. -/
theorem bridge_norm_le_of_ball {f : Lp F 2 (volume : Measure E)} {φ : E → F}
    (hf : ⇑f =ᵐ[volume] φ) {M r : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖φ x‖ ≤ M)
    (hs : ∀ x, r < ‖x‖ → φ x = 0) : ‖f‖ ≤ M * bridge_volK r := by
  have hsupp : Function.support φ ⊆ closedBall (0 : E) r := fun x hx => by
    by_contra hc
    exact hx (hs x (by simpa using hc))
  have hvol : volume (closedBall (0 : E) r) ≠ ⊤ := measure_closedBall_lt_top.ne
  rw [Lp.norm_def, eLpNorm_congr_ae hf, ← eLpNorm_restrict_eq_of_support_subset
    ((Lp.aestronglyMeasurable f).congr hf) hsupp]
  have h1 := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict (closedBall (0 : E) r))
    (f := φ) ((Lp.aestronglyMeasurable f).congr hf).restrict (Eventually.of_forall hb)
  have h2 : (volume (closedBall (0 : E) r)) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol
  have h3 : eLpNorm φ 2 (volume.restrict (closedBall (0 : E) r))
      ≤ (volume (closedBall (0 : E) r)) ^ (1 / 2 : ℝ) * ENNReal.ofReal M := by
    simpa using h1
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top h2 ENNReal.ofReal_ne_top) h3).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, mul_comm]
  rfl

/-- A continuous field that vanishes outside a ball is in every Lebesgue space. -/
theorem bridge_memLp_of_ball {φ : E → F} (hc : Continuous φ) {r : ℝ}
    (hs : ∀ x, r < ‖x‖ → φ x = 0) (p : ℝ≥0∞) : MemLp φ p volume := by
  refine hc.memLp_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 r) ?_)
  intro x hx
  exact hs x (by simpa using hx)

/-- The class of a square integrable field, zero if the field is not square integrable. -/
def bridge_cls (φ : E → F) : Lp F 2 (volume : Measure E) :=
  open Classical in if h : MemLp φ 2 volume then h.toLp φ else 0

theorem bridge_cls_coe {φ : E → F} (h : MemLp φ 2 volume) : ⇑(bridge_cls φ) =ᵐ[volume] φ := by
  rw [bridge_cls, dite_eq_left h]; exact h.coeFn_toLp

/-- A jointly continuous field with supports in a fixed ball is continuous in time, uniformly
in space. -/
theorem bridge_uniform {b r : ℝ} {Φ : ℝ → E → F}
    (hc : ContinuousOn (fun z : ℝ × E => Φ z.1 z.2) (Icc 0 b ×ˢ univ))
    (hs : ∀ t ∈ Icc 0 b, ∀ x, r < ‖x‖ → Φ t x = 0) {t : ℝ} (ht : t ∈ Icc 0 b) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ s ∈ Icc 0 b, |s - t| < δ → ∀ x, ‖Φ s x - Φ t x‖ ≤ ε := by
  have hu := ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod
    (isCompact_closedBall (0 : E) r)).uniformContinuousOn_of_continuous
    (hc.mono (Set.prod_mono (Subset.refl _) (subset_univ _)))
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ, hδ, fun s hs' hst x => ?_⟩
  by_cases hx : r < ‖x‖
  · rw [hs s hs' x hx, hs t ht x hx]; simpa using hε.le
  · have hx' : x ∈ closedBall (0 : E) r := by simpa using not_lt.1 hx
    have := h (s, x) ⟨hs', hx'⟩ (t, x) ⟨ht, hx'⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hst)
    rw [← dist_eq_norm]; exact this.le

theorem bridge_slice {b : ℝ} {Φ : ℝ → E → F}
    (hc : ContinuousOn (fun z : ℝ × E => Φ z.1 z.2) (Icc 0 b ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Icc 0 b) : Continuous (Φ t) := by
  rw [← continuousOn_univ]
  exact hc.comp (f := fun x => ((t, x) : ℝ × E)) (by fun_prop) fun x _ => ⟨ht, mem_univ _⟩

/-- The class of a jointly continuous field with supports in a fixed ball is a continuous
path in `L²`. -/
theorem bridge_cls_continuousOn {b r : ℝ} {Φ : ℝ → E → F}
    (hc : ContinuousOn (fun z : ℝ × E => Φ z.1 z.2) (Icc 0 b ×ˢ univ))
    (hs : ∀ t ∈ Icc 0 b, ∀ x, r < ‖x‖ → Φ t x = 0) :
    ContinuousOn (fun t => bridge_cls (Φ t)) (Icc 0 b) := by
  have hm : ∀ t ∈ Icc 0 b, MemLp (Φ t) 2 volume := fun t ht =>
    bridge_memLp_of_ball (bridge_slice hc ht) (hs t ht) 2
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hK : 0 < bridge_volK r + 1 := by linarith [bridge_volK_nonneg r]
  obtain ⟨δ, hδ, h⟩ := bridge_uniform hc hs ht (ε := ε / 2 / (bridge_volK r + 1)) (by positivity)
  refine ⟨δ, hδ, fun s hs' hst => ?_⟩
  rw [dist_eq_norm]
  have h1 : ⇑(bridge_cls (Φ s) - bridge_cls (Φ t)) =ᵐ[volume] fun x => Φ s x - Φ t x := by
    filter_upwards [Lp.coeFn_sub (bridge_cls (Φ s)) (bridge_cls (Φ t)),
      bridge_cls_coe (hm s hs'), bridge_cls_coe (hm t ht)] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  refine (bridge_norm_le_of_ball h1 (r := r) (by positivity)
    (h s hs' (by simpa [Real.dist_eq] using hst)) fun x hx => ?_).trans_lt ?_
  · rw [hs s hs' x hx, hs t ht x hx, sub_zero]
  · have h4 : ε / 2 / (bridge_volK r + 1) * bridge_volK r
        ≤ ε / 2 / (bridge_volK r + 1) * (bridge_volK r + 1) := by gcongr; linarith
    rw [div_mul_cancel₀ _ hK.ne'] at h4
    linarith

/-- The class of a field with a jointly continuous time derivative, with supports in a fixed
ball, is differentiable in time in `L²`. -/
theorem bridge_cls_hasDeriv [NormedSpace ℝ F] {b r : ℝ} {Φ Φ' : ℝ → E → F}
    (hc : ContinuousOn (fun z : ℝ × E => Φ z.1 z.2) (Icc 0 b ×ˢ univ))
    (hc' : ContinuousOn (fun z : ℝ × E => Φ' z.1 z.2) (Icc 0 b ×ˢ univ))
    (hs : ∀ t ∈ Icc 0 b, ∀ x, r < ‖x‖ → Φ t x = 0)
    (hs' : ∀ t ∈ Icc 0 b, ∀ x, r < ‖x‖ → Φ' t x = 0)
    (hd : ∀ t ∈ Icc 0 b, ∀ x, HasDerivWithinAt (fun s => Φ s x) (Φ' t x) (Icc 0 b) t) :
    ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun t => bridge_cls (Φ t)) (bridge_cls (Φ' t))
      (Icc 0 b) t := by
  intro t ht
  have hm : ∀ t ∈ Icc 0 b, MemLp (Φ t) 2 volume := fun t ht =>
    bridge_memLp_of_ball (bridge_slice hc ht) (hs t ht) 2
  have hm' : ∀ t ∈ Icc 0 b, MemLp (Φ' t) 2 volume := fun t ht =>
    bridge_memLp_of_ball (bridge_slice hc' ht) (hs' t ht) 2
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hK : 0 < bridge_volK r + 1 := by linarith [bridge_volK_nonneg r]
  obtain ⟨δ, hδ, h⟩ := bridge_uniform hc' hs' ht (ε := ε / (bridge_volK r + 1)) (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ)]
    with s hsI hsδ
  have hsub : uIcc t s ⊆ Icc 0 b := (convex_Icc (0 : ℝ) b).ordConnected.uIcc_subset ht hsI
  have hpt : ∀ x, ‖Φ s x - Φ t x - (s - t) • Φ' t x‖ ≤ ε / (bridge_volK r + 1) * ‖s - t‖ := by
    intro x
    have h1 : ∀ q ∈ uIcc t s, HasDerivWithinAt (fun q => Φ q x - (q - t) • Φ' t x)
        (Φ' q x - Φ' t x) (uIcc t s) q := by
      intro q hq
      have h2 := ((hasDerivWithinAt_id q (uIcc t s)).sub_const t).smul_const (Φ' t x)
      rw [one_smul] at h2
      exact ((hd q (hsub hq) x).mono hsub).sub h2
    have h3 := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le h1
      (C := ε / (bridge_volK r + 1)) (fun q hq => h q (hsub hq) (by
        have h4 : |q - t| ≤ |s - t| := abs_sub_left_of_mem_uIcc hq
        exact h4.trans_lt (by simpa [Real.dist_eq] using hsδ)) x) left_mem_uIcc right_mem_uIcc
    have h5 : Φ s x - Φ t x - (s - t) • Φ' t x
        = Φ s x - (s - t) • Φ' t x - (Φ t x - (t - t) • Φ' t x) := by
      rw [sub_self, zero_smul, sub_zero]; abel
    rw [h5]; exact h3
  have h1 : ⇑(bridge_cls (Φ s) - bridge_cls (Φ t) - (s - t) • bridge_cls (Φ' t))
      =ᵐ[volume] fun x => Φ s x - Φ t x - (s - t) • Φ' t x := by
    filter_upwards [Lp.coeFn_sub (bridge_cls (Φ s) - bridge_cls (Φ t))
      ((s - t) • bridge_cls (Φ' t)), Lp.coeFn_sub (bridge_cls (Φ s)) (bridge_cls (Φ t)),
      Lp.coeFn_smul (s - t) (bridge_cls (Φ' t)),
      bridge_cls_coe (hm s hsI), bridge_cls_coe (hm t ht), bridge_cls_coe (hm' t ht)]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, Pi.smul_apply, h4, h5, h6]
  refine (bridge_norm_le_of_ball h1 (r := r) (by positivity) hpt fun x hx => ?_).trans ?_
  · rw [hs s hsI x hx, hs t ht x hx, hs' t ht x hx]; simp
  · have h4 : ε / (bridge_volK r + 1) * bridge_volK r
        ≤ ε / (bridge_volK r + 1) * (bridge_volK r + 1) := by gcongr; linarith
    rw [div_mul_cancel₀ _ hK.ne'] at h4
    calc ε / (bridge_volK r + 1) * ‖s - t‖ * bridge_volK r
        = ε / (bridge_volK r + 1) * bridge_volK r * ‖s - t‖ := by ring
      _ ≤ ε * ‖s - t‖ := by gcongr

/-- A continuous field that decays like the inverse third power of the distance is in the
Lebesgue space with finite exponent `p > 1`. -/
theorem bridge_memLp_of_decay {u : E → F} (hu : Continuous u) {M r : ℝ} (hr : 0 < r)
    (h : ∀ x, r ≤ ‖x‖ → ‖u x‖ ≤ M * ‖x‖⁻¹ ^ 3) {p : ℝ≥0∞} (hp : 1 < p.toReal) :
    MemLp u p volume := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp; linarith
  have hpt : p ≠ ⊤ := by rintro rfl; simp at hp; linarith
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) r).exists_bound_of_continuousOn hu.continuousOn
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 (by simp [hr.le]))
  set C : ℝ := M₁ * (1 + r) ^ 3 + |M| * (r⁻¹ + 1) ^ 3 with hC
  have hC0 : 0 ≤ C := by positivity
  have hb : ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖) ^ (-3 : ℝ) := by
    intro x
    have hx0 : 0 < 1 + ‖x‖ := by positivity
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases hx : ‖x‖ ≤ r
    · have h1 := hM₁ x (by simpa using hx)
      calc ‖u x‖ * (1 + ‖x‖) ^ 3 ≤ M₁ * (1 + r) ^ 3 := by gcongr
        _ ≤ C := by rw [hC]; linarith [show 0 ≤ |M| * (r⁻¹ + 1) ^ 3 by positivity]
    · have hx1 : 0 < ‖x‖ := hr.trans (not_le.1 hx)
      have h1 := h x (not_le.1 hx).le
      have h2 : ‖x‖⁻¹ * (1 + ‖x‖) ≤ r⁻¹ + 1 := by
        rw [mul_add, inv_mul_cancel₀ hx1.ne', mul_one]
        gcongr
        exact (not_le.1 hx).le
      calc ‖u x‖ * (1 + ‖x‖) ^ 3 ≤ |M| * ‖x‖⁻¹ ^ 3 * (1 + ‖x‖) ^ 3 := by
            gcongr
            exact h1.trans (by gcongr; exact le_abs_self M)
        _ = |M| * (‖x‖⁻¹ * (1 + ‖x‖)) ^ 3 := by ring
        _ ≤ |M| * (r⁻¹ + 1) ^ 3 := by gcongr
        _ ≤ C := by rw [hC]; linarith [show 0 ≤ M₁ * (1 + r) ^ 3 by positivity]
  rw [← integrable_norm_rpow_iff hu.aestronglyMeasurable hp0 hpt]
  have hi : Integrable (fun x : E => (1 + ‖x‖) ^ (-(3 * p.toReal))) volume :=
    integrable_one_add_norm (by simp; linarith)
  refine (hi.const_mul (C ^ p.toReal)).mono'
    (hu.norm.rpow_const fun x => Or.inr (by linarith)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hx0 : 0 < 1 + ‖x‖ := by positivity
  calc ‖u x‖ ^ p.toReal ≤ (C * (1 + ‖x‖) ^ (-3 : ℝ)) ^ p.toReal :=
        Real.rpow_le_rpow (norm_nonneg _) (hb x) (by linarith)
    _ = C ^ p.toReal * (1 + ‖x‖) ^ (-(3 * p.toReal)) := by
        rw [Real.mul_rpow hC0 (by positivity), ← Real.rpow_mul hx0.le]; ring_nf

end general

/-- The constant in the tail bound. -/
def bridge_tailK : ℝ := √(2 ^ 5 * ∫ x : E, (1 + ‖x‖) ^ (-5 : ℝ))

/-- The norm of the class of a field that vanishes in the ball of radius `ρ` and decays like
the inverse third power of the distance outside. -/
theorem bridge_norm_le_of_tail {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : Lp F 2 (volume : Measure E)} {φ : E → F}
    (hf : ⇑f =ᵐ[volume] φ) {M ρ : ℝ} (hρ : 1 ≤ ρ) (hM : 0 ≤ M)
    (hd : ∀ x, ρ ≤ ‖x‖ → ‖φ x‖ ≤ M * ‖x‖⁻¹ ^ 3) (h0 : ∀ x, ‖x‖ < ρ → φ x = 0) :
    ‖f‖ ≤ M * (bridge_tailK * (√ρ)⁻¹) := by
  have hρ0 : 0 < ρ := by linarith
  have hi : Integrable (fun x : E => (1 + ‖x‖) ^ (-5 : ℝ)) volume :=
    integrable_one_add_norm (by simp; norm_num)
  have hJ : 0 ≤ ∫ x : E, (1 + ‖x‖) ^ (-5 : ℝ) := integral_nonneg fun x => by positivity
  have h1 : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
  have h2 : ‖f‖ ^ 2 ≤ ∫ x : E, M ^ 2 * ρ⁻¹ * 2 ^ 5 * (1 + ‖x‖) ^ (-5 : ℝ) := by
    rw [h1]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg ‖f x‖)
      (hi.const_mul _) ?_
    filter_upwards [hf] with x hx
    simp only [hx]
    have hx0 : 0 < 1 + ‖x‖ := by positivity
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    by_cases hx1 : ‖x‖ < ρ
    · rw [h0 x hx1, norm_zero, zero_pow two_ne_zero]; positivity
    · have hx2 : ρ ≤ ‖x‖ := not_lt.1 hx1
      have hx3 : 0 < ‖x‖ := hρ0.trans_le hx2
      have h4 : ‖x‖⁻¹ ≤ 2 * (1 + ‖x‖)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hx3 hx0]; linarith
      have h5 : ‖x‖⁻¹ ≤ ρ⁻¹ := by gcongr
      calc ‖φ x‖ ^ 2 ≤ (M * ‖x‖⁻¹ ^ 3) ^ 2 := by gcongr; exact hd x hx2
        _ = M ^ 2 * (‖x‖⁻¹ * ‖x‖⁻¹ ^ 5) := by ring
        _ ≤ M ^ 2 * (ρ⁻¹ * (2 * (1 + ‖x‖)⁻¹) ^ 5) := by gcongr
        _ = M ^ 2 * ρ⁻¹ * 2 ^ 5 * ((1 + ‖x‖) ^ 5)⁻¹ := by rw [mul_pow, inv_pow]; ring
  rw [integral_const_mul] at h2
  have h3 : (M * (bridge_tailK * (√ρ)⁻¹)) ^ 2
      = M ^ 2 * ρ⁻¹ * 2 ^ 5 * ∫ x : E, (1 + ‖x‖) ^ (-5 : ℝ) := by
    rw [mul_pow, mul_pow, bridge_tailK, Real.sq_sqrt (by positivity), inv_pow,
      Real.sq_sqrt hρ0.le]
    ring
  rw [← h3] at h2
  exact le_of_sq_le_sq h2 (by unfold bridge_tailK; positivity)

end NoSlip
