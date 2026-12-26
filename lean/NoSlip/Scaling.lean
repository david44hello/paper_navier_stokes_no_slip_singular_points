-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Return to physical variables (Section 5)

The dilation that takes viscosity one and final time one to viscosity `ν` and final time `T`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-! ### Dilations of three-space -/

/-- The dilation by a nonzero factor as a homeomorphism. -/
def scaling_homeo {a : ℝ} (ha : a ≠ 0) : E ≃ₜ E := Homeomorph.smulOfNeZero a ha

/-- The closure of a dilated set. -/
theorem scaling_closure {a : ℝ} (ha : a ≠ 0) (Ω : Set E) :
    closure ((fun x : E => a • x) ⁻¹' Ω) = (fun x : E => a • x) ⁻¹' closure Ω :=
  ((scaling_homeo ha).preimage_closure Ω).symm

/-- The boundary of a dilated set. -/
theorem scaling_frontier {a : ℝ} (ha : a ≠ 0) (Ω : Set E) :
    frontier ((fun x : E => a • x) ⁻¹' Ω) = (fun x : E => a • x) ⁻¹' frontier Ω :=
  ((scaling_homeo ha).preimage_frontier Ω).symm

/-- The preimage under a dilation is the image under the inverse dilation. -/
theorem scaling_preimage_eq_image {a : ℝ} (ha : a ≠ 0) (Ω : Set E) :
    (fun x : E => a • x) ⁻¹' Ω = (fun x : E => a⁻¹ • x) '' Ω := by
  ext x
  constructor
  · intro hx
    exact ⟨a • x, hx, by simp [smul_smul, inv_mul_cancel₀ ha]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [smul_smul, mul_inv_cancel₀ ha] using hy

/-- A dilation followed by its inverse gives back the set. -/
theorem scaling_preimage_preimage {a : ℝ} (ha : a ≠ 0) (Ω : Set E) :
    (fun x : E => a⁻¹ • x) ⁻¹' ((fun x : E => a • x) ⁻¹' Ω) = Ω := by
  ext x
  simp [smul_smul, mul_inv_cancel₀ ha]

/-! ### Derivatives of a dilated field

These hold at every point, also where the field is not differentiable. -/

/-- The derivative of a dilated map. -/
theorem scaling_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c a : ℝ)
    (f : E → F) (x : E) :
    fderiv ℝ (fun y => c • f (a • y)) x = (c * a) • fderiv ℝ f (a • x) := by
  have h1 : fderiv ℝ (fun y => c • f (a • y)) x = c • fderiv ℝ (fun y => f (a • y)) x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun y => f (a • y)) c) x
  rw [h1, fderiv_comp_smul, smul_smul]

/-- The gradient of a dilated vector field. -/
theorem scaling_grad (c a : ℝ) (f : E → E) (x : E) :
    grad (fun y => c • f (a • y)) x = (c * a) • grad f (a • x) := by
  ext i j
  simp [grad, scaling_fderiv]

/-- The divergence of a dilated vector field. -/
theorem scaling_divg (c a : ℝ) (f : E → E) (x : E) :
    divg (fun y => c • f (a • y)) x = (c * a) * divg f (a • x) := by
  simp [divg, scaling_fderiv, Finset.mul_sum]

/-- The Laplacian of a dilated vector field has two factors `a`. -/
theorem scaling_lap (c a : ℝ) (f : E → E) (x : E) :
    lap (fun y => c • f (a • y)) x = (c * a * a) • lap f (a • x) := by
  unfold lap
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun y => fderiv ℝ (fun z => c • f (a • z)) y (ee i))
      = fun y => (c * a) • (fun w => fderiv ℝ f w (ee i)) (a • y) := by
    funext y
    simp [scaling_fderiv]
  rw [h, scaling_fderiv (c * a) a (fun w => fderiv ℝ f w (ee i)) x]
  rfl

/-- The transport term of a dilated vector field. -/
theorem scaling_adv (c a : ℝ) (f : E → E) (x : E) :
    adv (fun y => c • f (a • y)) (fun y => c • f (a • y)) x = (c * a * c) • adv f f (a • x) := by
  simp only [adv, scaling_fderiv, _root_.smul_apply, map_smul, smul_smul]
  congr 1
  ring

/-- The gradient of a dilated scalar function. -/
theorem scaling_gradient (c a : ℝ) (q : E → ℝ) (x : E) :
    gradient (fun y => c * q (a • y)) x = (c * a) • gradient q (a • x) := by
  have h := scaling_fderiv c a q x
  simp only [smul_eq_mul] at h
  simp [gradient, h]

/-- The time derivative after a dilation of time. -/
theorem scaling_deriv (c b : ℝ) (f : ℝ → E) (t : ℝ) :
    deriv (fun s => c • f (b * s)) t = (c * b) • deriv f (b * t) := by
  have h1 : deriv (fun s => c • f (b * s)) t = c • deriv (fun s => f (b * s)) t :=
    deriv_const_smul_field c (fun s => f (b * s))
  rw [h1, deriv_comp_mul_left, smul_smul]

/-! ### The change of variables -/

/-- The change of variables `y = a x` in the lower integral, in dimension three. The function
need not be measurable. -/
theorem scaling_lintegral {a : ℝ} (ha : 0 < a) (Ω : Set E) (F : E → ℝ≥0∞) :
    ∫⁻ x in (fun x : E => a • x) ⁻¹' Ω, F (a • x)
      = ENNReal.ofReal ((a ^ 3)⁻¹) * ∫⁻ y in Ω, F y := by
  have hemb : MeasurableEmbedding (fun x : E => a • x) :=
    (scaling_homeo ha.ne').measurableEmbedding
  have hmap := Measure.map_addHaar_smul (volume : Measure E) ha.ne'
  have hfin : Module.finrank ℝ E = 3 := by simp
  rw [hfin, abs_of_pos (by positivity)] at hmap
  have hmap' : Measure.map (fun x : E => a • x) volume
      = ENNReal.ofReal ((a ^ 3)⁻¹) • (volume : Measure E) := hmap
  rw [← hemb.lintegral_map, ← hemb.restrict_map, hmap', Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul]

/-- The square integral of the gradient of a dilated vector field. -/
theorem scaling_gradSq {a : ℝ} (ha : 0 < a) (c : ℝ) (Ω : Set E) (f : E → E) :
    gradSq ((fun x : E => a • x) ⁻¹' Ω) (fun y => c • f (a • y))
      = ENNReal.ofReal ((c * a) ^ 2 * (a ^ 3)⁻¹) * gradSq Ω f := by
  unfold gradSq
  have h : ∀ x : E, ‖grad (fun y => c • f (a • y)) x‖ₑ ^ 2
      = (fun y => ENNReal.ofReal ((c * a) ^ 2) * ‖grad f y‖ₑ ^ 2) (a • x) := by
    intro x
    simp only [scaling_grad, eNorm_smul, mul_pow]
    congr 1
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow]
  simp only [h]
  rw [scaling_lintegral ha Ω (fun y => ENNReal.ofReal ((c * a) ^ 2) * ‖grad f y‖ₑ ^ 2),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_comm ((a ^ 3)⁻¹)]

/-! ### Dilation of a solution -/

/-- The dilation by `a` in space and by `b` in time of a solution. The amplitude is `c = b / a`,
the viscosity becomes `ν b / a²` and the final time becomes `T / b`. -/
theorem scaling_solution {Ω : Set E} {ν T ν' T' a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c * a = b) (hν : ν' * a ^ 2 = ν * b) (hT : b * T' = T) {u₀ : E → E}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : IsNoSlipSolution ν T Ω u₀ u p) :
    IsNoSlipSolution ν' T' ((fun x : E => a • x) ⁻¹' Ω) (fun x => c • u₀ (a • x))
      (fun t x => c • u (b * t) (a • x)) (fun t x => c ^ 2 * p (b * t) (a • x)) := by
  have hIoo : ∀ {t}, t ∈ Ioo 0 T' → b * t ∈ Ioo 0 T := by
    rintro t ⟨h0, h1⟩
    exact ⟨mul_pos hb h0, hT ▸ mul_lt_mul_of_pos_left h1 hb⟩
  have hIco : ∀ {t}, t ∈ Ico 0 T' → b * t ∈ Ico 0 T := by
    rintro t ⟨h0, h1⟩
    exact ⟨mul_nonneg hb.le h0, hT ▸ mul_lt_mul_of_pos_left h1 hb⟩
  have hΦ : ContDiff ℝ ∞ (fun z : ℝ × E => ((b * z.1, a • z.2) : ℝ × E)) := by fun_prop
  have hmaps : MapsTo (fun z : ℝ × E => ((b * z.1, a • z.2) : ℝ × E))
      (Ioo 0 T' ×ˢ closure ((fun x : E => a • x) ⁻¹' Ω)) (Ioo 0 T ×ˢ closure Ω) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [scaling_closure ha.ne'] at hx
    exact ⟨hIoo ht, hx⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h.smooth_u.comp hΦ.contDiffOn hmaps).const_smul c
  · exact contDiffOn_const.mul (h.smooth_p.comp hΦ.contDiffOn hmaps)
  · intro t ht x hx
    have hm := h.momentum (b * t) (hIoo ht) (a • x) hx
    rw [scaling_deriv c b (fun s => u s (a • x)) t, scaling_adv, scaling_lap,
      scaling_gradient (c ^ 2) a (p (b * t)) x, smul_smul]
    have e1 : c * a * c = c * b := by rw [hc]; ring
    have e2 : ν' * (c * a * a) = c * b * ν := by
      calc ν' * (c * a * a) = c * (ν' * a ^ 2) := by ring
        _ = c * b * ν := by rw [hν]; ring
    have e3 : c ^ 2 * a = c * b := by rw [← hc]; ring
    rw [e1, e2, e3, mul_smul (c * b) ν, ← smul_add, ← smul_sub, ← smul_add, hm, smul_zero]
  · intro t ht x hx
    rw [scaling_divg, h.div_free (b * t) (hIoo ht) (a • x) hx, mul_zero]
  · intro t ht x hx
    rw [scaling_frontier ha.ne'] at hx
    simp only [h.no_slip (b * t) (hIco ht) (a • x) hx, smul_zero]
  · intro x hx
    rw [scaling_closure ha.ne'] at hx
    simp only [mul_zero, h.initial (a • x) hx]
  · intro t₀ ht₀
    have hlim := h.continuous_H1 (b * t₀) (hIco ht₀)
    have htime : Tendsto (fun t => b * t) (𝓝[Ico 0 T'] t₀) (𝓝[Ico 0 T] (b * t₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht => hIco ht)
    have hcomp := hlim.comp htime
    set K : ℝ≥0∞ := max (‖c‖ₑ ^ 2) (‖c * a‖ₑ ^ 2) with hK
    have hKtop : K ≠ ⊤ :=
      max_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.pow_ne_top eNorm_ne_top)
    set A : ℝ≥0∞ := ENNReal.ofReal ((a ^ 3)⁻¹) with hA
    have hup : Tendsto (fun t => A * (K * ∫⁻ x in Ω, ‖u (b * t) x - u (b * t₀) x‖ₑ ^ 2
        + ‖grad (u (b * t)) x - grad (u (b * t₀)) x‖ₑ ^ 2)) (𝓝[Ico 0 T'] t₀) (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := K) hcomp (Or.inr hKtop)
      have h2 := ENNReal.Tendsto.const_mul (a := A) h1 (Or.inr ENNReal.ofReal_ne_top)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => bot_le) fun t => ?_
    have hbound : ∀ x : E, ‖c • u (b * t) (a • x) - c • u (b * t₀) (a • x)‖ₑ ^ 2
        + ‖grad (fun y => c • u (b * t) (a • y)) x
            - grad (fun y => c • u (b * t₀) (a • y)) x‖ₑ ^ 2
        ≤ (fun y => K * (‖u (b * t) y - u (b * t₀) y‖ₑ ^ 2
          + ‖grad (u (b * t)) y - grad (u (b * t₀)) y‖ₑ ^ 2)) (a • x) := by
      intro x
      simp only [scaling_grad, ← smul_sub, eNorm_smul, mul_pow, mul_add]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc ∫⁻ x in (fun x : E => a • x) ⁻¹' Ω,
          ‖c • u (b * t) (a • x) - c • u (b * t₀) (a • x)‖ₑ ^ 2
          + ‖grad (fun y => c • u (b * t) (a • y)) x
            - grad (fun y => c • u (b * t₀) (a • y)) x‖ₑ ^ 2
        ≤ ∫⁻ x in (fun x : E => a • x) ⁻¹' Ω, (fun y => K * (‖u (b * t) y - u (b * t₀) y‖ₑ ^ 2
          + ‖grad (u (b * t)) y - grad (u (b * t₀)) y‖ₑ ^ 2)) (a • x) :=
          lintegral_mono hbound
      _ = _ := by
          rw [scaling_lintegral ha Ω (fun y => K * (‖u (b * t) y - u (b * t₀) y‖ₑ ^ 2
            + ‖grad (u (b * t)) y - grad (u (b * t₀)) y‖ₑ ^ 2)), lintegral_const_mul' _ _ hKtop]

/-- A point that is singular for the dilated field is singular for the field. The cylinder of
radius `r` contains the image of the cylinder of radius `r'` when `a r' ≤ r` and
`b r'² ≤ r²`. -/
theorem scaling_singular {Ω : Set E} {T T' a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hT : b * T' = T) {u : ℝ → E → E} {x : E}
    (h : IsSingularAt ((fun x : E => a • x) ⁻¹' Ω) T' (fun t x => c • u (b * t) (a • x)) x) :
    IsSingularAt Ω T u (a • x) := by
  intro r hr hrT hM
  obtain ⟨M, hM⟩ := hM
  have hsb : 0 < √b := Real.sqrt_pos.2 hb
  have hsT : √T = √b * √T' := by rw [← hT, Real.sqrt_mul hb.le]
  set r' : ℝ := min (r / √b) (r / a) with hr'
  have hr'pos : 0 < r' := lt_min (div_pos hr hsb) (div_pos hr ha)
  have h1 : √b * r' ≤ r := by
    calc √b * r' ≤ √b * (r / √b) := mul_le_mul_of_nonneg_left (min_le_left _ _) hsb.le
      _ = r := by field_simp
  have h2 : a * r' ≤ r := by
    calc a * r' ≤ a * (r / a) := mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
      _ = r := by field_simp
  have h3 : b * r' ^ 2 ≤ r ^ 2 := by
    calc b * r' ^ 2 = (√b * r') ^ 2 := by rw [mul_pow, Real.sq_sqrt hb.le]
      _ ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 : r' < √T' := by
    refine lt_of_mul_lt_mul_left (a := √b) ?_ hsb.le
    calc √b * r' ≤ r := h1
      _ < √T := hrT
      _ = √b * √T' := hsT
  refine h r' hr'pos h4 ⟨c * M, ?_⟩
  rintro t ⟨ht0, ht1⟩ y ⟨hyΩ, hyb⟩
  have htime : b * t ∈ Ioo (T - r ^ 2) T := by
    constructor
    · have := mul_lt_mul_of_pos_left ht0 hb
      rw [mul_sub, hT] at this
      linarith
    · exact hT ▸ mul_lt_mul_of_pos_left ht1 hb
  have hball : a • y ∈ ball (a • x) r := by
    rw [mem_ball, dist_smul₀, Real.norm_of_nonneg ha.le]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (mem_ball.1 hyb) ha) h2
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left (hM (b * t) htime (a • y) ⟨hyΩ, hball⟩) hc.le

/-- A dilated smooth bounded domain is a smooth bounded domain. -/
theorem domain_smul {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {c : ℝ} (hc : 0 < c) :
    IsSmoothBoundedDomain ((fun x => c • x) ⁻¹' Ω) := by
  have hcont : Continuous (fun x : E => c • x) := continuous_const_smul c
  refine ⟨hΩ.isOpen.preimage hcont, ?_, ?_, ?_⟩
  · rw [scaling_preimage_eq_image hc.ne']
    exact hΩ.isConnected.image _ (continuous_const_smul c⁻¹).continuousOn
  · rw [scaling_preimage_eq_image hc.ne']
    exact hΩ.isBounded.smul₀ c⁻¹
  · intro x hx
    rw [scaling_frontier hc.ne'] at hx
    obtain ⟨ρ, U, hU, hxU, hρ, hdρ, hΩU⟩ := hΩ.smooth_boundary (c • x) hx
    refine ⟨fun y => ρ (c • y), (fun y : E => c • y) ⁻¹' U, hU.preimage hcont, hxU,
      hρ.comp (contDiff_const_smul c), ?_, ?_⟩
    · rw [fderiv_comp_smul]
      exact smul_ne_zero hc.ne' hdρ
    · rw [← preimage_inter, hΩU]
      rfl

/-- The rescaled solution, its singular points and its gradient norm. -/
theorem solution_rescale {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {ν T l : ℝ} (hν : 0 < ν)
    (hT : 0 < T) (hl : l = √(ν * T)) {u₀ : E → E} {u : ℝ → E → E} {p : ℝ → E → ℝ}
    (h : IsNoSlipSolution 1 1 ((fun x => l • x) ⁻¹' Ω) u₀ u p) :
    IsNoSlipSolution ν T Ω (fun x => (ν / l) • u₀ (l⁻¹ • x))
        (fun t x => (ν / l) • u (t / T) (l⁻¹ • x)) (fun t x => (ν / l) ^ 2 * p (t / T) (l⁻¹ • x)) ∧
      (∀ x, IsSingularAt Ω T (fun t x => (ν / l) • u (t / T) (l⁻¹ • x)) x ↔
        IsSingularAt ((fun x => l • x) ⁻¹' Ω) 1 u (l⁻¹ • x)) ∧
      ∀ t, gradSq Ω ((fun t x => (ν / l) • u (t / T) (l⁻¹ • x)) t)
        = ENNReal.ofReal (ν ^ 2 / l) * gradSq ((fun x => l • x) ⁻¹' Ω) (u (t / T)) := by
  have hνT : 0 < ν * T := mul_pos hν hT
  have hl0 : 0 < l := hl ▸ Real.sqrt_pos.2 hνT
  have hl2 : l ^ 2 = ν * T := by rw [hl, Real.sq_sqrt hνT.le]
  have hdiv : ∀ t, t / T = T⁻¹ * t := fun t => by rw [div_eq_inv_mul]
  have hpre := scaling_preimage_preimage hl0.ne' Ω
  have hc : 0 < ν / l := div_pos hν hl0
  have hTi : 0 < T⁻¹ := inv_pos.2 hT
  have hli : 0 < l⁻¹ := inv_pos.2 hl0
  have hback : ∀ (t : ℝ) (x : E), (ν / l)⁻¹ • ((ν / l) • u (T⁻¹ * (T * t)) (l⁻¹ • (l • x)))
      = u t x := by
    intro t x
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hc.ne', inv_mul_cancel₀ hl0.ne', ← mul_assoc,
      inv_mul_cancel₀ hT.ne', one_smul, one_smul, one_mul]
  simp only [hdiv]
  refine ⟨?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun t => ?_⟩
  · have := scaling_solution (ν' := ν) (T' := T) (c := ν / l) hli hTi
      (by field_simp; linarith) (by field_simp; linarith) (inv_mul_cancel₀ hT.ne') h
    rwa [hpre] at this
  · refine scaling_singular (T' := T) (c := ν / l) hli hTi hc (inv_mul_cancel₀ hT.ne') ?_
    rwa [hpre]
  · have := scaling_singular (Ω := Ω) (T := T) (T' := 1) (a := l) (b := T) (c := (ν / l)⁻¹)
      (u := fun t x => (ν / l) • u (T⁻¹ * t) (l⁻¹ • x)) (x := l⁻¹ • x) hl0 hT (inv_pos.2 hc)
      (mul_one T) (by simpa only [hback] using hx)
    rwa [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul] at this
  · have := scaling_gradSq hli (ν / l) ((fun x : E => l • x) ⁻¹' Ω) (u (T⁻¹ * t))
    rw [hpre] at this
    rw [this]
    congr 2
    field_simp

/-- The inverse dilation of a solution, used for uniqueness. -/
theorem solution_unscale {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {ν T l : ℝ} (hν : 0 < ν)
    (hT : 0 < T) (hl : l = √(ν * T)) {u₀ : E → E} {u : ℝ → E → E} {p : ℝ → E → ℝ}
    (h : IsNoSlipSolution ν T Ω u₀ u p) :
    IsNoSlipSolution 1 1 ((fun x => l • x) ⁻¹' Ω) (fun x => (l / ν) • u₀ (l • x))
      (fun t x => (l / ν) • u (T * t) (l • x)) (fun t x => (l / ν) ^ 2 * p (T * t) (l • x)) := by
  have hνT : 0 < ν * T := mul_pos hν hT
  have hl0 : 0 < l := hl ▸ Real.sqrt_pos.2 hνT
  have hl2 : l ^ 2 = ν * T := by rw [hl, Real.sq_sqrt hνT.le]
  exact scaling_solution hl0 hT (by field_simp; linarith) (by linarith) (mul_one T) h

end NoSlip
