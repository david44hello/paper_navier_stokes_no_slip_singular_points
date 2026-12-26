-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Poincare
public import NoSlip.Wall.Estimate

/-!
# Boundary suitability and the scaled gradient integral
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace NoSlip

theorem wall_gradient_eq (q : E → ℝ) (x : E) :
    gradient q x = WithLp.toLp 2 fun i => fderiv ℝ q x (ee i) := by
  ext i
  have h : ⟪gradient q x, ee i⟫ = fderiv ℝ q x (ee i) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  change gradient q x i = fderiv ℝ q x (ee i)
  rw [← h, ee, EuclideanSpace.inner_single_right]
  simp

theorem wall_gradient_aemeasurable {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {p : ℝ → E → ℝ} (hp : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) : AEMeasurable (fun x => ‖gradient (p t) x‖ₑ) (volume.restrict Ω) := by
  let g : ℝ × E → E := fun z =>
    WithLp.toLp 2 fun i => wall_D a b Ω (fun z : ℝ × E => p z.1 z.2) (0, ee i) z
  have hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω) :=
    contDiffOn_piLp' 2 fun i => wall_D_contDiffOn hΩ hp _
  refine wall_aemeasurable hΩ hg ht fun x hx => ?_
  simp only [g, wall_gradient_eq, wall_D_space hΩ hp ht hx]

theorem wall_hess_aemeasurable {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {v : ℝ → E → E} (hv : ContDiffOn ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) : AEMeasurable (fun x => hessNorm (v t) x) (volume.restrict Ω) := by
  unfold hessNorm
  refine Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun j _ => ?_
  refine wall_aemeasurable hΩ (wall_D_contDiffOn hΩ (wall_D_contDiffOn hΩ hv (0, ee j))
    (0, ee i)) ht fun x hx => ?_
  rw [wall_D_space2 hΩ hv ht hx]

theorem wall_deriv_aemeasurable {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {v : ℝ → E → E} (hv : ContDiffOn ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) :
    AEMeasurable (fun x => ‖deriv (fun s => v s x) t‖ₑ) (volume.restrict Ω) := by
  refine wall_aemeasurable hΩ (wall_D_contDiffOn hΩ hv (1, 0)) ht fun x hx => ?_
  rw [← (wall_D_time hΩ hv ht hx).deriv]

/-- The mixed norm of the velocity and its derivatives is finite. -/
theorem wall_mixed_v {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a T : ℝ} (ha : a < 0)
    (hT : 0 < T) {v : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a T Ω v p) {C : ℝ}
    (hgrad : ∀ t ∈ Ioo 0 T, gradSq Ω (v t) ≤ ENNReal.ofReal (C * (T - t) ^ (-(1 / 2) : ℝ)))
    {M : ℝ≥0} (hM : ∀ t ∈ Ioo 0 T, ∫⁻ x in Ω, ‖v t x‖ₑ ^ 2 ≤ M)
    (hR : ∫⁻ t in Ioo 0 T, wall_R Ω v p t < ⊤) :
    mixedNorm T Ω (fun t x => ‖v t x‖ₑ + ‖grad (v t) x‖ₑ + hessNorm (v t) x
      + ‖deriv (fun s => v s x) t‖ₑ) < ⊤ := by
  have hvol := wall_volume_lt_top hΩ
  have hbound : ∀ t ∈ Ioo 0 T, (∫⁻ x in Ω, (‖v t x‖ₑ + ‖grad (v t) x‖ₑ + hessNorm (v t) x
      + ‖deriv (fun s => v s x) t‖ₑ) ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
      ≤ volume Ω ^ (1 / 3 : ℝ) * (8 * ((2 * volume Ω + M)
        + ENNReal.ofReal (C * (T - t) ^ (-(1 / 2) : ℝ)) + wall_R Ω v p t)) := by
    intro t ht
    have ht' : t ∈ Ioo a T := ⟨ha.trans ht.1, ht.2⟩
    have m1 : AEMeasurable (fun x => ‖v t x‖ₑ) (volume.restrict Ω) :=
      wall_aemeasurable hΩ h.smooth_u ht' fun x _ => rfl
    have m2 := wall_grad_aemeasurable hΩ h.smooth_u ht'
    have m3 := wall_hess_aemeasurable hΩ h.smooth_u ht'
    have m4 := wall_deriv_aemeasurable hΩ h.smooth_u ht'
    refine (wall_mixed_le (((m1.add m2).add m3).add m4)).trans ?_
    refine mul_le_mul_right ?_ _
    have hpt : ∀ x, (‖v t x‖ₑ + ‖grad (v t) x‖ₑ + hessNorm (v t) x
        + ‖deriv (fun s => v s x) t‖ₑ) ^ (3 / 2 : ℝ)
        ≤ 8 * ((2 + ‖v t x‖ₑ ^ 2) + ‖grad (v t) x‖ₑ ^ 2
          + (‖deriv (fun s => v s x) t‖ₑ ^ (3 / 2 : ℝ)
            + hessNorm (v t) x ^ (3 / 2 : ℝ) + ‖gradient (p t) x‖ₑ ^ (3 / 2 : ℝ))) := by
      intro x
      generalize ‖v t x‖ₑ = q1
      generalize ‖grad (v t) x‖ₑ = q2
      generalize hessNorm (v t) x = q3
      generalize ‖deriv (fun s => v s x) t‖ₑ = q4
      generalize ‖gradient (p t) x‖ₑ ^ (3 / 2 : ℝ) = q5
      have e1 := wall_add_rpow_le (q1 + q2 + q3) q4
      have e2 := wall_add_rpow_le (q1 + q2) q3
      have e3 := wall_add_rpow_le q1 q2
      have e4 := wall_rpow_le_one_add_sq q1
      have e5 := wall_rpow_le_one_add_sq q2
      generalize q3 ^ (3 / 2 : ℝ) = r3 at *
      generalize q4 ^ (3 / 2 : ℝ) = r4 at *
      calc (q1 + q2 + q3 + q4) ^ (3 / 2 : ℝ)
          ≤ 2 * (2 * (2 * ((1 + q1 ^ 2) + (1 + q2 ^ 2)) + r3) + r4) := by
            refine e1.trans ?_
            gcongr
            refine e2.trans ?_
            gcongr
            refine e3.trans ?_
            gcongr
        _ ≤ 2 * (2 * (2 * ((1 + q1 ^ 2) + (1 + q2 ^ 2)) + r3) + r4)
            + (4 * r3 + 6 * r4 + 8 * q5) := le_self_add
        _ = 8 * ((2 + q1 ^ 2) + q2 ^ 2 + (r4 + r3 + q5)) := by ring
    refine (lintegral_mono hpt).trans ?_
    have m5 : AEMeasurable (fun x => 2 + ‖v t x‖ₑ ^ 2 + ‖grad (v t) x‖ₑ ^ 2)
        (volume.restrict Ω) := (aemeasurable_const.add (m1.pow_const 2)).add (m2.pow_const 2)
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' m5,
      lintegral_add_right' _ (m2.pow_const 2), lintegral_add_left measurable_const]
    refine mul_le_mul_right (add_le_add (add_le_add ?_ (hgrad t ht)) le_rfl) _
    refine add_le_add ?_ (hM t ht)
    simp
  refine (setLIntegral_mono' measurableSet_Ioo hbound).trans_lt ?_
  have hc : volume Ω ^ (1 / 3 : ℝ) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hvol.ne
  have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (C * (T - t) ^ (-(1 / 2) : ℝ)) := by
    fun_prop
  have hmeas' : Measurable fun t : ℝ => (2 * volume Ω + M)
      + ENNReal.ofReal (C * (T - t) ^ (-(1 / 2) : ℝ)) := measurable_const.add hmeas
  rw [lintegral_const_mul' _ _ hc.ne, lintegral_const_mul' _ _ (by simp),
    lintegral_add_left hmeas', lintegral_add_left measurable_const]
  refine ENNReal.mul_lt_top hc (ENNReal.mul_lt_top (by simp)
    (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, hR⟩))
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (by simp) hvol, by simp⟩) (by simp)
  · exact wall_lintegral_rate_lt_top (by norm_num) hT C

/-- The pressure bounds that follow from the Poincaré inequality. -/
theorem wall_pressure {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω)
    {a T : ℝ} (ha : a < 0) {v : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a T Ω v p)
    (hmean : ∀ t ∈ Ioo 0 T, ∫ x in Ω, p t x = 0) (hR : ∫⁻ t in Ioo 0 T, wall_R Ω v p t < ⊤) :
    ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖p t x‖ₑ ^ (3 / 2 : ℝ) < ⊤ ∧
    mixedNorm T Ω (fun t x => ‖p t x‖ₑ + ‖gradient (p t) x‖ₑ) < ⊤ := by
  obtain ⟨K, hK⟩ := poincare_inequality hΩ
  have hg : ∀ t, ∫⁻ x in Ω, ‖gradient (p t) x‖ₑ ^ (3 / 2 : ℝ) ≤ wall_R Ω v p t := fun t =>
    lintegral_mono fun x => le_add_self
  have hp : ∀ t ∈ Ioo 0 T, ∫⁻ x in Ω, ‖p t x‖ₑ ^ (3 / 2 : ℝ) ≤ K * wall_R Ω v p t := by
    intro t ht
    refine (hK (p t) (wall_slice_contDiffOn h.smooth_p ⟨ha.trans ht.1, ht.2⟩) (hmean t ht)).trans ?_
    exact mul_le_mul_right (hg t) _
  constructor
  · refine (setLIntegral_mono' measurableSet_Ioo hp).trans_lt ?_
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_lt_top (by simp) hR
  · have hbound : ∀ t ∈ Ioo 0 T,
        (∫⁻ x in Ω, (‖p t x‖ₑ + ‖gradient (p t) x‖ₑ) ^ (9 / 8 : ℝ)) ^ (4 / 3 : ℝ)
        ≤ (volume Ω ^ (1 / 3 : ℝ) * (2 * (K + 1))) * wall_R Ω v p t := by
      intro t ht
      have ht' : t ∈ Ioo a T := ⟨ha.trans ht.1, ht.2⟩
      have m1 : AEMeasurable (fun x => ‖p t x‖ₑ) (volume.restrict Ω) :=
        wall_aemeasurable hΩ h.smooth_p ht' fun x _ => rfl
      have m2 := wall_gradient_aemeasurable hΩ h.smooth_p ht'
      refine (wall_mixed_le (m1.add m2)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      refine (lintegral_mono fun x => wall_add_rpow_le _ _).trans ?_
      rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' (m1.pow_const _), mul_assoc,
        add_mul, one_mul]
      exact mul_le_mul_right (add_le_add (hp t ht) (hg t)) _
    refine (setLIntegral_mono' measurableSet_Ioo hbound).trans_lt ?_
    have hc : volume Ω ^ (1 / 3 : ℝ) * (2 * ((K : ℝ≥0∞) + 1)) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (wall_volume_lt_top hΩ).ne)
        (ENNReal.mul_lt_top (by simp) (by simp))
    rw [lintegral_const_mul' _ _ hc.ne]
    exact ENNReal.mul_lt_top hc hR

/-- The flow is a boundary suitable weak solution up to the final time. -/
theorem wall_suitable (hSol : Solonnikov_1_1) {Ω : Set E}
    (hΩ : IsSmoothBoundedDomain Ω) {a T : ℝ} (ha : a < 0) (hT : 0 < T) {v : ℝ → E → E}
    {p : ℝ → E → ℝ} (h : wall_IsFlow a T Ω v p) (hmean : ∀ t ∈ Ioo 0 T, ∫ x in Ω, p t x = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ t ∈ Ioo 0 T, gradSq Ω (v t) ≤ ENNReal.ofReal (C * (T - t) ^ (-(1 / 2) : ℝ)))
    (h6 : ∀ t ∈ Ioo 0 T, ∫⁻ x in Ω, ‖v t x‖ₑ ^ 6
      ≤ ENNReal.ofReal (C * (T - t) ^ (-(3 / 2) : ℝ))) :
    IsBoundarySuitable T Ω v p := by
  have hR := wall_R_lt_top hSol hΩ ha hT h hC hgrad h6
  obtain ⟨M, hM⟩ := wall_energy_sup hΩ h (c := 0) ⟨ha, hT⟩
  have hM' : ∀ t ∈ Ioo 0 T, ∫⁻ x in Ω, ‖v t x‖ₑ ^ 2 ≤ M := fun t ht => hM t ⟨ht.1.le, ht.2⟩
  have hIoo : Ioo 0 T ⊆ Ioo a T := Ioo_subset_Ioo_left ha.le
  obtain ⟨hp1, hp2⟩ := wall_pressure hΩ ha h hmean hR
  exact
    { smooth_v := h.smooth_u.mono (prod_mono hIoo Subset.rfl)
      smooth_p := h.smooth_p.mono (prod_mono hIoo Subset.rfl)
      momentum := fun t ht => h.momentum t (hIoo ht)
      div_free := fun t ht => h.div_free t (hIoo ht)
      no_slip := fun t ht => h.no_slip t (hIoo ht)
      energy_sup := ⟨M, hM'⟩
      energy_grad := (setLIntegral_mono' measurableSet_Ioo hgrad).trans_lt
        (wall_lintegral_rate_lt_top (by norm_num) hT C)
      mixed_v := wall_mixed_v hΩ ha hT h hgrad hM' hR
      pressure := hp1
      mixed_p := hp2
      local_energy := by
        intro ζ hζ _ hsupp _ t ht
        have h0 : ∀ x, ζ 0 x = 0 := by
          intro x
          by_contra hne
          have : ((0 : ℝ), x) ∈ tsupport (fun z : ℝ × E => ζ z.1 z.2) :=
            subset_tsupport _ hne
          exact lt_irrefl _ (hsupp this).1.1
        exact (wall_local_energy hΩ h hζ.contDiffOn ha ht.1.le ht.2 h0).le }

/-- The scaled gradient integral vanishes in the limit when the local rate is subcritical. -/
theorem wall_limsup {Ω : Set E} {T C κ r₀ : ℝ} (hT : 0 < T) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    {v : ℝ → E → E} {x₀ : E}
    (hloc : ∀ t ∈ Ioo 0 T, ∫⁻ x in Ω ∩ ball x₀ r₀, ‖grad (v t) x‖ₑ ^ 2
      ≤ ENNReal.ofReal (C * (T - t) ^ (-(1 / 2) + 2 * κ))) :
    limsup (fun ρ : ℝ => (ENNReal.ofReal ρ)⁻¹ *
      ∫⁻ t in Ioo (T - ρ ^ 2) T, ∫⁻ x in Ω ∩ ball x₀ ρ, ‖grad (v t) x‖ₑ ^ 2) (𝓝[>] 0) = 0 := by
  have hlim : Tendsto (fun ρ : ℝ => ENNReal.ofReal C
      * ENNReal.ofReal (ρ ^ (4 * κ) / (1 / 2 + 2 * κ))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => ρ ^ (4 * κ) / (1 / 2 + 2 * κ)) (𝓝 0) (𝓝 0) := by
      have h2 := ((Real.continuous_rpow_const (by positivity : 0 ≤ 4 * κ)).div_const
        (1 / 2 + 2 * κ)).tendsto 0
      simpa [Real.zero_rpow (by positivity : 4 * κ ≠ 0)] using h2
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
      (ENNReal.tendsto_ofReal h1) (Or.inr ENNReal.ofReal_ne_top)
    simp only [ENNReal.ofReal_zero, mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_).limsup_eq
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧ ρ < r₀ ∧ ρ ^ 2 < T := by
    have h1 : ∀ᶠ ρ : ℝ in 𝓝 0, ρ < r₀ := gt_mem_nhds hr₀
    have h2 : ∀ᶠ ρ : ℝ in 𝓝 0, ρ ^ 2 < T := by
      have : Tendsto (fun ρ : ℝ => ρ ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2 : Continuous fun ρ : ℝ => ρ ^ 2).tendsto 0
      exact this.eventually (gt_mem_nhds hT)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
      with ρ a b c using ⟨a, b, c⟩
  filter_upwards [hsmall] with ρ hρ
  obtain ⟨hρ0, hρr, hρT⟩ := hρ
  have h1 : ∫⁻ t in Ioo (T - ρ ^ 2) T, ∫⁻ x in Ω ∩ ball x₀ ρ, ‖grad (v t) x‖ₑ ^ 2
      ≤ ENNReal.ofReal C * ENNReal.ofReal ((ρ ^ 2) ^ (1 / 2 + 2 * κ) / (1 / 2 + 2 * κ)) := by
    have h2 := wall_lintegral_rate_mul (r := -(1 / 2) + 2 * κ) (by linarith)
      (sq_nonneg ρ) T C
    rw [show -(1 / 2) + 2 * κ + 1 = 1 / 2 + 2 * κ by ring] at h2
    rw [← h2]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    refine (lintegral_mono_set (inter_subset_inter_right _ (ball_subset_ball hρr.le))).trans ?_
    exact hloc t ⟨by linarith [ht.1], ht.2⟩
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos hρ0, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have h3 : (ρ ^ 2) ^ (1 / 2 + 2 * κ) = ρ * ρ ^ (4 * κ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    nth_rewrite 2 [← Real.rpow_one ρ]
    rw [← Real.rpow_add hρ0]
    congr 1; push_cast; ring
  rw [h3]
  field_simp

end NoSlip
