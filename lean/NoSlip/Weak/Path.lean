-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FieldSpace
public import NoSlip.Weak.ByParts
public import NoSlip.Weak.TimeDeriv

/-!
# The path of a classical solution and its weak formulation

The zero extensions of the gradients form a continuous path in the energy space, and the
equation tested against solenoidal fields gives the weak formulation from time zero on.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- At time zero the field agrees with the initial velocity near every point of the domain. -/
theorem weak_initial_eventuallyEq {Ω : Set E} (hΩ : IsOpen Ω) {u₀ : E → E} {u : ℝ → E → E}
    {p : ℝ → E → ℝ} (h : IsNoSlipSolution 1 1 Ω u₀ u p) {x : E} (hx : x ∈ Ω) :
    u 0 =ᶠ[𝓝 x] u₀ := by
  filter_upwards [hΩ.mem_nhds hx] with y hy using h.initial y (subset_closure hy)

/-- At time zero the gradient agrees with the gradient of the initial velocity inside. -/
theorem weak_initial_grad {Ω : Set E} (hΩ : IsOpen Ω) {u₀ : E → E} {u : ℝ → E → E}
    {p : ℝ → E → ℝ} (h : IsNoSlipSolution 1 1 Ω u₀ u p) :
    Ω.indicator (grad (u 0)) = Ω.indicator (grad u₀) := by
  refine indicator_congr fun x hx => ?_
  unfold grad
  rw [(weak_initial_eventuallyEq hΩ h hx).fderiv_eq]

/-- The slices of a classical solution are no-slip fields, time zero included. -/
theorem weak_slice {Ω : Set E} (hΩ : IsOpen Ω) {u₀ : E → E} (h₀ : IsNoSlipField Ω u₀)
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : IsNoSlipSolution 1 1 Ω u₀ u p) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : IsNoSlipField Ω (u t) := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    refine ⟨h₀.smooth.congr h.initial, fun x hx => ?_, h.no_slip 0 ht⟩
    have := h₀.div_free x hx
    unfold divg at this ⊢
    rwa [(weak_initial_eventuallyEq hΩ h hx).fderiv_eq]
  · exact ⟨h.smooth_u.comp (contDiff_prodMk_right t).contDiffOn fun x hx => ⟨⟨h0, ht.2⟩, hx⟩,
      h.div_free t ⟨h0, ht.2⟩, h.no_slip t ht⟩

/-- The square of the distance of two zero extensions in `L²`. -/
theorem weak_enorm_sub_sq {Ω : Set E} (hΩ : MeasurableSet Ω) {a b : E → G} {g k : L2G}
    (hg : ⇑g =ᵐ[volume] Ω.indicator a) (hk : ⇑k =ᵐ[volume] Ω.indicator b) :
    ‖g - k‖ₑ ^ 2 = ∫⁻ x in Ω, ‖a x - b x‖ₑ ^ 2 := by
  have h1 : ‖g - k‖ₑ ^ 2 = ∫⁻ x, ‖(g - k) x‖ₑ ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := ⇑(g - k)) (μ := (volume : Measure E))
      (p := 2) (by norm_num) (Lp.aestronglyMeasurable _)
    rw [Lp.eNorm_def]
    simpa using h
  rw [h1, ← lintegral_indicator hΩ]
  refine lintegral_congr_ae ?_
  filter_upwards [hg, hk, Lp.coeFn_sub g k] with x hx1 hx2 hx3
  rw [hx3, Pi.sub_apply, hx1, hx2]
  by_cases hx : x ∈ Ω <;> simp [hx]

/-- The path of a classical solution in the energy space. -/
theorem weak_exists_path {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {u₀ : E → E} (h₀ : IsNoSlipField Ω u₀) {u : ℝ → E → E}
    {p : ℝ → E → ℝ} (h : IsNoSlipSolution 1 1 Ω u₀ u p) : ∃ w : ℝ → Xs Ω,
      ContinuousOn w (Ico 0 1) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, ⇑(w t : L2G) =ᵐ[volume] Ω.indicator (grad (u t)) ∧
        ⇑(vel (w t)) =ᵐ[volume] Ω.indicator (u t) := by
  have hex : ∀ t, ∃ g : Xs Ω, t ∈ Ico (0 : ℝ) 1 →
      ⇑(g : L2G) =ᵐ[volume] Ω.indicator (grad (u t)) ∧
        ⇑(vel g) =ᵐ[volume] Ω.indicator (u t) := by
    intro t
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · obtain ⟨g, hg⟩ := noSlipField_mem hΩ hvel (weak_slice hΩ.isOpen h₀ h ht)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose w hw using hex
  refine ⟨w, fun t₀ ht₀ => ?_, fun t ht => hw t ht⟩
  have hsq : Tendsto (fun t => edist (w t) (w t₀) ^ 2) (𝓝[Ico 0 1] t₀) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h.continuous_H1 t₀ ht₀) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Subtype.edist_eq, eDist_eq_eNorm_sub,
      weak_enorm_sub_sq hΩ.isOpen.measurableSet (hw t ht).1 (hw t₀ ht₀).1]
    exact lintegral_mono fun x => le_add_self
  have hrt := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hsq
  rw [ContinuousWithinAt, tendsto_iff_edist_tendsto_0]
  convert hrt using 2 with t
  · rw [Function.comp_apply, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  · rw [ENNReal.zero_rpow_of_pos (by norm_num)]

/-- The source of a no-slip field is minus its transport term. -/
theorem weak_source_eq (v : E → E) (x : E) :
    source v v (grad v) (grad v) x = -adv v v x := by
  have h1 : adv v v x = ∑ i, v x i • fderiv ℝ v x (ee i) := by
    unfold adv
    conv_lhs => rw [← weak_sum_ee (v x)]
    simp [map_sum]
  have h2 : ∑ i, (v x i • grad v x i + v x i • grad v x i) = (2 : ℝ) • adv v v x := by
    rw [h1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (two_smul ℝ _).symm
  unfold source
  rw [h2, smul_smul]
  norm_num

/-- The pairing with a test field only sees the domain. -/
theorem weak_pairing_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Set E}
    {g a ψ : E → H} (hψ : ∀ x ∉ Ω, ψ x = 0) (hg : ∀ᵐ x ∂(volume : Measure E), x ∈ Ω → g x = a x) :
    ∫ x, inner ℝ (g x) (ψ x) = ∫ x, inner ℝ (a x) (ψ x) := by
  refine integral_congr_ae ?_
  filter_upwards [hg] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [hx hxΩ]
  · rw [hψ x hxΩ, inner_zero_right, inner_zero_right]

/-- The time derivative of the pairing with a test field, after integration by parts. -/
theorem weak_deriv_value {Ω : Set E} (hΩ : IsOpen Ω) {u₀ : E → E} {u : ℝ → E → E}
    {p : ℝ → E → ℝ} (h : IsNoSlipSolution 1 1 Ω u₀ u p) {φ : E → E} (hφ : IsTestField Ω φ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∫ x, inner ℝ (deriv (fun s => u s x) t) (φ x)
      = (∫ x, inner ℝ (-adv (u t) (u t) x) (φ x)) - ∫ x, inner ℝ (grad (u t) x) (grad φ x) := by
  have h0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hmaps : ∀ x ∈ Ω, (t, x) ∈ Ioo (0 : ℝ) 1 ×ˢ closure Ω := fun x hx =>
    ⟨ht, subset_closure hx⟩
  have hv : ContDiffOn ℝ ∞ (u t) Ω :=
    h.smooth_u.comp (contDiff_prodMk_right t).contDiffOn hmaps
  have hq : ContDiffOn ℝ ∞ (p t) Ω :=
    h.smooth_p.comp (contDiff_prodMk_right t).contDiffOn hmaps
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (u t)) Ω := hv.fderiv_of_isOpen hΩ (m := ∞) (by simp)
  have hadv : ContDiffOn ℝ ∞ (fun x => -adv (u t) (u t) x) Ω := (hD.clm_apply hv).neg
  have hlap : ContDiffOn ℝ ∞ (lap (u t)) Ω := by
    unfold lap
    exact ContDiffOn.sum fun i _ => (((hD.clm_apply contDiffOn_const).fderiv_of_isOpen hΩ
      (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hgr : ContDiffOn ℝ ∞ (gradient (p t)) Ω := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
      (hq.fderiv_of_isOpen hΩ (m := ∞) (by simp))
  have hint : ∀ a : E → E, ContDiffOn ℝ ∞ a Ω → Integrable fun x => inner ℝ (a x) (φ x) := by
    intro a ha
    refine (weak_contDiff_of_off hΩ (isClosed_tsupport φ) hφ.support
      (ha.inner ℝ hφ.smooth.contDiffOn) fun x hx => by
        simp [h0 x hx]).continuous.integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hφ.compact fun x hx => by simp [h0 x hx]
  have hsplit : ∀ x, inner ℝ (deriv (fun s => u s x) t) (φ x)
      = inner ℝ (-adv (u t) (u t) x) (φ x)
        + inner ℝ (lap (u t) x - gradient (p t) x) (φ x) := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [← inner_add_left]
      congr 1
      have hm := h.momentum t ht x (hφ.support hx)
      rw [one_smul] at hm
      rw [← sub_eq_zero, ← hm]
      abel
    · simp [h0 x hx]
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add (hint _ hadv) (hint _ (hlap.sub hgr)),
    weak_byParts hΩ hv hq hφ, sub_eq_add_neg]

/-- The weak formulation of a classical solution from time zero on. -/
theorem weak_formulation {Ω : Set E} (hΩ : IsOpen Ω) {vel : L2G →L[ℝ] L6} {u₀ : E → E}
    {u : ℝ → E → E} {p : ℝ → E → ℝ} (h : IsNoSlipSolution 1 1 Ω u₀ u p) {w : ℝ → Xs Ω}
    {F : ℝ → L32} (hw : ContinuousOn w (Ico 0 1)) (hF : ContinuousOn F (Ico 0 1))
    (hwF : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(w t : L2G) =ᵐ[volume] Ω.indicator (grad (u t)) ∧
        ⇑(vel (w t)) =ᵐ[volume] Ω.indicator (u t) ∧
        ⇑(F t) =ᵐ[volume] pathSource vel (w t) (w t)) {φ : E → E} (hφ : IsTestField Ω φ)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (∫ x, inner ℝ (vel (w t) x) (φ x)) - ∫ x, inner ℝ (vel (w 0) x) (φ x)
      = ∫ s in (0 : ℝ)..t, ((∫ x, inner ℝ (F s x) (φ x))
          - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x)) := by
  have hφ0 : ∀ x ∉ Ω, φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.support h)
  have hgφ0 : ∀ x ∉ Ω, grad φ x = 0 := fun x hx =>
    weak_grad_eq_zero fun h => hx (hφ.support h)
  obtain ⟨L₁, hL₁⟩ := weak_exists_pairing (p := 6) hφ.smooth.continuous hφ.compact
  obtain ⟨L₂, hL₂⟩ := weak_exists_pairing (p := 3 / 2) hφ.smooth.continuous hφ.compact
  obtain ⟨L₃, hL₃⟩ := weak_exists_pairing (p := 2) (weak_grad_contDiff hφ.smooth).continuous
    (weak_grad_compact hφ.compact)
  have hsub : Icc 0 t ⊆ Ico (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hw' : ContinuousOn (fun s => (w s : L2G)) (Icc 0 t) :=
    continuous_subtypeVal.comp_continuousOn (hw.mono hsub)
  have hA : ContinuousOn (fun s => ∫ x, inner ℝ (vel (w s) x) (φ x)) (Icc 0 t) := by
    simp only [← hL₁]
    exact L₁.continuous.comp_continuousOn (vel.continuous.comp_continuousOn hw')
  have hB : ContinuousOn (fun s => (∫ x, inner ℝ (F s x) (φ x))
      - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x)) (Icc 0 t) := by
    simp only [← hL₂, ← hL₃]
    exact (L₂.continuous.comp_continuousOn (hF.mono hsub)).sub
      (L₃.continuous.comp_continuousOn hw')
  have hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo 0 1 ×ˢ Ω) :=
    h.smooth_u.mono (prod_mono_right subset_closure)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hA (fun s hs => ?_)
    (hB.intervalIntegrable_of_Icc ht.1)).symm
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  have hs2 : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, hs1.2⟩
  have hval : (∫ x, inner ℝ (F s x) (φ x)) - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x)
      = ∫ x, inner ℝ (deriv (fun r => u r x) s) (φ x) := by
    obtain ⟨h1, h2, h3⟩ := hwF s hs2
    rw [weak_deriv_value hΩ h hφ hs1]
    congr 1
    · refine weak_pairing_congr hφ0 ?_
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 hx
      rw [hx3, ← weak_source_eq]
      unfold pathSource source
      rw [hx1, hx2, indicator_of_mem hx, indicator_of_mem hx]
    · refine weak_pairing_congr hgφ0 ?_
      filter_upwards [h1] with x hx1 hx
      rw [hx1, indicator_of_mem hx]
  rw [hval]
  refine (weak_hasDerivAt_pairing hΩ hu hφ hs1).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs1] with r hr
  refine weak_pairing_congr hφ0 ?_
  filter_upwards [(hwF r ⟨hr.1.le, hr.2⟩).2.1] with x hx1 hx
  rw [hx1, indicator_of_mem hx]

end NoSlip
