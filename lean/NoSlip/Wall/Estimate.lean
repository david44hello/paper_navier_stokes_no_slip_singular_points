-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Wall.Rates

/-!
# The estimate of Solonnikov up to the final time

The estimate is applied to the difference of the velocity and its value at time zero on
`[0, b]`, and `b` tends to the final time.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace NoSlip

theorem wall_contDiffAt_two {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ} {x : E}
    {v : ℝ → E → E} (hv : ContDiffOn ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) (hx : x ∈ Ω) : ContDiffAt ℝ 2 (v t) x := by
  exact_mod_cast contDiffAt_infty.1 (wall_contDiffAt_slice hΩ hv ht hx) 2

/-- Second partial derivatives of a difference. -/
theorem wall_second_sub {f g : E → E} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun y' => f y' - g y') y v) x w
      = fderiv ℝ (fun y => fderiv ℝ f y v) x w - fderiv ℝ (fun y => fderiv ℝ g y v) x w := by
  have h1 : ∀ {k : E → E}, ContDiffAt ℝ 2 k x →
      DifferentiableAt ℝ (fun y => fderiv ℝ k y v) x := fun hk =>
    ((hk.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have h2 : (fun y => fderiv ℝ (fun y' => f y' - g y') y v)
      =ᶠ[𝓝 x] fun y => fderiv ℝ f y v - fderiv ℝ g y v := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    rw [fderiv_fun_sub (hfy.differentiableAt (by simp)) (hgy.differentiableAt (by simp))]
    rfl
  rw [h2.fderiv_eq, fderiv_fun_sub (h1 hf) (h1 hg)]
  rfl

theorem wall_lap_sub {f g : E → E} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : lap (fun y => f y - g y) x = lap f x - lap g x := by
  simp only [lap, wall_second_sub hf hg, Finset.sum_sub_distrib]

theorem wall_hess_le {f g : E → E} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    hessNorm f x ≤ hessNorm (fun y => f y - g y) x + hessNorm g x := by
  simp only [hessNorm, wall_second_sub hf hg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc _ = ‖(fderiv ℝ (fun y => fderiv ℝ f y (ee j)) x (ee i)
        - fderiv ℝ (fun y => fderiv ℝ g y (ee j)) x (ee i))
        + fderiv ℝ (fun y => fderiv ℝ g y (ee j)) x (ee i)‖ₑ := by rw [sub_add_cancel]
    _ ≤ _ := eNorm_add_le _ _

/-- The integral over the domain of what the estimate controls. -/
def wall_R (Ω : Set E) (v : ℝ → E → E) (p : ℝ → E → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, (‖deriv (fun s => v s x) t‖ₑ ^ (3 / 2 : ℝ)
    + hessNorm (v t) x ^ (3 / 2 : ℝ) + ‖gradient (p t) x‖ₑ ^ (3 / 2 : ℝ))

/-- The estimate on `[0, b]` for the difference with the value at time zero. -/
theorem wall_solonnikov (hSol : Solonnikov_1_1) {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ C : ℝ≥0, ∀ {a T : ℝ} {v : ℝ → E → E} {p : ℝ → E → ℝ}, a < 0 →
      wall_IsFlow a T Ω v p → ∀ b ∈ Ioo 0 T,
      ∫⁻ t in Ioo 0 b, wall_R Ω (fun t x => v t x - v 0 x) p t
        ≤ C * ∫⁻ t in Ioo 0 b, ∫⁻ x in Ω, ‖lap (v 0) x - adv (v t) (v t) x‖ₑ ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ := hSol Ω hΩ
  refine ⟨C, fun {a T v p} ha h b hb => ?_⟩
  have h0 : (0 : ℝ) ∈ Ioo a T := ⟨ha, hb.1.trans hb.2⟩
  have hcyl : Icc 0 b ×ˢ closure Ω ⊆ Ioo a T ×ˢ closure Ω :=
    prod_mono (Icc_subset_Ioo ha hb.2) Subset.rfl
  have hIoo : ∀ {t}, t ∈ Ioo 0 b → t ∈ Ioo a T := fun ht => ⟨ha.trans ht.1, ht.2.trans hb.2⟩
  let v' : ℝ × E → E := fun z => v z.1 z.2
  have hat0 : ∀ {g : ℝ × E → E}, ContDiffOn ℝ ∞ g (Ioo a T ×ˢ closure Ω) →
      ContDiffOn ℝ ∞ (fun z : ℝ × E => g (0, z.2)) (Ioo a T ×ˢ closure Ω) := fun hg =>
    hg.comp (by fun_prop) fun z hz => ⟨h0, hz.2⟩
  let L : E → E := fun x => ∑ i, wall_D a T Ω (wall_D a T Ω v' (0, ee i)) (0, ee i) (0, x)
  let A : ℝ × E → E := fun z => ∑ i, v' z i • wall_D a T Ω v' (0, ee i) z
  have hA : ContDiffOn ℝ ∞ A (Ioo a T ×ˢ closure Ω) := ContDiffOn.sum fun i _ =>
    (wall_component_contDiffOn h.smooth_u i).smul (wall_D_contDiffOn hΩ h.smooth_u _)
  have hL : ContDiffOn ℝ ∞ (fun z : ℝ × E => L z.2) (Ioo a T ×ˢ closure Ω) :=
    ContDiffOn.sum fun i _ =>
      hat0 (wall_D_contDiffOn hΩ (wall_D_contDiffOn hΩ h.smooth_u _) _)
  have hLeq : ∀ x ∈ Ω, L x = lap (v 0) x := by
    intro x hx
    simp only [L, lap, v']
    exact Finset.sum_congr rfl fun i _ => wall_D_space2 hΩ h.smooth_u h0 hx _ _
  have hAeq : ∀ t ∈ Ioo a T, ∀ x ∈ Ω, A (t, x) = adv (v t) (v t) x := by
    intro t ht x hx
    rw [adv, wall_map_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [wall_D_space hΩ h.smooth_u ht hx]
  have key := hC 0 b (fun t x => v t x - v 0 x) (fun t x => L x - A (t, x)) p hb.1
    ((h.smooth_u.sub (hat0 h.smooth_u)).mono hcyl) (h.smooth_p.mono hcyl)
    ((hL.sub hA).mono hcyl) ?_ ?_ ?_ ?_
  · refine key.trans (le_of_eq ?_)
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    refine setLIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx => ?_
    simp only [hLeq x hx, hAeq t (hIoo ht) x hx]
  · intro t ht x hx
    have h2 := wall_contDiffAt_two hΩ h.smooth_u (hIoo ht) hx
    have h3 := wall_contDiffAt_two hΩ h.smooth_u h0 hx
    rw [deriv_sub_const, wall_lap_sub h2 h3, hLeq x hx, hAeq t (hIoo ht) x hx,
      wall_solve (h.momentum t (hIoo ht) x hx)]
    abel
  · intro t ht x hx
    have h2 := wall_contDiffAt_two hΩ h.smooth_u (hIoo ht) hx
    have h3 := wall_contDiffAt_two hΩ h.smooth_u h0 hx
    have h4 := h.div_free t (hIoo ht) x hx
    have h5 := h.div_free 0 h0 x hx
    simp only [divg] at h4 h5 ⊢
    rw [fderiv_fun_sub (h2.differentiableAt (by simp)) (h3.differentiableAt (by simp))]
    simp [Finset.sum_sub_distrib, h4, h5]
  · intro t ht x hx
    rw [h.no_slip t (Icc_subset_Ioo ha hb.2 ht) x hx, h.no_slip 0 h0 x hx, sub_zero]
  · intro x _
    exact sub_self _

/-- Second derivatives at a fixed time are bounded in the domain. -/
theorem wall_hess_bound {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {v : ℝ → E → E} (hv : ContDiffOn ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) : ∃ K : ℝ≥0, ∀ x ∈ Ω, hessNorm (v t) x ≤ K := by
  have h1 : ∀ i j : Fin 3, ∃ K : ℝ≥0, ∀ x ∈ Ω,
      ‖fderiv ℝ (fun y => fderiv ℝ (v t) y (ee j)) x (ee i)‖ₑ ≤ K := by
    intro i j
    have hc := wall_slice_continuousOn (wall_D_contDiffOn hΩ (wall_D_contDiffOn hΩ hv (0, ee j))
      (0, ee i)).continuousOn ht
    obtain ⟨M, hM⟩ := (wall_isCompact_closure hΩ).exists_bound_of_continuousOn hc
    refine ⟨M.toNNReal, fun x hx => ?_⟩
    have := hM x (subset_closure hx)
    rw [wall_D_space2 hΩ hv ht hx] at this
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal this
  choose K hK using h1
  refine ⟨∑ i, ∑ j, K i j, fun x hx => ?_⟩
  push_cast
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hK i j x hx

theorem wall_lap_le_hess (f : E → E) (x : E) : ‖lap f x‖ₑ ≤ hessNorm f x := by
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact Finset.single_le_sum
    (f := fun j => ‖fderiv ℝ (fun y => fderiv ℝ f y (ee j)) x (ee i)‖ₑ)
    (fun j _ => zero_le) (Finset.mem_univ i)

theorem wall_aemeasurable {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × E → F} {f : E → ℝ≥0∞}
    (hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω)) (ht : t ∈ Ioo a b)
    (hf : ∀ x ∈ Ω, f x = ‖g (t, x)‖ₑ) : AEMeasurable f (volume.restrict Ω) := by
  have hc : ContinuousOn (fun x => ‖g (t, x)‖ₑ) Ω :=
    continuous_eNorm.comp_continuousOn
      ((wall_slice_continuousOn hg.continuousOn ht).mono subset_closure)
  refine (hc.aemeasurable hΩ.isOpen.measurableSet).congr ?_
  exact (ae_restrict_iff' hΩ.isOpen.measurableSet).2 (Eventually.of_forall fun x hx => (hf x hx).symm)

theorem wall_grad_aemeasurable {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a b t : ℝ}
    {v : ℝ → E → E} (hv : ContDiffOn ℝ ∞ (fun z : ℝ × E => v z.1 z.2) (Ioo a b ×ˢ closure Ω))
    (ht : t ∈ Ioo a b) : AEMeasurable (fun x => ‖grad (v t) x‖ₑ) (volume.restrict Ω) := by
  let g : ℝ × E → G := fun z =>
    WithLp.toLp 2 fun i => wall_D a b Ω (fun z : ℝ × E => v z.1 z.2) (0, ee i) z
  have hg : ContDiffOn ℝ ∞ g (Ioo a b ×ˢ closure Ω) := by
    exact contDiffOn_piLp' 2 fun i => wall_D_contDiffOn hΩ hv _
  refine wall_aemeasurable hΩ hg ht fun x hx => ?_
  simp only [g, grad, wall_D_space hΩ hv ht hx]

/-- The source of the estimate has an integrable rate. -/
theorem wall_source_bound {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {a T : ℝ} (ha : a < 0)
    (hT : 0 < T) {v : ℝ → E → E} {p : ℝ → E → ℝ} (h : wall_IsFlow a T Ω v p) {C : ℝ}
    (hC : 0 ≤ C)
    (hgrad : ∀ t ∈ Ioo 0 T, gradSq Ω (v t) ≤ ENNReal.ofReal (C * (T - t) ^ (-(1 / 2) : ℝ)))
    (h6 : ∀ t ∈ Ioo 0 T, ∫⁻ x in Ω, ‖v t x‖ₑ ^ 6
      ≤ ENNReal.ofReal (C * (T - t) ^ (-(3 / 2) : ℝ))) :
    ∫⁻ t in Ioo 0 T, ∫⁻ x in Ω, ‖lap (v 0) x - adv (v t) (v t) x‖ₑ ^ (3 / 2 : ℝ) < ⊤ := by
  obtain ⟨K, hK⟩ := wall_hess_bound hΩ h.smooth_u (t := 0) ⟨ha, hT⟩
  have hbound : ∀ t ∈ Ioo 0 T,
      ∫⁻ x in Ω, ‖lap (v 0) x - adv (v t) (v t) x‖ₑ ^ (3 / 2 : ℝ)
        ≤ 2 * ((K : ℝ≥0∞) ^ (3 / 2 : ℝ) * volume Ω
          + ENNReal.ofReal (C * (T - t) ^ (-(3 / 4) : ℝ))) := by
    intro t ht
    have ht' : t ∈ Ioo a T := ⟨ha.trans ht.1, ht.2⟩
    have hs : 0 < T - t := by linarith [ht.2]
    calc ∫⁻ x in Ω, ‖lap (v 0) x - adv (v t) (v t) x‖ₑ ^ (3 / 2 : ℝ)
        ≤ ∫⁻ x in Ω, 2 * ((K : ℝ≥0∞) ^ (3 / 2 : ℝ) + ‖adv (v t) (v t) x‖ₑ ^ (3 / 2 : ℝ)) := by
          refine setLIntegral_mono' hΩ.isOpen.measurableSet fun x hx => ?_
          refine (ENNReal.rpow_le_rpow eNorm_sub_le (by norm_num)).trans
            ((wall_add_rpow_le _ _).trans ?_)
          gcongr
          exact (wall_lap_le_hess _ _).trans (hK x hx)
      _ = 2 * ((K : ℝ≥0∞) ^ (3 / 2 : ℝ) * volume Ω
          + ∫⁻ x in Ω, ‖adv (v t) (v t) x‖ₑ ^ (3 / 2 : ℝ)) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left measurable_const]
          simp
      _ ≤ _ := by
          have hadv := wall_lintegral_adv (Ω := Ω) (U := v t)
            (wall_aemeasurable hΩ h.smooth_u ht' fun x _ => rfl)
            (wall_grad_aemeasurable hΩ h.smooth_u ht')
          have hrate := mul_le_mul' (ENNReal.rpow_le_rpow (h6 t ht) (by norm_num : (0 : ℝ) ≤ 1 / 4))
            (ENNReal.rpow_le_rpow (hgrad t ht) (by norm_num : (0 : ℝ) ≤ 3 / 4))
          rw [wall_rate_product hC hs] at hrate
          exact mul_le_mul_right (add_le_add_right (hadv.trans hrate) _) _
  refine (setLIntegral_mono' measurableSet_Ioo hbound).trans_lt ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left measurable_const]
  have h1 := wall_lintegral_rate_lt_top (r := -(3 / 4)) (by norm_num) hT C
  have h2 : (K : ℝ≥0∞) ^ (3 / 2 : ℝ) * volume Ω < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp))
      (wall_volume_lt_top hΩ)
  refine ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨?_, h1⟩)
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top h2 (by simp)

/-- Time derivative, second derivatives and pressure gradient up to the final time. -/
theorem wall_R_lt_top (hSol : Solonnikov_1_1) {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω)
    {a T : ℝ} (ha : a < 0) (hT : 0 < T) {v : ℝ → E → E} {p : ℝ → E → ℝ}
    (h : wall_IsFlow a T Ω v p) {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ t ∈ Ioo 0 T, gradSq Ω (v t) ≤ ENNReal.ofReal (C * (T - t) ^ (-(1 / 2) : ℝ)))
    (h6 : ∀ t ∈ Ioo 0 T, ∫⁻ x in Ω, ‖v t x‖ₑ ^ 6
      ≤ ENNReal.ofReal (C * (T - t) ^ (-(3 / 2) : ℝ))) :
    ∫⁻ t in Ioo 0 T, wall_R Ω v p t < ⊤ := by
  obtain ⟨S, hS⟩ := wall_solonnikov hSol hΩ
  obtain ⟨K, hK⟩ := wall_hess_bound hΩ h.smooth_u (t := 0) ⟨ha, hT⟩
  have hsrc := wall_source_bound hΩ ha hT h hC hgrad h6
  have hdiff : ∫⁻ t in Ioo 0 T, wall_R Ω (fun t x => v t x - v 0 x) p t < ⊤ := by
    refine (wall_lintegral_exhaust hT _ fun b hb => (hS ha h b hb).trans ?_).trans_lt
      (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := S)) hsrc)
    gcongr
    exact hb.2.le
  have hbound : ∀ t ∈ Ioo 0 T, wall_R Ω v p t
      ≤ 2 * (wall_R Ω (fun t x => v t x - v 0 x) p t + (K : ℝ≥0∞) ^ (3 / 2 : ℝ) * volume Ω) := by
    intro t ht
    have ht' : t ∈ Ioo a T := ⟨ha.trans ht.1, ht.2⟩
    have hconst : (K : ℝ≥0∞) ^ (3 / 2 : ℝ) * volume Ω
        = ∫⁻ _ in Ω, (K : ℝ≥0∞) ^ (3 / 2 : ℝ) := by simp
    rw [hconst, wall_R, wall_R, ← lintegral_add_right _ measurable_const,
      ← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_mono' hΩ.isOpen.measurableSet fun x hx => ?_
    have h1 : hessNorm (v t) x ^ (3 / 2 : ℝ)
        ≤ 2 * (hessNorm (fun y => v t y - v 0 y) x ^ (3 / 2 : ℝ) + (K : ℝ≥0∞) ^ (3 / 2 : ℝ)) := by
      refine (ENNReal.rpow_le_rpow (wall_hess_le (wall_contDiffAt_two hΩ h.smooth_u ht' hx)
        (wall_contDiffAt_two hΩ h.smooth_u ⟨ha, hT⟩ hx)) (by norm_num)).trans
        ((wall_add_rpow_le _ _).trans ?_)
      gcongr
      exact hK x hx
    rw [deriv_sub_const]
    generalize hessNorm (v t) x ^ (3 / 2 : ℝ) = q1 at h1 ⊢
    generalize hessNorm (fun y => v t y - v 0 y) x ^ (3 / 2 : ℝ) = q2 at h1 ⊢
    generalize ‖deriv (fun s => v s x) t‖ₑ ^ (3 / 2 : ℝ) = q3
    generalize ‖gradient (p t) x‖ₑ ^ (3 / 2 : ℝ) = q4
    generalize (K : ℝ≥0∞) ^ (3 / 2 : ℝ) = q5 at h1 ⊢
    have h2 : ∀ q : ℝ≥0∞, q ≤ 2 * q := fun q => by rw [two_mul]; exact le_self_add
    calc q3 + q1 + q4 ≤ 2 * q3 + 2 * (q2 + q5) + 2 * q4 := by gcongr <;> exact h2 _
      _ = 2 * (q3 + q2 + q4 + q5) := by ring
  refine (setLIntegral_mono' measurableSet_Ioo hbound).trans_lt ?_
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ measurable_const]
  refine ENNReal.mul_lt_top (by simp) (ENNReal.add_lt_top.2 ⟨hdiff, ?_⟩)
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp)) (wall_volume_lt_top hΩ)) (by simp)

end NoSlip
