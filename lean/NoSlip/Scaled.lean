-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Glue
public import NoSlip.Weak
public import NoSlip.Regular
public import NoSlip.Growth
public import NoSlip.Interior
public import NoSlip.Wall
public import NoSlip.Scaled.Points
public import NoSlip.Scaled.Datum

/-!
# The theorem in rescaled variables (Proposition 4.1)

Viscosity one, final time one, and constants that depend only on the profile and the number
of centers.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Propositions 3.1 and 4.1 together, given the cited results: the solution, its uniqueness, its
singular set and the rate of its gradient at viscosity one and final time one. -/
theorem scaled_solution (hAB1 : AlpogeBuckmaster_4_1_and_4_2)
    (hAB3 : AlpogeBuckmaster_4_3) (hSol : Solonnikov_1_1) (hSSS : SereginShilkinSolonnikov_1_2) (hSm : Smoothness_up_to_wall) (P : Profile) (N : ℕ)
    (hN : 1 ≤ N) : ∃ R θ c₁ c₂ η A : ℝ, 1 ≤ R ∧ 0 < θ ∧ θ < 1 ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < η ∧ 0 ≤ A ∧
      ∀ (D : Set E) (y : Fin N → E) (b : E → E), IsSmoothBoundedDomain D →
      (∀ j, closedBall (y j) (4 * R) ⊆ D) →
      (Pairwise fun i j => Disjoint (closedBall (y i) (4 * R)) (closedBall (y j) (4 * R))) →
      IsNoSlipField D b → gradSq D b ≤ ENNReal.ofReal (η ^ 2) →
      ∃ (e : Fin N → E → E) (u : ℝ → E → E) (p : ℝ → E → ℝ),
        (∀ j, IsTestField (ball 0 R) (e j) ∧ ∀ x, ‖e j x‖ ≤ A ∧ ‖grad (e j) x‖ ≤ A) ∧
        IsNoSlipField D (fun x => b x + ∑ j, e j (x - y j)) ∧
        IsNoSlipSolution 1 1 D (fun x => b x + ∑ j, e j (x - y j)) u p ∧
        (∀ u' p', IsNoSlipSolution 1 1 D (fun x => b x + ∑ j, e j (x - y j)) u' p' →
          ∀ t ∈ Ico (0 : ℝ) 1, EqOn (u' t) (u t) (closure D)) ∧
        {x | x ∈ closure D ∧ IsSingularAt D 1 u x} = range y ∧
        ∀ t ∈ Ico θ 1, ENNReal.ofReal (c₁ * (1 - t) ^ (-(1 / 4) : ℝ)) ≤ gradSq D (u t) ^ (1 / 2 : ℝ) ∧
          gradSq D (u t) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (c₂ * (1 - t) ^ (-(1 / 4) : ℝ)) := by
  obtain ⟨vel, hvel⟩ := exists_velocityMap
  obtain ⟨CS, -, hflow⟩ := exists_stokesFlow vel hvel
  obtain ⟨κ, Es, R, η₀, C, a, hκ, hκ1, hfin, hR, hη₀, hC, hEs, hcut, hglue⟩ :=
    prop_3_1 hAB1 hAB3 hvel hflow P N hN
  obtain ⟨𝒰, hU, -, cU, CU, hcU, hUb⟩ := hAB1 P vel hvel
  obtain ⟨b₀, c₀, hb₀, hc₀, hconc⟩ := profile_concentration hAB1 hvel P
  have hR0 : 0 < R := by linarith
  have hcutR := hcut R le_rfl
  obtain ⟨AE, hAE, hAEb⟩ := scaled_finite_bound hvel Es fun e he =>
    scaled_testField_mono (hEs e he) (subset_univ _)
  obtain ⟨Aa, hAa, hAab⟩ := scaled_testField_bound (hcutR.test 0 one_pos)
  have hCU : 0 < CU := by
    have h1 := hUb 0 ⟨le_rfl, one_pos⟩
    simp only [sub_zero, Real.one_rpow, mul_one] at h1
    linarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := scaled_threshold hκ (half_pos hcU) (C * 2) √(C * R⁻¹)
  have hc₂ : 0 < N * (CU + √(C * R⁻¹)) + C * 2 := by positivity
  refine ⟨R, θ, cU / 2, N * (CU + √(C * R⁻¹)) + C * 2, min η₀ 1, Aa + AE * (C * 2), hR, hθ0, hθ1,
    half_pos hcU, hc₂, lt_min hη₀ one_pos, by positivity, ?_⟩
  intro D y b hD hballs hdisj hb hgr
  obtain ⟨S, N', K, hS⟩ := hflow D hD.isOpen
  obtain ⟨g, hg, -⟩ := noSlipField_mem hD hvel hb
  have hDm := hD.isOpen.measurableSet
  have hη : 0 ≤ min η₀ 1 := (lt_min hη₀ one_pos).le
  have hgn : ‖g‖ ≤ min η₀ 1 := by
    have h1 : ENNReal.ofReal ‖(g : L2G)‖ ≤ ENNReal.ofReal (min η₀ 1) := by
      have hm : AEStronglyMeasurable (grad b) (volume.restrict D) :=
        (aestronglyMeasurable_indicator_iff hDm).1 ((Lp.aestronglyMeasurable (g : L2G)).congr hg)
      rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hg,
        eLpNorm_indicator_eq_eLpNorm_restrict hDm.nullMeasurableSet, scaled_eLpNorm_two hm]
      refine (ENNReal.rpow_le_rpow hgr (by norm_num)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hη]
    exact (ENNReal.ofReal_le_ofReal_iff hη).1 h1
  obtain ⟨w, v, F, γ, hγ, hwc, hFc, hFe, hmild, hw0, hsum, hv, hγn⟩ := hglue R D y le_rfl
    hD.isOpen hballs hdisj S N' K hS g (hgn.trans (min_le_left _ _))
  have hbd : C * (‖g‖ + R ^ (-(1 / 2) : ℝ)) ≤ C * 2 := by
    have h1 : R ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
    have h2 := hgn.trans (min_le_right _ _)
    gcongr
    linarith
  set e : Fin N → E → E := fun j x => a R 0 x + γ j x with he
  have hγt (j : Fin N) : IsTestField (ball 0 R) (γ j) :=
    scaled_testField_mono (hEs _ (hγ j)) (ball_subset_ball (by linarith))
  have het (j : Fin N) : IsTestField (ball 0 R) (e j) :=
    scaled_testField_add (hcutR.test 0 one_pos) (hγt j)
  have hge (j : Fin N) (x : E) : grad (e j) x = grad (a R 0) x + grad (γ j) x :=
    scaled_grad_add ((hcutR.test 0 one_pos).smooth.differentiable (by simp) x)
      ((hγt j).smooth.differentiable (by simp) x)
  have heb (j : Fin N) (x : E) :
      ‖e j x‖ ≤ Aa + AE * (C * 2) ∧ ‖grad (e j) x‖ ≤ Aa + AE * (C * 2) := by
    have h1 := hAEb _ (hγ j) (C * 2) (by positivity)
      ((hγn j).trans (ENNReal.ofReal_le_ofReal hbd)) x
    refine ⟨norm_add_le_of_le (hAab x).1 h1.1, ?_⟩
    rw [hge]
    exact norm_add_le_of_le (hAab x).2 h1.2
  obtain ⟨h₀, hg₀⟩ := scaled_datum hD.isOpen hR0.le hballs het hb
  have hw₀ : ⇑(w 0 : L2G) =ᵐ[volume]
      D.indicator (grad fun x => b x + ∑ j, e j (x - y j)) := by
    filter_upwards [hw0, hg] with x hx hgx
    rw [hx, hgx]
    simp_rw [← hge]
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD, indicator_of_mem hxD, hg₀ x hxD]
    · rw [indicator_of_notMem hxD, indicator_of_notMem hxD, zero_add]
      exact Finset.sum_eq_zero fun j _ =>
        scaled_grad_eq_zero (scaled_translate_support hR0.le hballs het hxD j)
  obtain ⟨u, p, hsol, hpath⟩ := classical_of_mild hSm hD hvel hS hwc hFc hFe hmild h₀ hw₀
  have h : scaled_IsSum P C R κ (C * 2) D y vel (a R) u (fun t => w t) (fun t => v t) :=
    { R_pos := hR0
      C_pos := hC
      κ_pos := hκ
      κ_lt := hκ1
      B_nonneg := by positivity
      isOpen := hD.isOpen
      isVel := hvel
      cut := hcutR
      balls := hballs
      disj := hdisj
      path_grad := fun t ht => (hpath t ht).1
      path_vel := fun t ht => (hpath t ht).2
      sum := hsum
      rate := fun t ht => (hv t ht).trans (by
        have := ht.2
        have h1 : 0 ≤ (1 - t) ^ (κ - 1 / 4) := Real.rpow_nonneg (by linarith) _
        gcongr) }
  have hup (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :=
    h.scaled_rate_upper hU hCU.le (fun t ht => (hUb t ht).2) ht
  obtain ⟨A₀, hA₀⟩ := scaled_energy hD h₀ hsol
  refine ⟨e, u, p, fun j => ⟨het j, heb j⟩, h₀, hsol,
    fun u' p' h' => classical_unique hD hvel hS h₀ hsol h', ?_, fun t ht => ?_⟩
  · ext z
    constructor
    · rintro ⟨hz, hsing⟩
      by_contra hne
      by_cases hzD : z ∈ D
      · exact h.scaled_interior hsol hA₀ hzD hne hsing
      · exact h.scaled_wall hSol hSSS hD hsol hc₂.le hup
          (by rw [hD.isOpen.frontier_eq]; exact ⟨hz, hzD⟩) hsing
    · rintro ⟨j, rfl⟩
      exact ⟨subset_closure (hballs j (mem_closedBall_self (by positivity))),
        h.scaled_singular hb₀ hc₀ hconc j⟩
  · have ht0 : t ∈ Ico (0 : ℝ) 1 := ⟨hθ0.le.trans ht.1, ht.2⟩
    have hm : AEStronglyMeasurable (grad (u t)) (volume.restrict D) :=
      (aestronglyMeasurable_indicator_iff hDm).1
        ((Lp.aestronglyMeasurable (w t : L2G)).congr (hpath t ht0).1)
    rw [gradSq, ← scaled_eLpNorm_two hm]
    exact ⟨h.scaled_rate_lower hU hcU ⟨0, hN⟩ (hUb t ht0).1 ht0 (hθ t ht), hup t ht0⟩

end NoSlip
