-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Pushing a smooth bounded domain into itself

Near a boundary point a constant direction moves the closed domain into the open domain. A
finite cover of the boundary glues these directions to one smooth vector field. The boundary
is a null set.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Pointwise

noncomputable section

namespace NoSlip

/-- Near a boundary point one constant direction, and all directions close to it, move the
closed domain into the open domain. -/
theorem fieldSpace_local_push {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) {x₀ : E}
    (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (v : E) (δ : ℝ), 0 < δ ∧ ∀ x ∈ closure Ω, dist x x₀ < δ → ∀ τ ∈ Ioc 0 δ, ∀ e : E,
      ‖e‖ ≤ δ → x + τ • (v + e) ∈ Ω := by
  obtain ⟨ρ, U, hU, hxU, hρ, hd, heq⟩ := hΩ.smooth_boundary x₀ hx₀
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ ρ x₀ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hd (ContinuousLinearMap.ext hcon)
  set v : E := -(fderiv ℝ ρ x₀ w)⁻¹ • w with hv
  have hAv : fderiv ℝ ρ x₀ v = -1 := by
    rw [hv, map_smul, smul_eq_mul, neg_mul, inv_mul_cancel₀ hw]
  have hcont : Continuous fun q : E × E => fderiv ℝ ρ q.1 (v + q.2) :=
    ((hρ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
      (continuous_const.add continuous_snd)
  have hev : ∀ᶠ q : E × E in 𝓝 (x₀, 0), fderiv ℝ ρ q.1 (v + q.2) < 0 ∧ q.1 ∈ U := by
    refine (hcont.continuousAt.eventually_lt continuousAt_const ?_).and
      (continuous_fst.continuousAt.eventually (hU.mem_nhds hxU))
    simp [hAv]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hP : 0 < 2 * (‖v‖ + 2) := by positivity
  refine ⟨v, min 1 (ε / (2 * (‖v‖ + 2))), by positivity, ?_⟩
  set δ := min 1 (ε / (2 * (‖v‖ + 2))) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (‖v‖ + 2) ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * (‖v‖ + 2)) := min_le_right _ _
    rw [le_div_iff₀ hP] at h1
    linarith
  intro x hx hxd τ hτ e he
  have hδε : δ < ε := by nlinarith [norm_nonneg v]
  have hseg : ∀ s ∈ Icc 0 τ, fderiv ℝ ρ (x + s • (v + e)) (v + e) < 0 ∧ x + s • (v + e) ∈ U := by
    intro s hs
    refine hball (y := (x + s • (v + e), e)) ?_
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · have h1 : dist (x + s • (v + e)) x₀ ≤ dist x x₀ + ‖s • (v + e)‖ := by
        rw [dist_eq_norm, dist_eq_norm]
        calc ‖x + s • (v + e) - x₀‖ = ‖(x - x₀) + s • (v + e)‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h2 : ‖s • (v + e)‖ ≤ δ * (‖v‖ + 1) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        have : ‖v + e‖ ≤ ‖v‖ + 1 := (norm_add_le _ _).trans (by linarith)
        exact mul_le_mul (hs.2.trans hτ.2) this (norm_nonneg _) hδ.le
      show dist (x + s • (v + e)) x₀ < ε
      nlinarith
    · show dist e 0 < ε
      rw [dist_zero_right]
      linarith
  have hxU' : x ∈ U := by
    have := (hseg 0 ⟨le_rfl, hτ.1.le⟩).2
    simpa using this
  have hρx : ρ x ≤ 0 := by
    have h1 : x ∈ closure (Ω ∩ U) := by
      rw [inter_comm]
      exact hU.inter_closure ⟨hxU', hx⟩
    have h2 : closure (Ω ∩ U) ⊆ {y | ρ y ≤ 0} := by
      refine closure_minimal ?_ (isClosed_le hρ.continuous continuous_const)
      rw [heq]
      exact fun y hy => le_of_lt hy.2
    exact h2 h1
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ρ (x + s • (v + e)))
      (fderiv ℝ ρ (x + s • (v + e)) (v + e)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s • (v + e)) (v + e) s := by
      simpa using ((hasDerivAt_id s).smul_const (v + e)).const_add x
    exact ((hρ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
  have hanti : StrictAntiOn (fun s : ℝ => ρ (x + s • (v + e))) (Icc 0 τ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 τ)
      (fun s _ => (hder s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [(hder s).deriv]
    exact (hseg s (interior_subset hs)).1
  have hlt := hanti (left_mem_Icc.2 hτ.1.le) (right_mem_Icc.2 hτ.1.le) hτ.1
  have hmem : x + τ • (v + e) ∈ {y ∈ U | ρ y < 0} :=
    ⟨(hseg τ ⟨hτ.1.le, le_rfl⟩).2, lt_of_lt_of_le hlt (by simpa using hρx)⟩
  rw [← heq] at hmem
  exact hmem.1

/-- The boundary of a smooth bounded domain is a null set. -/
theorem fieldSpace_volume_frontier {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    volume (frontier Ω) = 0 := by
  refine measure_null_of_locally_null _ fun x₀ hx₀ => ?_
  obtain ⟨v, δ, hδ, hpush⟩ := fieldSpace_local_push hΩ hx₀
  refine ⟨frontier Ω ∩ ball x₀ δ, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ hδ)), ?_⟩
  have key : ∀ y ∈ frontier Ω ∩ ball x₀ δ, ∀ y' ∈ frontier Ω, ∀ t ∈ Ioc 0 δ, y' ≠ y + t • v := by
    intro y hy y' hy' t ht h
    have h1 := hpush y (frontier_subset_closure hy.1) hy.2 t ht 0 (by simpa using hδ.le)
    rw [add_zero, ← h] at h1
    rw [hΩ.isOpen.frontier_eq] at hy'
    exact hy'.2 h1
  have hanti : ∀ m n : ℕ, m < n → δ / (n + 1 : ℝ) < δ / (m + 1 : ℝ) := by
    intro m n hmn
    have : (m : ℝ) < n := by exact_mod_cast hmn
    exact div_lt_div_of_pos_left hδ (by positivity) (by linarith)
  have hle : ∀ m : ℕ, δ / (m + 1 : ℝ) ≤ δ := fun m => div_le_self hδ.le (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have hdisj : ∀ m n : ℕ, m < n → Disjoint
      ({(δ / (m + 1 : ℝ)) • v} + (frontier Ω ∩ ball x₀ δ))
      ({(δ / (n + 1 : ℝ)) • v} + (frontier Ω ∩ ball x₀ δ)) := by
    intro m n hmn
    rw [Set.disjoint_left]
    rintro z hz1 hz2
    rw [singleton_add] at hz1 hz2
    obtain ⟨y, hy, rfl⟩ := hz1
    obtain ⟨y', hy', h⟩ := hz2
    have h0 : (0 : ℝ) < δ / (n + 1 : ℝ) := by positivity
    refine key y hy y' hy'.1 (δ / (m + 1 : ℝ) - δ / (n + 1 : ℝ))
      ⟨sub_pos.2 (hanti m n hmn), by linarith [hle m]⟩ ?_
    have h' : (δ / (n + 1 : ℝ)) • v + y' = (δ / (m + 1 : ℝ)) • v + y := h
    rw [sub_smul]
    have : y' = (δ / (m + 1 : ℝ)) • v + y - (δ / (n + 1 : ℝ)) • v := by rw [← h']; abel
    rw [this]; abel
  refine Measure.addHaar_eq_zero_of_disjoint_translates volume
    (fun n : ℕ => (δ / (n + 1 : ℝ)) • v) ?_ ?_
    (isClosed_frontier.measurableSet.inter measurableSet_ball)
  · refine (isBounded_iff_forall_norm_le.2 ⟨δ * ‖v‖, ?_⟩)
    rintro _ ⟨n, rfl⟩
    have h0 : (0 : ℝ) < δ / (n + 1 : ℝ) := by positivity
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
    exact mul_le_mul_of_nonneg_right (hle n) (norm_nonneg v)
  · intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hdisj m n h
    · exact (hdisj n m h).symm

/-- The local direction together with a bump function. -/
theorem fieldSpace_local_bump {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) (x₀ : E)
    (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (v : E) (χ : E → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ᶠ x in 𝓝 x₀, χ x = 1) ∧
      (∀ x, χ x ≠ 0 → dist x x₀ < δ / 2) ∧
      ∀ x ∈ closure Ω, dist x x₀ < δ → ∀ τ ∈ Ioc 0 δ, ∀ e : E,
        ‖e‖ ≤ δ → x + τ • (v + e) ∈ Ω := by
  obtain ⟨v, δ, hδ, hpush⟩ := fieldSpace_local_push hΩ hx₀
  let β : ContDiffBump x₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨v, β, δ, hδ, β.contDiff, β.hasCompactSupport, fun x => ⟨β.nonneg, β.le_one⟩,
    β.eventuallyEq_one, fun x hx => ?_, hpush⟩
  have : x ∈ Function.support β := hx
  rw [β.support_eq] at this
  exact this

/-- One smooth compactly supported vector field moves the closed domain into the open domain,
with a margin that is proportional to the length of the step. -/
theorem fieldSpace_push {Ω : Set E} (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (n : E → E) (c : ℝ), ContDiff ℝ ∞ n ∧ HasCompactSupport n ∧ 0 < c ∧
      ∀ x ∈ closure Ω, ∀ τ ∈ Ioc 0 c, ∀ e : E, ‖e‖ ≤ c → x + τ • (n x + e) ∈ Ω := by
  have hcomp : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hfr : IsCompact (frontier Ω) :=
    hcomp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose! v χ δ hδ hχs hχc hχ01 hχ1 hχd hpush using fieldSpace_local_bump hΩ
  obtain ⟨t, ht, hcover⟩ := hfr.elim_nhds_subcover (fun p => interior {x | χ p x = 1})
    fun p hp => interior_mem_nhds.2 (hχ1 p hp)
  set n : E → E := fun x => ∑ p ∈ t, χ p x • v p with hn
  have hns : ContDiff ℝ ∞ n :=
    ContDiff.sum fun p hp => (hχs p (ht p hp)).smul contDiff_const
  have hnc : HasCompactSupport n := by
    refine HasCompactSupport.intro (K := ⋃ p ∈ t, tsupport (χ p))
      (t.isCompact_biUnion fun p hp => hχc p (ht p hp)) fun x hx => ?_
    simp only [mem_iUnion, not_exists] at hx
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [image_eq_zero_of_notMem_tsupport (hx p hp), zero_smul]
  obtain ⟨N, hN⟩ := hnc.exists_bound_of_continuous hns.continuous
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  set V : ℝ := ∑ p ∈ t, ‖v p‖ with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun p _ => norm_nonneg _
  set O : Set E := ⋃ p ∈ t, interior {x | χ p x = 1} with hO
  have hOo : IsOpen O := isOpen_biUnion fun p _ => isOpen_interior
  have hKc : IsCompact (closure Ω \ O) := hcomp.diff hOo
  have hKΩ : closure Ω \ O ⊆ Ω := by
    intro x hx
    by_contra hxΩ
    refine hx.2 (hcover ?_)
    rw [hΩ.isOpen.frontier_eq]
    exact ⟨hx.1, hxΩ⟩
  obtain ⟨η, hη, hthick⟩ := hKc.exists_thickening_subset_open hΩ.isOpen hKΩ
  have hc : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c ≤ 1 ∧ c * (N + 1) < η ∧
      ∀ p ∈ t, c ≤ δ p ∧ c * V < δ p / 2 := by
    have hlin : ∀ (a : ℝ) (b : ℝ), 0 < b → ∀ᶠ c : ℝ in 𝓝[>] 0, c * a < b := by
      intro a b hb
      have : Tendsto (fun c : ℝ => c * a) (𝓝[>] 0) (𝓝 (0 * a)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at this
      exact this.eventually_lt_const hb
    refine (eventually_mem_nhdsWithin).and (((hlin 1 1 one_pos).mono fun c h => by linarith).and
      ((hlin _ _ hη).and ((Finset.eventually_all t).2 fun p hp => ?_)))
    exact ((hlin 1 _ (hδ p (ht p hp))).mono fun c h => by linarith).and
      (hlin V _ (half_pos (hδ p (ht p hp))))
  obtain ⟨c, hc0, hc1, hcη, hct⟩ := hc.exists
  refine ⟨n, c, hns, hnc, hc0, fun x hx τ hτ e he => ?_⟩
  -- partial sums stay in the closed domain
  have hpart : ∀ s ⊆ t, x + τ • ∑ p ∈ s, χ p x • v p ∈ closure Ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using hx
    | insert p s hps ih =>
      intro hsub
      have hpt : p ∈ t := hsub (Finset.mem_insert_self p s)
      have hy := ih ((Finset.subset_insert p s).trans hsub)
      rw [Finset.sum_insert hps]
      by_cases h0 : χ p x = 0
      · simpa [h0] using hy
      have hpos : 0 < χ p x := lt_of_le_of_ne (hχ01 p (ht p hpt) x).1 (Ne.symm h0)
      have hdist : dist (x + τ • ∑ p ∈ s, χ p x • v p) p < δ p := by
        have h1 : ‖∑ p ∈ s, χ p x • v p‖ ≤ V := by
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_sum fun q hq => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.subset_insert p s).trans hsub)
              fun q _ _ => norm_nonneg (v q))
          have hq' := hχ01 q (ht q (hsub (Finset.mem_insert_of_mem hq))) x
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq'.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hq'.2
        have h2 : ‖τ • ∑ p ∈ s, χ p x • v p‖ ≤ c * V := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1]
          exact mul_le_mul hτ.2 h1 (norm_nonneg _) hc0.le
        have h3 := hχd p (ht p hpt) x h0
        have h4 := (hct p hpt).2
        calc dist (x + τ • ∑ p ∈ s, χ p x • v p) p
            ≤ dist (x + τ • ∑ p ∈ s, χ p x • v p) x + dist x p := dist_triangle _ _ _
          _ = ‖τ • ∑ p ∈ s, χ p x • v p‖ + dist x p := by rw [dist_eq_norm, add_sub_cancel_left]
          _ < δ p := by linarith
      have h5 := hpush p (ht p hpt) _ hy hdist (τ * χ p x) ⟨mul_pos hτ.1 hpos, by
        have := (hct p hpt).1
        have h6 := (hχ01 p (ht p hpt) x).2
        calc τ * χ p x ≤ τ * 1 := mul_le_mul_of_nonneg_left h6 hτ.1.le
          _ ≤ δ p := by linarith [hτ.2]⟩ 0 (by simpa using (hδ p (ht p hpt)).le)
      refine subset_closure ?_
      convert h5 using 1
      rw [add_zero, smul_add, smul_smul]
      abel
  by_cases hxO : x ∈ O
  · simp only [hO, mem_iUnion] at hxO
    obtain ⟨p, hp, hxp⟩ := hxO
    have hone : χ p x = 1 := interior_subset hxp
    have hy := hpart (t.erase p) (Finset.erase_subset p t)
    have hdist : dist (x + τ • ∑ q ∈ t.erase p, χ q x • v q) p < δ p := by
      have h1 : ‖∑ q ∈ t.erase p, χ q x • v q‖ ≤ V := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun q hq => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p t)
            fun q _ _ => norm_nonneg (v q))
        have hq' := hχ01 q (ht q (Finset.mem_of_mem_erase hq)) x
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq'.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hq'.2
      have h2 : ‖τ • ∑ q ∈ t.erase p, χ q x • v q‖ ≤ c * V := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1]
        exact mul_le_mul hτ.2 h1 (norm_nonneg _) hc0.le
      have h3 := hχd p (ht p hp) x (by rw [hone]; exact one_ne_zero)
      have h4 := (hct p hp).2
      calc dist (x + τ • ∑ q ∈ t.erase p, χ q x • v q) p
          ≤ dist (x + τ • ∑ q ∈ t.erase p, χ q x • v q) x + dist x p := dist_triangle _ _ _
        _ = ‖τ • ∑ q ∈ t.erase p, χ q x • v q‖ + dist x p := by
            rw [dist_eq_norm, add_sub_cancel_left]
        _ < δ p := by linarith
    have h5 := hpush p (ht p hp) _ hy hdist τ ⟨hτ.1, hτ.2.trans (hct p hp).1⟩ e
      (he.trans (hct p hp).1)
    convert h5 using 1
    have h6 : n x = v p + ∑ q ∈ t.erase p, χ q x • v q := by
      rw [hn]
      simp only
      rw [← Finset.add_sum_erase t _ hp, hone, one_smul]
    rw [h6]
    simp only [smul_add]
    abel
  · refine hthick (mem_thickening_iff.2 ⟨x, ⟨hx, hxO⟩, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1]
    refine lt_of_le_of_lt (mul_le_mul hτ.2 ?_ (norm_nonneg _) hc0.le) hcη
    exact (norm_add_le _ _).trans (add_le_add (hN x) (he.trans hc1))

end NoSlip
