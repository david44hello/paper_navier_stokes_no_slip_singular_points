-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Scaling

/-!
# Return to physical variables (Section 5): dilations

How fields, domains, distances and the gradient integral change under a dilation, and the choice
of the small length.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The derivative of a field that is dilated in space and multiplied by a constant. -/
theorem main_fderiv_dilate (b : E → E) (c k : ℝ) (x : E) :
    fderiv ℝ (fun y => k • b (c • y)) x = (k * c) • fderiv ℝ b (c • x) := by
  have h1 : fderiv ℝ (fun y => k • b (c • y)) x = k • fderiv ℝ (fun y => b (c • y)) x :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun y => b (c • y)) k) x
  rw [h1, fderiv_comp_smul (f := b) c, smul_smul]

/-- The gradient of a dilated field. -/
theorem main_grad_dilate (b : E → E) (c k : ℝ) (x : E) :
    grad (fun y => k • b (c • y)) x = (k * c) • grad b (c • x) := by
  unfold grad
  rw [main_fderiv_dilate]
  rfl

/-- The divergence of a dilated field. -/
theorem main_divg_dilate (b : E → E) (c k : ℝ) (x : E) :
    divg (fun y => k • b (c • y)) x = (k * c) * divg b (c • x) := by
  unfold divg
  rw [main_fderiv_dilate, Finset.mul_sum]
  simp

/-- The closure of a dilated set. -/
theorem main_closure_dilate {c : ℝ} (hc : c ≠ 0) (Ω : Set E) :
    closure ((fun x : E => c • x) ⁻¹' Ω) = (fun x : E => c • x) ⁻¹' closure Ω :=
  ((Homeomorph.smulOfNeZero c hc).preimage_closure Ω).symm

/-- The boundary of a dilated set. -/
theorem main_frontier_dilate {c : ℝ} (hc : c ≠ 0) (Ω : Set E) :
    frontier ((fun x : E => c • x) ⁻¹' Ω) = (fun x : E => c • x) ⁻¹' frontier Ω :=
  ((Homeomorph.smulOfNeZero c hc).preimage_frontier Ω).symm

/-- A dilated no-slip field is a no-slip field of the dilated domain. -/
theorem main_field_dilate {Ω : Set E} {b : E → E} (hb : IsNoSlipField Ω b) {c : ℝ} (hc : c ≠ 0)
    (k : ℝ) : IsNoSlipField ((fun x => c • x) ⁻¹' Ω) (fun y => k • b (c • y)) where
  smooth := by
    rw [main_closure_dilate hc]
    exact (hb.smooth.comp (contDiff_const_smul c).contDiffOn (fun _ hx => hx)).const_smul k
  div_free x hx := by rw [main_divg_dilate, hb.div_free _ hx, mul_zero]
  no_slip x hx := by
    rw [main_frontier_dilate hc] at hx
    rw [hb.no_slip _ hx, smul_zero]

/-- The gradient integral of a dilated field. -/
theorem main_gradSq_dilate {Ω : Set E} (b : E → E) {c : ℝ} (hc : 0 < c) (k : ℝ) :
    gradSq ((fun x => c • x) ⁻¹' Ω) (fun y => k • b (c • y))
      = ENNReal.ofReal (k ^ 2 / c) * gradSq Ω b := by
  have hc0 : c ≠ 0 := hc.ne'
  have hemb : MeasurableEmbedding (fun x : E => c • x) :=
    (Homeomorph.smulOfNeZero c hc0).measurableEmbedding
  have hmap : Measure.map (fun x : E => c • x) volume
      = ENNReal.ofReal ((c ^ 3)⁻¹) • (volume : Measure E) := by
    have h := Measure.map_addHaar_smul (volume : Measure E) hc0
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h
    exact h
  have h1 : gradSq ((fun x => c • x) ⁻¹' Ω) (fun y => k • b (c • y))
      = ∫⁻ y in (fun x : E => c • x) ⁻¹' Ω,
          (fun z => ENNReal.ofReal ((k * c) ^ 2) * ‖grad b z‖ₑ ^ 2) (c • y) := by
    unfold gradSq
    refine lintegral_congr fun y => ?_
    simp only
    rw [main_grad_dilate, eNorm_smul, mul_pow, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h2 := hemb.lintegral_map (μ := volume.restrict ((fun x : E => c • x) ⁻¹' Ω))
    (fun z => ENNReal.ofReal ((k * c) ^ 2) * ‖grad b z‖ₑ ^ 2)
  rw [h1, ← h2, ← hemb.restrict_map, hmap, Measure.restrict_smul,
    lintegral_smul_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  unfold gradSq
  congr 2
  field_simp

/-- A field that is smooth on the closed domain has a bounded gradient near each point. -/
theorem main_grad_locally_bounded {Ω : Set E} (hΩ : IsOpen Ω) {b : E → E}
    (hb : ContDiffOn ℝ ∞ b (closure Ω)) {x : E} (hx : x ∈ closure Ω) :
    ∃ v ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ v ∩ Ω, ‖fderiv ℝ b y‖ ≤ M := by
  have h1 : ContDiffWithinAt ℝ (0 + 1) b (closure Ω) x := (hb x hx).of_le (by simp)
  obtain ⟨u, hu, -, f', hf', hc⟩ :=
    (contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp)).1 h1
  rw [insert_eq_of_mem hx] at hu
  have hxu : x ∈ u := mem_of_mem_nhdsWithin hx hu
  have h2 : ∀ᶠ y in 𝓝[u] x, ‖f' y‖ < ‖f' x‖ + 1 :=
    (hc.continuousWithinAt.norm).eventually_lt_const (lt_add_one _)
  obtain ⟨v, hv, hvu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hu
  obtain ⟨w, hw, hwu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h2
  refine ⟨interior v ∩ w, inter_mem (interior_mem_nhds.2 hv) hw, ‖f' x‖ + 1, ?_⟩
  rintro y ⟨⟨hyv, hyw⟩, hyΩ⟩
  have hyu : y ∈ u := hvu ⟨interior_subset hyv, subset_closure hyΩ⟩
  have hnh : u ∈ 𝓝 y := by
    refine mem_of_superset (inter_mem (isOpen_interior.mem_nhds hyv) (hΩ.mem_nhds hyΩ)) ?_
    exact fun z hz => hvu ⟨interior_subset hz.1, subset_closure hz.2⟩
  rw [((hf' y hyu).hasFDerivAt hnh).fderiv]
  exact (hwu ⟨hyw, hyu⟩).le

/-- The gradient integral of a field that is smooth on the closed bounded domain is finite. -/
theorem main_gradSq_lt_top {Ω : Set E} (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {b : E → E}
    (hb : ContDiffOn ℝ ∞ b (closure Ω)) : gradSq Ω b < ⊤ := by
  have hK : IsCompact (closure Ω) := hbd.isCompact_closure
  have hbound : ∃ M : ℝ, ∀ y ∈ closure Ω ∩ Ω, ‖fderiv ℝ b y‖ ≤ M := by
    refine hK.induction_on (p := fun s => ∃ M : ℝ, ∀ y ∈ s ∩ Ω, ‖fderiv ℝ b y‖ ≤ M)
      ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨M, hM⟩
      exact ⟨M, fun y hy => hM y ⟨hst hy.1, hy.2⟩⟩
    · rintro s t ⟨M, hM⟩ ⟨M', hM'⟩
      refine ⟨max M M', ?_⟩
      rintro y ⟨hy | hy, hyΩ⟩
      · exact (hM y ⟨hy, hyΩ⟩).trans (le_max_left _ _)
      · exact (hM' y ⟨hy, hyΩ⟩).trans (le_max_right _ _)
    · intro x hx
      obtain ⟨v, hv, M, hM⟩ := main_grad_locally_bounded hΩ hb hx
      exact ⟨v, mem_nhdsWithin_of_mem_nhds hv, M, hM⟩
  obtain ⟨M, hM⟩ := hbound
  have hg : ∀ y ∈ Ω, ‖grad b y‖ₑ ^ 2 ≤ ENNReal.ofReal (3 * M ^ 2) := by
    intro y hy
    have hMy := hM y ⟨subset_closure hy, hy⟩
    have h1 : ‖grad b y‖ ^ 2 ≤ 3 * M ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ i, ‖(grad b y) i‖ ^ 2 ≤ ∑ _i : Fin 3, M ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            calc ‖fderiv ℝ b y (ee i)‖ ≤ ‖fderiv ℝ b y‖ * ‖ee i‖ := ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ b y‖ := by simp [ee]
              _ ≤ M := hMy
        _ = 3 * M ^ 2 := by simp
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h1
  calc gradSq Ω b ≤ ∫⁻ _ in Ω, ENNReal.ofReal (3 * M ^ 2) :=
        setLIntegral_mono measurable_const hg
    _ = ENNReal.ofReal (3 * M ^ 2) * volume Ω := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbd.measure_lt_top

/-- A closed ball about a point of an open set that is shorter than the distance to the boundary
lies in the set. -/
theorem main_closedBall_subset {Ω : Set E} (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) {r : ℝ}
    (hr : 0 ≤ r) (h : r < infDist x (frontier Ω)) : closedBall x r ⊆ Ω := by
  have hconn : IsPreconnected (closedBall x r) := (convex_closedBall x r).isPreconnected
  refine hconn.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.2 subset_closure) ?_ ⟨x, mem_closedBall_self hr, hx⟩
  intro z hz
  by_contra hcon
  rw [mem_union, not_or, notMem_compl_iff] at hcon
  have hzf : z ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact ⟨hcon.2, hcon.1⟩
  have h1 := infDist_le_dist_of_mem (x := x) hzf
  rw [dist_comm] at h1
  exact absurd (h1.trans (mem_closedBall.1 hz)) (not_le.2 h)

/-- Dilation and distances. -/
theorem main_dist_dilate {l : ℝ} (hl : 0 < l) (z w : E) :
    dist z (l⁻¹ • w) * l = dist (l • z) w := by
  conv_rhs => rw [← smul_inv_smul₀ hl.ne' w]
  rw [dist_smul₀, Real.norm_of_nonneg hl.le, mul_comm]

/-- A length below which the scaled gradient integral is small. -/
theorem main_small_length {ν η : ℝ} (hν : 0 < ν) (hη : 0 < η) {g : ℝ≥0∞} (hg : g < ⊤) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ l, 0 < l → l ≤ m →
      ENNReal.ofReal (l / ν ^ 2) * g ≤ ENNReal.ofReal (η ^ 2) := by
  have hg0 : 0 ≤ g.toReal := ENNReal.toReal_nonneg
  refine ⟨min 1 (η ^ 2 * ν ^ 2 / (g.toReal + 1)), by positivity, min_le_left _ _, ?_⟩
  intro l hl hlm
  have h1 : l * (g.toReal + 1) ≤ η ^ 2 * ν ^ 2 :=
    (le_div_iff₀ (by positivity)).1 (hlm.trans (min_le_right _ _))
  rw [← ENNReal.ofReal_toReal hg.ne, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- The factor of the gradient rate in the physical variables. -/
theorem main_rate {ν T l t : ℝ} (hν : 0 < ν) (hT : 0 < T) (hl : l = √(ν * T)) (ht : t < T) :
    ν ^ (3 / 4 : ℝ) * (T - t) ^ (-(1 / 4) : ℝ)
      = (ν ^ 2 / l) ^ (1 / 2 : ℝ) * (1 - t / T) ^ (-(1 / 4) : ℝ) := by
  have h1 : 1 - t / T = (T - t) / T := by field_simp
  have h2 : 0 < T - t := sub_pos.2 ht
  have h3 : ν ^ 2 / l = ν ^ (3 / 2 : ℝ) * T ^ (-(1 / 2) : ℝ) := by
    rw [hl, Real.sqrt_eq_rpow, Real.mul_rpow hν.le hT.le, Real.rpow_neg hT.le]
    have h4 : ν ^ 2 = ν ^ (3 / 2 : ℝ) * ν ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hν]
      norm_num
    rw [h4]
    field_simp
  rw [h1, h3, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hν.le,
    ← Real.rpow_mul hT.le, Real.div_rpow h2.le hT.le]
  norm_num
  field_simp

end NoSlip
