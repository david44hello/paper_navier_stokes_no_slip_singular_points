-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# The zero extension of a no-slip field

The zero extension is Lipschitz with compact support. Integration by parts for Lipschitz
functions shows that it is solenoidal in the weak sense.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The derivative of a field that is smooth up to the wall of a bounded domain is bounded. -/
theorem fieldSpace_exists_bound {Ω : Set E} (hO : IsOpen Ω) (hB : Bornology.IsBounded Ω)
    {b : E → E} (hb : ContDiffOn ℝ ∞ b (closure Ω)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ω, ‖fderiv ℝ b x‖ ≤ M := by
  have key : ∃ M : ℝ, ∀ x ∈ closure Ω ∩ Ω, ‖fderiv ℝ b x‖ ≤ M := by
    refine hB.isCompact_closure.induction_on (p := fun s => ∃ M : ℝ, ∀ x ∈ s ∩ Ω,
      ‖fderiv ℝ b x‖ ≤ M) ⟨0, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨M, hM⟩
      exact ⟨M, fun x hx => hM x ⟨hst hx.1, hx.2⟩⟩
    · rintro s t ⟨M, hM⟩ ⟨N, hN⟩
      refine ⟨max M N, fun x hx => ?_⟩
      rcases hx.1 with h | h
      · exact (hM x ⟨h, hx.2⟩).trans (le_max_left _ _)
      · exact (hN x ⟨h, hx.2⟩).trans (le_max_right _ _)
    · intro x hx
      have h1 : ContDiffWithinAt ℝ (0 + 1) b (closure Ω) x := (hb x hx).of_le (by simp)
      obtain ⟨u, hu, -, -, f', hf', hf'c⟩ :=
        (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (by simp)).1 h1
      rw [insert_eq_of_mem hx] at hu
      have h2 : ∀ᶠ y in 𝓝[closure Ω] x, ‖f' y‖ < ‖f' x‖ + 1 :=
        hf'c.continuousWithinAt.norm.eventually_lt_const (lt_add_one _)
      refine ⟨u ∩ {y | ‖f' y‖ < ‖f' x‖ + 1}, inter_mem hu h2, ‖f' x‖ + 1, fun y hy => ?_⟩
      have h3 : HasFDerivAt b (f' y) y := (hf' y hy.1.1).hasFDerivAt
        (mem_of_superset (hO.mem_nhds hy.2) subset_closure)
      rw [h3.fderiv]
      exact le_of_lt hy.1.2
  obtain ⟨M, hM⟩ := key
  exact ⟨max M 0, le_max_right _ _, fun x hx =>
    (hM x ⟨subset_closure hx, hx⟩).trans (le_max_left _ _)⟩

/-- A field that vanishes on the wall is bounded by the bound of its derivative times the distance
to any exterior point. -/
theorem fieldSpace_exit {Ω : Set E} (hO : IsOpen Ω) {b : E → E} (hc : ContinuousOn b (closure Ω))
    (hd : ∀ x ∈ Ω, DifferentiableAt ℝ b x) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x ∈ Ω, ‖fderiv ℝ b x‖ ≤ M) (h0 : ∀ x ∈ frontier Ω, b x = 0) {x y : E}
    (hx : x ∈ Ω) (hy : y ∉ Ω) : ‖b x‖ ≤ M * ‖x - y‖ := by
  set γ : ℝ → E := fun t => x + t • (y - x) with hγ
  have hγc : Continuous γ := by fun_prop
  set S : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Ωᶜ with hS
  have hSc : IsClosed S := isClosed_Icc.inter (hO.isClosed_compl.preimage hγc)
  have hSne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [hγ] using hy⟩
  have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf S with hT
  have hTS : T ∈ S := hSc.csInf_mem hSne hSb
  have hTpos : 0 < T := by
    refine lt_of_le_of_ne hTS.1.1 fun h => ?_
    have := hTS.2
    rw [← h] at this
    simp [hγ, hx] at this
  have hin : ∀ t ∈ Ico 0 T, γ t ∈ Ω := by
    intro t ht
    by_contra hcon
    exact absurd (csInf_le hSb (show t ∈ S from ⟨⟨ht.1, ht.2.le.trans hTS.1.2⟩, hcon⟩))
      (not_le.2 ht.2)
  have hTcl : γ T ∈ closure Ω := by
    have h1 : T ∈ closure (Ico 0 T) := by
      rw [closure_Ico hTpos.ne]
      exact ⟨hTpos.le, le_rfl⟩
    exact map_mem_closure hγc h1 hin
  have hbT : b (γ T) = 0 := by
    refine h0 _ ?_
    rw [hO.frontier_eq]
    exact ⟨hTcl, hTS.2⟩
  have hmaps : MapsTo γ (Icc 0 T) (closure Ω) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]; exact hTcl
    · exact subset_closure (hin t ⟨ht.1, h⟩)
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment (f := b ∘ γ)
    (f' := fun t => fderiv ℝ b (γ t) (y - x)) (C := M * ‖y - x‖) (a := 0) (b := T)
    (hc.comp hγc.continuousOn hmaps) (fun t ht => ?_) (fun t ht => ?_) T ⟨hTpos.le, le_rfl⟩
  · simp only [Function.comp_apply, hbT, zero_sub, norm_neg, sub_zero] at hmv
    have hγ0 : γ 0 = x := by simp [hγ]
    rw [hγ0] at hmv
    refine hmv.trans ?_
    rw [norm_sub_rev x y]
    exact mul_le_of_le_one_right (by positivity) hTS.1.2
  · have h1 : HasDerivAt γ (y - x) t := by
      show HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) t
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    exact ((hd _ (hin t ht)).hasFDerivAt.comp_hasDerivAt t h1).hasDerivWithinAt
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM _ (hin t ht)) (norm_nonneg _))

/-- The zero extension of a field that vanishes on the wall is Lipschitz. -/
theorem fieldSpace_lipschitz {Ω : Set E} (hO : IsOpen Ω) {b : E → E}
    (hc : ContinuousOn b (closure Ω)) (hd : ∀ x ∈ Ω, DifferentiableAt ℝ b x) {M : ℝ≥0}
    (hM : ∀ x ∈ Ω, ‖fderiv ℝ b x‖ ≤ M) (h0 : ∀ x ∈ frontier Ω, b x = 0) :
    LipschitzWith M (Ω.indicator b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hex := @fieldSpace_exit Ω hO b hc hd M M.2 hM h0
  by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
  · rw [indicator_of_mem hx, indicator_of_mem hy]
    by_cases hseg : segment ℝ y x ⊆ Ω
    · exact (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le (fun z hz => hd z (hseg hz))
        (fun z hz => hM z (hseg hz)) (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
    · obtain ⟨z, hz, hzΩ⟩ := not_subset.1 hseg
      have h1 := hex hx hzΩ
      have h2 := hex hy hzΩ
      have h3 : dist y z + dist z x = dist y x := dist_add_dist_of_mem_segment hz
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev z x, norm_sub_rev y x] at h3
      calc ‖b x - b y‖ ≤ ‖b x‖ + ‖b y‖ := norm_sub_le _ _
        _ ≤ M * ‖x - z‖ + M * ‖y - z‖ := add_le_add h1 h2
        _ = M * ‖x - y‖ := by rw [← h3]; ring
  · rw [indicator_of_mem hx, indicator_of_notMem hy, sub_zero]
    exact hex hx hy
  · rw [indicator_of_notMem hx, indicator_of_mem hy, zero_sub, norm_neg, norm_sub_rev]
    exact hex hy hx
  · rw [indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
    positivity

/-- Outside the boundary the derivative of the zero extension is the derivative of the field
in the domain and zero outside. -/
theorem fieldSpace_fderiv_indicator {Ω : Set E} (hO : IsOpen Ω) (hF : volume (frontier Ω) = 0)
    (b : E → E) :
    ∀ᵐ x ∂(volume : Measure E), (x ∈ Ω → fderiv ℝ (Ω.indicator b) x = fderiv ℝ b x) ∧
      (x ∉ Ω → fderiv ℝ (Ω.indicator b) x = 0) := by
  have h1 : ∀ᵐ x ∂(volume : Measure E), x ∉ frontier Ω := measure_eq_zero_iff_ae_notMem.1 hF
  filter_upwards [h1] with x hx
  constructor
  · intro hxΩ
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hO.mem_nhds hxΩ] with y hy using indicator_of_mem hy b
  · intro hxΩ
    have h2 : x ∉ closure Ω := fun h => hx (by rw [hO.frontier_eq]; exact ⟨h, hxΩ⟩)
    have h3 : Ω.indicator b =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h2] with y hy
      exact indicator_of_notMem (fun h => hy (subset_closure h)) b
    rw [h3.fderiv_eq]
    simp

/-- The gradient of the zero extension is the zero extension of the gradient almost everywhere. -/
theorem fieldSpace_grad_indicator {Ω : Set E} (hO : IsOpen Ω) (hF : volume (frontier Ω) = 0)
    (b : E → E) : grad (Ω.indicator b) =ᵐ[volume] Ω.indicator (grad b) := by
  filter_upwards [fieldSpace_fderiv_indicator hO hF b] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [indicator_of_mem hxΩ, grad, grad, hx.1 hxΩ]
  · rw [indicator_of_notMem hxΩ, grad, hx.2 hxΩ]
    ext i j
    simp

/-- Integration by parts for a compactly supported Lipschitz field. -/
theorem fieldSpace_parts {u : E → E} {C D : ℝ≥0} (hu : LipschitzWith C u)
    (hc : HasCompactSupport u) {ψ : E → ℝ} (hψ : LipschitzWith D ψ) (hψd : Differentiable ℝ ψ)
    (e : E) (j : Fin 3) :
    ∫ x, (fderiv ℝ u x e) j * ψ x = -∫ x, u x j * fderiv ℝ ψ x e := by
  have huj : LipschitzWith C fun x => u x j := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine le_trans ?_ (hu.dist_le_mul x y)
    rw [dist_eq_norm, dist_eq_norm]
    exact PiLp.norm_apply_le (u x - u y) j
  have hcj : HasCompactSupport fun x => u x j :=
    hc.comp_left (g := fun v : E => v j) (by simp)
  have h := hψ.integral_lineDeriv_mul_eq (μ := (volume : Measure E)) huj hcj (-e)
  have h1 : ∫ x, lineDeriv ℝ (fun x => u x j) x (- -e) * ψ x = ∫ x, (fderiv ℝ u x e) j * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [hu.ae_differentiableAt (μ := (volume : Measure E))] with x hx
    have h2 : HasFDerivAt (fun x => u x j)
        ((EuclideanSpace.proj j : E →L[ℝ] ℝ).comp (fderiv ℝ u x)) x :=
      (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp x hx.hasFDerivAt
    rw [neg_neg, h2.differentiableAt.lineDeriv_eq_fderiv, h2.fderiv]
    simp
  have h2 : ∫ x, lineDeriv ℝ ψ x (-e) * u x j = -∫ x, u x j * fderiv ℝ ψ x e := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [(hψd x).lineDeriv_eq_fderiv, map_neg]
    ring
  rw [← h1, ← h, h2]

/-- A linear functional on three-space is the sum of its values on the coordinates. -/
theorem fieldSpace_apply_eq_sum (A : E →L[ℝ] ℝ) (v : E) : A v = ∑ i, v i * A (ee i) := by
  have h : v = ∑ i, v i • ee i := by
    ext j
    simp [ee, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp [map_sum]

/-- The entries of the derivative of a compactly supported Lipschitz field are integrable
against continuous functions. -/
theorem fieldSpace_integrable {u : E → E} {C : ℝ≥0} (hu : LipschitzWith C u)
    (hc : HasCompactSupport u) {ψ : E → ℝ} (hψ : Continuous ψ) (e : E) (j : Fin 3) :
    Integrable fun x => (fderiv ℝ u x e) j * ψ x := by
  have hmeas : Measurable fun x => (fderiv ℝ u x e) j * ψ x :=
    ((EuclideanSpace.proj j : E →L[ℝ] ℝ).measurable.comp (measurable_fderiv_apply_const ℝ u e)).mul
      hψ.measurable
  have hsupp : Function.support (fun x => (fderiv ℝ u x e) j * ψ x) ⊆ tsupport u := by
    intro x hx
    by_contra hxu
    refine hx ?_
    have : fderiv ℝ u x = 0 := by
      by_contra h
      exact hxu (support_fderiv_subset ℝ h)
    simp [this]
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  obtain ⟨P, hP⟩ := hc.isCompact.exists_bound_of_continuousOn hψ.continuousOn
  refine Measure.integrableOn_of_bounded (M := C * ‖e‖ * P) hc.isCompact.measure_lt_top.ne
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hc.isCompact.measurableSet] with x hx
  rw [norm_mul]
  refine mul_le_mul ?_ (hP x hx) (norm_nonneg _) (by positivity)
  exact (PiLp.norm_apply_le _ j).trans ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _)))

/-- A compactly supported Lipschitz field whose divergence vanishes almost everywhere is
solenoidal in the weak sense. -/
theorem fieldSpace_weak_div {u : E → E} {C D : ℝ≥0} (hu : LipschitzWith C u)
    (hc : HasCompactSupport u) (hdiv : ∀ᵐ x ∂(volume : Measure E), divg u x = 0) {ψ : E → ℝ}
    (hψ : LipschitzWith D ψ) (hψ1 : ContDiff ℝ 1 ψ) : ∫ x, fderiv ℝ ψ x (u x) = 0 := by
  have hψ' : Continuous (fderiv ℝ ψ) := hψ1.continuous_fderiv (by simp)
  have h1 : ∀ i : Fin 3, Integrable fun x => u x i * fderiv ℝ ψ x (ee i) := by
    intro i
    have hcont : Continuous fun x => u x i * fderiv ℝ ψ x (ee i) :=
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp hu.continuous).mul
        (hψ'.clm_apply continuous_const)
    refine hcont.integrable_of_hasCompactSupport ?_
    exact (hc.comp_left (g := fun v : E => v i) (by simp)).mul_right
  calc ∫ x, fderiv ℝ ψ x (u x) = ∫ x, ∑ i, u x i * fderiv ℝ ψ x (ee i) := by
        exact integral_congr_ae (Eventually.of_forall fun x => fieldSpace_apply_eq_sum _ _)
    _ = ∑ i, ∫ x, u x i * fderiv ℝ ψ x (ee i) := integral_finsetSum _ fun i _ => h1 i
    _ = -∑ i, ∫ x, (fderiv ℝ u x (ee i)) i * ψ x := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [fieldSpace_parts hu hc hψ (hψ1.differentiable (by simp)) (ee i) i, neg_neg]
    _ = -∫ x, ∑ i, (fderiv ℝ u x (ee i)) i * ψ x := by
        rw [integral_finsetSum _ fun i _ => fieldSpace_integrable hu hc hψ1.continuous (ee i) i]
    _ = 0 := by
        rw [neg_eq_zero]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hdiv] with x hx
        rw [← Finset.sum_mul]
        rw [divg] at hx
        rw [hx, zero_mul, Pi.zero_apply]

end NoSlip
