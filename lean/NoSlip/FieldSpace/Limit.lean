-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FieldSpace.Lipschitz

/-!
# Limits of solenoidal test fields

If solenoidal test fields of a set have a common Lipschitz bound and a common compact support,
and tend to a field at every point, then the gradient of the limit is in the energy space, and
the velocity map recovers the limit. The proof uses that a closed subspace of a Hilbert space
is weakly closed.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- A bounded sequence that converges weakly against a dense set converges weakly. -/
theorem fieldSpace_weak_of_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g : ℕ → H} {g₀ : H} {S : Set H} (hS : Dense S) {R : ℝ} (hR : ∀ m, ‖g m‖ ≤ R)
    (hlim : ∀ s ∈ S, Tendsto (fun m => inner ℝ (g m) s) atTop (𝓝 (inner ℝ g₀ s))) (k : H) :
    Tendsto (fun m => inner ℝ (g m) k) atTop (𝓝 (inner ℝ g₀ k)) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D : ℝ := R + ‖g₀‖ + 1 with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨s, hs, hks⟩ := hS.exists_dist_lt k (show 0 < ε / (2 * D) by positivity)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (hlim s hs) (ε / 2) (by positivity)
  refine ⟨M, fun m hm => ?_⟩
  have h1 := hM m hm
  rw [Real.dist_eq, ← inner_sub_left] at h1 ⊢
  have h2 : inner ℝ (g m - g₀) k = inner ℝ (g m - g₀) s + inner ℝ (g m - g₀) (k - s) := by
    rw [← inner_add_right, add_sub_cancel]
  have h3 : |inner ℝ (g m - g₀) (k - s)| ≤ D * (ε / (2 * D)) := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) hDpos.le)
    · exact (norm_sub_le _ _).trans (by linarith [hR m])
    · rw [← dist_eq_norm]; exact hks.le
  have h4 : D * (ε / (2 * D)) = ε / 2 := by field_simp
  rw [h2]
  have h5 := abs_add_le (inner ℝ (g m - g₀) s) (inner ℝ (g m - g₀) (k - s))
  linarith

/-- The gradient of a Lipschitz field is bounded. -/
theorem fieldSpace_norm_grad_le {u : E → E} {C : ℝ≥0} (hu : LipschitzWith C u) (x : E) :
    ‖grad u x‖ ≤ 2 * C := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∀ i : Fin 3, ‖(grad u x) i‖ ^ 2 ≤ (C : ℝ) ^ 2 := by
    intro i
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine ((fderiv ℝ u x).le_opNorm (ee i)).trans ?_
    have h2 : ‖ee i‖ = 1 := by simp [ee]
    rw [h2, mul_one]
    exact norm_fderiv_le_of_lipschitz ℝ hu
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg (C : ℝ)]

/-- The gradient of a field is measurable. -/
theorem fieldSpace_measurable_grad (u : E → E) : Measurable (grad u) :=
  (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun i => measurable_fderiv_apply_const ℝ u (ee i))

/-- The gradient of a field vanishes outside the support of the field. -/
theorem fieldSpace_grad_support {u : E → E} {K : Set E} (hK : tsupport u ⊆ K) :
    Function.support (grad u) ⊆ K := by
  intro x hx
  by_contra hxK
  refine hx ?_
  have h1 : fderiv ℝ u x = 0 := by
    by_contra h
    exact hxK (hK (support_fderiv_subset ℝ h))
  ext i j
  simp [grad, h1]

/-- The square norm of the gradient has a bound that depends only on the Lipschitz constant and
the support. -/
theorem fieldSpace_eLpNorm_grad {u : E → E} {C : ℝ≥0} (hu : LipschitzWith C u) {K : Set E}
    (hK : tsupport u ⊆ K) :
    eLpNorm (grad u) 2 volume ≤ volume K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (2 * C) := by
  have hm := (fieldSpace_measurable_grad u).aestronglyMeasurable (μ := (volume : Measure E))
  rw [← eLpNorm_restrict_eq_of_support_subset hm (fieldSpace_grad_support hK)]
  refine (eLpNorm_le_of_ae_bound hm.restrict
    (Eventually.of_forall (fieldSpace_norm_grad_le hu))).trans ?_
  rw [Measure.restrict_apply_univ]

/-- The gradient of a compactly supported Lipschitz field is square integrable. -/
theorem fieldSpace_memLp_grad {u : E → E} {C : ℝ≥0} (hu : LipschitzWith C u) {K : Set E}
    (hKc : IsCompact K) (hK : tsupport u ⊆ K) : MemLp (grad u) 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 ((fieldSpace_eLpNorm_grad hu hK).trans_lt ?_)
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    hKc.measure_lt_top.ne) ENNReal.ofReal_lt_top

/-- One entry of a gradient field. -/
theorem fieldSpace_entry_smooth {k : E → G} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (i j : Fin 3) : ContDiff ℝ ∞ (fun x => k x i j) ∧ HasCompactSupport (fun x => k x i j) := by
  constructor
  · exact (contDiff_euclidean.1 ((contDiff_piLp 2).1 hk i)) j
  · exact hkc.comp_left (g := fun v : G => v i j) (by simp)

/-- The pairing of the gradient of a Lipschitz field with a smooth compactly supported field,
after integration by parts. -/
theorem fieldSpace_pairing {u : E → E} {C : ℝ≥0} (hu : LipschitzWith C u)
    (hc : HasCompactSupport u) {k : E → G} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    {gu gk : L2G} (hgu : ⇑gu =ᵐ[volume] grad u) (hgk : ⇑gk =ᵐ[volume] k) :
    inner ℝ gu gk = ∑ i, ∑ j, -∫ x, u x j * fderiv ℝ (fun y => k y i j) x (ee i) := by
  have hint : ∀ i j : Fin 3, Integrable fun x => (fderiv ℝ u x (ee i)) j * k x i j := fun i j =>
    fieldSpace_integrable hu hc (fieldSpace_entry_smooth hk hkc i j).1.continuous (ee i) j
  have h1 : inner ℝ gu gk = ∫ x, ∑ i, ∑ j, (fderiv ℝ u x (ee i)) j * k x i j := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hgu, hgk] with x hx hx'
    rw [hx, hx', PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [grad, mul_comm]
  rw [h1, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hs, hsc⟩ := fieldSpace_entry_smooth hk hkc i j
  obtain ⟨D, hD⟩ := hs.lipschitzWith_of_hasCompactSupport hsc (by simp)
  exact fieldSpace_parts hu hc hD (hs.differentiable (by simp)) (ee i) j

/-- Test fields of a set are test fields of three-space. -/
theorem fieldSpace_test_univ {D : Set E} {φ : E → E} (h : IsTestField D φ) :
    IsTestField univ φ := ⟨h.smooth, h.compact, subset_univ _, h.div_free⟩

/-- A pointwise limit of uniformly Lipschitz solenoidal test fields with a common compact
support has its gradient in the energy space, and the velocity map recovers the limit. -/
theorem fieldSpace_limit {Ω K : Set E} (hKc : IsCompact K) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {h : E → E} {C L : ℝ≥0} (hh : LipschitzWith C h)
    (hhK : tsupport h ⊆ K) {F : ℕ → E → E} (hF : ∀ m, IsTestField Ω (F m))
    (hFK : ∀ m, tsupport (F m) ⊆ K) (hFL : ∀ m, LipschitzWith L (F m))
    (hFb : ∀ m x, ‖F m x‖ ≤ L) (hlim : ∀ x, Tendsto (fun m => F m x) atTop (𝓝 (h x))) :
    ∃ g : Xs Ω, ⇑(g : L2G) =ᵐ[volume] grad h ∧ ⇑(vel g) =ᵐ[volume] h := by
  have hhc : HasCompactSupport h := hKc.of_isClosed_subset (isClosed_tsupport _) hhK
  have hhb : ∀ x, ‖h x‖ ≤ L := fun x =>
    le_of_tendsto (hlim x).norm (Eventually.of_forall fun m => hFb m x)
  have hhm : MemLp (grad h) 2 volume := fieldSpace_memLp_grad hh hKc hhK
  have hFm : ∀ m, MemLp (grad (F m)) 2 volume := fun m => fieldSpace_memLp_grad (hFL m) hKc (hFK m)
  set g₀ : L2G := hhm.toLp (grad h) with hg₀
  set g : ℕ → L2G := fun m => (hFm m).toLp (grad (F m)) with hg
  have hg₀e : ⇑g₀ =ᵐ[volume] grad h := hhm.coeFn_toLp
  have hge : ∀ m, ⇑(g m) =ᵐ[volume] grad (F m) := fun m => (hFm m).coeFn_toLp
  -- the gradients are bounded
  set R : ℝ≥0∞ := volume K ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal (2 * L) with hRdef
  have hRtop : R ≠ ⊤ := (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
    hKc.measure_lt_top.ne) ENNReal.ofReal_lt_top).ne
  have hR : ∀ m, ‖g m‖ ≤ R.toReal := by
    intro m
    rw [hg, Lp.norm_toLp]
    exact ENNReal.toReal_mono hRtop (fieldSpace_eLpNorm_grad (hFL m) (hFK m))
  -- the gradients converge weakly
  have hweak : ∀ k : L2G, Tendsto (fun m => inner ℝ (g m) k) atTop (𝓝 (inner ℝ g₀ k)) := by
    refine fieldSpace_weak_of_dense
      (Lp.dense_hasCompactSupport_contDiff (F := G) (μ := (volume : Measure E))
        (p := 2) (by simp)) hR ?_
    rintro s ⟨k, hsk, hkc, hk⟩
    have h1 : ∀ m, inner ℝ (g m) s =
        ∑ i, ∑ j, -∫ x, F m x j * fderiv ℝ (fun y => k y i j) x (ee i) := fun m =>
      fieldSpace_pairing (hFL m) (hF m).compact hk hkc (hge m) hsk
    rw [fieldSpace_pairing hh hhc hk hkc hg₀e hsk]
    simp_rw [h1]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => Tendsto.neg ?_
    obtain ⟨hs, hsc⟩ := fieldSpace_entry_smooth hk hkc i j
    set q : E → ℝ := fun x => fderiv ℝ (fun y => k y i j) x (ee i) with hq
    have hqc : Continuous q := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    have hqs : HasCompactSupport q := hsc.fderiv_apply ℝ (ee i)
    refine tendsto_integral_of_dominated_convergence (fun x => L * ‖q x‖) (fun m => ?_)
      ((hqc.norm.integrable_of_hasCompactSupport hqs.norm).const_mul _) (fun m => ?_) ?_
    · exact (((EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.comp
        (hFL m).continuous).mul hqc).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ j).trans (hFb m x)) (norm_nonneg _)
    · refine Eventually.of_forall fun x => Tendsto.mul_const _ ?_
      exact ((EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.tendsto _).comp (hlim x)
  -- the limit is in the closed subspace
  have hgX : ∀ m, g m ∈ Xs Ω := fun m =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F m, hF m, hge m⟩)
  have hg₀X : g₀ ∈ Xs Ω := by
    rw [← Submodule.orthogonal_orthogonal (Xs Ω), Submodule.mem_orthogonal]
    intro u hu
    have h1 : ∀ m, inner ℝ (g m) u = 0 := fun m =>
      (Submodule.mem_orthogonal _ _).1 hu (g m) (hgX m)
    have h2 := hweak u
    simp_rw [h1] at h2
    rw [real_inner_comm]
    exact (tendsto_nhds_unique h2 tendsto_const_nhds)
  refine ⟨⟨g₀, hg₀X⟩, hg₀e, ?_⟩
  -- the fields converge in the sixth power
  have hFm6 : ∀ m, MemLp (F m) 6 volume := fun m =>
    (hFL m).continuous.memLp_of_hasCompactSupport (hF m).compact
  have hhm6 : MemLp h 6 volume := hh.continuous.memLp_of_hasCompactSupport hhc
  have hconv : Tendsto (fun m => (hFm6 m).toLp (F m)) atTop (𝓝 (hhm6.toLp h)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    have hms : ∀ m, AEStronglyMeasurable (F m - h) (volume : Measure E) := fun m =>
      ((hFL m).continuous.sub hh.continuous).aestronglyMeasurable
    have h1 : ∀ m, eLpNorm (F m - h) 6 volume =
        (∫⁻ x, ‖F m x - h x‖ₑ ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
      intro m
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) (hms m)]
      simp
    simp_rw [h1]
    have h2 : Tendsto (fun m => ∫⁻ x, ‖F m x - h x‖ₑ ^ (6 : ℝ)) atTop
        (𝓝 (∫⁻ _ : E, 0)) := by
      refine tendsto_lintegral_of_dominated_convergence
        (K.indicator fun _ => ENNReal.ofReal (2 * L) ^ (6 : ℝ)) (fun m => ?_) (fun m => ?_) ?_ ?_
      · exact (((hFL m).continuous.sub hh.continuous).eNorm.measurable.pow_const _)
      · refine Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
          linarith [hFb m x, hhb x]
        · have h3 : F m x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hFK m h)
          have h4 : h x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hhK h)
          simp [h3, h4]
      · rw [lintegral_indicator hKc.isClosed.measurableSet, setLIntegral_const]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
          ENNReal.ofReal_ne_top) hKc.measure_lt_top.ne
      · refine Eventually.of_forall fun x => ?_
        have h3 : Tendsto (fun m => F m x - h x) atTop (𝓝 0) := by
          simpa using (hlim x).sub_const (h x)
        have h4 := (ENNReal.continuous_rpow_const (y := (6 : ℝ))).tendsto _ |>.comp h3.eNorm
        simpa [Function.comp_def] using h4
    have h5 := (ENNReal.continuous_rpow_const (y := (1 / 6 : ℝ))).tendsto _ |>.comp h2
    simpa [Function.comp_def] using h5
  -- functionals do not separate the velocity of the limit from the limit
  have hvelF : ∀ m, vel (g m) = (hFm6 m).toLp (F m) := fun m =>
    Lp.ext ((hvel.1 (F m) (fieldSpace_test_univ (hF m)) (g m) (hge m)).trans
      (hFm6 m).coeFn_toLp.symm)
  have hveq : vel g₀ = hhm6.toLp h := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ => ?_
    set k : L2G := (InnerProductSpace.toDual ℝ L2G).symm (ℓ.comp vel) with hk
    have hkx : ∀ x, ℓ (vel x) = inner ℝ x k := by
      intro x
      rw [real_inner_comm, hk, InnerProductSpace.toDual_symm_apply]
      rfl
    have h1 : Tendsto (fun m => ℓ (vel (g m))) atTop (𝓝 (ℓ (vel g₀))) := by
      simp_rw [hkx]
      exact hweak k
    have h2 : Tendsto (fun m => ℓ (vel (g m))) atTop (𝓝 (ℓ (hhm6.toLp h))) := by
      simp_rw [hvelF]
      exact (ℓ.continuous.tendsto _).comp hconv
    exact tendsto_nhds_unique h1 h2
  show ⇑(vel g₀) =ᵐ[volume] h
  rw [hveq]
  exact hhm6.coeFn_toLp

end NoSlip
