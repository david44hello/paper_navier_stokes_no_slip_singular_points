-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Scaled.Fields

/-!
# Uniform bounds: finite-dimensional families of fields, powers of `1 - t`, and norms

Elementary estimates used in the proof of Proposition 4.1.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

section Norms

variable {F : Type*} [NormedAddCommGroup F] {μ : Measure E} {f : E → F}

theorem scaled_eLpNorm_two (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp

theorem scaled_eLpNorm_six (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 6 μ = (∫⁻ x, ‖f x‖ₑ ^ 6 ∂μ) ^ (1 / 6 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  have h (x : E) : ‖f x‖ₑ ^ (6 : ℝ) = ‖f x‖ₑ ^ 6 := by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp [h]

theorem scaled_lintegral_two_le : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ eLpNorm f 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (scaled_eLpNorm_two hf).ge
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]

theorem scaled_lintegral_six_le : (∫⁻ x, ‖f x‖ₑ ^ 6 ∂μ) ^ (1 / 6 : ℝ) ≤ eLpNorm f 6 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (scaled_eLpNorm_six hf).ge
  · simp [eLpNorm_of_not_aestronglyMeasurable hf]

/-- From a bound of a root to a bound of the integral. -/
theorem scaled_le_pow_of_rpow_le {I : ℝ≥0∞} {n : ℕ} (hn : n ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (h : I ^ (1 / (n : ℝ)) ≤ ENNReal.ofReal B) : I ≤ ENNReal.ofReal (B ^ n) := by
  rw [ENNReal.ofReal_pow hB, ← ENNReal.rpow_natCast]
  calc I = (I ^ (1 / (n : ℝ))) ^ (n : ℝ) := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by exact_mod_cast hn), ENNReal.rpow_one]
    _ ≤ _ := by gcongr

theorem scaled_lintegral_sq_le {B : ℝ} (hB : 0 ≤ B) (h : eLpNorm f 2 μ ≤ ENNReal.ofReal B) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (B ^ 2) :=
  scaled_le_pow_of_rpow_le two_ne_zero hB (by simpa using scaled_lintegral_two_le.trans h)

theorem scaled_lintegral_pow_six_le {B : ℝ} (hB : 0 ≤ B) (h : eLpNorm f 6 μ ≤ ENNReal.ofReal B) :
    ∫⁻ x, ‖f x‖ₑ ^ 6 ∂μ ≤ ENNReal.ofReal (B ^ 6) :=
  scaled_le_pow_of_rpow_le (by norm_num) hB (by simpa using scaled_lintegral_six_le.trans h)

end Norms

/-- The gradient of a multiple. -/
theorem scaled_grad_smul (c : ℝ) {f : E → E} {x : E} (hf : DifferentiableAt ℝ f x) :
    grad (fun z => c • f z) x = c • grad f x := by
  unfold grad
  rw [fderiv_fun_const_smul hf]
  ext i : 1
  simp

theorem scaled_testField_bound {D : Set E} {φ : E → E} (h : IsTestField D φ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖φ x‖ ≤ A ∧ ‖grad φ x‖ ≤ A := by
  obtain ⟨A, hA⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  obtain ⟨B, hB⟩ := (scaled_grad_hasCompactSupport h.compact).exists_bound_of_continuous
    (scaled_grad_continuous h.smooth)
  exact ⟨max A B, (norm_nonneg _).trans ((hA 0).trans (le_max_left _ _)),
    fun x => ⟨(hA x).trans (le_max_left _ _), (hB x).trans (le_max_right _ _)⟩⟩

/-- On a finite-dimensional space of test fields the gradient norm controls the supremum of the
field and of its gradient. -/
theorem scaled_finite_bound {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel)
    (Es : Submodule ℝ (E → E)) [FiniteDimensional ℝ Es] (hEs : ∀ e ∈ Es, IsTestField univ e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ e ∈ Es, ∀ M : ℝ, 0 ≤ M → gradNorm e ≤ ENNReal.ofReal M →
      ∀ x, ‖e x‖ ≤ A * M ∧ ‖grad e x‖ ≤ A * M := by
  have hd (e : Es) (x : E) : DifferentiableAt ℝ (e : E → E) x :=
    (hEs e e.2).smooth.differentiable (by simp) x
  let T : Es →ₗ[ℝ] L2G :=
    { toFun := fun e => (scaled_testField_memLp_grad (hEs e e.2) 2).toLp
      map_add' := fun e f => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        exact scaled_grad_add (hd e x) (hd f x)
      map_smul' := fun c e => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        exact scaled_grad_smul c (hd e x) }
  have hT (e : Es) : ⇑(T e) =ᵐ[volume] grad (e : E → E) :=
    (scaled_testField_memLp_grad (hEs e e.2) 2).coeFn_toLp
  have hTn (e : Es) : ‖T e‖ₑ = gradNorm (e : E → E) := by
    rw [gradNorm, ← scaled_eLpNorm_two (scaled_testField_memLp_grad (hEs e e.2) 2).aestronglyMeasurable]
    exact Lp.eNorm_toLp (scaled_testField_memLp_grad (hEs e e.2) 2)
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    have h1 := hvel.1 _ (hEs e e.2) _ (hT e)
    rw [he, map_zero] at h1
    have h2 : (e : E → E) =ᵐ[volume] fun _ => (0 : E) := h1.symm.trans (Lp.coeFn_zero _ _ _)
    have h3 := (Continuous.ae_eq_iff_eq volume (hEs e e.2).smooth.continuous
      continuous_const).1 h2
    exact Subtype.ext h3
  let b := Module.finBasis ℝ Es
  let ℓ (i) : LinearMap.range T →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((b.coord i) ∘ₗ ((LinearEquiv.ofInjective T hinj).symm : LinearMap.range T →ₗ[ℝ] Es))
  have hℓ (i) (e : Es) : |b.repr e i| ≤ ‖ℓ i‖ * ‖T e‖ := by
    have h := (ℓ i).le_opNorm (LinearEquiv.ofInjective T hinj e)
    simpa [ℓ] using h
  choose B hB0 hB using fun i => scaled_testField_bound (hEs (b i) (b i).2)
  refine ⟨∑ i, ‖ℓ i‖ * B i, Finset.sum_nonneg fun i _ => by have := hB0 i; positivity,
    fun e he M hM hMe x => ?_⟩
  have hTe : ‖T ⟨e, he⟩‖ ≤ M := by
    have h := hTn ⟨e, he⟩
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff hM).1 (h.le.trans hMe)
  set r := b.repr ⟨e, he⟩ with hr
  have hsum : e = fun z => ∑ i, r i • (b i : E → E) z := by
    have h := congrArg (fun f : Es => (f : E → E)) (b.sum_repr ⟨e, he⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    refine h.symm.trans ?_
    ext1 z
    simp [r]
  have key (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (g : _ → V)
      (hg : ∀ i, ‖g i‖ ≤ B i) : ‖∑ i, r i • g i‖ ≤ (∑ i, ‖ℓ i‖ * B i) * M := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc |r i| * ‖g i‖ ≤ (‖ℓ i‖ * M) * B i := by
          have := hB0 i
          gcongr
          · exact (hℓ i _).trans (by gcongr)
          · exact hg i
      _ = _ := by ring
  have hg : grad e x = ∑ i, r i • grad (b i : E → E) x := by
    rw [hsum]
    refine (scaled_grad_sum Finset.univ (f := fun i z => r i • (b i : E → E) z)
      fun i _ => (hd (b i) x).fun_const_smul _).trans ?_
    exact Finset.sum_congr rfl fun i _ => scaled_grad_smul (r i) (hd (b i) x)
  constructor
  · rw [hsum]
    exact key E _ fun i => (hB i x).1
  · rw [hg]
    exact key G _ fun i => (hB i x).2

/-- Lower order terms are small against `(1-t)^(-1/4)` near the final time. -/
theorem scaled_threshold {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (C K : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ t ∈ Ico θ 1,
      C * (1 - t) ^ (κ - 1 / 4) + K ≤ c * (1 - t) ^ (-(1 / 4) : ℝ) := by
  have h1 : Tendsto (fun d : ℝ => C * d ^ κ + K * d ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous fun d : ℝ => C * d ^ κ + K * d ^ (1 / 4 : ℝ) :=
      (continuous_const.mul (Real.continuous_rpow_const hκ.le)).add
        (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
    have h3 := h2.tendsto 0
    rwa [Real.zero_rpow hκ.ne', Real.zero_rpow (by norm_num), mul_zero, mul_zero, add_zero] at h3
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hc))
  refine ⟨max (1 / 2) (1 - ε / 2), by positivity, by
    rw [max_lt_iff]; constructor <;> linarith, fun t ht => ?_⟩
  have ht1 : 1 - ε / 2 ≤ t := (le_max_right _ _).trans ht.1
  have hd : 0 < 1 - t := by linarith [ht.2]
  have h4 := h (y := 1 - t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd]; linarith)
  have h5 : C * (1 - t) ^ (κ - 1 / 4) + K
      = (C * (1 - t) ^ κ + K * (1 - t) ^ (1 / 4 : ℝ)) * (1 - t) ^ (-(1 / 4) : ℝ) := by
    rw [add_mul, mul_assoc, mul_assoc, ← Real.rpow_add hd, ← Real.rpow_add hd]
    norm_num [sub_eq_add_neg]
  rw [h5]
  gcongr

end NoSlip
