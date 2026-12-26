-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# The vector potential of a solenoidal field

For a smooth solenoidal field `u` the field `A x = ∫₀¹ λ u(λx) × x dλ` has curl `u`. If `u`
and its gradient are bounded by `C/|x|` and `C/|x|²`, then `A` and its gradient are bounded by
multiples of `C` and `C/|x|`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-! ### The cross product and the curl as continuous linear maps -/

/-- The cross product as a bilinear map. -/
def cutoff_crossLin : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ (fun a b : E => (WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : E))
    (by intro a a' b; ext i; fin_cases i <;> simp <;> ring)
    (by intro c a b; ext i; fin_cases i <;> simp <;> ring)
    (by intro a b b'; ext i; fin_cases i <;> simp <;> ring)
    (by intro c a b; ext i; fin_cases i <;> simp <;> ring)

/-- The cross product as a continuous bilinear map. -/
def cutoff_cross : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] E) ≃ₗ[ℝ] (E →L[ℝ] E)).toLinearMap ∘ₗ
      cutoff_crossLin)

theorem cutoff_cross_apply (a b : E) : cutoff_cross a b = WithLp.toLp 2
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := rfl

/-- The curl as a linear function of the derivative. -/
def cutoff_curl : (E →L[ℝ] E) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (WithLp.toLp 2 ![M (ee 1) 2 - M (ee 2) 1,
        M (ee 2) 0 - M (ee 0) 2, M (ee 0) 1 - M (ee 1) 0] : E)
      map_add' := by intro M N; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro c M; ext i; fin_cases i <;> simp <;> ring }

theorem cutoff_curl_apply (M : E →L[ℝ] E) : cutoff_curl M = WithLp.toLp 2
    ![M (ee 1) 2 - M (ee 2) 1, M (ee 2) 0 - M (ee 0) 2, M (ee 0) 1 - M (ee 1) 0] := rfl

/-- A vector is the sum of its coordinates times the coordinate vectors. -/
theorem cutoff_sum_ee (v : E) : v = v 0 • ee 0 + v 1 • ee 1 + v 2 • ee 2 := by
  ext i; fin_cases i <;> simp [ee]

/-- The value of a linear map in terms of its values at the coordinate vectors. -/
theorem cutoff_map_apply (M : E →L[ℝ] E) (v : E) (j : Fin 3) :
    M v j = v 0 * M (ee 0) j + v 1 * M (ee 1) j + v 2 * M (ee 2) j := by
  conv_lhs => rw [cutoff_sum_ee v]
  simp

theorem cutoff_ee_apply (i j : Fin 3) : ee i j = if j = i then 1 else 0 := by
  simp [ee]

/-! ### Operator norm and gradient norm -/

theorem cutoff_norm_ee (i : Fin 3) : ‖ee i‖ = 1 := by simp [ee]

theorem cutoff_grad_apply (u : E → E) (x : E) (i : Fin 3) :
    grad u x i = fderiv ℝ u x (ee i) := rfl

theorem cutoff_grad_le (u : E → E) (x : E) : ‖grad u x‖ ≤ 3 * ‖fderiv ℝ u x‖ := by
  have hi : ∀ i, ‖grad u x i‖ ≤ ‖fderiv ℝ u x‖ := fun i => by
    simpa [cutoff_grad_apply, cutoff_norm_ee] using (fderiv ℝ u x).le_opNorm (ee i)
  have h0 := norm_nonneg (fderiv ℝ u x)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  have hs : ∀ i, ‖grad u x i‖ ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
  nlinarith [hs 0, hs 1, hs 2, sq_nonneg ‖fderiv ℝ u x‖]

theorem cutoff_le_grad (u : E → E) (x : E) : ‖fderiv ℝ u x‖ ≤ 3 * ‖grad u x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hi : ∀ i, ‖v i • fderiv ℝ u x (ee i)‖ ≤ ‖v‖ * ‖grad u x‖ := fun i => by
    rw [norm_smul]
    exact mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le (grad u x) i)
      (norm_nonneg _) (norm_nonneg _)
  have hv : fderiv ℝ u x v = v 0 • fderiv ℝ u x (ee 0) + v 1 • fderiv ℝ u x (ee 1)
      + v 2 • fderiv ℝ u x (ee 2) := by
    conv_lhs => rw [cutoff_sum_ee v]
    simp
  rw [hv]
  have h3 := norm_add₃_le (a := v 0 • fderiv ℝ u x (ee 0)) (b := v 1 • fderiv ℝ u x (ee 1))
    (c := v 2 • fderiv ℝ u x (ee 2))
  linarith [hi 0, hi 1, hi 2]

/-! ### The potential -/

/-- The vector potential `∫₀¹ λ u(λx) × x dλ`. -/
def cutoff_pot (u : E → E) (x : E) : E :=
  ∫ l in (0 : ℝ)..1, l • cutoff_cross (u (l • x)) x

/-- The derivative in `x` of the integrand of the potential. -/
def cutoff_potDeriv (u : E → E) (x : E) (l : ℝ) : E →L[ℝ] E :=
  l • (cutoff_cross (u (l • x)) + (cutoff_cross.flip x).comp (l • fderiv ℝ u (l • x)))

theorem cutoff_potDeriv_apply (u : E → E) (x : E) (l : ℝ) (v : E) :
    cutoff_potDeriv u x l v = l • (cutoff_cross (u (l • x)) v
      + cutoff_cross (l • fderiv ℝ u (l • x) v) x) := by
  simp [cutoff_potDeriv]

theorem cutoff_hasFDerivAt_scale {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) (l : ℝ) :
    HasFDerivAt (fun y : E => u (l • y)) (l • fderiv ℝ u (l • x)) x := by
  have h1 : HasFDerivAt (fun y : E => l • y) (l • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul l
  have h2 : HasFDerivAt u (fderiv ℝ u (l • x)) (l • x) :=
    (hu.differentiable (by simp) _).hasFDerivAt
  have h3 := h2.comp x h1
  refine h3.congr_fderiv ?_
  ext v : 1
  simp

theorem cutoff_hasFDerivAt_integrand {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) (l : ℝ) :
    HasFDerivAt (fun y : E => l • cutoff_cross (u (l • y)) y) (cutoff_potDeriv u x l) x := by
  have h := (cutoff_cross.hasFDerivAt_of_bilinear (cutoff_hasFDerivAt_scale hu x l)
    (hasFDerivAt_id x)).const_smul l
  refine h.congr_fderiv ?_
  ext v : 1
  simp [cutoff_potDeriv]

theorem cutoff_continuous_potDeriv {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) :
    Continuous (cutoff_potDeriv u x) := by
  have h1 : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  have h2 : Continuous u := hu.continuous
  unfold cutoff_potDeriv
  fun_prop

theorem cutoff_hasFDerivAt_pot {u : E → E} (hu : ContDiff ℝ ∞ u) (x : E) :
    HasFDerivAt (cutoff_pot u) (∫ l in (0 : ℝ)..1, cutoff_potDeriv u x l) x := by
  have hF : ContDiffOn ℝ 1 (Function.uncurry
      fun (y : E) (l : ℝ) => l • cutoff_cross (u (l • y)) y) (univ ×ˢ uIcc (0 : ℝ) 1) := by
    apply ContDiff.contDiffOn
    have h1 : ContDiff ℝ 1 u := hu.of_le (by simp)
    unfold Function.uncurry
    fun_prop
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x)
    univ_mem hF
  have he : ∀ l, fderiv ℝ (fun y : E => l • cutoff_cross (u (l • y)) y) x
      = cutoff_potDeriv u x l := fun l => (cutoff_hasFDerivAt_integrand hu x l).fderiv
  simp only [he] at h
  exact h

/-- The curl of the integrand is the derivative of `λ² u(λx)`. -/
theorem cutoff_curl_potDeriv {u : E → E} (hdiv : ∀ x, divg u x = 0) (x : E) (l : ℝ) :
    cutoff_curl (cutoff_potDeriv u x l)
      = (2 * l) • u (l • x) + l ^ 2 • fderiv ℝ u (l • x) x := by
  have hd := hdiv (l • x)
  simp only [divg, Fin.sum_univ_three] at hd
  set M := fderiv ℝ u (l • x) with hM
  ext j
  have hx := cutoff_map_apply M x j
  fin_cases j <;>
    simp [cutoff_curl_apply, cutoff_potDeriv_apply, cutoff_cross_apply, cutoff_ee_apply,
      ← hM] at hx ⊢ <;> rw [hx]
  · linear_combination (-l ^ 2 * x 0) * hd
  · linear_combination (-l ^ 2 * x 1) * hd
  · linear_combination (-l ^ 2 * x 2) * hd

/-- The curl of the potential is the field. -/
theorem cutoff_curl_pot {u : E → E} (hu : ContDiff ℝ ∞ u) (hdiv : ∀ x, divg u x = 0) (x : E) :
    cutoff_curl (fderiv ℝ (cutoff_pot u) x) = u x := by
  have : CompleteSpace (E →L[ℝ] E) := FiniteDimensional.completeSpace ℝ _
  rw [(cutoff_hasFDerivAt_pot hu x).fderiv,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((cutoff_continuous_potDeriv hu x).intervalIntegrable 0 1)]
  have hder : ∀ l ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun l : ℝ => l ^ 2 • u (l • x))
      (cutoff_curl (cutoff_potDeriv u x l)) l := fun l _ => by
    rw [cutoff_curl_potDeriv hdiv]
    have h1 : HasDerivAt (fun l : ℝ => l • x) x l := by
      simpa using (hasDerivAt_id l).smul_const x
    have h2 : HasDerivAt (fun l : ℝ => u (l • x)) (fderiv ℝ u (l • x) x) l :=
      (hu.differentiable (by simp) (l • x)).hasFDerivAt.comp_hasDerivAt l h1
    have h3 : HasDerivAt (fun l : ℝ => l ^ 2) (2 * l) l := by simpa using hasDerivAt_pow 2 l
    have h4 := h3.smul h2
    rw [add_comm]
    exact h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((cutoff_curl.continuous.comp (cutoff_continuous_potDeriv hu x)).intervalIntegrable 0 1)]
  simp

/-- The potential is bounded. -/
theorem cutoff_pot_bound {u : E → E} {C : ℝ} (hC : ∀ x ≠ 0, ‖u x‖ ≤ C * ‖x‖⁻¹) {x : E}
    (hx : x ≠ 0) : ‖cutoff_pot u x‖ ≤ ‖cutoff_cross‖ * C := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun l : ℝ => l • cutoff_cross (u (l • x)) x) (C := ‖cutoff_cross‖ * C) ?_
  · simpa [cutoff_pot] using h
  · intro l hl
    rw [uIoc_of_le zero_le_one] at hl
    have hl0 : 0 < l := hl.1
    have h1 := hC (l • x) (smul_ne_zero hl0.ne' hx)
    rw [norm_smul, Real.norm_of_nonneg hl0.le] at h1
    rw [norm_smul, Real.norm_of_nonneg hl0.le]
    calc l * ‖cutoff_cross (u (l • x)) x‖
        ≤ l * (‖cutoff_cross‖ * (C * (l * ‖x‖)⁻¹) * ‖x‖) := by
          gcongr
          refine (cutoff_cross.le_opNorm₂ _ _).trans ?_
          gcongr
      _ = ‖cutoff_cross‖ * C := by field_simp

/-- The derivative of the potential decays like the inverse distance. -/
theorem cutoff_fderiv_pot_bound {u : E → E} (hu : ContDiff ℝ ∞ u) {C : ℝ}
    (hC : ∀ x ≠ 0, ‖u x‖ ≤ C * ‖x‖⁻¹) (hC' : ∀ x ≠ 0, ‖fderiv ℝ u x‖ ≤ C * ‖x‖⁻¹ ^ 2) {x : E}
    (hx : x ≠ 0) : ‖fderiv ℝ (cutoff_pot u) x‖ ≤ 2 * ‖cutoff_cross‖ * C * ‖x‖⁻¹ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC x hx)
    exact nonneg_of_mul_nonneg_left h (by positivity)
  rw [(cutoff_hasFDerivAt_pot hu x).fderiv]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := cutoff_potDeriv u x) (C := 2 * ‖cutoff_cross‖ * C * ‖x‖⁻¹) ?_
  · simpa using h
  · intro l hl
    rw [uIoc_of_le zero_le_one] at hl
    have hl0 : 0 < l := hl.1
    have h1 := hC (l • x) (smul_ne_zero hl0.ne' hx)
    have h2 := hC' (l • x) (smul_ne_zero hl0.ne' hx)
    rw [norm_smul, Real.norm_of_nonneg hl0.le] at h1 h2
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [cutoff_potDeriv_apply, norm_smul, Real.norm_of_nonneg hl0.le]
    have h3 : ‖cutoff_cross (u (l • x)) v‖ ≤ ‖cutoff_cross‖ * (C * (l * ‖x‖)⁻¹) * ‖v‖ := by
      refine (cutoff_cross.le_opNorm₂ _ _).trans ?_
      gcongr
    have h4 : ‖l • fderiv ℝ u (l • x) v‖ ≤ l * (C * (l * ‖x‖)⁻¹ ^ 2 * ‖v‖) := by
      rw [norm_smul, Real.norm_of_nonneg hl0.le]
      gcongr
      exact ((fderiv ℝ u (l • x)).le_opNorm v).trans (by gcongr)
    have h5 : ‖cutoff_cross (l • fderiv ℝ u (l • x) v) x‖
        ≤ ‖cutoff_cross‖ * (l * (C * (l * ‖x‖)⁻¹ ^ 2 * ‖v‖)) * ‖x‖ := by
      refine (cutoff_cross.le_opNorm₂ _ _).trans ?_
      gcongr
    calc l * ‖cutoff_cross (u (l • x)) v + cutoff_cross (l • fderiv ℝ u (l • x) v) x‖
        ≤ l * (‖cutoff_cross‖ * (C * (l * ‖x‖)⁻¹) * ‖v‖
          + ‖cutoff_cross‖ * (l * (C * (l * ‖x‖)⁻¹ ^ 2 * ‖v‖)) * ‖x‖) := by
          gcongr
          exact (norm_add_le _ _).trans (add_le_add h3 h5)
      _ = 2 * ‖cutoff_cross‖ * C * ‖x‖⁻¹ * ‖v‖ := by field_simp; ring

/-- Smoothness of the potential of a field that depends on time. -/
theorem cutoff_contDiffOn_pot {U : ℝ → E → E}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × E => U z.1 z.2) (Iio 1 ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => cutoff_pot (U z.1) z.2) (Iio 1 ×ˢ univ) := by
  have hF : ContDiffOn ℝ ∞ (Function.uncurry
      fun (z : ℝ × E) (l : ℝ) => l • cutoff_cross (U z.1 (l • z.2)) z.2)
      ((Iio 1 ×ˢ univ) ×ˢ uIcc (0 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ ∞ (fun w : (ℝ × E) × ℝ => U w.1.1 (w.2 • w.1.2))
        ((Iio 1 ×ˢ univ) ×ˢ uIcc (0 : ℝ) 1) := by
      have hg : ContDiff ℝ ∞ (fun w : (ℝ × E) × ℝ => (w.1.1, w.2 • w.1.2)) := by fun_prop
      exact hU.comp hg.contDiffOn fun w hw => ⟨hw.1.1, mem_univ _⟩
    unfold Function.uncurry
    exact contDiff_snd.contDiffOn.smul
      ((cutoff_cross.contDiff.comp_contDiffOn h1).clm_apply (by fun_prop))
  exact hF.parametric_intervalIntegral (n := ⊤) (isOpen_Iio.prod isOpen_univ)

end NoSlip
