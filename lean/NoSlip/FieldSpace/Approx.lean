-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FieldSpace.Lipschitz

/-!
# Approximation by solenoidal test fields

A compactly supported solenoidal Lipschitz field `h` is transported along `x ↦ x + τ n(x)` and
smoothed at a scale proportional to `τ`. The two steps are written as one integral, which is
smooth and solenoidal for `τ > 0`, has a Lipschitz bound that does not depend on `τ`, and tends
to `h` as `τ → 0`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The field `(1 + τ Dn) h`, the derivative of the map `x ↦ x + τ n(x)` applied to `h`. -/
def fieldSpace_weight (n h : E → E) (τ : ℝ) (x : E) : E := h x + τ • fderiv ℝ n x (h x)

/-- The field `h`, transported along `x ↦ x + τ n(x)` and smoothed with the kernel `κ`. -/
def fieldSpace_approx (κ : E → ℝ) (n h : E → E) (τ : ℝ) (y : E) : E :=
  ∫ z, κ (z - n (y - τ • z)) • fieldSpace_weight n h τ (y - τ • z)

/-- The kernel at scale `τ`. -/
def fieldSpace_kernel (κ : E → ℝ) (τ : ℝ) (v : E) : ℝ := (τ ^ 3)⁻¹ * κ (τ⁻¹ • v)

/-- The approximation as an integral against a smooth kernel. -/
theorem fieldSpace_approx_eq (κ : E → ℝ) (n h : E → E) {τ : ℝ} (hτ : 0 < τ) (y : E) :
    fieldSpace_approx κ n h τ y =
      ∫ x, fieldSpace_kernel κ τ (y - (x + τ • n x)) • fieldSpace_weight n h τ x := by
  set f : E → E := fun x => κ (τ⁻¹ • (y - x) - n x) • fieldSpace_weight n h τ x with hf
  have h1 : fieldSpace_approx κ n h τ y = ∫ z, f (y - τ • z) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hf, sub_sub_cancel]
    rw [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  have h2 : ∫ z, f (y - τ • z) = |(τ ^ 3)⁻¹| • ∫ z, f (y - z) := by
    have := Measure.integral_comp_smul (volume : Measure E) (fun z => f (y - z)) τ
    rw [finrank_euclideanSpace_fin] at this
    exact this
  rw [h1, h2, integral_sub_left_eq_self f volume y, abs_of_pos (by positivity),
    ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hf, fieldSpace_kernel]
  rw [smul_smul]
  congr 3
  rw [← sub_sub, smul_sub τ⁻¹ (y - x), smul_smul τ⁻¹ τ, inv_mul_cancel₀ hτ.ne', one_smul]

/-- Differentiation under the integral sign for a smooth compactly supported kernel. -/
theorem fieldSpace_hasFDerivAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : E → F}
    (hK : ContDiff ℝ 1 K) (hKc : HasCompactSupport K) {a : E → ℝ} {Φ : E → E}
    (ha : Continuous a) (hac : HasCompactSupport a) (hΦ : Continuous Φ) (y : E) :
    HasFDerivAt (fun y => ∫ x, a x • K (y - Φ x)) (∫ x, a x • fderiv ℝ K (y - Φ x)) y := by
  have hK' : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := (hKc.fderiv ℝ).exists_bound_of_continuous hK'
  have hcont : ∀ y, Continuous fun x => a x • K (y - Φ x) := fun y =>
    ha.smul (hK.continuous.comp (continuous_const.sub hΦ))
  have hcont' : Continuous fun x => a x • fderiv ℝ K (y - Φ x) :=
    ha.smul (hK'.comp (continuous_const.sub hΦ))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
    (F' := fun y x => a x • fderiv ℝ K (y - Φ x)) (bound := fun x => ‖a x‖ * B)
    univ_mem (Eventually.of_forall fun y => (hcont y).aestronglyMeasurable) ?_
    hcont'.aestronglyMeasurable (Eventually.of_forall fun x y _ => ?_) ?_
    (Eventually.of_forall fun x y _ => ?_)
  · exact (hcont y).integrable_of_hasCompactSupport hac.smul_right
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
  · exact (ha.norm.integrable_of_hasCompactSupport hac.norm).mul_const B
  · have h2 := ((hK.differentiable (by simp)) (y - Φ x)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).sub_const (Φ x))
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.const_smul (a x)

/-- An integral against a smooth compactly supported kernel is smooth. -/
theorem fieldSpace_contDiff_nat {a : E → ℝ} {Φ : E → E} (ha : Continuous a)
    (hac : HasCompactSupport a) (hΦ : Continuous Φ) (m : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : E → F}, ContDiff ℝ ∞ K →
    HasCompactSupport K → ContDiff ℝ m (fun y => ∫ x, a x • K (y - Φ x)) := by
  induction m with
  | zero =>
    intro F _ _ K hK hKc
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun y => ?_)
    exact (fieldSpace_hasFDerivAt (hK.of_le (by simp)) hKc ha hac hΦ y).continuousAt
  | succ m ih =>
    intro F _ _ K hK hKc
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨fun y => ∫ x, a x • fderiv ℝ K (y - Φ x),
      ih (K := fderiv ℝ K) (hK.fderiv_right (by simp)) (hKc.fderiv ℝ),
      fun y => fieldSpace_hasFDerivAt (hK.of_le (by simp)) hKc ha hac hΦ y⟩

variable {κ : E → ℝ} {n h : E → E}

/-- The derivative of `x ↦ k(y - x - τ n(x))` along `h`. -/
theorem fieldSpace_fderiv_comp {k : E → ℝ} (hk : ContDiff ℝ 1 k) (hn : ContDiff ℝ 1 n) (τ : ℝ)
    (y x : E) : fderiv ℝ (fun x => k (y - (x + τ • n x))) x (h x) =
      -fderiv ℝ k (y - (x + τ • n x)) (fieldSpace_weight n h τ x) := by
  have h1 : HasFDerivAt (fun x => y - (x + τ • n x))
      (-(ContinuousLinearMap.id ℝ E + τ • fderiv ℝ n x)) x := by
    have h2 := ((hn.differentiable (by simp)) x).hasFDerivAt
    exact ((hasFDerivAt_id x).add (h2.const_smul τ)).const_sub y
  have h3 := ((hk.differentiable (by simp)) (y - (x + τ • n x))).hasFDerivAt.comp x h1
  have h4 : fderiv ℝ (fun x => k (y - (x + τ • n x))) x = _ := h3.fderiv
  rw [h4]
  simp [fieldSpace_weight]

/-- The weight is continuous. -/
theorem fieldSpace_weight_continuous (hn : ContDiff ℝ ∞ n) (hh : Continuous h) (τ : ℝ) :
    Continuous (fieldSpace_weight n h τ) :=
  hh.add (((hn.continuous_fderiv (by simp)).clm_apply hh).const_smul τ)

/-- The weight vanishes where the field vanishes. -/
theorem fieldSpace_weight_eq_zero {x : E} (hx : h x = 0) (τ : ℝ) :
    fieldSpace_weight n h τ x = 0 := by simp [fieldSpace_weight, hx]

/-- The kernel is smooth. -/
theorem fieldSpace_kernel_contDiff (hκ : ContDiff ℝ ∞ κ) (τ : ℝ) :
    ContDiff ℝ ∞ (fieldSpace_kernel κ τ) :=
  contDiff_const.mul (hκ.comp (contDiff_const_smul _))

/-- The kernel has compact support. -/
theorem fieldSpace_kernel_compact (hκc : HasCompactSupport κ) {τ : ℝ} (hτ : 0 < τ) :
    HasCompactSupport (fieldSpace_kernel κ τ) :=
  (hκc.comp_smul (inv_ne_zero hτ.ne')).mul_left

/-- For positive `τ` the approximation is smooth, and its divergence is zero if `h` is
solenoidal. -/
theorem fieldSpace_approx_smooth (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hn : ContDiff ℝ ∞ n) (hnc : HasCompactSupport n) {C : ℝ≥0} (hh : LipschitzWith C h)
    (hhc : HasCompactSupport h) (hdiv : ∀ᵐ x ∂(volume : Measure E), divg h x = 0) {τ : ℝ}
    (hτ : 0 < τ) :
    ContDiff ℝ ∞ (fieldSpace_approx κ n h τ) ∧ ∀ y, divg (fieldSpace_approx κ n h τ) y = 0 := by
  set k := fieldSpace_kernel κ τ with hkdef
  have hk : ContDiff ℝ ∞ k := fieldSpace_kernel_contDiff hκ τ
  have hkc : HasCompactSupport k := fieldSpace_kernel_compact hκc hτ
  set w := fieldSpace_weight n h τ with hwdef
  have hw : Continuous w := fieldSpace_weight_continuous hn hh.continuous τ
  have hwc : HasCompactSupport w := hhc.mono fun x hx hx0 => hx (fieldSpace_weight_eq_zero hx0 τ)
  set Φ : E → E := fun x => x + τ • n x with hΦdef
  have hΦ : Continuous Φ := continuous_id.add (hn.continuous.const_smul τ)
  have hwi : ∀ i : Fin 3, Continuous fun x => w x i := fun i =>
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp hw
  have hwic : ∀ i : Fin 3, HasCompactSupport fun x => w x i := fun i =>
    hwc.comp_left (g := fun v : E => v i) (by simp)
  have hk' : Continuous (fderiv ℝ k) := hk.continuous_fderiv (by simp)
  have hint : ∀ y, Integrable fun x => k (y - Φ x) • w x := fun y =>
    ((hk.continuous.comp (continuous_const.sub hΦ)).smul hw).integrable_of_hasCompactSupport
      hwc.smul_left
  have hcomp : ∀ i : Fin 3, (fun y => fieldSpace_approx κ n h τ y i) =
      fun y => ∫ x, w x i • k (y - Φ x) := by
    intro i
    funext y
    rw [fieldSpace_approx_eq κ n h hτ y]
    refine Eq.trans ((EuclideanSpace.proj i : E →L[ℝ] ℝ).integral_comp_comm (hint y)).symm ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  have hsm : ContDiff ℝ ∞ (fieldSpace_approx κ n h τ) := by
    refine (contDiff_euclidean (𝕜 := ℝ)).2 fun i => ?_
    rw [hcomp i]
    exact contDiff_infty.2 fun m => fieldSpace_contDiff_nat (hwi i) (hwic i) hΦ m hk hkc
  refine ⟨hsm, fun y => ?_⟩
  have hentry : ∀ i : Fin 3, (fderiv ℝ (fieldSpace_approx κ n h τ) y (ee i)) i =
      ∫ x, w x i * fderiv ℝ k (y - Φ x) (ee i) := by
    intro i
    have h1 : HasFDerivAt (fun y => fieldSpace_approx κ n h τ y i)
        ((EuclideanSpace.proj i : E →L[ℝ] ℝ).comp (fderiv ℝ (fieldSpace_approx κ n h τ) y)) y :=
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp y
        ((hsm.differentiable (by simp)) y).hasFDerivAt
    rw [hcomp i] at h1
    have h2 := h1.unique
      (fieldSpace_hasFDerivAt (hk.of_le (by simp)) hkc (hwi i) (hwic i) hΦ y)
    have h3 := congrArg (fun A : E →L[ℝ] ℝ => A (ee i)) h2
    have hc : Integrable fun x => w x i • fderiv ℝ k (y - Φ x) :=
      ((hwi i).smul (hk'.comp (continuous_const.sub hΦ))).integrable_of_hasCompactSupport
        (hwic i).smul_right
    refine Eq.trans h3 ?_
    simp only
    rw [ContinuousLinearMap.integral_apply hc]
    rfl
  have hi : ∀ i : Fin 3, Integrable fun x => w x i * fderiv ℝ k (y - Φ x) (ee i) := by
    intro i
    have hc : Continuous fun x => w x i * fderiv ℝ k (y - Φ x) (ee i) :=
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp hw).mul
        ((hk'.comp (continuous_const.sub hΦ)).clm_apply continuous_const)
    refine hc.integrable_of_hasCompactSupport ?_
    exact (hwc.comp_left (g := fun v : E => v i) (by simp)).mul_right
  have hψ : ContDiff ℝ 1 fun x => k (y - Φ x) :=
    (hk.of_le (by simp)).comp (contDiff_const.sub
      (contDiff_id.add ((hn.of_le (by simp)).const_smul τ)))
  obtain ⟨D, hD1⟩ : ∃ D, LipschitzWith D fun x => k (y - Φ x) := by
    obtain ⟨D1, hD1⟩ := hk.lipschitzWith_of_hasCompactSupport hkc (by simp)
    obtain ⟨D2, hD2⟩ := hn.lipschitzWith_of_hasCompactSupport hnc (by simp)
    have h1 : LipschitzWith (1 + ‖τ‖₊ * D2) Φ :=
      LipschitzWith.id.add ((lipschitzWith_smul τ).comp hD2)
    exact ⟨_, hD1.comp ((LipschitzWith.const y).sub h1)⟩
  rw [divg, Finset.sum_congr rfl fun i _ => hentry i, ← integral_finsetSum _ fun i _ => hi i]
  have h2 : ∀ x, ∑ i, w x i * fderiv ℝ k (y - Φ x) (ee i) =
      -fderiv ℝ (fun x => k (y - Φ x)) x (h x) := by
    intro x
    rw [← fieldSpace_apply_eq_sum, fieldSpace_fderiv_comp (hk.of_le (by simp))
      (hn.of_le (by simp)) τ y x, neg_neg]
  rw [integral_congr_ae (Eventually.of_forall h2), integral_neg,
    fieldSpace_weak_div hh hhc hdiv hD1 hψ, neg_zero]

end NoSlip
