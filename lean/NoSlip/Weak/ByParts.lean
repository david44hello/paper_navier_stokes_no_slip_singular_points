-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Weak.Pairing

/-!
# Integration by parts against a solenoidal test field

The Laplacian gives minus the pairing of the gradients and the pressure term vanishes.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The integral of a partial derivative of a compactly supported function is zero. -/
theorem weak_integral_fderiv_eq_zero {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (v : E) : ∫ x, fderiv ℝ f x v = 0 := by
  have h1 : Continuous fun x => fderiv ℝ f x v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : HasCompactSupport fun x => fderiv ℝ f x v := hc.fderiv_apply ℝ v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun _ => (1 : ℝ)) (g := f) (v := v) (by simp)
    (by simpa using h1.integrable_of_hasCompactSupport h2)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hf.differentiable (by simp) x)
  simpa using h

/-- A coordinate of a vector as a bounded functional. -/
def weak_coord (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The derivative of a coordinate of a field. -/
theorem weak_fderiv_coord {φ : E → E} {x : E} (hφ : DifferentiableAt ℝ φ x) (i : Fin 3)
    (w : E) : fderiv ℝ (fun y => φ y i) x w = (fderiv ℝ φ x w) i := by
  have h := ((weak_coord i).hasFDerivAt.comp x
    hφ.hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y => φ y i) x
    = (weak_coord i).comp (fderiv ℝ φ x) := h
  rw [h']
  rfl

/-- A vector is the sum of its coordinates times the coordinate vectors. -/
theorem weak_sum_ee (y : E) : ∑ i, y i • ee i = y := by
  ext j
  simp [ee, Finset.sum_apply, Pi.single_apply]

/-- The pairing with the gradient of a function is the directional derivative. -/
theorem weak_inner_gradient (q : E → ℝ) (x y : E) :
    inner ℝ (gradient q x) y = ∑ i, y i * fderiv ℝ q x (ee i) := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]
  conv_lhs => rw [← weak_sum_ee y]
  simp [map_sum]

/-- The pointwise identity behind the integration by parts. -/
theorem weak_pointwise {v φ : E → E} {q : E → ℝ} {x : E} (hv : ContDiffAt ℝ ∞ v x)
    (hq : ContDiffAt ℝ ∞ q x) (hφ : ContDiffAt ℝ ∞ φ x) (hdiv : divg φ x = 0) :
    ∑ i, fderiv ℝ (fun y => inner ℝ (fderiv ℝ v y (ee i)) (φ y) - q y * φ y i) x (ee i)
      = inner ℝ (lap v x - gradient q x) (φ x) + inner ℝ (grad v x) (grad φ x) := by
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have hqd : DifferentiableAt ℝ q x := hq.differentiableAt (by simp)
  have hvi : ∀ i, DifferentiableAt ℝ (fun y => fderiv ℝ v y (ee i)) x := fun i =>
    ((hv.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hφi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => φ y i) x := fun i =>
    (weak_coord i).differentiableAt.comp x hφd
  have key : ∀ i, fderiv ℝ (fun y => inner ℝ (fderiv ℝ v y (ee i)) (φ y) - q y * φ y i) x (ee i)
      = inner ℝ (fderiv ℝ (fun y => fderiv ℝ v y (ee i)) x (ee i)) (φ x)
        + inner ℝ (fderiv ℝ v x (ee i)) (fderiv ℝ φ x (ee i))
        - φ x i * fderiv ℝ q x (ee i) - q x * fderiv ℝ φ x (ee i) i := by
    intro i
    have hsub : ∀ A B : E →L[ℝ] ℝ, ∀ y, (A - B) y = A y - B y := fun _ _ _ => rfl
    have hadd : ∀ A B : E →L[ℝ] ℝ, ∀ y, (A + B) y = A y + B y := fun _ _ _ => rfl
    have hsmul : ∀ (c : ℝ) (A : E →L[ℝ] ℝ), ∀ y, (c • A) y = c * A y := fun _ _ _ => rfl
    rw [fderiv_fun_sub ((hvi i).inner ℝ hφd) (hqd.fun_mul (hφi i)), hsub,
      fderiv_inner_apply ℝ (hvi i) hφd, fderiv_fun_mul hqd (hφi i), hadd, hsmul, hsmul,
      weak_fderiv_coord hφd]
    ring
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, show ∑ i, fderiv ℝ φ x (ee i) i = 0 from hdiv, inner_sub_left,
    weak_inner_gradient, lap, sum_inner]
  simp only [grad, PiLp.inner_apply]
  ring

/-- Integration by parts for the Laplacian and the pressure. -/
theorem weak_byParts {Ω : Set E} (hΩ : IsOpen Ω) {v : E → E} (hv : ContDiffOn ℝ ∞ v Ω)
    {q : E → ℝ} (hq : ContDiffOn ℝ ∞ q Ω) {φ : E → E} (hφ : IsTestField Ω φ) :
    ∫ x, inner ℝ (lap v x - gradient q x) (φ x) = -∫ x, inner ℝ (grad v x) (grad φ x) := by
  have hφs := hφ.smooth
  have h0 : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hD : ∀ i, ContDiffOn ℝ ∞ (fun y => fderiv ℝ v y (ee i)) Ω := fun i =>
    (hv.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hDD : ContDiffOn ℝ ∞ (lap v) Ω := by
    unfold lap
    exact ContDiffOn.sum fun i _ =>
      ((hD i).fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hgr : ContDiffOn ℝ ∞ (gradient q) Ω := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
      (hq.fderiv_of_isOpen hΩ (m := ∞) (by simp))
  have hgv : ContDiffOn ℝ ∞ (grad v) Ω := by
    unfold grad
    rw [contDiffOn_piLp]
    exact hD
  -- the three functions are smooth with compact support
  have hgi : ∀ i : Fin 3, ContDiff ℝ ∞
      (fun y => inner ℝ (fderiv ℝ v y (ee i)) (φ y) - q y * φ y i) := by
    intro i
    refine weak_contDiff_of_off hΩ (isClosed_tsupport φ) hφ.support ?_ fun x hx => by
      simp [h0 x hx]
    exact ((hD i).inner ℝ hφs.contDiffOn).sub (hq.mul
      ((weak_coord i).contDiff.comp hφs).contDiffOn)
  have hgc : ∀ i : Fin 3, HasCompactSupport
      (fun y => inner ℝ (fderiv ℝ v y (ee i)) (φ y) - q y * φ y i) := fun i =>
    HasCompactSupport.intro hφ.compact fun x hx => by simp [h0 x hx]
  have hA : Integrable (fun x => inner ℝ (lap v x - gradient q x) (φ x)) := by
    refine (weak_contDiff_of_off hΩ (isClosed_tsupport φ) hφ.support
      ((hDD.sub hgr).inner ℝ hφs.contDiffOn) fun x hx => by
        simp [h0 x hx]).continuous.integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hφ.compact fun x hx => by simp [h0 x hx]
  have hB : Integrable (fun x => inner ℝ (grad v x) (grad φ x)) := by
    refine (weak_contDiff_of_off hΩ (isClosed_tsupport φ) hφ.support
      (hgv.inner ℝ (weak_grad_contDiff hφs).contDiffOn) fun x hx => by
        simp [weak_grad_eq_zero hx]).continuous.integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro hφ.compact fun x hx => by simp [weak_grad_eq_zero hx]
  have hpt : ∀ x, ∑ i, fderiv ℝ
      (fun y => inner ℝ (fderiv ℝ v y (ee i)) (φ y) - q y * φ y i) x (ee i)
      = inner ℝ (lap v x - gradient q x) (φ x) + inner ℝ (grad v x) (grad φ x) := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hx' := hΩ.mem_nhds (hφ.support hx)
      exact weak_pointwise (hv.contDiffAt hx') (hq.contDiffAt hx') hφs.contDiffAt (hφ.div_free x)
    · rw [weak_grad_eq_zero hx, h0 x hx, inner_zero_right, inner_zero_right, add_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (fun y => inner ℝ (fderiv ℝ v y (ee i)) (φ y) - q y * φ y i) =ᶠ[𝓝 x]
          fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
        simp [h0 y hy]
      rw [this.fderiv_eq]
      simp
  have hsum : ∫ x, ∑ i, fderiv ℝ
      (fun y => inner ℝ (fderiv ℝ v y (ee i)) (φ y) - q y * φ y i) x (ee i) = 0 := by
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => weak_integral_fderiv_eq_zero (hgi i) (hgc i) _
    · intro i _
      exact (((hgi i).continuous_fderiv (by simp)).clm_apply
        continuous_const).integrable_of_hasCompactSupport ((hgc i).fderiv_apply ℝ _)
  rw [integral_congr_ae (ae_of_all _ hpt), integral_add hA hB] at hsum
  linarith

end NoSlip
