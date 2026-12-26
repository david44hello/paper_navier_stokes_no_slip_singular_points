-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Parts.ByParts

/-!
# The weak derivative of the zero extension

The zero extension of a function that is `C^1` on the closed domain and zero on the wall has a
weak derivative on three-space: the zero extension of the derivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {Ω : Set E}

/-- Bounded measurable functions on the domain, extended by zero, lie in every `L^p`. -/
theorem parts_memLp_indicator {F : Type*} [NormedAddCommGroup F]
    (hΩ : IsSmoothBoundedDomain Ω) {f : E → F}
    (hm : AEStronglyMeasurable f (volume.restrict Ω)) (hb : ∃ M : ℝ, ∀ x ∈ Ω, ‖f x‖ ≤ M)
    (q : ℝ≥0∞) : MemLp (Ω.indicator f) q volume := by
  obtain ⟨M, hM⟩ := hb
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using parts_volume_lt_top hΩ⟩
  rw [memLp_indicator_iff_restrict hΩ.isOpen.measurableSet.nullMeasurableSet]
  exact MemLp.of_bound hm M (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet hM)

section Weak

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H]

/-- The zero extension and the zero extension of each partial derivative lie in every `L^p`. -/
theorem parts_memLp_extension (hΩ : IsSmoothBoundedDomain Ω) {f : E → H}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (v : E) (q : ℝ≥0∞) :
    MemLp (Ω.indicator f) q volume ∧
      MemLp (Ω.indicator fun x => fderiv ℝ f x v) q volume := by
  have h := parts_tame_of_contDiffOn hΩ hf
  exact ⟨parts_memLp_indicator hΩ (h.integrableOn hΩ).aestronglyMeasurable h.bdd q,
    parts_memLp_indicator hΩ (h.integrableOn_partial hΩ v).aestronglyMeasurable (h.bdd_partial v) q⟩

/-- The weak derivative of the zero extension, tested against vector fields. -/
theorem parts_weak_derivative_inner (hΩ : IsSmoothBoundedDomain Ω) {f : E → H}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (hf0 : ∀ x ∈ frontier Ω, f x = 0) (v : E) {ψ : E → H}
    (hψ : ContDiff ℝ 1 ψ) :
    ∫ x, inner ℝ (Ω.indicator (fun x => fderiv ℝ f x v) x) (ψ x)
      = - ∫ x, inner ℝ (Ω.indicator f x) (fderiv ℝ ψ x v) := by
  have h := (parts_integral_inner (f := f) (g := ψ) hΩ (parts_tame_of_contDiffOn hΩ hf)
    (parts_tame_of_contDiffOn hΩ hψ.contDiffOn)
    (parts_vanish_of_continuousOn hf.continuousOn hf0) v).2.2
  rw [← integral_indicator hΩ.isOpen.measurableSet, ← integral_indicator hΩ.isOpen.measurableSet]
    at h
  have h1 : ∀ x, inner ℝ (Ω.indicator (fun x => fderiv ℝ f x v) x) (ψ x)
      = Ω.indicator (fun x => inner ℝ (fderiv ℝ f x v) (ψ x)) x := fun x => by
    by_cases hx : x ∈ Ω <;> simp [hx]
  have h2 : ∀ x, inner ℝ (Ω.indicator f x) (fderiv ℝ ψ x v)
      = Ω.indicator (fun x => inner ℝ (f x) (fderiv ℝ ψ x v)) x := fun x => by
    by_cases hx : x ∈ Ω <;> simp [hx]
  simp only [h1, h2]
  exact h

/-- The weak derivative of the zero extension, tested against real functions. -/
theorem parts_weak_derivative (hΩ : IsSmoothBoundedDomain Ω) {f : E → H}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (hf0 : ∀ x ∈ frontier Ω, f x = 0) (v : E) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) :
    ∫ x, φ x • Ω.indicator (fun x => fderiv ℝ f x v) x
      = - ∫ x, fderiv ℝ φ x v • Ω.indicator f x := by
  have ht := parts_tame_of_contDiffOn hΩ hf
  have hφt := parts_tame_of_contDiffOn hΩ hφ.contDiffOn
  have hi : ∀ {a : E → ℝ} {g : E → H}, AEStronglyMeasurable a (volume.restrict Ω) →
      (∃ M : ℝ, ∀ x ∈ Ω, ‖a x‖ ≤ M) → AEStronglyMeasurable g (volume.restrict Ω) →
      (∃ M : ℝ, ∀ x ∈ Ω, ‖g x‖ ≤ M) → Integrable (fun x => a x • Ω.indicator g x) := by
    rintro a g ha ⟨A, hA⟩ hg ⟨B, hB⟩
    have h1 := parts_integrableOn hΩ (ha.smul hg) ⟨A * B, fun x hx => by
      simp only [Pi.smul_apply', norm_smul]
      exact mul_le_mul (hA x hx) (hB x hx) (norm_nonneg _) ((norm_nonneg _).trans (hA x hx))⟩
    rw [← integrable_indicator_iff hΩ.isOpen.measurableSet] at h1
    refine h1.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω <;> simp [hx]
  refine ext_inner_left ℝ fun c => ?_
  rw [inner_neg_right, ← integral_inner (hi (hφt.integrableOn hΩ).aestronglyMeasurable hφt.bdd
      (ht.integrableOn_partial hΩ v).aestronglyMeasurable (ht.bdd_partial v)),
    ← integral_inner (hi (hφt.integrableOn_partial hΩ v).aestronglyMeasurable (hφt.bdd_partial v)
      (ht.integrableOn hΩ).aestronglyMeasurable ht.bdd)]
  have hψ : ContDiff ℝ 1 (fun x => φ x • c) := hφ.smul contDiff_const
  have h := parts_weak_derivative_inner hΩ hf hf0 v hψ
  have h1 : ∀ x, inner ℝ c (φ x • Ω.indicator (fun x => fderiv ℝ f x v) x)
      = inner ℝ (Ω.indicator (fun x => fderiv ℝ f x v) x) (φ x • c) := fun x => by
    rw [inner_smul_right, inner_smul_right, real_inner_comm]
  have h2 : ∀ x, inner ℝ c (fderiv ℝ φ x v • Ω.indicator f x)
      = inner ℝ (Ω.indicator f x) (fderiv ℝ (fun x => φ x • c) x v) := fun x => by
    have h3 : fderiv ℝ (fun x => φ x • c) x v = fderiv ℝ φ x v • c := by
      rw [fderiv_smul_const ((hφ.differentiable one_ne_zero) x)]; rfl
    rw [h3, inner_smul_right, inner_smul_right, real_inner_comm]
  rw [integral_congr_ae (Eventually.of_forall h1), integral_congr_ae (Eventually.of_forall h2)]
  exact h

end Weak

/-- The zero extension of the gradient lies in every `L^p`. -/
theorem parts_memLp_grad (hΩ : IsSmoothBoundedDomain Ω) {f : E → E}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (q : ℝ≥0∞) :
    MemLp (Ω.indicator (grad f)) q volume := by
  have h := fun i => (parts_memLp_extension hΩ hf (ee i) q).2
  refine (MemLp.of_eval_piLp fun i => (h i).ae_eq (Eventually.of_forall fun x => ?_))
  by_cases hx : x ∈ Ω <;> simp [hx, grad]

/-- The gradient of the zero extension, tested against the gradient of a field. -/
theorem parts_weak_gradient (hΩ : IsSmoothBoundedDomain Ω) {f ψ : E → E}
    (hf : ContDiffOn ℝ 1 f (closure Ω)) (hf0 : ∀ x ∈ frontier Ω, f x = 0)
    (hψ : ContDiff ℝ 2 ψ) :
    ∫ x, inner ℝ (Ω.indicator (grad f) x) (grad ψ x)
      = - ∫ x, inner ℝ (Ω.indicator f x) (lap ψ x) := by
  have hψi : ∀ i : Fin 3, ContDiff ℝ 1 (fun x => fderiv ℝ ψ x (ee i)) := fun i =>
    (hψ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hP := fun i => parts_integral_inner hΩ (parts_tame_of_contDiffOn hΩ hf)
    (parts_tame_of_contDiffOn hΩ (hψi i).contDiffOn)
    (parts_vanish_of_continuousOn hf.continuousOn hf0) (ee i)
  have h1 : ∀ x, inner ℝ (Ω.indicator (grad f) x) (grad ψ x)
      = Ω.indicator (fun x => ∑ i, inner ℝ (fderiv ℝ f x (ee i)) (fderiv ℝ ψ x (ee i))) x :=
    fun x => by by_cases hx : x ∈ Ω <;> simp [hx, grad, PiLp.inner_apply]
  have h2 : ∀ x, inner ℝ (Ω.indicator f x) (lap ψ x)
      = Ω.indicator (fun x => ∑ i, inner ℝ (f x)
          (fderiv ℝ (fun y => fderiv ℝ ψ y (ee i)) x (ee i))) x :=
    fun x => by by_cases hx : x ∈ Ω <;> simp [hx, lap, inner_sum]
  simp only [h1, h2]
  rw [integral_indicator hΩ.isOpen.measurableSet, integral_indicator hΩ.isOpen.measurableSet,
    integral_finsetSum _ fun i _ => (hP i).1, integral_finsetSum _ fun i _ => (hP i).2.1,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hP i).2.2

end NoSlip
