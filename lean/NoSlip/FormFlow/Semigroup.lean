-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FormFlow.Functions

/-!
# The semigroup of a resolvent

For a self-adjoint `R` with `0 ≤ R ≤ 1` the operators `f_t(R)`, `t > 0`, together with the
projection onto the orthogonal complement of the kernel of `R` at `t = 0`, are a strongly
continuous semigroup of self-adjoint contractions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

noncomputable section

namespace NoSlip

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The kernel of `R`. -/
def formFlow_ker (R : H →L[ℝ] H) : Submodule ℝ H := LinearMap.ker R.toLinearMap

omit [CompleteSpace H] in
theorem formFlow_mem_ker (R : H →L[ℝ] H) (x : H) : x ∈ formFlow_ker R ↔ R x = 0 := Iff.rfl

/-- The projection onto the orthogonal complement of the kernel of `R`. -/
def formFlow_P (R : H →L[ℝ] H) : H →L[ℝ] H := (formFlow_ker R)ᗮ.starProjection

theorem formFlow_sub_P (R : H →L[ℝ] H) (x : H) : R (x - formFlow_P R x) = 0 := by
  have hc : IsClosed (formFlow_ker R : Set H) := R.isClosed_ker
  have : CompleteSpace (formFlow_ker R) := hc.completeSpace_coe
  have h := Submodule.sub_starProjection_mem_orthogonal (K := (formFlow_ker R)ᗮ) x
  rw [Submodule.orthogonal_orthogonal] at h
  exact h

theorem formFlow_P_eq (R : H →L[ℝ] H) (x : H) (hx : ∀ y, R y = 0 → inner ℝ y x = 0) :
    formFlow_P R x = x :=
  Submodule.starProjection_eq_self_iff.mpr ((Submodule.mem_orthogonal _ _).mpr fun y hy => hx y hy)

/-- The semigroup of `R`. -/
def formFlow_E (R : H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  if 0 < t then formFlow_calc R (formFlow_f t) else formFlow_P R

theorem formFlow_E_pos (R : H →L[ℝ] H) {t : ℝ} (ht : 0 < t) :
    formFlow_E R t = formFlow_calc R (formFlow_f t) := by simp [formFlow_E, ht]

theorem formFlow_E_nonpos (R : H →L[ℝ] H) {t : ℝ} (ht : t ≤ 0) :
    formFlow_E R t = formFlow_P R := by simp [formFlow_E, ht.not_gt]

variable {R : H →L[ℝ] H} (hR : formFlow_IsRes R)

include hR

theorem formFlow_calc_mul_apply (f g : C(formFlow_I, ℝ)) (x : H) :
    formFlow_calc R (f * g) x = formFlow_calc R f (formFlow_calc R g x) := by
  rw [formFlow_calc_mul hR]; rfl

/-- `f_t(R) = g_t(R) R`. -/
theorem formFlow_calc_f (t : ℝ) (x : H) :
    formFlow_calc R (formFlow_f t) x = formFlow_calc R (formFlow_g t) (R x) := by
  rw [formFlow_f, mul_comm, formFlow_calc_mul_apply hR, formFlow_calc_id hR]

/-- `f_t(R) = R g_t(R)`. -/
theorem formFlow_calc_f' (t : ℝ) (x : H) :
    formFlow_calc R (formFlow_f t) x = R (formFlow_calc R (formFlow_g t) x) := by
  rw [formFlow_f, formFlow_calc_mul_apply hR, formFlow_calc_id hR]

theorem formFlow_calc_f_ker (t : ℝ) {x : H} (hx : R x = 0) :
    formFlow_calc R (formFlow_f t) x = 0 := by rw [formFlow_calc_f hR, hx, map_zero]

theorem formFlow_calc_f_P (t : ℝ) (x : H) :
    formFlow_calc R (formFlow_f t) (formFlow_P R x) = formFlow_calc R (formFlow_f t) x := by
  have := formFlow_calc_f_ker hR t (formFlow_sub_P R x)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

theorem formFlow_P_calc_f (t : ℝ) (x : H) :
    formFlow_P R (formFlow_calc R (formFlow_f t) x) = formFlow_calc R (formFlow_f t) x := by
  refine formFlow_P_eq R _ fun y hy => ?_
  rw [← formFlow_calc_symm hR, formFlow_calc_f_ker hR t hy, inner_zero_left]

omit hR in
theorem formFlow_P_P (x : H) : formFlow_P R (formFlow_P R x) = formFlow_P R x :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

theorem formFlow_E_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    formFlow_E R (s + t) = formFlow_E R s ∘L formFlow_E R t := by
  ext x
  rw [ContinuousLinearMap.comp_apply]
  rcases hs.eq_or_lt with h0 | h0 <;> rcases ht.eq_or_lt with h1 | h1
  · rw [← h0, ← h1, add_zero, formFlow_E_nonpos R le_rfl, formFlow_P_P]
  · rw [← h0, zero_add, formFlow_E_nonpos R le_rfl, formFlow_E_pos R h1, formFlow_P_calc_f hR]
  · rw [← h1, add_zero, formFlow_E_nonpos R le_rfl, formFlow_E_pos R h0, formFlow_calc_f_P hR]
  · rw [formFlow_E_pos R h0, formFlow_E_pos R h1, formFlow_E_pos R (add_pos h0 h1),
      ← formFlow_f_mul h0 h1, formFlow_calc_mul_apply hR]

theorem formFlow_E_norm (t : ℝ) : ‖formFlow_E R t‖ ≤ 1 := by
  rcases le_or_gt t 0 with h | h
  · rw [formFlow_E_nonpos R h]
    exact Submodule.starProjection_norm_le _
  · rw [formFlow_E_pos R h]
    exact (formFlow_calc_norm hR _).trans (formFlow_f_norm h)

theorem formFlow_E_symm (t : ℝ) (x y : H) :
    inner ℝ (formFlow_E R t x) y = inner ℝ x (formFlow_E R t y) := by
  rcases le_or_gt t 0 with h | h
  · rw [formFlow_E_nonpos R h]
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  · rw [formFlow_E_pos R h]
    exact formFlow_calc_symm hR _ _ _

omit hR in
theorem formFlow_E_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (formFlow_E R)
      (formFlow_calc R (-((1 - formFlow_id) * formFlow_g t))) t := by
  have h := (formFlow_calc R).hasFDerivAt.comp_hasDerivAt t (formFlow_f_deriv ht)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact formFlow_E_pos R hu

/-- The projection onto the orthogonal complement of the kernel has values in the closure of the
range. -/
theorem formFlow_P_mem_closure (x : H) : formFlow_P R x ∈ closure (range R) := by
  have h1 : (LinearMap.range R.toLinearMap)ᗮ = formFlow_ker R := by
    ext y
    rw [Submodule.mem_orthogonal, formFlow_mem_ker]
    constructor
    · intro h
      have := h (R (R y)) ⟨R y, rfl⟩
      rw [hR.symm, real_inner_self_eq_norm_sq] at this
      simpa using this
    · rintro h _ ⟨z, rfl⟩
      change inner ℝ (R z) y = 0
      rw [hR.symm, h, inner_zero_right]
  have h2 : formFlow_P R x ∈ (formFlow_ker R)ᗮ := Submodule.starProjection_apply_mem _ _
  rw [← h1, Submodule.orthogonal_orthogonal_eq_closure, ← SetLike.mem_coe,
    Submodule.topologicalClosure_coe] at h2
  exact h2

/-- Strong continuity at time zero on the closure of the range. -/
theorem formFlow_tendsto_zero {x : H} (hx : x ∈ closure (range R)) :
    Tendsto (fun t => formFlow_calc R (formFlow_f t) x) (𝓝[>] 0) (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hx (ε / 3) (by positivity)
  rw [dist_eq_norm] at hz
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖z‖ < ε / 3 := by
    have : Tendsto (fun t : ℝ => t * ‖z‖) (𝓝[>] 0) (𝓝 (0 * ‖z‖)) :=
      ((continuous_id.mul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at this
    exact this.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
  have ht0' : (0 : ℝ) < t := ht0
  have h2 : ‖formFlow_calc R (formFlow_f t) (x - R z)‖ ≤ ‖x - R z‖ := by
    refine ((formFlow_calc R (formFlow_f t)).le_opNorm _).trans ?_
    have := (formFlow_calc_norm hR _).trans (formFlow_f_norm ht0')
    exact (mul_le_mul_of_nonneg_right this (norm_nonneg _)).trans (one_mul _).le
  have h3 : ‖formFlow_calc R (formFlow_f t) (R z) - R z‖ ≤ t * ‖z‖ := by
    have h4 : formFlow_calc R (formFlow_f t) (R z) - R z
        = formFlow_calc R (formFlow_f t * formFlow_id - formFlow_id) z := by
      rw [map_sub, sub_apply, formFlow_calc_mul_apply hR,
        formFlow_calc_id hR]
    rw [h4]
    refine ((formFlow_calc R _).le_opNorm _).trans ?_
    have := (formFlow_calc_norm hR _).trans (formFlow_f_zero_bound ht0')
    gcongr
  have h5 : formFlow_calc R (formFlow_f t) x - x
      = formFlow_calc R (formFlow_f t) (x - R z)
        + (formFlow_calc R (formFlow_f t) (R z) - R z) - (x - R z) := by
    rw [map_sub]; abel
  rw [dist_eq_norm, h5]
  calc _ ≤ ‖formFlow_calc R (formFlow_f t) (x - R z)‖
        + ‖formFlow_calc R (formFlow_f t) (R z) - R z‖ + ‖x - R z‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith

theorem formFlow_E_cont (x : H) : ContinuousOn (fun t => formFlow_E R t x) (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with h | h
  · subst h
    rw [← insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt,
      formFlow_E_nonpos R le_rfl]
    refine (formFlow_tendsto_zero hR (formFlow_P_mem_closure hR x)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [formFlow_E_pos R ht, formFlow_calc_f_P hR]
  · exact ((formFlow_E_deriv h).continuousAt.clm_apply continuousAt_const).continuousWithinAt

end NoSlip
