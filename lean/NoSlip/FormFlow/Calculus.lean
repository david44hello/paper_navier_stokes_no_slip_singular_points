-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A continuous functional calculus on real Hilbert spaces

For a self-adjoint operator `R` on a real Hilbert space with `0 ≤ R ≤ 1`, continuous real
functions on `[0,1]` act on `R`. The bound `‖p(R) x‖ ≤ sup |p| ‖x‖` for a polynomial `p` is
reduced to the finite-dimensional spectral theorem: `p(R) x` only sees the span of
`x, R x, ..., R^n x`, and there `R` can be replaced by its compression.
-/

@[expose] public section

open Set Filter Topology Polynomial

noncomputable section

namespace NoSlip

/-- The interval on which the functions of the calculus live. -/
abbrev formFlow_I : Set ℝ := Icc 0 1

/-- `R` is self-adjoint and `0 ≤ R ≤ 1`. -/
structure formFlow_IsRes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H →L[ℝ] H) : Prop where
  symm : ∀ x y, inner ℝ (R x) y = inner ℝ x (R y)
  nonneg : ∀ x, 0 ≤ inner ℝ (R x) x
  le_one : ∀ x, inner ℝ (R x) x ≤ ‖x‖ ^ 2

section FiniteDimensional

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The bound for polynomials in finite dimension, by diagonalization. -/
theorem formFlow_poly_bound_fin (A : W →ₗ[ℝ] W) (hA : A.IsSymmetric)
    (h0 : ∀ x, 0 ≤ inner ℝ (A x) x) (h1 : ∀ x, inner ℝ (A x) x ≤ ‖x‖ ^ 2) (p : ℝ[X]) (M : ℝ)
    (hM : ∀ r ∈ formFlow_I, |p.eval r| ≤ M) (x : W) : ‖aeval A p x‖ ≤ M * ‖x‖ := by
  classical
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  set b := hA.eigenvectorBasis rfl with hb
  set l := hA.eigenvalues rfl with hl
  have hAb : ∀ i, A (b i) = l i • b i := fun i => hA.apply_eigenvectorBasis rfl i
  have hlI : ∀ i, l i ∈ formFlow_I := by
    intro i
    have hbi : ‖b i‖ = 1 := b.norm_eq_one i
    have h : inner ℝ (A (b i)) (b i) = l i := by
      rw [hAb, real_inner_smul_left, real_inner_self_eq_norm_sq, hbi]; ring
    refine ⟨h ▸ h0 (b i), ?_⟩
    have := h1 (b i)
    rw [h, hbi] at this
    simpa using this
  have hrepr : ∀ y i, b.repr (aeval A p y) i = p.eval (l i) * b.repr y i := by
    intro y i
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum, map_sum]
    simp only [map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul (hAb _)]
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  have hsq : ‖aeval A p x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [← b.repr.norm_map (aeval A p x), ← b.repr.norm_map x, mul_pow,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hrepr, norm_mul, mul_pow, Real.norm_eq_abs]
    have := hM _ (hlI i)
    gcongr
  exact le_of_sq_le_sq hsq (by positivity)

end FiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bound for polynomials: `‖p(R) x‖ ≤ sup |p| ‖x‖`. -/
theorem formFlow_poly_bound {R : H →L[ℝ] H} (hR : formFlow_IsRes R) (p : ℝ[X]) (M : ℝ)
    (hM : ∀ r ∈ formFlow_I, |p.eval r| ≤ M) (x : H) : ‖aeval R p x‖ ≤ M * ‖x‖ := by
  classical
  let n := p.natDegree
  let W : Submodule ℝ H :=
    Submodule.span ℝ (((Finset.range (n + 1)).image fun k => (R ^ k) x : Finset H) : Set H)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_finset ℝ _
  have hmem : ∀ k ≤ n, (R ^ k) x ∈ W := fun k hk =>
    Submodule.subset_span (by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
      exact ⟨k, by omega, rfl⟩)
  have hx : x ∈ W := by simpa using hmem 0 (Nat.zero_le _)
  let A : W →ₗ[ℝ] W := (W.orthogonalProjectionOnto ∘L R ∘L W.subtypeL).toLinearMap
  have hA : ∀ y z : W, inner ℝ (A y) z = inner ℝ (R y) (z : H) := by
    intro y z
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right z (R y)
  have hAs : A.IsSymmetric := by
    intro y z
    rw [real_inner_comm (A z) y, hA, hA, hR.symm, real_inner_comm]
  have hpow : ∀ k ≤ n, (((A ^ k) ⟨x, hx⟩ : W) : H) = (R ^ k) x := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : R (((A ^ k) ⟨x, hx⟩ : W) : H) = (R ^ (k + 1)) x := by
        rw [ih (by omega), pow_succ']; rfl
      have h2 : (((A ^ (k + 1)) ⟨x, hx⟩ : W) : H)
          = (W.orthogonalProjectionOnto (R (((A ^ k) ⟨x, hx⟩ : W) : H)) : H) := by
        rw [pow_succ']; rfl
      rw [h2, h1]
      exact Submodule.starProjection_eq_self_iff.mpr (hmem _ hk)
  have hae : ((aeval A p ⟨x, hx⟩ : W) : H) = aeval R p x := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_apply,
      smul_apply, Submodule.coe_sum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hpow k (by simpa [n, Nat.lt_succ_iff] using hk)]
  have := formFlow_poly_bound_fin A hAs (fun y => by rw [hA]; exact hR.nonneg _)
    (fun y => by rw [hA]; exact hR.le_one _) p M hM ⟨x, hx⟩
  rw [← hae]
  exact this

variable [CompleteSpace H]

/-- Polynomials are dense in the continuous functions on `[0,1]`. -/
theorem formFlow_poly_dense :
    DenseRange (toContinuousMapOnAlgHom (R := ℝ) formFlow_I) := by
  intro f
  have := continuousMap_mem_polynomialFunctions_closure 0 1 f
  rwa [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, polynomialFunctions_coe] at this

/-- The functional calculus of `R`. -/
def formFlow_calc (R : H →L[ℝ] H) : C(formFlow_I, ℝ) →L[ℝ] (H →L[ℝ] H) :=
  (aeval R : ℝ[X] →ₐ[ℝ] (H →L[ℝ] H)).toLinearMap.extendOfNorm
    (toContinuousMapOnAlgHom (R := ℝ) formFlow_I).toLinearMap

omit [CompleteSpace H] in
theorem formFlow_calc_aux {R : H →L[ℝ] H} (hR : formFlow_IsRes R) (p : ℝ[X]) :
    ‖(aeval R : ℝ[X] →ₐ[ℝ] (H →L[ℝ] H)).toLinearMap p‖
      ≤ 1 * ‖(toContinuousMapOnAlgHom (R := ℝ) formFlow_I).toLinearMap p‖ := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  refine formFlow_poly_bound hR p _ (fun r hr => ?_) x
  exact ((toContinuousMapOnAlgHom (R := ℝ) formFlow_I) p).norm_coe_le_norm ⟨r, hr⟩

theorem formFlow_calc_poly {R : H →L[ℝ] H} (hR : formFlow_IsRes R) (p : ℝ[X]) :
    formFlow_calc R (toContinuousMapOnAlgHom (R := ℝ) formFlow_I p) = aeval R p :=
  LinearMap.extendOfNorm_eq (f := (aeval R : ℝ[X] →ₐ[ℝ] (H →L[ℝ] H)).toLinearMap)
    (e := (toContinuousMapOnAlgHom (R := ℝ) formFlow_I).toLinearMap)
    formFlow_poly_dense ⟨1, formFlow_calc_aux hR⟩ p

theorem formFlow_calc_norm {R : H →L[ℝ] H} (hR : formFlow_IsRes R) (f : C(formFlow_I, ℝ)) :
    ‖formFlow_calc R f‖ ≤ ‖f‖ := by
  rw [← one_mul ‖f‖]
  exact LinearMap.norm_extendOfNorm_apply_le
    (f := (aeval R : ℝ[X] →ₐ[ℝ] (H →L[ℝ] H)).toLinearMap)
    (e := (toContinuousMapOnAlgHom (R := ℝ) formFlow_I).toLinearMap)
    formFlow_poly_dense 1 (formFlow_calc_aux hR) f

/-- The identity function of `[0,1]`. -/
def formFlow_id : C(formFlow_I, ℝ) := ⟨fun r => r, continuous_subtypeVal⟩

theorem formFlow_calc_id {R : H →L[ℝ] H} (hR : formFlow_IsRes R) :
    formFlow_calc R formFlow_id = R := by
  have h : formFlow_id = toContinuousMapOnAlgHom (R := ℝ) formFlow_I X := by
    ext r; simp [formFlow_id]
  rw [h, formFlow_calc_poly hR, aeval_X]

theorem formFlow_calc_one {R : H →L[ℝ] H} (hR : formFlow_IsRes R) :
    formFlow_calc R 1 = 1 := by
  rw [← map_one (toContinuousMapOnAlgHom (R := ℝ) formFlow_I), formFlow_calc_poly hR, map_one]

theorem formFlow_calc_mul {R : H →L[ℝ] H} (hR : formFlow_IsRes R) (f g : C(formFlow_I, ℝ)) :
    formFlow_calc R (f * g) = formFlow_calc R f ∘L formFlow_calc R g := by
  refine formFlow_poly_dense.induction_on₂ (p := fun f g =>
    formFlow_calc R (f * g) = formFlow_calc R f ∘L formFlow_calc R g) ?_ ?_ f g
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro p q
    rw [← map_mul, formFlow_calc_poly hR, formFlow_calc_poly hR, formFlow_calc_poly hR, map_mul]
    rfl

/-- The operators of the calculus are self-adjoint. -/
theorem formFlow_calc_symm {R : H →L[ℝ] H} (hR : formFlow_IsRes R) (f : C(formFlow_I, ℝ))
    (x y : H) : inner ℝ (formFlow_calc R f x) y = inner ℝ x (formFlow_calc R f y) := by
  refine formFlow_poly_dense.induction_on (p := fun f =>
    inner ℝ (formFlow_calc R f x) y = inner ℝ x (formFlow_calc R f y)) f ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro p
    rw [formFlow_calc_poly hR]
    have hpow : ∀ (k : ℕ) (x y : H), inner ℝ ((R ^ k) x) y = inner ℝ x ((R ^ k) y) := by
      intro k
      induction k with
      | zero => intro x y; simp
      | succ k ih =>
        intro x y
        have h1 : (R ^ (k + 1)) x = (R ^ k) (R x) := by rw [pow_succ]; rfl
        have h2 : (R ^ (k + 1)) y = R ((R ^ k) y) := by rw [pow_succ']; rfl
        rw [h1, h2, ih, hR.symm]
    rw [aeval_eq_sum_range]
    simp only [sum_apply, smul_apply, sum_inner,
      inner_sum, real_inner_smul_left, real_inner_smul_right, hpow]

/-- Operators that intertwine `R` and `R'` intertwine the two calculi. -/
theorem formFlow_calc_comm {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {R : H →L[ℝ] H} (hR : formFlow_IsRes R) {R' : K →L[ℝ] K}
    (hR' : formFlow_IsRes R') (B : H →L[ℝ] K) (hB : B ∘L R = R' ∘L B) (f : C(formFlow_I, ℝ)) :
    B ∘L formFlow_calc R f = formFlow_calc R' f ∘L B := by
  refine formFlow_poly_dense.induction_on (p := fun f =>
    B ∘L formFlow_calc R f = formFlow_calc R' f ∘L B) f ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro p
    rw [formFlow_calc_poly hR, formFlow_calc_poly hR']
    have hpow : ∀ (k : ℕ) (x : H), B ((R ^ k) x) = (R' ^ k) (B x) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        have h1 : (R ^ (k + 1)) x = (R ^ k) (R x) := by rw [pow_succ]; rfl
        have h2 : (R' ^ (k + 1)) (B x) = (R' ^ k) (R' (B x)) := by rw [pow_succ]; rfl
        have h3 : B (R x) = R' (B x) := DFunLike.congr_fun hB x
        rw [h1, h2, ih, h3]
    ext x
    rw [aeval_eq_sum_range, aeval_eq_sum_range]
    simp [sum_apply, hpow]

end NoSlip
