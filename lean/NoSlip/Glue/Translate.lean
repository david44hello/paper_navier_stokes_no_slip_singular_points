-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatBridge

/-!
# Translations

Translations act isometrically on the function spaces, and they commute with the recovery of
the velocity and with the flow of three-space.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Translation by `y` on a Lebesgue space. -/
def glue_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (y : E) : Lp F p (volume : Measure E) →ₗᵢ[ℝ] Lp F p (volume : Measure E) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x - y) (measurePreserving_sub_right volume y)

theorem glue_shift_coe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (y : E) (g : Lp F p (volume : Measure E)) :
    ⇑(glue_shift y g) =ᵐ[volume] fun x => g (x - y) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_sub_right volume y)

theorem glue_ae_shift {F : Type*} {f g : E → F} (h : f =ᵐ[volume] g) (y : E) :
    (fun x => f (x - y)) =ᵐ[volume] fun x => g (x - y) :=
  (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp h

theorem glue_shift_coe_of_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (y : E) {g : Lp F p (volume : Measure E)} {f : E → F} (h : ⇑g =ᵐ[volume] f) :
    ⇑(glue_shift y g) =ᵐ[volume] fun x => f (x - y) :=
  (glue_shift_coe y g).trans (glue_ae_shift h y)

theorem glue_fderiv_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → F)
    (y x : E) : fderiv ℝ (fun x => φ (x - y)) x = fderiv ℝ φ (x - y) := by
  simpa [sub_eq_add_neg] using fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := x) (-y)

theorem glue_grad_shift (φ : E → E) (y x : E) :
    grad (fun x => φ (x - y)) x = grad φ (x - y) := by
  unfold grad
  simp only [glue_fderiv_shift]

theorem glue_testField_shift {A B : Set E} {φ : E → E} (h : IsTestField A φ) (y : E)
    (hAB : ∀ x, x - y ∈ A → x ∈ B) : IsTestField B fun x => φ (x - y) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  compact := h.compact.comp_homeomorph (Homeomorph.subRight y)
  support := by
    have h1 := tsupport_comp_eq_preimage φ (Homeomorph.subRight y)
    have h2 : (φ ∘ ⇑(Homeomorph.subRight y)) = fun x => φ (x - y) := rfl
    rw [h2] at h1
    rw [h1]
    exact fun x hx => hAB x (h.support hx)
  div_free x := by
    have := h.div_free (x - y)
    unfold divg at this ⊢
    simpa only [glue_fderiv_shift] using this

theorem glue_testField_mono {A B : Set E} {φ : E → E} (h : IsTestField A φ) (hAB : A ⊆ B) :
    IsTestField B φ := ⟨h.smooth, h.compact, h.support.trans hAB, h.div_free⟩

theorem glue_testField_ball {φ : E → E} {R : ℝ} (h : IsTestField (ball 0 R) φ) (y : E) :
    IsTestField (ball y R) fun x => φ (x - y) :=
  glue_testField_shift h y fun x hx => by simpa [mem_ball, dist_eq_norm] using hx

theorem glue_heat_shift (t : ℝ) (ψ : E → E) (y x : E) :
    heat t (fun x => ψ (x - y)) x = heat t ψ (x - y) := by
  unfold heat
  split_ifs
  · rfl
  · rw [← integral_sub_right_eq_self (fun z => gaussian t (x - y - z) • ψ z) y]
    simp only [sub_sub_sub_cancel_right]

theorem glue_lap_shift (φ : E → E) (y x : E) :
    lap (fun x => φ (x - y)) x = lap φ (x - y) := by
  unfold lap
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [glue_fderiv_shift]
  rw [glue_fderiv_shift (fun z => fderiv ℝ φ z (ee i)) y x]

/-- The class of the gradient of a test field is in the energy space. -/
theorem glue_class_mem {D : Set E} {φ : E → E} (h : IsTestField D φ) {g : L2G}
    (hg : ⇑g =ᵐ[volume] grad φ) : g ∈ Xs D :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, h, hg⟩)

/-- A closed subspace that contains the gradients of all test fields contains the energy
space. -/
theorem glue_Xs_le {D : Set E} {p : Submodule ℝ L2G} (hp : IsClosed (p : Set L2G))
    (h : ∀ φ, IsTestField D φ → ∀ g : L2G, ⇑g =ᵐ[volume] grad φ → g ∈ p) : Xs D ≤ p :=
  Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 fun g ⟨φ, hφ, hg⟩ => h φ hφ g hg) hp

/-- Two elements of the energy space with the same pairings with test fields are equal. -/
theorem glue_ext_of_pairing {g h : Xs univ} (H : ∀ ψ, IsTestField univ ψ →
    ∫ x, inner ℝ ((g : L2G) x) (grad ψ x) = ∫ x, inner ℝ ((h : L2G) x) (grad ψ x)) : g = h := by
  have h1 : Xs univ ≤ (Submodule.span ℝ {((g : L2G) - (h : L2G))})ᗮ := by
    refine glue_Xs_le (Submodule.isClosed_orthogonal _) fun φ hφ k hk => ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sub_eq_zero,
      L2.inner_def, L2.inner_def]
    have h2 : ∀ f : L2G, ∫ x, inner ℝ (f x) (k x) = ∫ x, inner ℝ (f x) (grad φ x) := fun f =>
      integral_congr_ae (by filter_upwards [hk] with x hx; rw [hx])
    rw [h2, h2]
    exact H φ hφ
  have h3 := h1 ((Xs univ).sub_mem g.2 h.2)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero, sub_eq_zero] at h3
  exact Subtype.ext h3

theorem glue_shift_mem (y : E) {g : L2G} (hg : g ∈ Xs univ) : glue_shift y g ∈ Xs univ := by
  have h : Xs univ ≤ (Xs univ).comap (glue_shift (F := G) (p := 2) y).toLinearMap := by
    refine glue_Xs_le ?_ fun φ hφ k hk => ?_
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        (glue_shift (F := G) (p := 2) y).continuous
    · refine glue_class_mem (glue_testField_shift hφ y fun _ _ => mem_univ _) ?_
      refine (glue_shift_coe_of_ae y hk).trans (Eventually.of_forall fun x => ?_)
      exact (glue_grad_shift φ y x).symm
  exact h hg

/-- Translation on the energy space. -/
def glue_shiftX (y : E) : Xs univ →ₗᵢ[ℝ] Xs univ where
  toLinearMap := (glue_shift y).toLinearMap.restrict fun _ hg => glue_shift_mem y hg
  norm_map' g := (glue_shift (F := G) (p := 2) y).norm_map g

theorem glue_shiftX_coe (y : E) (g : Xs univ) :
    ((glue_shiftX y g : Xs univ) : L2G) = glue_shift y (g : L2G) := rfl

theorem glue_vel_shift {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) (y : E) (g : Xs univ) :
    vel (glue_shift y (g : L2G)) = glue_shift y (vel g) := by
  have h : Xs univ ≤ LinearMap.eqLocus
      (vel ∘L (glue_shift (F := G) (p := 2) y).toContinuousLinearMap).toLinearMap
      ((glue_shift (F := E) (p := 6) y).toContinuousLinearMap ∘L vel).toLinearMap := by
    refine glue_Xs_le ?_ fun φ hφ k hk => ?_
    · exact isClosed_eq
        (vel ∘L (glue_shift (F := G) (p := 2) y).toContinuousLinearMap).continuous
        ((glue_shift (F := E) (p := 6) y).toContinuousLinearMap ∘L vel).continuous
    · show vel (glue_shift y k) = glue_shift y (vel k)
      refine Lp.ext ?_
      refine (hvel.1 _ (glue_testField_shift hφ y fun _ _ => mem_univ _) _ ?_).trans
        (glue_shift_coe_of_ae y (hvel.1 φ hφ k hk)).symm
      refine (glue_shift_coe_of_ae y hk).trans (Eventually.of_forall fun x => ?_)
      exact (glue_grad_shift φ y x).symm
  exact h g.2

theorem glue_shift_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (y : E) (g : Lp F p (volume : Measure E)) :
    glue_shift y (glue_shift (-y) g) = g := by
  refine Lp.ext ((glue_shift_coe_of_ae y (glue_shift_coe (-y) g)).trans ?_)
  exact Eventually.of_forall fun x => by simp

/-- Translations move from one factor of a pairing to the other. -/
theorem glue_pairing_shift {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (y : E) (g : Lp F p (volume : Measure E)) (h : E → F) :
    ∫ x, inner ℝ (glue_shift y g x) (h x) = ∫ x, inner ℝ (g x) (h (x - -y)) := by
  rw [← integral_sub_right_eq_self (fun x => inner ℝ (g x) (h (x - -y))) y]
  refine integral_congr_ae ?_
  filter_upwards [glue_shift_coe y g] with x hx
  rw [hx]
  simp

theorem glue_flow_shift {C : ℝ} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {S N K}
    (h : IsStokesFlow C univ vel S N K) (y : E) :
    (∀ t, 0 ≤ t → ∀ χ : Xs univ, glue_shiftX y (S t χ) = S t (glue_shiftX y χ)) ∧
      ∀ t, 0 < t → ∀ F : L32, glue_shiftX y (K t F) = K t (glue_shift y F) := by
  have hψ' : ∀ ψ, IsTestField univ ψ → IsTestField univ fun x => ψ (x - -y) := fun ψ hψ =>
    glue_testField_shift hψ (-y) fun _ _ => mem_univ _
  have hheat : ∀ t (ψ : E → E), heat t (fun x => ψ (x - -y)) = fun x => heat t ψ (x - -y) :=
    fun t ψ => funext fun x => glue_heat_shift t ψ (-y) x
  refine ⟨fun t ht χ => glue_ext_of_pairing fun ψ hψ => ?_,
    fun t ht F => glue_ext_of_pairing fun ψ hψ => ?_⟩
  · rw [(flow_univ_pairing hvel h hψ).1 t ht, glue_shiftX_coe, glue_shiftX_coe,
      glue_pairing_shift, glue_pairing_shift]
    have h1 := (flow_univ_pairing hvel h (hψ' ψ hψ)).1 t ht χ
    rw [hheat] at h1
    simpa only [glue_grad_shift] using h1
  · rw [(flow_univ_pairing hvel h hψ).2 t ht, glue_shiftX_coe, glue_pairing_shift,
      glue_pairing_shift]
    have h1 := (flow_univ_pairing hvel h (hψ' ψ hψ)).2 t ht F
    rw [hheat] at h1
    simpa only [glue_grad_shift, glue_lap_shift] using h1

end NoSlip
