-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatPotential

/-!
# Fields whose space derivatives are jointly continuous in time and space

A calculus for time dependent fields: products and linear images keep joint continuity of
the space derivatives, and a time derivative can be exchanged with a space derivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The space derivatives of `A` up to order `n` exist and are jointly continuous in time and
space, for times in `I`. -/
def bridge_Joint (I : Set ℝ) : ∀ (_ : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (_ : ℝ → E → F), Prop
  | 0, _, _, _, A => ContinuousOn (fun z : ℝ × E => A z.1 z.2) (I ×ˢ univ)
  | n + 1, _, _, _, A => ContinuousOn (fun z : ℝ × E => A z.1 z.2) (I ×ˢ univ) ∧
      (∀ t ∈ I, Differentiable ℝ (A t)) ∧ bridge_Joint I n (fun t x => fderiv ℝ (A t) x)

section

variable {F F₁ F₂ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {I : Set ℝ}

theorem bridge_Joint.cont {n : ℕ} {A : ℝ → E → F} (h : bridge_Joint I n A) :
    ContinuousOn (fun z : ℝ × E => A z.1 z.2) (I ×ˢ univ) := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem bridge_Joint.congr {n : ℕ} : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : ℝ → E → F}, bridge_Joint I n A → (∀ t ∈ I, A t = B t) → bridge_Joint I n B := by
  induction n with
  | zero =>
    intro F _ _ A B h he
    refine ContinuousOn.congr h fun z hz => ?_
    simp only [he z.1 hz.1]
  | succ n ih =>
    intro F _ _ A B h he
    refine ⟨h.1.congr fun z hz => by simp only [he z.1 hz.1], fun t ht => he t ht ▸ h.2.1 t ht,
      ih h.2.2 fun t ht => ?_⟩
    simp only [he t ht]

theorem bridge_Joint.pred {n : ℕ} : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E → F}, bridge_Joint I (n + 1) A → bridge_Joint I n A := by
  induction n with
  | zero => intro F _ _ A h; exact h.1
  | succ n ih => intro F _ _ A h; exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem bridge_Joint.mono {n : ℕ} {J : Set ℝ} (hJ : J ⊆ I) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → E → F}, bridge_Joint I n A → bridge_Joint J n A := by
  induction n with
  | zero => intro F _ _ A h; exact ContinuousOn.mono h (prod_mono hJ le_rfl)
  | succ n ih =>
    intro F _ _ A h
    exact ⟨h.1.mono (prod_mono hJ le_rfl), fun t ht => h.2.1 t (hJ ht), ih h.2.2⟩

theorem bridge_Joint.fderiv {n : ℕ} {A : ℝ → E → F} (h : bridge_Joint I (n + 1) A) :
    bridge_Joint I n (fun t x => fderiv ℝ (A t) x) := h.2.2

/-- Fields with jointly continuous iterated derivatives. -/
theorem bridge_Joint_of_iterated {n : ℕ} : ∀ {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : ℝ → E → F}, (∀ t ∈ I, ContDiff ℝ ∞ (A t)) →
    (∀ k : ℕ, ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ k (A z.1) z.2) (I ×ˢ univ)) →
    bridge_Joint I n A := by
  have h0 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℝ → E → F},
      (∀ k : ℕ, ContinuousOn (fun z : ℝ × E => iteratedFDeriv ℝ k (A z.1) z.2) (I ×ˢ univ)) →
      ContinuousOn (fun z : ℝ × E => A z.1 z.2) (I ×ˢ univ) := by
    intro F _ _ A h
    have h1 := (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn (h 0)
    refine h1.congr fun z _ => ?_
    simp
  induction n with
  | zero => intro F _ _ A _ h; exact h0 h
  | succ n ih =>
    intro F _ _ A hs h
    refine ⟨h0 h, fun t ht => (hs t ht).differentiable (by simp),
      ih (fun t ht => (hs t ht).fderiv_right (m := ∞) (by simp)) fun k => ?_⟩
    have h1 := (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.comp_continuousOn
      (h (k + 1))
    refine h1.congr fun z _ => ?_
    simp only [Function.comp_apply, iteratedFDeriv_succ_eq_comp_right,
      LinearIsometryEquiv.apply_symm_apply]

/-- A smooth field that does not depend on time. -/
theorem bridge_Joint_const {n : ℕ} {f : E → F} (hf : ContDiff ℝ ∞ f) :
    bridge_Joint I n (fun _ => f) :=
  bridge_Joint_of_iterated (fun _ _ => hf) fun k =>
    ((hf.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).comp
      continuous_snd).continuousOn

theorem bridge_Joint.add {n : ℕ} : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : ℝ → E → F}, bridge_Joint I n A → bridge_Joint I n B →
    bridge_Joint I n (fun t x => A t x + B t x) := by
  induction n with
  | zero => intro F _ _ A B hA hB; exact ContinuousOn.add hA hB
  | succ n ih =>
    intro F _ _ A B hA hB
    refine ⟨hA.1.add hB.1, fun t ht => (hA.2.1 t ht).add (hB.2.1 t ht),
      (ih hA.2.2 hB.2.2).congr fun t ht => ?_⟩
    funext x
    exact (fderiv_fun_add (hA.2.1 t ht x) (hB.2.1 t ht x)).symm

/-- A linear image keeps joint continuity of the derivatives. -/
theorem bridge_Joint.clm {n : ℕ} : ∀ {F F₁ : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] (L : F →L[ℝ] F₁)
    {A : ℝ → E → F}, bridge_Joint I n A → bridge_Joint I n (fun t x => L (A t x)) := by
  induction n with
  | zero => intro F F₁ _ _ _ _ L A hA; exact L.continuous.comp_continuousOn hA
  | succ n ih =>
    intro F F₁ _ _ _ _ L A hA
    refine ⟨L.continuous.comp_continuousOn hA.1,
      fun t ht => L.differentiable.comp (hA.2.1 t ht),
      (ih (ContinuousLinearMap.compL ℝ E F F₁ L) hA.2.2).congr fun t ht => ?_⟩
    funext x
    exact (L.hasFDerivAt.comp x (hA.2.1 t ht x).hasFDerivAt).fderiv.symm

/-- A bilinear product keeps joint continuity of the derivatives. -/
theorem bridge_Joint.bilin {n : ℕ} : ∀ {F F₁ F₂ : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] (L : F₁ →L[ℝ] F₂ →L[ℝ] F) {A : ℝ → E → F₁} {B : ℝ → E → F₂},
    bridge_Joint I n A → bridge_Joint I n B →
    bridge_Joint I n (fun t x => L (A t x) (B t x)) := by
  induction n with
  | zero =>
    intro F F₁ F₂ _ _ _ _ _ _ L A B hA hB
    exact (L.continuous.comp_continuousOn hA).clm_apply hB
  | succ n ih =>
    intro F F₁ F₂ _ _ _ _ _ _ L A B hA hB
    refine ⟨(L.continuous.comp_continuousOn hA.1).clm_apply hB.1,
      fun t ht x => (L.hasFDerivAt_of_bilinear (hA.2.1 t ht x).hasFDerivAt
        (hB.2.1 t ht x).hasFDerivAt).differentiableAt,
      ((ih (L.precompR E) hA.pred hB.2.2).add (ih (L.precompL E) hA.2.2 hB.pred)).congr
        fun t ht => ?_⟩
    funext x
    exact (L.hasFDerivAt_of_bilinear (hA.2.1 t ht x).hasFDerivAt
        (hB.2.1 t ht x).hasFDerivAt).fderiv.symm

theorem bridge_Joint.smul {n : ℕ} {χ : ℝ → E → ℝ} {A : ℝ → E → F} (hχ : bridge_Joint I n χ)
    (hA : bridge_Joint I n A) : bridge_Joint I n (fun t x => χ t x • A t x) :=
  hχ.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hA

/-- The integral of a path that is continuous on `[0,b]` is differentiable in its end point. -/
theorem bridge_hasDeriv_integral [CompleteSpace F] {b : ℝ} {c : ℝ → F}
    (hc : ContinuousOn c (Icc 0 b)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, c r) (c t) (Icc 0 b) t := by
  have hsub : uIcc 0 t ⊆ Icc 0 b := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have : Fact (t ∈ Icc 0 b) := ⟨ht⟩
  refine intervalIntegral.integral_hasDerivWithinAt_right (hc.mono hsub).intervalIntegrable ?_
    (hc t ht)
  exact hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t

/-- A time derivative and a space derivative can be exchanged. -/
theorem bridge_hasDeriv_fderiv [CompleteSpace F] {b : ℝ} {A B : ℝ → E → F}
    (hA : ∀ t ∈ Icc 0 b, Differentiable ℝ (A t)) (hB : bridge_Joint (Icc 0 b) 1 B)
    (h : ∀ t ∈ Icc 0 b, ∀ x, HasDerivWithinAt (fun s => A s x) (B t x) (Icc 0 b) t) :
    ∀ t ∈ Icc 0 b, ∀ x,
      HasDerivWithinAt (fun s => fderiv ℝ (A s) x) (fderiv ℝ (B t) x) (Icc 0 b) t := by
  intro t ht x
  have slice : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {D : ℝ → E → F'},
      ContinuousOn (fun z : ℝ × E => D z.1 z.2) (Icc 0 b ×ˢ univ) → ∀ y,
      ContinuousOn (fun s => D s y) (Icc 0 b) := by
    intro F' _ _ D hD y
    exact hD.comp (f := fun s => ((s, y) : ℝ × E)) (by fun_prop) fun s hs => ⟨hs, mem_univ _⟩
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hI : ∀ s ∈ Icc 0 b, uIcc 0 s ⊆ Icc 0 b := fun s hs => by
    rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
  have ftc : ∀ s ∈ Icc 0 b, ∀ y, A s y = A 0 y + ∫ r in (0 : ℝ)..s, B r y := by
    intro s hs y
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (f := fun r => A r y) (f' := fun r => B r y)]
    · abel
    · exact fun r hr => ((h r ⟨hr.1, hr.2.trans hs.2⟩ y).continuousWithinAt).mono
        (Icc_subset_Icc_right hs.2)
    · intro r hr
      exact (h r ⟨hr.1.le, hr.2.le.trans hs.2⟩ y).hasDerivAt
        (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))
    · exact ((slice hB.1 y).mono (hI s hs)).intervalIntegrable
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod
    (isCompact_closedBall x 1)).exists_bound_of_continuousOn
    (hB.2.2.cont.mono (Set.prod_mono (Subset.refl _) (subset_univ _)))
  have hd : ∀ s ∈ Icc 0 b, fderiv ℝ (A s) x
      = fderiv ℝ (A 0) x + ∫ r in (0 : ℝ)..s, fderiv ℝ (B r) x := by
    intro s hs
    have hio : uIoc 0 s ⊆ Icc 0 b := uIoc_subset_uIcc.trans (hI s hs)
    have h1 : HasFDerivAt (fun y => ∫ r in (0 : ℝ)..s, B r y)
        (∫ r in (0 : ℝ)..s, fderiv ℝ (B r) x) x := by
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F' := fun y r => fderiv ℝ (B r) y) (bound := fun _ => M) (closedBall_mem_nhds x one_pos)
        (Eventually.of_forall fun y => ?_) ?_ ?_ ?_ (by simp) ?_
      · exact ((slice hB.1 y).mono hio).aestronglyMeasurable measurableSet_uIoc
      · exact ((slice hB.1 x).mono (hI s hs)).intervalIntegrable
      · exact ((slice hB.2.2.cont x).mono hio).aestronglyMeasurable measurableSet_uIoc
      · exact Eventually.of_forall fun r hr y hy => hM (r, y) ⟨hio hr, hy⟩
      · exact Eventually.of_forall fun r hr y _ => (hB.2.1 r (hio hr) y).hasFDerivAt
    have h2 := (hA 0 hb0 x).hasFDerivAt.add h1
    rw [show A s = (A 0) + fun y => ∫ r in (0 : ℝ)..s, B r y from funext (ftc s hs)]
    exact h2.fderiv
  have h3 := (bridge_hasDeriv_integral (slice (D := fun s y => fderiv ℝ (B s) y) hB.2.2.cont x) ht).const_add (fderiv ℝ (A 0) x)
  exact h3.congr (fun s hs => hd s hs) (hd t ht)

end

end NoSlip
