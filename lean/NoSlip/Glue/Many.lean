-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Glue.Fields

/-!
# Sums over separated centers

The localized responses at different centers do not interact with the cutoffs at the other
centers. Hence residuals and approximate inverses add up.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

theorem glue_coe_sum {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} {ι : Type*} (I : Finset ι)
    (f : ι → Lp F p (volume : Measure E)) :
    ⇑(∑ i ∈ I, f i) =ᵐ[volume] fun x => ∑ i ∈ I, f i x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero F p (volume : Measure E)] with x _
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

/-- Negative powers of the radius become small. -/
theorem glue_exists_large {ε : ℝ} (hε : 0 < ε) : ∃ R₂ : ℝ, 1 ≤ R₂ ∧ ∀ R, R₂ ≤ R →
    R ^ (-(1 / 2) : ℝ) ≤ ε := by
  have h := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).eventually (ge_mem_nhds hε)
  obtain ⟨R₂, h2⟩ := eventually_atTop.1 h
  exact ⟨max 1 R₂, le_max_left _ _, fun R hR => h2 R ((le_max_right _ _).trans hR)⟩

/-- In a sum over separated centers only the diagonal terms of the source survive. -/
theorem glue_diagonal {N : ℕ} (Q : L2G →L[ℝ] L2G →L[ℝ] L32) (f g : Fin N → L2G) (w : L2G)
    (h : ∀ i j, i ≠ j → Q (f i) (g j) = 0) :
    Q (∑ i, f i) (w + ∑ j, g j) = ∑ i, Q (f i) (w + g i) := by
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_add, map_sum, Finset.sum_eq_single i (fun j _ hj => h i j hj.symm)
    (fun hi => absurd (Finset.mem_univ i) hi)]

/-- The paths of the cutoffs at `N` separated centers of a domain. -/
structure glue_Centers (vel : L2G →L[ℝ] L6) (Q : L2G →L[ℝ] L2G →L[ℝ] L32) (CS R : ℝ) {N : ℕ}
    (D : Set E) (y : Fin N → E) (S : ℝ → Xs D →L[ℝ] Xs D) (Nf : ℝ → L2 →L[ℝ] Xs D)
    (K : ℝ → L32 →L[ℝ] Xs D) (α : Fin N → ℝ → Xs D) : Prop where
  flow : IsStokesFlow CS D vel S Nf K
  hQ : ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h
  nonneg : 0 ≤ R
  disj : ∀ i j, i ≠ j → Disjoint (ball (y i) R) (ball (y j) (3 * R))
  cont : ∀ j, ContinuousOn (α j) (Ico 0 1)
  van : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, VanishesOff (ball (y j) R) (α j t : L2G) ∧
    VanishesOff (ball (y j) R) (vel (α j t))

section Many

variable {vel : L2G →L[ℝ] L6} {Q : L2G →L[ℝ] L2G →L[ℝ] L32} {CS R : ℝ} {N : ℕ} {D : Set E}
  {y : Fin N → E} {S : ℝ → Xs D →L[ℝ] Xs D} {Nf : ℝ → L2 →L[ℝ] Xs D} {K : ℝ → L32 →L[ℝ] Xs D}
  {α : Fin N → ℝ → Xs D}

theorem glue_many_cont (H : glue_Centers vel Q CS R D y S Nf K α) (j : Fin N) :
    ContinuousOn (fun s => (α j s : L2G)) (Ico 0 1) :=
  continuous_subtypeVal.comp_continuousOn (H.cont j)

/-- The source of the sum of the cutoffs is the sum of their sources. -/
theorem glue_many_source (H : glue_Centers vel Q CS R D y S Nf K α) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : Q ((∑ j, α j s : Xs D) : L2G) ((∑ j, α j s : Xs D) : L2G)
      = ∑ j, Q (α j s) (α j s) := by
  have := glue_diagonal Q (fun j => (α j s : L2G)) (fun j => (α j s : L2G)) 0 fun i j hij =>
    glue_Q_eq_zero H.hQ ((H.disj i j hij).mono_right (ball_subset_ball (by linarith [H.nonneg])))
      (H.van i s hs).1 (H.van i s hs).2 (H.van j s hs).1 (H.van j s hs).2
  simpa using this

/-- The residual of the sum over the centers is at most the sum of the bounds of the residuals. -/
theorem glue_many_residual (H : glue_Centers vel Q CS R D y S Nf K α) {B w : ℝ} {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1)
    (h : ∀ j, ‖α j t - S t (α j 0) - glue_conv K (fun s => Q (α j s) (α j s)) t‖ ≤ B * w) :
    ‖∑ j, α j t - S t (∑ j, α j 0) - glue_conv K
      (fun s => Q ((∑ j, α j s : Xs D) : L2G) ((∑ j, α j s : Xs D) : L2G)) t‖
        ≤ N * B * w := by
  have h4 : glue_conv K (fun s => Q ((∑ j, α j s : Xs D) : L2G) ((∑ j, α j s : Xs D) : L2G)) t
      = ∑ j, glue_conv K (fun s => Q (α j s) (α j s)) t := by
    rw [← glue_conv_sum H.flow Finset.univ
      (fun j _ => glue_Q_continuousOn (glue_many_cont H j) (glue_many_cont H j)) ht]
    exact glue_conv_congr (fun s hs => glue_many_source H hs) ht
  rw [h4, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The source of the sum of the cutoffs with the common input and all responses. -/
theorem glue_many_source_inverse (H : glue_Centers vel Q CS R D y S Nf K α) {κ : ℝ}
    (g : Ico (0 : ℝ) 1 →ᵇ Xs D) (c : Fin N → Ico (0 : ℝ) 1 →ᵇ Xs D)
    (hc : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, VanishesOff (ball (y j) (3 * R)) ((ev κ (c j) t : Xs D) : L2G) ∧
      VanishesOff (ball (y j) (3 * R)) (vel ((ev κ (c j) t : Xs D) : L2G))) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    Q ((∑ j, α j s : Xs D) : L2G) ((ev κ (g + ∑ j, c j) s : Xs D) : L2G)
      = ∑ j, Q (α j s) ((ev κ g s + ev κ (c j) s : Xs D) : L2G) := by
  have := glue_diagonal Q (fun j => (α j s : L2G)) (fun j => ((ev κ (c j) s : Xs D) : L2G))
    ((ev κ g s : Xs D) : L2G) fun i j hij =>
    glue_Q_eq_zero H.hQ (H.disj i j hij) (H.van i s hs).1 (H.van i s hs).2
      (hc j s hs).1 (hc j s hs).2
  rw [glue_ev_add, glue_ev_sum]
  simpa using this

/-- The errors of the approximate inverses add up. -/
theorem glue_many_inverse (H : glue_Centers vel Q CS R D y S Nf K α) {κ : ℝ}
    (g : Ico (0 : ℝ) 1 →ᵇ Xs D) (c : Fin N → Ico (0 : ℝ) 1 →ᵇ Xs D)
    (hc : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, VanishesOff (ball (y j) (3 * R)) ((ev κ (c j) t : Xs D) : L2G) ∧
      VanishesOff (ball (y j) (3 * R)) (vel ((ev κ (c j) t : Xs D) : L2G))) (k : Fin N → Xs D)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {B : ℝ}
    (h : ∀ j, ‖ev κ (c j) t - S t (k j) - glue_conv K
      (fun s => (2 : ℝ) • Q (α j s) ((ev κ g s + ev κ (c j) s : Xs D) : L2G)) t‖ ≤ B) :
    ‖ev κ (g + ∑ j, c j) t - glue_conv K
      (fun s => (2 : ℝ) • Q ((∑ j, α j s : Xs D) : L2G)
        ((ev κ (g + ∑ j, c j) s : Xs D) : L2G)) t - S t (∑ j, k j) - ev κ g t‖ ≤ N * B := by
  have hFc : ∀ j, ContinuousOn (fun s => (2 : ℝ) •
      Q (α j s) ((ev κ g s + ev κ (c j) s : Xs D) : L2G)) (Ico 0 1) := fun j => by
    have h1 : ContinuousOn (fun s => ((ev κ g s + ev κ (c j) s : Xs D) : L2G)) (Ico 0 1) :=
      continuous_subtypeVal.comp_continuousOn
        ((glue_ev_continuousOn κ g).add (glue_ev_continuousOn κ (c j)))
    exact (glue_Q_continuousOn (Q := Q) (glue_many_cont H j) h1).const_smul (2 : ℝ)
  have h4 : glue_conv K (fun s => (2 : ℝ) • Q ((∑ j, α j s : Xs D) : L2G)
        ((ev κ (g + ∑ j, c j) s : Xs D) : L2G)) t
      = ∑ j, glue_conv K (fun s => (2 : ℝ) •
          Q (α j s) ((ev κ g s + ev κ (c j) s : Xs D) : L2G)) t := by
    rw [← glue_conv_sum H.flow Finset.univ (fun j _ => hFc j) ht]
    refine glue_conv_congr (fun s hs => ?_) ht
    rw [glue_many_source_inverse H g c hc hs, Finset.smul_sum]
  rw [h4, glue_ev_add, glue_ev_sum, map_sum]
  have h5 : ev κ g t + ∑ j, ev κ (c j) t - ∑ j, glue_conv K (fun s => (2 : ℝ) •
          Q (α j s) ((ev κ g s + ev κ (c j) s : Xs D) : L2G)) t
        - ∑ j, S t (k j) - ev κ g t
      = ∑ j, (ev κ (c j) t - S t (k j) - glue_conv K (fun s => (2 : ℝ) •
          Q (α j s) ((ev κ g s + ev κ (c j) s : Xs D) : L2G)) t) := by
    simp only [Finset.sum_sub_distrib]; abel
  rw [h5]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans ?_)
  simp

/-- The initial value and the values of the solution as classes of functions. -/
theorem glue_many_values {a : ℝ → E → E} {t : ℝ}
    (hα : ∀ j, ⇑(α j t : L2G) =ᵐ[volume] fun x => grad (a t) (x - y j)) (w : Xs D) :
    ⇑(((∑ j, α j t) + w : Xs D) : L2G) =ᵐ[volume]
      fun x => ∑ j, grad (a t) (x - y j) + (w : L2G) x := by
  have h00 : (((∑ j, α j t) + w : Xs D) : L2G) = ∑ j, (α j t : L2G) + (w : L2G) := by simp
  rw [h00]
  filter_upwards [Lp.coeFn_add (∑ j, (α j t : L2G)) (w : L2G),
    glue_coe_sum Finset.univ fun j => (α j t : L2G), ae_all_iff.2 hα] with x e1 e2 e3
  rw [e1, Pi.add_apply, e2]
  simp only [e3]

theorem glue_many_initial {f : E → E} {γ : Fin N → E → E} {β k : Fin N → Xs D}
    (hβ : ∀ j, ⇑(β j : L2G) =ᵐ[volume] fun x => grad f (x - y j))
    (hk : ∀ j, ⇑(k j : L2G) =ᵐ[volume] grad fun x => γ j (x - y j)) (h : Xs D) :
    ⇑((h + ∑ j, β j + ∑ j, k j : Xs D) : L2G) =ᵐ[volume] fun x => (h : L2G) x
      + ∑ j, (grad f (x - y j) + grad (γ j) (x - y j)) := by
  have h00 : ((h + ∑ j, β j + ∑ j, k j : Xs D) : L2G)
      = (h : L2G) + (∑ j, (β j : L2G) + ∑ j, (k j : L2G)) := by simp [add_assoc]
  rw [h00]
  filter_upwards [Lp.coeFn_add (h : L2G) (∑ j, (β j : L2G) + ∑ j, (k j : L2G)),
    Lp.coeFn_add (∑ j, (β j : L2G)) (∑ j, (k j : L2G)),
    glue_coe_sum Finset.univ fun j => (β j : L2G),
    glue_coe_sum Finset.univ fun j => (k j : L2G),
    ae_all_iff.2 hβ, ae_all_iff.2 hk] with x e1 e2 e3 e4 e5 e6
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e3, e4, Finset.sum_add_distrib]
  simp only [e5, e6, glue_grad_shift]

end Many

end NoSlip
