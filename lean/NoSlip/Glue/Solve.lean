-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Glue.Path
public import NoSlip.Fixed

/-!
# The nonlinear correction on a domain (end of Section 3)

From an approximate right inverse of the linearized equation and a small residual to a
solution of the integral equation.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The correction when the norm of the parameters comes from an injective linear map. -/
theorem glue_correction (M K : ℝ) (hM : 0 < M) (hK : 0 < K) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y Γ X : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [CompleteSpace Y] [AddCommGroup Γ] [Module ℝ Γ] [NormedAddCommGroup X] [NormedSpace ℝ X]
      (J : Γ →ₗ[ℝ] X), Function.Injective J → ∀ (L : Γ × Y →ₗ[ℝ] Y) (A : Y →ₗ[ℝ] Γ × Y)
      (B : Y → Y → Y), (∀ g, ‖J (A g).1‖ ≤ M * ‖g‖) → (∀ g, ‖(A g).2‖ ≤ M * ‖g‖) →
      (∀ g, ‖L (A g) - g‖ ≤ 1 / 2 * ‖g‖) →
      (∀ v w, ‖B v v - B w w‖ ≤ K * (‖v‖ + ‖w‖) * ‖v - w‖) → B 0 0 = 0 →
      ∀ g : Y, ‖g‖ ≤ η → ∃ w : Γ × Y, L w = g + B w.2 w.2 ∧ ‖J w.1‖ ≤ 4 * M * ‖g‖ ∧
        ‖w.2‖ ≤ 4 * M * ‖g‖ := by
  obtain ⟨η, hη, h⟩ := exists_correction M K hM hK
  refine ⟨η, hη, ?_⟩
  intro Y Γ X _ _ _ _ _ _ _ J hJ L A B hA1 hA2 hLA hB hB0 g hg
  let _ : NormedAddCommGroup Γ := NormedAddCommGroup.induced Γ X J hJ
  let _ : NormedSpace ℝ Γ := NormedSpace.induced ℝ Γ X J
  obtain ⟨w, hw, hw'⟩ := h Y Γ L A B
    (fun g => by rw [Prod.norm_def]; exact max_le (hA1 g) (hA2 g)) hLA hB hB0 g hg
  exact ⟨w, hw, (norm_fst_le w).trans hw', (norm_snd_le w).trans hw'⟩

/-- The solution near `a` of the integral equation, from an approximate right inverse `A` of
the equation linearized about `a` and a bound `ρ` of the residual of `a`. -/
theorem glue_solve {κ CS M : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 4) (hCS : 0 ≤ CS) (hM : 0 < M)
    (vel : L2G →L[ℝ] L6) (Q : L2G →L[ℝ] L2G →L[ℝ] L32) (hQ : ∀ g h, Q g h = Q h g) :
    ∃ η : ℝ, 0 < η ∧ ∀ (D : Set E) S N K, IsStokesFlow CS D vel S N K →
      ∀ (Γ X : Type) [AddCommGroup Γ] [Module ℝ Γ] [NormedAddCommGroup X] [NormedSpace ℝ X]
      (J : Γ →ₗ[ℝ] X), Function.Injective J → ∀ (a : ℝ → Xs D) (Ca : ℝ) (T : Γ →ₗ[ℝ] Xs D)
      (A : (Ico (0 : ℝ) 1 →ᵇ Xs D) →ₗ[ℝ] Γ × (Ico (0 : ℝ) 1 →ᵇ Xs D)) (h : Xs D) (ρ : ℝ),
      ContinuousOn a (Ico 0 1) → 0 ≤ Ca →
      (∀ t ∈ Ico (0 : ℝ) 1, ‖a t‖ ≤ Ca * (1 - t) ^ (-(1 / 4) : ℝ)) →
      (∀ g, ‖J (A g).1‖ ≤ M * ‖g‖) → (∀ g, ‖(A g).2‖ ≤ M * ‖g‖) →
      (∀ g, ∀ t ∈ Ico (0 : ℝ) 1, ‖ev κ (A g).2 t - glue_conv K
          (fun s => (2 : ℝ) • Q (a s) ((ev κ (A g).2 s : Xs D) : L2G)) t - S t (T (A g).1)
          - ev κ g t‖ ≤ 1 / 2 * ‖g‖ * (1 - t) ^ (κ - 1 / 4)) →
      0 ≤ ρ → (∀ t ∈ Ico (0 : ℝ) 1, ‖a t - S t (a 0) - glue_conv K (fun s => Q (a s) (a s)) t‖
        ≤ ρ * (1 - t) ^ (κ - 1 / 4)) → ‖h‖ + ρ ≤ η →
      ∃ (γ : Γ) (V : Ico (0 : ℝ) 1 →ᵇ Xs D), ‖J γ‖ ≤ 4 * M * (‖h‖ + ρ) ∧
        ‖V‖ ≤ 4 * M * (‖h‖ + ρ) ∧ a 0 + ev κ V 0 = h + a 0 + T γ ∧
        ∀ t ∈ Ico (0 : ℝ) 1, a t + ev κ V t = S t (a 0 + ev κ V 0) + glue_conv K
          (fun s => Q ((a s + ev κ V s : Xs D) : L2G) ((a s + ev κ V s : Xs D) : L2G)) t := by
  obtain ⟨Ak, hAk, hconv⟩ := glue_conv_bound hκ hκ1 hCS vel
  obtain ⟨η, hη, hcorr⟩ := glue_correction M (Ak * ‖Q‖ + 1) hM (by positivity)
  refine ⟨η, hη, ?_⟩
  intro D S N K hS Γ X _ _ _ _ J hJ a Ca T A h ρ hac hCa hab hA1 hA2 hLA hρ hres hsmall
  have hcoe : ∀ {f : ℝ → Xs D}, ContinuousOn f (Ico 0 1) →
      ContinuousOn (fun s => (f s : L2G)) (Ico 0 1) := fun hf =>
    continuous_subtypeVal.comp_continuousOn hf
  have hev : ∀ V : Ico (0 : ℝ) 1 →ᵇ Xs D, ContinuousOn (fun s => ((ev κ V s : Xs D) : L2G))
      (Ico 0 1) := fun V => hcoe (glue_ev_continuousOn κ V)
  -- sources and their sizes
  have hF1c : ∀ V : Ico (0 : ℝ) 1 →ᵇ Xs D, ContinuousOn
      (fun s => (2 : ℝ) • Q (a s) ((ev κ V s : Xs D) : L2G)) (Ico 0 1) := fun V =>
    (glue_Q_continuousOn' Q (hcoe hac) (hev V)).const_smul (2 : ℝ)
  have hF2c : ∀ V W : Ico (0 : ℝ) 1 →ᵇ Xs D, ContinuousOn
      (fun s => Q ((ev κ V s : Xs D) : L2G) ((ev κ W s : Xs D) : L2G)) (Ico 0 1) := fun V W =>
    glue_Q_continuousOn' Q (hev V) (hev W)
  have hF0c : ContinuousOn (fun s => Q (a s) (a s)) (Ico 0 1) :=
    glue_Q_continuousOn' Q (hcoe hac) (hcoe hac)
  have hF1b : ∀ V : Ico (0 : ℝ) 1 →ᵇ Xs D, ∀ s ∈ Ico (0 : ℝ) 1,
      ‖(2 : ℝ) • Q (a s) ((ev κ V s : Xs D) : L2G)‖
        ≤ (2 * ‖Q‖ * Ca * ‖V‖) * (1 - s) ^ (-(1 / 2) + κ) := by
    intro V s hs
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_left (glue_Q_weight Q hs (hab s hs) (glue_ev_norm_le κ V hs)
      hCa (norm_nonneg V)) (by norm_num)).trans (le_of_eq ?_)
    rw [show -(1 / 4 : ℝ) + (κ - 1 / 4) = -(1 / 2) + κ by ring]
    ring
  have hF2b : ∀ V W : Ico (0 : ℝ) 1 →ᵇ Xs D, ∀ s ∈ Ico (0 : ℝ) 1,
      ‖Q ((ev κ V s : Xs D) : L2G) ((ev κ W s : Xs D) : L2G)‖
        ≤ (‖Q‖ * ‖V‖ * ‖W‖) * (1 - s) ^ (-(1 / 2) + κ) := by
    intro V W s hs
    refine (glue_Q_weight Q hs (glue_ev_norm_le κ V hs) (glue_ev_norm_le κ W hs)
      (norm_nonneg V) (norm_nonneg W)).trans ?_
    exact mul_le_mul_of_nonneg_left (glue_weight_le hs (by linarith)) (by positivity)
  have hScont : ∀ x : Xs D, ContinuousOn (fun t => S t x) (Ico 0 1) := fun x =>
    (hS.S_cont x).mono fun t ht => ht.1
  have hSb : ∀ (x : Xs D), ∀ t ∈ Ico (0 : ℝ) 1, ‖S t x‖ ≤ ‖x‖ * (1 - t) ^ (κ - 1 / 4) := by
    intro x t ht
    have h1 : ‖S t x‖ ≤ 1 * ‖x‖ := (S t).le_of_opNorm_le (hS.S_norm t ht.1) x
    rw [one_mul] at h1
    exact h1.trans (le_mul_of_one_le_right (norm_nonneg x)
      (glue_one_le_weight ht (by linarith)))
  -- the linearized operator
  obtain ⟨L₁, hL₁⟩ := glue_exists_linear (κ := κ)
    (fun (V : Ico (0 : ℝ) 1 →ᵇ Xs D) t => ev κ V t - glue_conv K
      (fun s => (2 : ℝ) • Q (a s) ((ev κ V s : Xs D) : L2G)) t)
    (fun V => (glue_ev_continuousOn κ V).sub (glue_conv_basic hS (hF1c V)).2) (fun V => by
        refine ⟨‖V‖ + Ak * (2 * ‖Q‖ * Ca * ‖V‖), fun t ht => ?_⟩
        have h1 := glue_ev_norm_le κ V ht
        have h2 := hconv D S N K hS _ _ (by positivity) (hF1b V) t ht
        refine (norm_sub_le _ _).trans ?_
        linarith) (fun r V W t ht => by
        have h1 : ∀ s, (2 : ℝ) • Q (a s) ((ev κ (r • V + W) s : Xs D) : L2G)
            = r • ((2 : ℝ) • Q (a s) ((ev κ V s : Xs D) : L2G))
              + (2 : ℝ) • Q (a s) ((ev κ W s : Xs D) : L2G) := by
          intro s
          rw [glue_ev_add, glue_ev_smul, Submodule.coe_add, Submodule.coe_smul, map_add,
            map_smul, smul_add, smul_comm r]
        have h2 := glue_conv_add hS
          (F := fun s => r • ((2 : ℝ) • Q (a s) ((ev κ V s : Xs D) : L2G)))
          ((hF1c V).const_smul r) (hF1c W) ht
        have h3 := glue_conv_smul (K := K) r
          (fun s => (2 : ℝ) • Q (a s) ((ev κ V s : Xs D) : L2G)) t
        simp only [h1]
        rw [h2, h3, glue_ev_add, glue_ev_smul]
        simp only [smul_sub]
        abel)
  obtain ⟨L₂, hL₂⟩ := glue_exists_linear (κ := κ) (fun (γ : Γ) t => S t (T γ))
    (fun γ => hScont _) (fun γ => ⟨‖T γ‖, hSb (T γ)⟩) (fun r γ γ' t _ => by
      rw [map_add, map_smul, map_add, map_smul])
  obtain ⟨L, hL⟩ : ∃ L : Γ × (Ico (0 : ℝ) 1 →ᵇ Xs D) →ₗ[ℝ] (Ico (0 : ℝ) 1 →ᵇ Xs D),
      ∀ w, ∀ t ∈ Ico (0 : ℝ) 1, ev κ (L w) t = ev κ w.2 t - glue_conv K
        (fun s => (2 : ℝ) • Q (a s) ((ev κ w.2 s : Xs D) : L2G)) t - S t (T w.1) := by
    refine ⟨L₁ ∘ₗ LinearMap.snd ℝ _ _ - L₂ ∘ₗ LinearMap.fst ℝ _ _, fun w t ht => ?_⟩
    rw [← hL₁ w.2 t ht, ← hL₂ w.1 t ht, ← glue_ev_sub]
    rfl
  -- the quadratic term
  choose B hB using fun V W : Ico (0 : ℝ) 1 →ᵇ Xs D => glue_exists_traj (κ := κ)
    (glue_conv_basic hS (hF2c V W)).2 (hconv D S N K hS _ _ (by positivity) (hF2b V W))
  -- the datum
  obtain ⟨g, hg⟩ := glue_exists_traj (κ := κ) (f := fun t => S t h
      - (a t - S t (a 0) - glue_conv K (fun s => Q (a s) (a s)) t)) (M := ‖h‖ + ρ)
    ((hScont h).sub ((hac.sub (hScont _)).sub (glue_conv_basic hS hF0c).2)) (fun t ht => by
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add (hSb h t ht) (hres t ht))
  have hgn : ‖g‖ ≤ ‖h‖ + ρ := glue_norm_le_of_ev (κ := κ) (by positivity) fun t ht => by
    rw [hg t ht]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (hSb h t ht) (hres t ht)
  obtain ⟨w, hw, hw1, hw2⟩ := hcorr _ Γ X J hJ L A B hA1 hA2 (fun g => by
      refine glue_norm_le_of_ev (κ := κ) (by positivity) fun t ht => ?_
      rw [glue_ev_sub, hL _ t ht]
      exact hLA g t ht) (fun V W => by
      refine glue_norm_le_of_ev (κ := κ) (by positivity) fun t ht => ?_
      rw [glue_ev_sub, hB _ _ t ht, hB _ _ t ht, ← glue_conv_sub hS (hF2c V V) (hF2c W W) ht]
      have h1 : ∀ s, Q ((ev κ V s : Xs D) : L2G) ((ev κ V s : Xs D) : L2G)
          - Q ((ev κ W s : Xs D) : L2G) ((ev κ W s : Xs D) : L2G)
          = Q ((ev κ (V - W) s : Xs D) : L2G) ((ev κ V s : Xs D) : L2G)
            + Q ((ev κ W s : Xs D) : L2G) ((ev κ (V - W) s : Xs D) : L2G) := by
        intro s
        rw [glue_ev_sub, Submodule.coe_sub, map_sub, map_sub, sub_apply]
        abel
      refine (hconv D S N K hS _ (‖Q‖ * (‖V‖ + ‖W‖) * ‖V - W‖) (by positivity) (fun s hs => ?_)
        t ht).trans ?_
      · rw [h1 s]
        refine (norm_add_le _ _).trans ((add_le_add (hF2b _ _ s hs) (hF2b _ _ s hs)).trans ?_)
        exact le_of_eq (by ring)
      · refine mul_le_mul_of_nonneg_right ?_ (glue_rpow_pos ht _).le
        have h2 : 0 ≤ (‖V‖ + ‖W‖) * ‖V - W‖ := by positivity
        nlinarith) (glue_ev_ext (κ := κ) fun t ht => by
      rw [hB _ _ t ht, glue_ev_zero]
      simp [glue_conv, glue_ev_zero]) g (hgn.trans hsmall)
  have hM4 : 4 * M * ‖g‖ ≤ 4 * M * (‖h‖ + ρ) := mul_le_mul_of_nonneg_left hgn (by positivity)
  -- the equation at time `t`
  have heq : ∀ t ∈ Ico (0 : ℝ) 1, ev κ w.2 t - glue_conv K
      (fun s => (2 : ℝ) • Q (a s) ((ev κ w.2 s : Xs D) : L2G)) t - S t (T w.1)
      = S t h - (a t - S t (a 0) - glue_conv K (fun s => Q (a s) (a s)) t)
        + glue_conv K (fun s => Q ((ev κ w.2 s : Xs D) : L2G) ((ev κ w.2 s : Xs D) : L2G)) t := by
    intro t ht
    rw [← hL w t ht, hw, glue_ev_add, hg t ht, hB _ _ t ht]
  have h0 : a 0 + ev κ w.2 0 = h + a 0 + T w.1 := by
    have h1 := heq 0 ⟨le_rfl, one_pos⟩
    have hone : ∀ x, S 0 x = x := fun x => by rw [hS.S_zero]; rfl
    simp only [glue_conv_zero, hone, sub_zero, sub_self, add_zero] at h1
    rw [sub_eq_iff_eq_add.1 h1]
    abel
  refine ⟨w.1, w.2, hw1.trans hM4, hw2.trans hM4, h0, fun t ht => ?_⟩
  have h2 : ∀ s, Q ((a s + ev κ w.2 s : Xs D) : L2G) ((a s + ev κ w.2 s : Xs D) : L2G)
      = (Q (a s) (a s) + (2 : ℝ) • Q (a s) ((ev κ w.2 s : Xs D) : L2G))
        + Q ((ev κ w.2 s : Xs D) : L2G) ((ev κ w.2 s : Xs D) : L2G) := by
    intro s
    rw [Submodule.coe_add, map_add, map_add, add_apply, add_apply,
      hQ ((ev κ w.2 s : Xs D) : L2G) (a s), two_smul]
    abel
  have h4 := glue_conv_add hS (F := fun s => Q (a s) (a s)
      + (2 : ℝ) • Q (a s) ((ev κ w.2 s : Xs D) : L2G)) (hF0c.add (hF1c w.2)) (hF2c w.2 w.2) ht
  have h5 := glue_conv_add hS hF0c (hF1c w.2) ht
  simp only [h2]
  rw [h4, h5, h0, map_add, map_add]
  have h3 := heq t ht
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h3
  rw [h3]
  abel

end NoSlip
