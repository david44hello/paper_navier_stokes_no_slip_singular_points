-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Response
public import NoSlip.Fixed
public import NoSlip.Source
public import NoSlip.Cutoff
public import NoSlip.HeatBridge
public import NoSlip.Pulse
public import NoSlip.Flow
public import NoSlip.Glue.Residual
public import NoSlip.Glue.Inverse
public import NoSlip.Glue.Whole
public import NoSlip.Glue.Solve
public import NoSlip.Glue.Many

/-!
# Simultaneous correction in the domain (Proposition 3.1)

The solution near the sum of the cut off profiles, for every open set that contains the
separated balls. All constants depend only on the profile and the number of centers.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Proposition 3.1, given the two cited results of Alpöge and Buckmaster. It holds for every open
set `D`. -/
theorem prop_3_1 (hAB1 : AlpogeBuckmaster_4_1_and_4_2) (hAB3 : AlpogeBuckmaster_4_3)
    {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {CS : ℝ}
    (hflow : ∀ D : Set E, IsOpen D → ∃ S N K, IsStokesFlow CS D vel S N K)
    (P : Profile) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (κ : ℝ) (Es : Submodule ℝ (E → E)) (R₀ η₀ C : ℝ) (a : ℝ → ℝ → E → E), 0 < κ ∧ κ < 1 / 4 ∧
      FiniteDimensional ℝ Es ∧ 1 ≤ R₀ ∧ 0 < η₀ ∧ 0 < C ∧
      (∀ e ∈ Es, IsTestField (ball 0 (R₀ / 2)) e) ∧ (∀ R, R₀ ≤ R → IsCutoff P C R (a R)) ∧
      ∀ (R : ℝ) (D : Set E) (y : Fin N → E), R₀ ≤ R → IsOpen D →
      (∀ j, closedBall (y j) (4 * R) ⊆ D) →
      (Pairwise fun i j => Disjoint (closedBall (y i) (4 * R)) (closedBall (y j) (4 * R))) →
      ∀ S N' K, IsStokesFlow CS D vel S N' K → ∀ h : Xs D, ‖h‖ ≤ η₀ →
      ∃ (u v : ℝ → Xs D) (F : ℝ → L32) (γ : Fin N → E → E), (∀ j, γ j ∈ Es) ∧
        ContinuousOn u (Ico 0 1) ∧ ContinuousOn F (Ico 0 1) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, ⇑(F t) =ᵐ[volume] pathSource vel (u t) (u t)) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, u t = S t (u 0) + ∫ s in (0 : ℝ)..t, K (t - s) (F s)) ∧
        ⇑(u 0 : L2G) =ᵐ[volume] (fun x => (h : L2G) x
          + ∑ j, (grad (a R 0) (x - y j) + grad (γ j) (x - y j))) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, ⇑(u t : L2G) =ᵐ[volume]
          fun x => ∑ j, grad (a R t) (x - y j) + (v t : L2G) x) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, ‖v t‖ ≤ C * (‖h‖ + R ^ (-(1 / 2) : ℝ)) * (1 - t) ^ (κ - 1 / 4)) ∧
        ∀ j, gradNorm (γ j) ≤ ENNReal.ofReal (C * (‖h‖ + R ^ (-(1 / 2) : ℝ))) := by
  classical
  obtain ⟨Q, hQ⟩ := exists_sourceMap vel
  obtain ⟨S', N', K', h'⟩ := hflow univ isOpen_univ
  have hCS := glue_const_nonneg h'
  obtain ⟨𝒰, Cu, hU, hCu, hmild, hbU⟩ := glue_exists_whole hAB1 hvel h' hQ P
  obtain ⟨κ, Es, J, Cz, R₁, hκ, hκ1, hfin, hR₁, hJ, I⟩ := glue_exists_inverse hAB3 hvel h' hQ hU
  have W : glue_Whole P vel Q CS Cu κ S' N' K' 𝒰 :=
    ⟨hκ, hκ1, hvel, hQ, h', hU, hmild, hCu, hbU⟩
  obtain ⟨Cc, hCc, hcut⟩ := exists_cutoff P
  obtain ⟨Cr, hCr, hres⟩ := glue_residual W hCc.le
  obtain ⟨Ci, hCi, hinv⟩ := glue_inverse W hCc.le I
  choose! a ha using hcut
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hM : 0 < 1 + Ci + N * Ci := by positivity
  obtain ⟨η, hη, hsolve⟩ := glue_solve hκ hκ1 hCS hM vel Q (glue_Q_symm hQ)
  obtain ⟨R₂, hR₂, hsmall⟩ := glue_exists_large
    (ε := min (1 / (2 * (N * Ci + 1))) (η / (2 * (N * Cr + 1)))) (by positivity)
  refine ⟨κ, Es, max R₁ R₂, η / 2, Cc + 4 * (1 + Ci + N * Ci) * (1 + N * Cr), a, hκ, hκ1, hfin,
    hR₁.trans (le_max_left _ _), by positivity, by positivity, fun e he => ?_, fun R hR => ?_, ?_⟩
  · exact glue_testField_mono (I.test ⟨e, he⟩) (ball_subset_ball (by
      have := le_max_left R₁ R₂
      linarith))
  · have hR0 : 0 < R := by linarith [(le_max_left R₁ R₂).trans hR]
    exact glue_cutoff_mono (ha R hR0) hR0 (by
      have : 0 ≤ 4 * (1 + Ci + N * Ci) * (1 + N * Cr) := by positivity
      linarith)
  intro R D y hR hD hball hdisj S Nf K hS h hh
  have hRR₁ : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := hR₁.trans hRR₁
  have hR0 : 0 < R := by linarith
  have hsm := hsmall R ((le_max_right _ _).trans hR)
  have hsm1 : N * Ci * R ^ (-(1 / 2) : ℝ) ≤ 1 / 2 := by
    have h1 := hsm.trans (min_le_left _ _)
    have h2 : (0 : ℝ) ≤ N * Ci := by positivity
    calc N * Ci * R ^ (-(1 / 2) : ℝ) ≤ N * Ci * (1 / (2 * (N * Ci + 1))) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hsm2 : N * Cr * R ^ (-(1 / 2) : ℝ) ≤ η / 2 := by
    have h1 := hsm.trans (min_le_right _ _)
    have h2 : (0 : ℝ) ≤ N * Cr := by positivity
    calc N * Cr * R ^ (-(1 / 2) : ℝ) ≤ N * Cr * (η / (2 * (N * Cr + 1))) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hballR : ∀ j, ball (y j) R ⊆ D := fun j =>
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans (hball j)
  choose α hα using fun j => glue_exists_path (ha R hR0) (hballR j)
  have L : ∀ j, glue_Local P vel CS Cc R D (y j) S Nf K (a R) (α j) := fun j =>
    ⟨hR1, hD, hball j, hS, ha R hR0, hα j⟩
  choose Γ c hΓc using fun j => hinv (L j) hRR₁
  have htest : ∀ (j : Fin N) (e : Es), IsTestField D fun x => (e : E → E) (x - y j) := by
    intro j e
    refine glue_testField_mono (glue_testField_ball (glue_testField_mono (I.test e)
      (ball_subset_ball ?_)) (y j)) (hballR j)
    linarith
  choose T hT using fun j => glue_exists_gradMap Es (y j) D (htest j)
  have hsep : ∀ i j, i ≠ j → Disjoint (ball (y i) R) (ball (y j) (3 * R)) := fun i j hij =>
    (hdisj hij).mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  have H : glue_Centers vel Q CS R D y S Nf K α := ⟨hS, hQ, hR0.le, hsep,
    fun j => glue_path_continuousOn (ha R hR0) (hα j),
    fun j => glue_path_vanishes (ha R hR0) hvel (hα j)⟩
  have hacont : ContinuousOn (fun s => ∑ j, α j s) (Ico 0 1) :=
    continuousOn_finsetSum _ fun j _ => H.cont j
  obtain ⟨A, hA1, hA2⟩ : ∃ A : (Ico (0 : ℝ) 1 →ᵇ Xs D) →ₗ[ℝ]
      (Fin N → Es) × (Ico (0 : ℝ) 1 →ᵇ Xs D),
      (∀ g, (A g).1 = fun j => Γ j g) ∧ ∀ g, (A g).2 = g + ∑ j, c j g :=
    ⟨LinearMap.prod (LinearMap.pi Γ) (LinearMap.id + ∑ j, c j), fun g => rfl, fun g => by simp⟩
  obtain ⟨T', hT'⟩ : ∃ T' : (Fin N → Es) →ₗ[ℝ] Xs D, ∀ γ, T' γ = ∑ j, T j (γ j) :=
    ⟨∑ j, T j ∘ₗ LinearMap.proj j, fun γ => by simp⟩
  -- size of the sum of the cutoffs
  have H1 : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖∑ j, α j t‖ ≤ N * (√Cc + Cu) * (1 - t) ^ (-(1 / 4) : ℝ) := by
    intro t ht
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => glue_local_bound W hCc.le (L j) t ht).trans ?_
    simp [mul_assoc]
  have H2 : ∀ g, ‖J.compLeft (Fin N) (A g).1‖ ≤ (1 + Ci + N * Ci) * ‖g‖ := by
    intro g
    rw [pi_norm_le_iff_of_nonneg (by positivity), hA1]
    intro j
    refine ((hΓc j g).1).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
    have : 0 ≤ N * Ci := by positivity
    linarith
  have H3 : ∀ g, ‖(A g).2‖ ≤ (1 + Ci + N * Ci) * ‖g‖ := by
    intro g
    have h1 : ‖∑ j, c j g‖ ≤ N * Ci * ‖g‖ := by
      refine (norm_sum_le Finset.univ fun j => c j g).trans
        ((Finset.sum_le_sum fun j _ => (hΓc j g).2.1).trans ?_)
      simp [mul_assoc]
    rw [hA2]
    refine (norm_add_le g _).trans ?_
    have h3 : 0 ≤ Ci * ‖g‖ := by positivity
    linarith
  -- approximate inverse
  have H4 : ∀ g, ∀ t ∈ Ico (0 : ℝ) 1, ‖ev κ (A g).2 t - glue_conv K
      (fun s => (2 : ℝ) • Q ((∑ j, α j s : Xs D) : L2G) ((ev κ (A g).2 s : Xs D) : L2G)) t
        - S t (T' (A g).1) - ev κ g t‖ ≤ 1 / 2 * ‖g‖ * (1 - t) ^ (κ - 1 / 4) := by
    intro g t ht
    rw [hT', hA2, hA1]
    refine (glue_many_inverse H g (fun j => c j g) (fun j => (hΓc j g).2.2.1)
      (fun j => T j (Γ j g)) ht
      (fun j => (hΓc j g).2.2.2 (T j (Γ j g)) (hT j (Γ j g)) t ht)).trans ?_
    have h6 : 0 ≤ ‖g‖ * (1 - t) ^ (κ - 1 / 4) :=
      mul_nonneg (norm_nonneg g) (glue_rpow_pos ht (κ - 1 / 4)).le
    have h7 := mul_le_mul_of_nonneg_right hsm1 h6
    calc _ = N * Ci * R ^ (-(1 / 2) : ℝ) * (‖g‖ * (1 - t) ^ (κ - 1 / 4)) := by ring
      _ ≤ 1 / 2 * (‖g‖ * (1 - t) ^ (κ - 1 / 4)) := h7
      _ = _ := by ring
  have H5 : ∀ t ∈ Ico (0 : ℝ) 1, ‖∑ j, α j t - S t (∑ j, α j 0) - glue_conv K
      (fun s => Q ((∑ j, α j s : Xs D) : L2G) ((∑ j, α j s : Xs D) : L2G)) t‖
        ≤ N * Cr * R ^ (-(1 / 2) : ℝ) * (1 - t) ^ (κ - 1 / 4) := by
    intro t ht
    rw [mul_assoc (N : ℝ)]
    exact glue_many_residual H ht fun j => hres (L j) t ht
  obtain ⟨γ, V, hγ, hV, h0, hmildu⟩ := hsolve D S Nf K hS (Fin N → Es) (Fin N → Xs univ)
    (J.compLeft (Fin N)) (fun e e' hee => funext fun j => hJ (congrFun hee j))
    (fun s => ∑ j, α j s) (N * (√Cc + Cu)) T' A h (N * Cr * R ^ (-(1 / 2) : ℝ)) hacont
    (by positivity) H1 H2 H3 H4 (by positivity) H5 (by linarith)
  have hfac : ‖h‖ + N * Cr * R ^ (-(1 / 2) : ℝ)
      ≤ (1 + N * Cr) * (‖h‖ + R ^ (-(1 / 2) : ℝ)) := by
    have h1 : 0 ≤ N * Cr * ‖h‖ := by positivity
    have h2 : 0 ≤ R ^ (-(1 / 2) : ℝ) := by positivity
    nlinarith
  have hX : 0 ≤ ‖h‖ + R ^ (-(1 / 2) : ℝ) := by positivity
  have hC : 4 * (1 + Ci + N * Ci) * (‖h‖ + N * Cr * R ^ (-(1 / 2) : ℝ))
      ≤ (Cc + 4 * (1 + Ci + N * Ci) * (1 + N * Cr)) * (‖h‖ + R ^ (-(1 / 2) : ℝ)) := by
    have h3 := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ 4 * (1 + Ci + N * Ci))
    have h4 : 0 ≤ Cc * (‖h‖ + R ^ (-(1 / 2) : ℝ)) := by positivity
    nlinarith
  have hucont : ContinuousOn (fun t => (∑ j, α j t) + ev κ V t) (Ico 0 1) :=
    hacont.add (glue_ev_continuousOn κ V)
  have hucont' : ContinuousOn (fun t => (((∑ j, α j t) + ev κ V t : Xs D) : L2G)) (Ico 0 1) :=
    continuous_subtypeVal.comp_continuousOn hucont
  refine ⟨fun t => (∑ j, α j t) + ev κ V t, fun t => ev κ V t,
    fun s => Q (((∑ j, α j s) + ev κ V s : Xs D) : L2G) (((∑ j, α j s) + ev κ V s : Xs D) : L2G),
    fun j => γ j, fun j => (γ j).2, hucont, glue_Q_continuousOn hucont' hucont',
    fun t _ => hQ _ _, hmildu, ?_, fun t ht => ?_, fun t ht => ?_, fun j => ?_⟩
  · show ⇑(((∑ j, α j 0) + ev κ V 0 : Xs D) : L2G) =ᵐ[volume] _
    rw [h0, hT']
    exact glue_many_initial (fun j => hα j 0 ⟨le_rfl, one_pos⟩) (fun j => hT j (γ j)) h
  · exact glue_many_values (fun j => hα j t ht) (ev κ V t)
  · exact (glue_ev_norm_le κ V ht).trans
      (mul_le_mul_of_nonneg_right (hV.trans hC) (glue_rpow_pos ht _).le)
  · rw [glue_gradNorm_eq (I.J_eq (γ j))]
    exact ENNReal.ofReal_le_ofReal
      (((norm_le_pi_norm (J.compLeft (Fin N) γ) j).trans hγ).trans hC)

end NoSlip
