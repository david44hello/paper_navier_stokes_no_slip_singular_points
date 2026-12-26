-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Glue.Local

/-!
# The residual of the cutoff profile at one center, for estimate (3.5)
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- A nonnegative constant is at most that constant times `(1-t)^(κ-1/4)`. -/
theorem glueResidual_rate {κ : ℝ} (hκ1 : κ < 1 / 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {b : ℝ}
    (hb : 0 ≤ b) : b ≤ b * (1 - t) ^ (κ - 1 / 4) :=
  le_mul_of_one_le_right hb (glue_one_le_weight ht (by linarith))

/-- The translated profile solves the integral equation of three-space. -/
theorem glueResidual_mild {P vel Q CS Cu κ S' N' K' 𝒰}
    (W : glue_Whole P vel Q CS Cu κ S' N' K' 𝒰) (y : E) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    glue_shiftX y (𝒰 t) = S' t (glue_shiftX y (𝒰 0))
      + glue_conv K' (fun s => Q (glue_shift y (𝒰 s : L2G)) (glue_shift y (𝒰 s : L2G))) t := by
  obtain ⟨h1, h2⟩ := glue_flow_shift W.hvel W.flow y
  conv_lhs => rw [W.mild t ht]
  rw [map_add, h1 t ht.1]
  congr 1
  refine glue_conv_map (glue_shiftX y) ht.1 fun s hs => ?_
  rw [h2 (t - s) (by linarith [hs.2]), glue_Q_shift W.hvel W.hQ]

/-- The difference of the sources of two paths that are close, with critical rates. -/
theorem glueResidual_source_diff (Q : L2G →L[ℝ] L2G →L[ℝ] L32) {f g : L2G} {b m n w : ℝ}
    (hb : 0 ≤ b) (hfg : ‖f - g‖ ≤ b) (hf : ‖f‖ ≤ m * w) (hg : ‖g‖ ≤ n * w) :
    ‖Q f f - Q g g‖ ≤ ‖Q‖ * b * (m + n) * w := by
  have h1 : Q f f - Q g g = Q (f - g) f + Q g (f - g) := by
    simp only [map_sub, sub_apply]
    abel
  have hQ0 : 0 ≤ ‖Q‖ := norm_nonneg Q
  have h2 : ‖Q (f - g) f‖ ≤ ‖Q‖ * b * (m * w) :=
    (glue_Q_norm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hfg hQ0) hf (norm_nonneg _)
      (mul_nonneg hQ0 hb))
  have h3 : ‖Q g (f - g)‖ ≤ ‖Q‖ * (n * w) * b :=
    (glue_Q_norm _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hg hQ0) hfg (norm_nonneg _)
      (mul_nonneg hQ0 ((norm_nonneg _).trans hg)))
  rw [h1]
  calc ‖Q (f - g) f + Q g (f - g)‖ ≤ ‖Q‖ * b * (m * w) + ‖Q‖ * (n * w) * b :=
        (norm_add_le _ _).trans (add_le_add h2 h3)
    _ = ‖Q‖ * b * (m + n) * w := by ring

/-- The path of the cutoff solves the integral equation of three-space up to an error of size
`R^(-1/2)` in the weighted norm. -/
theorem glueResidual_whole {P vel Q CS Cu κ S' N' K' 𝒰}
    (W : glue_Whole P vel Q CS Cu κ S' N' K' 𝒰) {Cc : ℝ} (hCc : 0 ≤ Cc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R D y S N K a α}, glue_Local P vel CS Cc R D y S N K a α →
      ∀ t ∈ Ico (0 : ℝ) 1,
        ‖glue_incl D (α t) - S' t (glue_incl D (α 0))
            - glue_conv K' (fun s => Q (α s) (α s)) t‖
          ≤ C * R ^ (-(1 / 2) : ℝ) * (1 - t) ^ (κ - 1 / 4) := by
  obtain ⟨A, hA, hconv⟩ :=
    glue_conv_bound W.κ_pos W.κ_lt (glue_const_nonneg W.flow) vel
  have hCu := W.Cu_nonneg
  have hs : 0 ≤ √Cc := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ ‖Q‖ := norm_nonneg Q
  refine ⟨2 * √Cc + A * (‖Q‖ * √Cc * (√Cc + Cu + Cu)), by positivity, ?_⟩
  intro R D y S N K a α L t ht
  have hR : 0 < R := one_pos.trans_le L.one_le
  have hR' : 0 ≤ R ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hR _).le
  have hb : 0 ≤ √Cc * R ^ (-(1 / 2) : ℝ) := mul_nonneg hs hR'
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hclose : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖(α s : L2G) - glue_shift y (𝒰 s : L2G)‖ ≤ √Cc * R ^ (-(1 / 2) : ℝ) :=
    glue_path_close L.cutoff hR hCc W.path L.path
  have hclose' : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖glue_incl D (α s) - glue_shiftX y (𝒰 s)‖ ≤ √Cc * R ^ (-(1 / 2) : ℝ) := hclose
  have hαc : ContinuousOn (fun s => (α s : L2G)) (Ico 0 1) :=
    continuous_subtypeVal.comp_continuousOn (glue_path_continuousOn L.cutoff L.path)
  have hUc : ContinuousOn (fun s => glue_shift y (𝒰 s : L2G)) (Ico 0 1) :=
    (glue_shift (F := G) (p := 2) y).continuous.comp_continuousOn
      (continuous_subtypeVal.comp_continuousOn W.path.cont)
  have hUn : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖glue_shift y (𝒰 s : L2G)‖ ≤ Cu * (1 - s) ^ (-(1 / 4) : ℝ) := fun s hs => by
    rw [(glue_shift (F := G) (p := 2) y).norm_map]
    exact W.bound s hs
  have hsrc : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖Q (α s) (α s) - Q (glue_shift y (𝒰 s : L2G)) (glue_shift y (𝒰 s : L2G))‖
        ≤ ‖Q‖ * (√Cc * R ^ (-(1 / 2) : ℝ)) * (√Cc + Cu + Cu)
          * (1 - s) ^ (-(1 / 2) + κ) := fun s hs => by
    refine (glueResidual_source_diff Q hb (hclose s hs) (glue_local_bound W hCc L s hs)
      (hUn s hs)).trans (mul_le_mul_of_nonneg_left (glue_weight_le hs ?_) (by positivity))
    linarith [W.κ_lt]
  have h1 := hconv univ S' N' K' W.flow _ _ (by positivity) hsrc t ht
  rw [glue_conv_sub W.flow (glue_Q_continuousOn hαc hαc) (glue_Q_continuousOn hUc hUc) ht] at h1
  have h2 : ‖S' t (glue_incl D (α 0) - glue_shiftX y (𝒰 0))‖ ≤ √Cc * R ^ (-(1 / 2) : ℝ) := by
    refine ((S' t).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_right (W.flow.S_norm t ht.1) (norm_nonneg _)).trans ?_
    rw [one_mul]
    exact hclose' 0 h0
  have h3 : glue_incl D (α t) - S' t (glue_incl D (α 0))
        - glue_conv K' (fun s => Q (α s) (α s)) t
      = (glue_incl D (α t) - glue_shiftX y (𝒰 t))
        - S' t (glue_incl D (α 0) - glue_shiftX y (𝒰 0))
        - (glue_conv K' (fun s => Q (α s) (α s)) t
          - glue_conv K' (fun s => Q (glue_shift y (𝒰 s : L2G)) (glue_shift y (𝒰 s : L2G))) t) := by
    rw [map_sub]
    conv_rhs => rw [glueResidual_mild W y ht]
    abel
  have h4 := glueResidual_rate W.κ_lt ht hb
  rw [h3]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hclose' t ht) h2)) h1).trans ?_)
  calc _ ≤ √Cc * R ^ (-(1 / 2) : ℝ) * (1 - t) ^ (κ - 1 / 4)
          + √Cc * R ^ (-(1 / 2) : ℝ) * (1 - t) ^ (κ - 1 / 4)
          + A * (‖Q‖ * (√Cc * R ^ (-(1 / 2) : ℝ)) * (√Cc + Cu + Cu))
            * (1 - t) ^ (κ - 1 / 4) := add_le_add (add_le_add h4 h4) le_rfl
    _ = _ := by ring

/-- The evolution of the domain and the evolution of three-space, with the cutoff at time zero
as the datum and the source of its path, differ by at most a constant times
`R^(-1/2)` in the weighted norm. -/
theorem glueResidual_compare {P vel Q CS Cu κ S' N' K' 𝒰}
    (W : glue_Whole P vel Q CS Cu κ S' N' K' 𝒰) {Cc : ℝ} (hCc : 0 ≤ Cc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R D y S N K a α}, glue_Local P vel CS Cc R D y S N K a α →
      ∀ t ∈ Ico (0 : ℝ) 1,
        ‖((S' t (glue_incl D (α 0)) + glue_conv K' (fun s => Q (α s) (α s)) t : Xs univ) : L2G)
            - ((S t (α 0) + glue_conv K (fun s => Q (α s) (α s)) t : Xs D) : L2G)‖
          ≤ C * R ^ (-(1 / 2) : ℝ) * (1 - t) ^ (κ - 1 / 4) := by
  obtain ⟨A, hA, hresp⟩ := glue_response W.κ_pos W.κ_lt W.hvel W.flow
  obtain ⟨B, hB, hint⟩ := glue_cutoff_integral
  have hCu := W.Cu_nonneg
  have hs : 0 ≤ √Cc := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ ‖Q‖ := norm_nonneg Q
  refine ⟨2 * (A * (B * Cc + ‖Q‖ * (√Cc + Cu) ^ 2)), by positivity, ?_⟩
  intro R D y S N K a α L t ht
  have hR : 0 < R := one_pos.trans_le L.one_le
  have hR' : 0 ≤ R ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hR _).le
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  obtain ⟨c, -, hc⟩ := hresp R D y S N K L.one_le L.isOpen L.ball_subset L.flow
  have hαc : ContinuousOn (fun s => (α s : L2G)) (Ico 0 1) :=
    continuous_subtypeVal.comp_continuousOn (glue_path_continuousOn L.cutoff L.path)
  have hd : ⇑(α 0 : L2G) =ᵐ[volume] grad fun x => a 0 (x - y) :=
    (L.path 0 h0).trans (Eventually.of_forall fun x => (glue_grad_shift (a 0) y x).symm)
  have hFn : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖Q (α s) (α s)‖ ≤ ‖Q‖ * (√Cc + Cu) ^ 2 * (1 - s) ^ (-(1 / 2) : ℝ) := fun s hs' => by
    have h1 := glue_local_bound W hCc L s hs'
    have h2 : (1 - s) ^ (-(1 / 4) : ℝ) * (1 - s) ^ (-(1 / 4) : ℝ) = (1 - s) ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_add (by linarith [hs'.2])]
      norm_num
    calc ‖Q (α s) (α s)‖ ≤ ‖Q‖ * ‖(α s : L2G)‖ * ‖(α s : L2G)‖ := glue_Q_norm _ _
      _ = ‖Q‖ * (‖α s‖ * ‖α s‖) := by rw [mul_assoc]; rfl
      _ ≤ ‖Q‖ * (((√Cc + Cu) * (1 - s) ^ (-(1 / 4) : ℝ))
            * ((√Cc + Cu) * (1 - s) ^ (-(1 / 4) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg _) h1) hQ0
      _ = ‖Q‖ * (√Cc + Cu) ^ 2 * ((1 - s) ^ (-(1 / 4) : ℝ) * (1 - s) ^ (-(1 / 4) : ℝ)) := by ring
      _ = _ := by rw [h2]
  obtain ⟨-, h1⟩ := hc (fun x => a 0 (x - y)) (glue_incl D (α 0)) (α 0)
    (fun s => Q (α s) (α s)) (‖Q‖ * (√Cc + Cu) ^ 2)
    (glue_testField_ball (L.cutoff.test 0 one_pos) y) hd hd (glue_Q_continuousOn hαc hαc)
    (fun s hs' => by
      obtain ⟨h2, h3⟩ := glue_path_vanishes L.cutoff W.hvel L.path s hs'
      exact glue_Q_vanishes W.hQ h2 h3 _) (by positivity) hFn
  obtain ⟨-, -, h2, h3⟩ := h1 t ht
  have h4 : R ^ (-2 : ℝ) * (∫ x, ‖a 0 (x - y)‖) ≤ B * Cc := by
    have h5 : R ^ (-2 : ℝ) * R ^ 2 = 1 := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR]
      norm_num
    calc R ^ (-2 : ℝ) * (∫ x, ‖a 0 (x - y)‖) ≤ R ^ (-2 : ℝ) * (B * Cc * R ^ 2) :=
          mul_le_mul_of_nonneg_left (hint P Cc R a hCc hR L.cutoff y)
            (Real.rpow_pos_of_pos hR _).le
      _ = B * Cc * (R ^ (-2 : ℝ) * R ^ 2) := by ring
      _ = B * Cc := by rw [h5, mul_one]
  have h6 : A * R ^ (-(1 / 2) : ℝ) * (R ^ (-2 : ℝ) * (∫ x, ‖a 0 (x - y)‖)
        + ‖Q‖ * (√Cc + Cu) ^ 2) * (1 - t) ^ (κ - 1 / 4)
      ≤ A * R ^ (-(1 / 2) : ℝ) * (B * Cc + ‖Q‖ * (√Cc + Cu) ^ 2) * (1 - t) ^ (κ - 1 / 4) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl)
      (mul_nonneg hA hR')) (glue_rpow_pos ht _).le
  have h7 := h2.trans h6
  have h8 : ‖(c (fun x => a 0 (x - y)) (fun s => Q (α s) (α s)) t : L2G)
      - ((S t (α 0) + glue_conv K (fun s => Q (α s) (α s)) t : Xs D) : L2G)‖ ≤ _ := h3.trans h6
  rw [norm_sub_rev] at h7
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h7 h8).trans_eq ?_)
  ring

/-- The cut off profile solves the integral equation of the domain up to an error of size
`R^(-1/2)` in the weighted norm. -/
theorem glue_residual {P vel Q CS Cu κ S' N' K' 𝒰}
    (W : glue_Whole P vel Q CS Cu κ S' N' K' 𝒰) {Cc : ℝ} (hCc : 0 ≤ Cc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R D y S N K a α}, glue_Local P vel CS Cc R D y S N K a α →
      ∀ t ∈ Ico (0 : ℝ) 1,
        ‖α t - S t (α 0) - glue_conv K (fun s => Q (α s) (α s)) t‖
          ≤ C * R ^ (-(1 / 2) : ℝ) * (1 - t) ^ (κ - 1 / 4) := by
  obtain ⟨C₁, hC₁, h₁⟩ := glueResidual_whole W hCc
  obtain ⟨C₂, hC₂, h₂⟩ := glueResidual_compare W hCc
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {R D y S N K a α} L t ht => ?_⟩
  have h3 := h₁ L t ht
  have h4 := h₂ L t ht
  rw [sub_sub] at h3 ⊢
  have h5 : ‖(α t : L2G)
      - ((S' t (glue_incl D (α 0)) + glue_conv K' (fun s => Q (α s) (α s)) t : Xs univ) : L2G)‖
      ≤ C₁ * R ^ (-(1 / 2) : ℝ) * (1 - t) ^ (κ - 1 / 4) := h3
  show ‖(α t : L2G) - ((S t (α 0) + glue_conv K (fun s => Q (α s) (α s)) t : Xs D) : L2G)‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h5 h4).trans_eq ?_)
  ring

end NoSlip
