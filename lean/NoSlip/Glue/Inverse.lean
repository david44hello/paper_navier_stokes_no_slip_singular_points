-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Glue.Local

/-!
# The approximate right inverse at one center (Section 3.3)
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

section Helpers

variable {P : Profile} {vel : L2G →L[ℝ] L6} {Q : L2G →L[ℝ] L2G →L[ℝ] L32} {CS Cu κ : ℝ}
  {S' : ℝ → Xs univ →L[ℝ] Xs univ} {N' : ℝ → L2 →L[ℝ] Xs univ} {K' : ℝ → L32 →L[ℝ] Xs univ}
  {𝒰 : ℝ → Xs univ} {Cc R : ℝ} {D : Set E} {y : E} {S : ℝ → Xs D →L[ℝ] Xs D}
  {N : ℝ → L2 →L[ℝ] Xs D} {K : ℝ → L32 →L[ℝ] Xs D} {a : ℝ → E → E} {α : ℝ → Xs D}

/-- The extension by zero acts on weighted paths and does not increase the norm. -/
theorem glueInverse_incl (κ : ℝ) (D : Set E) :
    ∃ T : (Ico (0 : ℝ) 1 →ᵇ Xs D) →ₗ[ℝ] (Ico (0 : ℝ) 1 →ᵇ Xs univ),
      (∀ g, ∀ t ∈ Ico (0 : ℝ) 1, ev κ (T g) t = glue_incl D (ev κ g t)) ∧ ∀ g, ‖T g‖ ≤ ‖g‖ := by
  obtain ⟨T, hT⟩ := glue_ev_comp κ (glue_incl D).toContinuousLinearMap
  refine ⟨T, hT, fun g => glue_norm_le_of_ev (κ := κ) (norm_nonneg g) fun t ht => ?_⟩
  rw [hT g t ht]
  exact ((glue_incl D).norm_map _).le.trans (glue_ev_norm_le κ g ht)

/-- The weighted size of the source of two paths. -/
theorem glueInverse_source_bound (Q : L2G →L[ℝ] L2G →L[ℝ] L32) {f h : L2G} {s A B p q r : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ‖f‖ ≤ A * (1 - s) ^ p)
    (hh : ‖h‖ ≤ B * (1 - s) ^ q) (hr : r ≤ p + q) :
    ‖(2 : ℝ) • Q f h‖ ≤ 2 * ‖Q‖ * A * B * (1 - s) ^ r := by
  have hp := (glue_rpow_pos hs p).le
  have hq := (glue_rpow_pos hs q).le
  have h1 : (1 - s) ^ p * (1 - s) ^ q ≤ (1 - s) ^ r := by
    rw [← Real.rpow_add (by linarith [hs.2])]
    exact glue_weight_le hs hr
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  calc 2 * ‖Q f h‖ ≤ 2 * (‖Q‖ * ‖f‖ * ‖h‖) := by gcongr; exact glue_Q_norm f h
    _ ≤ 2 * (‖Q‖ * (A * (1 - s) ^ p) * (B * (1 - s) ^ q)) := by gcongr
    _ = 2 * ‖Q‖ * A * B * ((1 - s) ^ p * (1 - s) ^ q) := by ring
    _ ≤ 2 * ‖Q‖ * A * B * (1 - s) ^ r := by gcongr

theorem glueInverse_coe_continuousOn {D : Set E} {f : ℝ → Xs D} (hf : ContinuousOn f (Ico 0 1)) :
    ContinuousOn (fun s => (f s : L2G)) (Ico 0 1) :=
  continuous_subtypeVal.comp_continuousOn hf

/-- The source of the cutoff and a path of three-space is continuous. -/
theorem glueInverse_source_continuousOn (L : glue_Local P vel CS Cc R D y S N K a α)
    (Q : L2G →L[ℝ] L2G →L[ℝ] L32) {D' : Set E} {f : ℝ → Xs D'} (hf : ContinuousOn f (Ico 0 1)) :
    ContinuousOn (fun s => (2 : ℝ) • Q (α s) (f s : L2G)) (Ico 0 1) :=
  (glue_Q_continuousOn (glueInverse_coe_continuousOn (glue_path_continuousOn L.cutoff L.path))
    (glueInverse_coe_continuousOn hf)).const_smul (2 : ℝ)

/-- The whole-space response with the cutoff in place of the profile is close to `z - g`. -/
theorem glueInverse_whole (W : glue_Whole P vel Q CS Cu κ S' N' K' 𝒰) (hCc : 0 ≤ Cc)
    (L : glue_Local P vel CS Cc R D y S N K a α) {Ac : ℝ}
    (hconv : ∀ (F : ℝ → L32) (M : ℝ), 0 ≤ M →
      (∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) + κ)) →
      ∀ t ∈ Ico (0 : ℝ) 1, ‖glue_conv K' F t‖ ≤ Ac * M * (1 - t) ^ (κ - 1 / 4))
    {g z : Ico (0 : ℝ) 1 →ᵇ Xs univ} {χ : Xs univ} {b : ℝ} (hb : ‖z‖ ≤ b)
    (hz : ∀ t ∈ Ico (0 : ℝ) 1, ev κ z t = ev κ g t + S' t χ
      + glue_conv K' (fun s => (2 : ℝ) • Q (glue_shift y (𝒰 s : L2G)) ((ev κ z s : Xs univ) : L2G)) t) :
    ∀ t ∈ Ico (0 : ℝ) 1, ‖S' t χ + glue_conv K'
        (fun s => (2 : ℝ) • Q (α s) ((ev κ z s : Xs univ) : L2G)) t - (ev κ z t - ev κ g t)‖
      ≤ Ac * (2 * ‖Q‖ * (√Cc * R ^ (-(1 / 2) : ℝ)) * b) * (1 - t) ^ (κ - 1 / 4) := by
  intro t ht
  have hR : 0 < R := one_pos.trans_le L.one_le
  have hb0 : 0 ≤ b := (norm_nonneg z).trans hb
  have hzc := glueInverse_coe_continuousOn (glue_ev_continuousOn κ z)
  have hF0 : ContinuousOn (fun s => (2 : ℝ) •
      Q (glue_shift y (𝒰 s : L2G)) ((ev κ z s : Xs univ) : L2G)) (Ico 0 1) :=
    (glue_Q_continuousOn ((glue_shift (F := G) (p := 2) y).continuous.comp_continuousOn
      (glueInverse_coe_continuousOn W.path.cont)) hzc).const_smul (2 : ℝ)
  have h1 : S' t χ + glue_conv K' (fun s => (2 : ℝ) • Q (α s) ((ev κ z s : Xs univ) : L2G)) t
      - (ev κ z t - ev κ g t) = glue_conv K' (fun s => (2 : ℝ) •
        Q ((α s : L2G) - glue_shift y (𝒰 s : L2G)) ((ev κ z s : Xs univ) : L2G)) t := by
    have h2 := glue_conv_sub W.flow
      (glueInverse_source_continuousOn L Q (glue_ev_continuousOn κ z)) hF0 ht
    have h3 : (fun s => (2 : ℝ) • Q ((α s : L2G) - glue_shift y (𝒰 s : L2G))
        ((ev κ z s : Xs univ) : L2G)) = fun s =>
        (2 : ℝ) • Q (α s) ((ev κ z s : Xs univ) : L2G)
          - (2 : ℝ) • Q (glue_shift y (𝒰 s : L2G)) ((ev κ z s : Xs univ) : L2G) := by
      funext s
      rw [map_sub, sub_apply, smul_sub]
    rw [h3, h2]
    rw [hz t ht]
    abel
  rw [h1]
  refine hconv _ _ (by positivity) (fun s hs => ?_) t ht
  refine glueInverse_source_bound Q hs (by positivity) hb0 (p := 0) (q := κ - 1 / 4) ?_ ?_
    (by linarith)
  · simpa using glue_path_close L.cutoff hR hCc W.path L.path s hs
  · exact (glue_ev_norm_le κ z hs).trans
      (mul_le_mul_of_nonneg_right hb (glue_rpow_pos hs _).le)

/-- The error of the approximate inverse in the domain, from the comparison of the localized
response `w` with the evolution of the domain and with `z - g`. -/
theorem glueInverse_domain (W : glue_Whole P vel Q CS Cu κ S' N' K' 𝒰) (hCc : 0 ≤ Cc)
    (L : glue_Local P vel CS Cc R D y S N K a α) {Ac : ℝ}
    (hconv : ∀ (F : ℝ → L32) (M : ℝ), 0 ≤ M →
      (∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) + κ)) →
      ∀ t ∈ Ico (0 : ℝ) 1, ‖glue_conv K F t‖ ≤ Ac * M * (1 - t) ^ (κ - 1 / 4))
    {g w : Ico (0 : ℝ) 1 →ᵇ Xs D} {z : Ico (0 : ℝ) 1 →ᵇ Xs univ} {k : Xs D} {B₁ B₂ : ℝ}
    (hB₂ : 0 ≤ B₂)
    (h1 : ∀ t ∈ Ico (0 : ℝ) 1, ‖ev κ w t - (S t k + glue_conv K
        (fun s => (2 : ℝ) • Q (α s) ((ev κ z s : Xs univ) : L2G)) t)‖ ≤ B₁ * (1 - t) ^ (κ - 1 / 4))
    (h2 : ∀ t ∈ Ico (0 : ℝ) 1, ‖((ev κ w t : Xs D) : L2G)
        - (((ev κ z t : Xs univ) : L2G) - ((ev κ g t : Xs D) : L2G))‖ ≤ B₂ * (1 - t) ^ (κ - 1 / 4)) :
    ∀ t ∈ Ico (0 : ℝ) 1, ‖ev κ w t - S t k - glue_conv K
        (fun s => (2 : ℝ) • Q (α s) ((ev κ g s + ev κ w s : Xs D) : L2G)) t‖
      ≤ (B₁ + Ac * (2 * ‖Q‖ * (√Cc + Cu) * B₂)) * (1 - t) ^ (κ - 1 / 4) := by
  intro t ht
  have hCu := W.Cu_nonneg
  have hs1 := glueInverse_source_continuousOn L Q (glue_ev_continuousOn κ z)
  have hs2 : ContinuousOn (fun s => (2 : ℝ) •
      Q (α s) ((ev κ g s + ev κ w s : Xs D) : L2G)) (Ico 0 1) :=
    glueInverse_source_continuousOn L Q
      ((glue_ev_continuousOn κ g).add (glue_ev_continuousOn κ w))
  have h3 := glue_conv_sub L.flow hs1 hs2 ht
  have h4 : ev κ w t - S t k - glue_conv K
        (fun s => (2 : ℝ) • Q (α s) ((ev κ g s + ev κ w s : Xs D) : L2G)) t
      = (ev κ w t - (S t k + glue_conv K
          (fun s => (2 : ℝ) • Q (α s) ((ev κ z s : Xs univ) : L2G)) t))
        + glue_conv K (fun s => (2 : ℝ) • Q (α s) ((ev κ z s : Xs univ) : L2G)
          - (2 : ℝ) • Q (α s) ((ev κ g s + ev κ w s : Xs D) : L2G)) t := by
    rw [h3]; abel
  rw [h4, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h1 t ht) ?_)
  refine hconv _ _ (by positivity) (fun s hs => ?_) t ht
  have h5 : (2 : ℝ) • Q (α s) ((ev κ z s : Xs univ) : L2G)
      - (2 : ℝ) • Q (α s) ((ev κ g s + ev κ w s : Xs D) : L2G)
      = (2 : ℝ) • Q (α s) (((ev κ z s : Xs univ) : L2G) - ((ev κ g s : Xs D) : L2G)
        - ((ev κ w s : Xs D) : L2G)) := by
    rw [← smul_sub, ← map_sub, Submodule.coe_add, sub_sub]
  rw [h5]
  refine glueInverse_source_bound Q hs (by positivity) hB₂ (q := κ - 1 / 4)
    (glue_local_bound W hCc L s hs) ?_ (le_of_eq (by ring))
  rw [norm_sub_rev]
  exact h2 s hs

end Helpers

/-- The localized response at one center to an arbitrary input `g` of the domain. The first
map gives the datum, the second the response `c`. Then `g + c` solves the equation linearized
about the cutoff at this center, up to an error of size `R^(-1/2)`. -/
theorem glue_inverse {P vel Q CS Cu κ S' N' K' 𝒰}
    (W : glue_Whole P vel Q CS Cu κ S' N' K' 𝒰) {Cc : ℝ} (hCc : 0 ≤ Cc) {Cz R₀ Es J}
    (I : glue_Inverse Q Cz κ R₀ S' K' 𝒰 Es J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R D y S N K a α}, glue_Local P vel CS Cc R D y S N K a α → R₀ ≤ R →
      ∃ (Γ : (Ico (0 : ℝ) 1 →ᵇ Xs D) →ₗ[ℝ] Es)
        (c : (Ico (0 : ℝ) 1 →ᵇ Xs D) →ₗ[ℝ] (Ico (0 : ℝ) 1 →ᵇ Xs D)), ∀ g,
        ‖J (Γ g)‖ ≤ C * ‖g‖ ∧ ‖c g‖ ≤ C * ‖g‖ ∧
        (∀ t ∈ Ico (0 : ℝ) 1, VanishesOff (ball y (3 * R)) ((ev κ (c g) t : Xs D) : L2G) ∧
          VanishesOff (ball y (3 * R)) (vel ((ev κ (c g) t : Xs D) : L2G))) ∧
        ∀ k : Xs D, (⇑(k : L2G) =ᵐ[volume] grad fun x => (Γ g : E → E) (x - y)) →
          ∀ t ∈ Ico (0 : ℝ) 1,
          ‖ev κ (c g) t - S t k - glue_conv K
              (fun s => (2 : ℝ) • Q (α s) ((ev κ g s + ev κ (c g) s : Xs D) : L2G)) t‖
            ≤ C * R ^ (-(1 / 2) : ℝ) * ‖g‖ * (1 - t) ^ (κ - 1 / 4) := by
  have hCu := W.Cu_nonneg
  have hCz := I.Cz_nonneg
  obtain ⟨Ac, hAc, hconv⟩ :=
    glue_conv_bound W.κ_pos W.κ_lt (glue_const_nonneg W.flow) vel
  obtain ⟨Ar, hAr, hresp⟩ := glue_response W.κ_pos W.κ_lt W.hvel W.flow
  obtain ⟨Ai, hAi, hint⟩ := glue_testField_integral W.hvel (R₀ / 2)
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = 2 * ‖Q‖ * (√Cc + Cu) * Cz := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = Ar * (Ai * Cz + M₁) := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = C₁ + Ac * (2 * ‖Q‖ * √Cc * Cz) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = C₁ + Ac * (2 * ‖Q‖ * (√Cc + Cu) * C₂) := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by rw [hM₁]; positivity
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  refine ⟨Cz + 1 + C₂ + C₃, by positivity, ?_⟩
  intro R D y S N K a α L hR
  have hR1 := L.one_le
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hρ0 : 0 ≤ R ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hR0.le _
  have hρ1 : R ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
  have hρ2 : R ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
  have hρ20 : 0 ≤ R ^ (-2 : ℝ) := Real.rpow_nonneg hR0.le _
  obtain ⟨T, hT, hTn⟩ := glueInverse_incl κ D
  obtain ⟨Z, hZ⟩ := I.inv y
  obtain ⟨cr, hlin, hcr⟩ := hresp R D y S N K hR1 L.isOpen L.ball_subset L.flow
  have hballD : ball y R ⊆ D := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))).trans L.ball_subset
  -- the datum and the source of the localized response
  obtain ⟨d, hd⟩ : ∃ d : (Ico (0 : ℝ) 1 →ᵇ Xs D) → E → E,
      ∀ g, d g = fun x => ((Z (T g)).1 : E → E) (x - y) := ⟨_, fun _ => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : (Ico (0 : ℝ) 1 →ᵇ Xs D) → ℝ → L32,
      ∀ g, F g = fun s => (2 : ℝ) • Q (α s) ((ev κ (Z (T g)).2 s : Xs univ) : L2G) :=
    ⟨_, fun _ => rfl⟩
  have hJ : ∀ g, ‖J (Z (T g)).1‖ ≤ Cz * ‖g‖ := fun g =>
    ((hZ (T g)).1).trans (mul_le_mul_of_nonneg_left (hTn g) hCz)
  have hz : ∀ g, ‖(Z (T g)).2‖ ≤ Cz * ‖g‖ := fun g =>
    ((hZ (T g)).2.1).trans (mul_le_mul_of_nonneg_left (hTn g) hCz)
  have hdt : ∀ g, IsTestField (ball y R) (d g) := fun g => by
    rw [hd]
    exact glue_testField_ball (glue_testField_mono (I.test (Z (T g)).1)
      (ball_subset_ball (by linarith))) y
  have hdG : ∀ g, ⇑((glue_shiftX y (J (Z (T g)).1) : Xs univ) : L2G) =ᵐ[volume] grad (d g) := by
    intro g
    rw [hd, glue_shiftX_coe]
    exact (glue_shift_coe_of_ae y (I.J_eq (Z (T g)).1)).trans
      (Eventually.of_forall fun x => (glue_grad_shift _ y x).symm)
  have hdi : ∀ g, ∫ x, ‖d g x‖ ≤ Ai * (Cz * ‖g‖) := fun g => by
    rw [hd]
    exact (hint _ (I.test (Z (T g)).1) _ (I.J_eq (Z (T g)).1) y).trans
      (mul_le_mul_of_nonneg_left (hJ g) hAi)
  have hFc : ∀ g, ContinuousOn (F g) (Ico 0 1) := fun g => by
    rw [hF]
    exact glueInverse_source_continuousOn L Q (glue_ev_continuousOn κ _)
  have hFv : ∀ g, ∀ s ∈ Ico (0 : ℝ) 1, VanishesOff (ball y R) (F g s) := fun g s hs => by
    have hα := glue_path_vanishes L.cutoff W.hvel L.path s hs
    rw [hF]
    simp only [← map_smul]
    exact glue_Q_vanishes W.hQ hα.1 hα.2 _
  have hFn : ∀ g, ∀ s ∈ Ico (0 : ℝ) 1, ‖F g s‖ ≤ M₁ * ‖g‖ * (1 - s) ^ (-(1 / 2) : ℝ) := by
    intro g s hs
    have h1 := glueInverse_source_bound Q hs (by positivity) (by positivity : 0 ≤ Cz * ‖g‖)
      (glue_local_bound W hCc L s hs) ((glue_ev_norm_le κ (Z (T g)).2 hs).trans
        (mul_le_mul_of_nonneg_right (hz g) (glue_rpow_pos hs _).le))
      (r := -(1 / 2)) (by linarith [W.κ_pos])
    rw [hF]
    refine h1.trans (le_of_eq ?_)
    rw [hM₁]; ring
  have hMg : ∀ g : Ico (0 : ℝ) 1 →ᵇ Xs D, 0 ≤ M₁ * ‖g‖ := fun g => by positivity
  have hB : ∀ g : Ico (0 : ℝ) 1 →ᵇ Xs D, ∀ t ∈ Ico (0 : ℝ) 1,
      Ar * R ^ (-(1 / 2) : ℝ) * (R ^ (-2 : ℝ) * (∫ x, ‖d g x‖) + M₁ * ‖g‖)
        * (1 - t) ^ (κ - 1 / 4) ≤ C₁ * R ^ (-(1 / 2) : ℝ) * ‖g‖ * (1 - t) ^ (κ - 1 / 4) := by
    intro g t ht
    refine mul_le_mul_of_nonneg_right ?_ (glue_rpow_pos ht _).le
    have h1 : R ^ (-2 : ℝ) * (∫ x, ‖d g x‖) ≤ Ai * (Cz * ‖g‖) :=
      (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) hρ2).trans (hdi g)
    calc _ ≤ Ar * R ^ (-(1 / 2) : ℝ) * (Ai * (Cz * ‖g‖) + M₁ * ‖g‖) := by gcongr
      _ = _ := by rw [hC₁]; ring
  -- the localized response is close to `z - g`
  have hclose : ∀ g, ∀ t ∈ Ico (0 : ℝ) 1, ‖((cr (d g) (F g) t : Xs D) : L2G)
      - (((ev κ (Z (T g)).2 t : Xs univ) : L2G) - ((ev κ g t : Xs D) : L2G))‖
        ≤ C₂ * R ^ (-(1 / 2) : ℝ) * ‖g‖ * (1 - t) ^ (κ - 1 / 4) := by
    intro g t ht
    obtain ⟨k, hk⟩ := glue_exists_class (glue_testField_mono (hdt g) hballD)
    have h1 := (((hcr (d g) _ k (F g) (M₁ * ‖g‖) (hdt g) (hdG g) hk (hFc g) (hFv g) (hMg g)
      (hFn g)).2 t ht).2.2.1).trans (hB g t ht)
    have h2 := glueInverse_whole W hCc L (hconv univ S' N' K' W.flow) (hz g) (hZ (T g)).2.2 t ht
    rw [← hF, hT g t ht] at h2
    have h3 : ((cr (d g) (F g) t : Xs D) : L2G)
        - (((ev κ (Z (T g)).2 t : Xs univ) : L2G) - ((ev κ g t : Xs D) : L2G))
        = (((cr (d g) (F g) t : Xs D) : L2G) - ((S' t (glue_shiftX y (J (Z (T g)).1))
            + glue_conv K' (F g) t : Xs univ) : L2G))
          + ((S' t (glue_shiftX y (J (Z (T g)).1)) + glue_conv K' (F g) t
            - (ev κ (Z (T g)).2 t - glue_incl D (ev κ g t)) : Xs univ) : L2G) := by
      rw [Submodule.coe_sub, Submodule.coe_sub, glue_incl_coe]
      abel
    rw [h3]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [hC₂]; ring
  have hsize : ∀ g, ∀ t ∈ Ico (0 : ℝ) 1, ‖cr (d g) (F g) t‖
      ≤ (Cz + 1 + C₂) * ‖g‖ * (1 - t) ^ (κ - 1 / 4) := by
    intro g t ht
    have hw := (glue_rpow_pos ht (κ - 1 / 4)).le
    have h1 := hclose g t ht
    have h2 : ‖((ev κ (Z (T g)).2 t : Xs univ) : L2G)‖ ≤ Cz * ‖g‖ * (1 - t) ^ (κ - 1 / 4) :=
      (glue_ev_norm_le κ (Z (T g)).2 ht).trans (mul_le_mul_of_nonneg_right (hz g) hw)
    have h3 : ‖((ev κ g t : Xs D) : L2G)‖ ≤ ‖g‖ * (1 - t) ^ (κ - 1 / 4) := glue_ev_norm_le κ g ht
    have h4 : C₂ * R ^ (-(1 / 2) : ℝ) * ‖g‖ * (1 - t) ^ (κ - 1 / 4)
        ≤ C₂ * 1 * ‖g‖ * (1 - t) ^ (κ - 1 / 4) := by gcongr
    have h5 : ‖((cr (d g) (F g) t : Xs D) : L2G)‖ ≤ ‖((cr (d g) (F g) t : Xs D) : L2G)
        - (((ev κ (Z (T g)).2 t : Xs univ) : L2G) - ((ev κ g t : Xs D) : L2G))‖
        + (‖((ev κ (Z (T g)).2 t : Xs univ) : L2G)‖ + ‖((ev κ g t : Xs D) : L2G)‖) := by
      refine le_trans ?_ (add_le_add_right (norm_sub_le _ _) _)
      exact (norm_add_le _ _).trans' (le_of_eq (by rw [sub_add_cancel]))
    show ‖((cr (d g) (F g) t : Xs D) : L2G)‖ ≤ _
    linarith
  have hk0 : ∀ g, ∃ k : Xs D, ⇑(k : L2G) =ᵐ[volume] grad (d g) := fun g =>
    glue_exists_class (glue_testField_mono (hdt g) hballD)
  choose k₀ hk₀ using hk0
  have hresp' := fun g => hcr (d g) _ (k₀ g) (F g) (M₁ * ‖g‖) (hdt g) (hdG g) (hk₀ g) (hFc g)
    (hFv g) (hMg g) (hFn g)
  obtain ⟨c, hc⟩ := glue_exists_linear (κ := κ) (fun g t => cr (d g) (F g) t)
    (fun g => (hresp' g).1) (fun g => ⟨_, hsize g⟩) (by
      intro r g g' t ht
      have h1 : d (r • g + g') = r • d g + d g' := by
        rw [hd, hd, hd, map_add, map_smul, map_add, map_smul]
        rfl
      have h2 : F (r • g + g') = fun s => r • F g s + F g' s := by
        funext s
        rw [hF, hF, hF, map_add, map_smul, map_add, map_smul]
        simp only [Prod.snd_add, Prod.smul_snd, glue_ev_add, glue_ev_smul, Submodule.coe_add,
          Submodule.coe_smul, map_add, map_smul, smul_add]
        rw [smul_comm]
      simp only [h1, h2]
      exact hlin r (d g) (d g') (F g) (F g') _ _ (hdt g) (hdt g') (hFc g) (hFc g') (hFv g)
        (hFv g') (hMg g) (hMg g') (hFn g) (hFn g') t ht)
  refine ⟨LinearMap.fst ℝ _ _ ∘ₗ Z ∘ₗ T, c, fun g => ⟨?_, ?_, fun t ht => ?_, fun k hk t ht => ?_⟩⟩
  · refine (hJ g).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
    linarith
  · refine glue_norm_le_of_ev (κ := κ) (by positivity) fun t ht => ?_
    rw [hc g t ht]
    refine (hsize g t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g)) (glue_rpow_pos ht _).le)
    linarith
  · rw [hc g t ht]
    exact ⟨((hresp' g).2 t ht).1, ((hresp' g).2 t ht).2.1⟩
  · have hk' : k = k₀ g := by
      have h := hk₀ g
      rw [hd] at h
      exact glue_class_ext hk h
    have h1 : ∀ s ∈ Ico (0 : ℝ) 1, ‖ev κ (c g) s - (S s k + glue_conv K
        (fun s => (2 : ℝ) • Q (α s) ((ev κ (Z (T g)).2 s : Xs univ) : L2G)) s)‖
          ≤ C₁ * R ^ (-(1 / 2) : ℝ) * ‖g‖ * (1 - s) ^ (κ - 1 / 4) := by
      intro s hs
      rw [hc g s hs, hk', ← hF]
      exact (((hresp' g).2 s hs).2.2.2).trans (hB g s hs)
    have hB₂ : 0 ≤ C₂ * R ^ (-(1 / 2) : ℝ) * ‖g‖ := by positivity
    refine (glueInverse_domain W hCc L (hconv D S N K L.flow) hB₂ h1
      (fun s hs => by rw [hc g s hs]; exact hclose g s hs) t ht).trans
        (mul_le_mul_of_nonneg_right ?_ (glue_rpow_pos ht _).le)
    calc _ = C₃ * R ^ (-(1 / 2) : ℝ) * ‖g‖ := by rw [hC₃]; ring
      _ ≤ _ := by
        gcongr
        linarith

end NoSlip
