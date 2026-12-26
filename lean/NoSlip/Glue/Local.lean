-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Glue.Cut
public import NoSlip.Response
public import NoSlip.Pulse
public import NoSlip.Source

/-!
# The data of Section 3 and the localized response at one center

The whole-space facts about the profile, the data at one center of a domain, and the
localized response as one operator with its two error bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The whole-space facts about the profile: it is a solution of the integral equation, and
its norm is bounded by a multiple of `(1-t)^(-1/4)`. -/
structure glue_Whole (P : Profile) (vel : L2G →L[ℝ] L6) (Q : L2G →L[ℝ] L2G →L[ℝ] L32)
    (CS Cu κ : ℝ) (S' : ℝ → Xs univ →L[ℝ] Xs univ) (N' : ℝ → L2 →L[ℝ] Xs univ)
    (K' : ℝ → L32 →L[ℝ] Xs univ) (𝒰 : ℝ → Xs univ) : Prop where
  κ_pos : 0 < κ
  κ_lt : κ < 1 / 4
  hvel : IsVelocityMap vel
  hQ : ∀ g h, ⇑(Q g h) =ᵐ[volume] pathSource vel g h
  flow : IsStokesFlow CS univ vel S' N' K'
  path : IsProfilePath P vel 𝒰
  mild : ∀ t ∈ Ico (0 : ℝ) 1, 𝒰 t = S' t (𝒰 0) + glue_conv K' (fun s => Q (𝒰 s) (𝒰 s)) t
  Cu_nonneg : 0 ≤ Cu
  bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖𝒰 t‖ ≤ Cu * (1 - t) ^ (-(1 / 4) : ℝ)

/-- The data at one center `y` of a domain `D`: the flow of `D`, the cutoff `a` at radius `R`
and its path `α` in the energy space of `D`. -/
structure glue_Local (P : Profile) (vel : L2G →L[ℝ] L6) (CS Cc R : ℝ) (D : Set E) (y : E)
    (S : ℝ → Xs D →L[ℝ] Xs D) (N : ℝ → L2 →L[ℝ] Xs D) (K : ℝ → L32 →L[ℝ] Xs D)
    (a : ℝ → E → E) (α : ℝ → Xs D) : Prop where
  one_le : 1 ≤ R
  isOpen : IsOpen D
  ball_subset : closedBall y (4 * R) ⊆ D
  flow : IsStokesFlow CS D vel S N K
  cutoff : IsCutoff P Cc R a
  path : ∀ t ∈ Ico (0 : ℝ) 1, ⇑(α t : L2G) =ᵐ[volume] fun x => grad (a t) (x - y)

/-- The right inverse of the equation linearized about the translated profile, for every
center, in the energy space of three-space. -/
structure glue_Inverse (Q : L2G →L[ℝ] L2G →L[ℝ] L32) (Cz κ R₀ : ℝ)
    (S' : ℝ → Xs univ →L[ℝ] Xs univ) (K' : ℝ → L32 →L[ℝ] Xs univ) (𝒰 : ℝ → Xs univ)
    (Es : Submodule ℝ (E → E)) (J : Es →ₗ[ℝ] Xs univ) : Prop where
  test : ∀ e : Es, IsTestField (ball 0 (R₀ / 2)) e
  J_eq : ∀ e : Es, ⇑(J e : L2G) =ᵐ[volume] grad e
  Cz_nonneg : 0 ≤ Cz
  inv : ∀ y : E, ∃ Z : (Ico (0 : ℝ) 1 →ᵇ Xs univ) →ₗ[ℝ] Es × (Ico (0 : ℝ) 1 →ᵇ Xs univ),
    ∀ g, ‖J (Z g).1‖ ≤ Cz * ‖g‖ ∧ ‖(Z g).2‖ ≤ Cz * ‖g‖ ∧ ∀ t ∈ Ico (0 : ℝ) 1,
      ev κ (Z g).2 t = ev κ g t + S' t (glue_shiftX y (J (Z g).1))
        + glue_conv K' (fun s => (2 : ℝ) • Q (glue_shift y (𝒰 s : L2G)) ((ev κ (Z g).2 s : Xs univ) : L2G)) t

/-- The size of the path of the cutoff. -/
theorem glue_local_bound {P vel Q CS Cu κ S' N' K' 𝒰}
    (W : glue_Whole P vel Q CS Cu κ S' N' K' 𝒰) {Cc : ℝ} (hCc : 0 ≤ Cc) {R D y S N K a α}
    (L : glue_Local P vel CS Cc R D y S N K a α) :
    ∀ t ∈ Ico (0 : ℝ) 1, ‖α t‖ ≤ (√Cc + Cu) * (1 - t) ^ (-(1 / 4) : ℝ) := by
  intro t ht
  have hR0 : 0 < R := by linarith [L.one_le]
  have h1 := glue_path_close L.cutoff hR0 hCc W.path L.path t ht
  have h2 : ‖glue_shift y (𝒰 t : L2G)‖ ≤ Cu * (1 - t) ^ (-(1 / 4) : ℝ) := by
    rw [LinearIsometry.norm_map]
    exact W.bound t ht
  have h3 : R ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos L.one_le (by norm_num)
  have h4 : (1 : ℝ) ≤ (1 - t) ^ (-(1 / 4) : ℝ) := glue_one_le_weight ht (by norm_num)
  have h5 : √Cc * R ^ (-(1 / 2) : ℝ) ≤ √Cc * (1 - t) ^ (-(1 / 4) : ℝ) :=
    mul_le_mul_of_nonneg_left (h3.trans h4) (Real.sqrt_nonneg _)
  have h6 : (α t : L2G) = ((α t : L2G) - glue_shift y (𝒰 t : L2G)) + glue_shift y (𝒰 t : L2G) := by
    abel
  have h7 : ‖α t‖ = ‖(α t : L2G)‖ := rfl
  rw [h7, h6]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- Translations commute with the time integral of three-space. -/
theorem glue_shift_conv {CS : ℝ} {vel : L2G →L[ℝ] L6} (hvel : IsVelocityMap vel) {S' N' K'}
    (h' : IsStokesFlow CS univ vel S' N' K') (y : E) (F : ℝ → L32) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    glue_shiftX y (glue_conv K' F t) = glue_conv K' (fun s => glue_shift y (F s)) t :=
  glue_conv_map (glue_shiftX y) ht.1 fun s hs =>
    (glue_flow_shift hvel h' y).2 (t - s) (by linarith [hs.2]) (F s)

theorem glue_rpow_split {R : ℝ} (hR : 0 < R) (b M : ℝ) :
    R ^ (-(5 / 2) : ℝ) * b + R ^ (-(1 / 2) : ℝ) * M
      = R ^ (-(1 / 2) : ℝ) * (R ^ (-2 : ℝ) * b + M) := by
  have h : R ^ (-(5 / 2) : ℝ) = R ^ (-(1 / 2) : ℝ) * R ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hR]; norm_num
  rw [h]; ring

/-- The localized response as an operator on data and sources at one center: it is linear, its
values are supported in the ball of radius `3R`, and it is close to both evolutions. -/
theorem glue_response {CS κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 4) {vel : L2G →L[ℝ] L6}
    (hvel : IsVelocityMap vel) {S' N' K'} (h' : IsStokesFlow CS univ vel S' N' K') :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (R : ℝ) (D : Set E) (y : E) S N K, 1 ≤ R → IsOpen D →
      closedBall y (4 * R) ⊆ D → IsStokesFlow CS D vel S N K →
      ∃ c : (E → E) → (ℝ → L32) → ℝ → Xs D,
        (∀ (r : ℝ) (d e : E → E) (F F' : ℝ → L32) (M M' : ℝ), IsTestField (ball y R) d → IsTestField (ball y R) e →
          ContinuousOn F (Ico 0 1) → ContinuousOn F' (Ico 0 1) →
          (∀ s ∈ Ico (0 : ℝ) 1, VanishesOff (ball y R) (F s)) →
          (∀ s ∈ Ico (0 : ℝ) 1, VanishesOff (ball y R) (F' s)) → 0 ≤ M → 0 ≤ M' →
          (∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) : ℝ)) →
          (∀ s ∈ Ico (0 : ℝ) 1, ‖F' s‖ ≤ M' * (1 - s) ^ (-(1 / 2) : ℝ)) →
          ∀ t ∈ Ico (0 : ℝ) 1, c (r • d + e) (fun s => r • F s + F' s) t
            = r • c d F t + c e F' t) ∧
        ∀ (d : E → E) (g : Xs univ) (k : Xs D) (F : ℝ → L32) (M : ℝ),
          IsTestField (ball y R) d → ⇑(g : L2G) =ᵐ[volume] grad d →
          ⇑(k : L2G) =ᵐ[volume] grad d → ContinuousOn F (Ico 0 1) →
          (∀ s ∈ Ico (0 : ℝ) 1, VanishesOff (ball y R) (F s)) → 0 ≤ M →
          (∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) : ℝ)) →
          ContinuousOn (c d F) (Ico 0 1) ∧ ∀ t ∈ Ico (0 : ℝ) 1,
            VanishesOff (ball y (3 * R)) (c d F t : L2G) ∧
            VanishesOff (ball y (3 * R)) (vel (c d F t)) ∧
            ‖(c d F t : L2G) - ((S' t g + glue_conv K' F t : Xs univ) : L2G)‖
              ≤ A * R ^ (-(1 / 2) : ℝ) * (R ^ (-2 : ℝ) * (∫ x, ‖d x‖) + M)
                * (1 - t) ^ (κ - 1 / 4) ∧
            ‖c d F t - (S t k + glue_conv K F t)‖
              ≤ A * R ^ (-(1 / 2) : ℝ) * (R ^ (-2 : ℝ) * (∫ x, ‖d x‖) + M)
                * (1 - t) ^ (κ - 1 / 4) := by
  obtain ⟨Cp, hCp, hpulse⟩ := exists_pulse hvel h'
  obtain ⟨A, hA, hresp⟩ := exists_response hκ hκ1 hCp.le
  refine ⟨A, hA.le, fun R D y S N K hR hD hb hS => ?_⟩
  obtain ⟨V, V₀, hP⟩ := hpulse R D y hR hD hb S N K hS
  have hR0 : 0 < R := by linarith
  have hbD : ball y R ⊆ D :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hb
  have hint : ∀ (d : E → E) (F : ℝ → L32) (M : ℝ), IsTestField (ball y R) d →
      ContinuousOn F (Ico 0 1) → (∀ s ∈ Ico (0 : ℝ) 1, VanishesOff (ball y R) (F s)) → 0 ≤ M →
      (∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) : ℝ)) →
      ∀ t ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun s => V (t - s) (F s)) volume 0 t := by
    intro d F M hd hF hFs hM hFM
    obtain ⟨g, hg⟩ := glue_exists_class (glue_testField_mono hd (subset_univ _))
    obtain ⟨k, hk⟩ := glue_exists_class (glue_testField_mono hd hbD)
    exact (hresp R CS D y vel S N K S' N' K' V V₀ hR hS h' hP d g k F M hd hg hk hF hFs hM hFM).1
  refine ⟨fun d F t => V₀ t d + ∫ s in (0 : ℝ)..t, V (t - s) (F s), ?_, ?_⟩
  · intro r d e F F' M M' hd he hF hF' hFs hFs' hM hM' hFM hFM' t ht
    have h1 := hint d F M hd hF hFs hM hFM t ht
    have h2 := hint e F' M' he hF' hFs' hM' hFM' t ht
    have h3 : ∫ s in (0 : ℝ)..t, V (t - s) (r • F s + F' s)
        = r • (∫ s in (0 : ℝ)..t, V (t - s) (F s)) + ∫ s in (0 : ℝ)..t, V (t - s) (F' s) := by
      simp only [map_add, map_smul]
      have h1' : IntervalIntegrable (fun s => r • V (t - s) (F s)) volume 0 t := h1.smul r
      rw [intervalIntegral.integral_add h1' h2, intervalIntegral.integral_smul]
    simp only [h3, hP.data_linear t ⟨ht.1, ht.2.le⟩ r d e hd he, smul_add]
    abel
  · intro d g k F M hd hg hk hF hFs hM hFM
    obtain ⟨-, hc, h⟩ :=
      hresp R CS D y vel S N K S' N' K' V V₀ hR hS h' hP d g k F M hd hg hk hF hFs hM hFM
    refine ⟨hc, fun t ht => ?_⟩
    obtain ⟨h1, h2, -, h4⟩ := h t ht _ rfl _ rfl
    rw [glue_rpow_split hR0, ← mul_assoc A] at h4
    exact ⟨h1, h2, (le_add_of_nonneg_right (norm_nonneg _)).trans h4,
      (le_add_of_nonneg_left (norm_nonneg _)).trans h4⟩

end NoSlip
