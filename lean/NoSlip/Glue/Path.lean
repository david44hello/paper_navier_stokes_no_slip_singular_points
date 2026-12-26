-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.Evolution

/-!
# Weighted paths and time integrals for Section 3

The passage between functions of time and elements of the weighted path space, and the
integral of a source against the flow of an open set, with constants that do not depend on
the open set.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

section Paths

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem glue_ev_of_mem (κ : ℝ) (V : Ico (0 : ℝ) 1 →ᵇ X) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ev κ V t = (1 - t) ^ (κ - 1 / 4) • V ⟨t, ht⟩ := by
  simp only [ev, dite_eq_left ht]

theorem glue_rpow_pos {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (p : ℝ) : 0 < (1 - t) ^ p :=
  Real.rpow_pos_of_pos (by linarith [ht.2]) p

/-- A path is bounded by its weighted norm. -/
theorem glue_ev_norm_le (κ : ℝ) (V : Ico (0 : ℝ) 1 →ᵇ X) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ‖ev κ V t‖ ≤ ‖V‖ * (1 - t) ^ (κ - 1 / 4) := by
  rw [glue_ev_of_mem κ V ht, norm_smul, Real.norm_of_nonneg (glue_rpow_pos ht _).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (V.norm_coe_le_norm _) (glue_rpow_pos ht _).le

theorem glue_ev_add (κ : ℝ) (V W : Ico (0 : ℝ) 1 →ᵇ X) (t : ℝ) :
    ev κ (V + W) t = ev κ V t + ev κ W t := by
  unfold ev; split_ifs <;> simp

theorem glue_ev_smul (κ c : ℝ) (V : Ico (0 : ℝ) 1 →ᵇ X) (t : ℝ) :
    ev κ (c • V) t = c • ev κ V t := by
  unfold ev; split_ifs
  · simp [smul_comm c]
  · simp

theorem glue_ev_sub (κ : ℝ) (V W : Ico (0 : ℝ) 1 →ᵇ X) (t : ℝ) :
    ev κ (V - W) t = ev κ V t - ev κ W t := by
  unfold ev; split_ifs <;> simp [smul_sub]

theorem glue_ev_zero (κ : ℝ) (t : ℝ) : ev κ (0 : Ico (0 : ℝ) 1 →ᵇ X) t = 0 := by
  unfold ev; split_ifs <;> simp

theorem glue_ev_sum (κ : ℝ) {ι : Type*} (s : Finset ι) (V : ι → Ico (0 : ℝ) 1 →ᵇ X) (t : ℝ) :
    ev κ (∑ i ∈ s, V i) t = ∑ i ∈ s, ev κ (V i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [glue_ev_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, glue_ev_add, ih]

theorem glue_weight_continuousOn (p : ℝ) : ContinuousOn (fun t : ℝ => (1 - t) ^ p) (Ico 0 1) := by
  refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
  have := ht.2
  intro h; linarith

theorem glue_ev_continuousOn (κ : ℝ) (V : Ico (0 : ℝ) 1 →ᵇ X) :
    ContinuousOn (ev κ V) (Ico 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Ico (0 : ℝ) 1).domRestrict (ev κ V)
      = fun t : Ico (0 : ℝ) 1 => (1 - (t : ℝ)) ^ (κ - 1 / 4) • V t := by
    funext t
    simp only [domRestrict_apply]
    exact glue_ev_of_mem κ V t.2
  rw [h]
  exact ((continuousOn_iff_continuous_domRestrict.1 (glue_weight_continuousOn (κ - 1 / 4)))).smul
    V.continuous

/-- A pointwise weighted bound of the path is a bound of its norm. -/
theorem glue_norm_le_of_ev {κ : ℝ} {V : Ico (0 : ℝ) 1 →ᵇ X} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, ‖ev κ V t‖ ≤ M * (1 - t) ^ (κ - 1 / 4)) : ‖V‖ ≤ M := by
  refine (BoundedContinuousFunction.norm_le hM).2 fun t => ?_
  have h1 := h t t.2
  rw [glue_ev_of_mem κ V t.2, norm_smul, Real.norm_of_nonneg (glue_rpow_pos t.2 _).le,
    mul_comm] at h1
  exact le_of_mul_le_mul_right h1 (glue_rpow_pos t.2 _)

theorem glue_ev_ext {κ : ℝ} {V W : Ico (0 : ℝ) 1 →ᵇ X}
    (h : ∀ t ∈ Ico (0 : ℝ) 1, ev κ V t = ev κ W t) : V = W := by
  ext t
  have h1 := h t t.2
  rw [glue_ev_of_mem κ V t.2, glue_ev_of_mem κ W t.2] at h1
  exact smul_right_injective X (glue_rpow_pos t.2 (κ - 1 / 4)).ne' h1

/-- A continuous function of time with a weighted bound is a path. -/
theorem glue_exists_traj {κ : ℝ} {f : ℝ → X} (hf : ContinuousOn f (Ico 0 1)) {M : ℝ}
    (h : ∀ t ∈ Ico (0 : ℝ) 1, ‖f t‖ ≤ M * (1 - t) ^ (κ - 1 / 4)) :
    ∃ V : Ico (0 : ℝ) 1 →ᵇ X, ∀ t ∈ Ico (0 : ℝ) 1, ev κ V t = f t := by
  have hc : Continuous fun t : Ico (0 : ℝ) 1 => (1 - (t : ℝ)) ^ (1 / 4 - κ) • f t :=
    (continuousOn_iff_continuous_domRestrict.1 (glue_weight_continuousOn (1 / 4 - κ))).smul
      (continuousOn_iff_continuous_domRestrict.1 hf)
  have hw : ∀ t ∈ Ico (0 : ℝ) 1, (1 - t) ^ (κ - 1 / 4) * (1 - t) ^ (1 / 4 - κ) = 1 := by
    intro t ht
    rw [← Real.rpow_add (by linarith [ht.2])]
    simp
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc M fun t => ?_, fun t ht => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (glue_rpow_pos t.2 _).le]
    calc (1 - (t : ℝ)) ^ (1 / 4 - κ) * ‖f t‖
        ≤ (1 - (t : ℝ)) ^ (1 / 4 - κ) * (M * (1 - (t : ℝ)) ^ (κ - 1 / 4)) :=
          mul_le_mul_of_nonneg_left (h t t.2) (glue_rpow_pos t.2 _).le
      _ = M * ((1 - (t : ℝ)) ^ (κ - 1 / 4) * (1 - (t : ℝ)) ^ (1 / 4 - κ)) := by ring
      _ = M := by rw [hw t t.2, mul_one]
  · rw [glue_ev_of_mem _ _ ht]
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_smul, hw t ht, one_smul]

/-- A family of paths that is linear in a parameter is a linear map into the path space. -/
theorem glue_exists_linear {κ : ℝ} {W : Type*} [AddCommGroup W] [Module ℝ W] (p : W → ℝ → X)
    (hc : ∀ w, ContinuousOn (p w) (Ico 0 1))
    (hb : ∀ w, ∃ M : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ‖p w t‖ ≤ M * (1 - t) ^ (κ - 1 / 4))
    (hl : ∀ (c : ℝ) (w w' : W), ∀ t ∈ Ico (0 : ℝ) 1, p (c • w + w') t = c • p w t + p w' t) :
    ∃ T : W →ₗ[ℝ] (Ico (0 : ℝ) 1 →ᵇ X), ∀ w, ∀ t ∈ Ico (0 : ℝ) 1, ev κ (T w) t = p w t := by
  choose M hM using hb
  choose T hT using fun w => glue_exists_traj (hc w) (hM w)
  have hlin : ∀ (c : ℝ) (w w' : W), T (c • w + w') = c • T w + T w' := by
    intro c w w'
    refine glue_ev_ext (κ := κ) fun t ht => ?_
    rw [glue_ev_add, glue_ev_smul, hT _ t ht, hT _ t ht, hT _ t ht, hl c w w' t ht]
  have h0 : T 0 = 0 := by
    have := hlin 1 0 0
    simpa using this
  refine ⟨{ toFun := T, map_add' := fun w w' => ?_, map_smul' := fun c w => ?_ }, hT⟩
  · simpa using hlin 1 w w'
  · simpa [h0] using hlin c w 0

/-- A bounded linear map acts on paths. -/
theorem glue_ev_comp {X' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X'] (κ : ℝ)
    (T : X →L[ℝ] X') : ∃ T' : (Ico (0 : ℝ) 1 →ᵇ X) →ₗ[ℝ] (Ico (0 : ℝ) 1 →ᵇ X'),
      ∀ V, ∀ t ∈ Ico (0 : ℝ) 1, ev κ (T' V) t = T (ev κ V t) := by
  refine glue_exists_linear (fun V t => T (ev κ V t))
    (fun V => T.continuous.comp_continuousOn (glue_ev_continuousOn κ V)) (fun V => ?_) ?_
  · refine ⟨‖T‖ * ‖V‖, fun t ht => ?_⟩
    rw [mul_assoc]
    exact (T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (glue_ev_norm_le κ V ht) (norm_nonneg _))
  · intro c V W t _
    simp [glue_ev_add, glue_ev_smul]

/-- For exponents that are ordered, the weights are ordered the other way. -/
theorem glue_weight_le {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {p q : ℝ} (h : p ≤ q) :
    (1 - t) ^ q ≤ (1 - t) ^ p :=
  Real.rpow_le_rpow_of_exponent_ge (by linarith [ht.2]) (by linarith [ht.1]) h

theorem glue_one_le_weight {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) {p : ℝ} (h : p ≤ 0) :
    1 ≤ (1 - t) ^ p := by
  simpa using glue_weight_le ht h

end Paths

section Convolution

variable {CS : ℝ} {D : Set E} {vel : L2G →L[ℝ] L6} {S : ℝ → Xs D →L[ℝ] Xs D}
  {N : ℝ → L2 →L[ℝ] Xs D} {K : ℝ → L32 →L[ℝ] Xs D}

/-- The integral of a source against the flow. -/
def glue_conv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : ℝ → L32 →L[ℝ] X)
    (F : ℝ → L32) (t : ℝ) : X := ∫ s in (0 : ℝ)..t, K (t - s) (F s)

theorem glue_const_nonneg (h : IsStokesFlow CS D vel S N K) : 0 ≤ CS := by
  have := (ContinuousLinearMap.opNorm_nonneg _).trans (h.K_norm 1 one_pos)
  simpa using this

theorem glue_conv_basic (h : IsStokesFlow CS D vel S N K) {F : ℝ → L32}
    (hF : ContinuousOn F (Ico 0 1)) :
    (∀ t ∈ Ico (0 : ℝ) 1, IntervalIntegrable (fun s => K (t - s) (F s)) volume 0 t) ∧
      ContinuousOn (glue_conv K F) (Ico 0 1) :=
  convolution_continuousOn (a := 3 / 4) (C := CS) (by norm_num) (by norm_num)
    (fun t ht => h.K_norm t ht.1) (fun z => (h.K_cont z).mono fun _ ht => ht.1) hF

theorem glue_conv_add (h : IsStokesFlow CS D vel S N K) {F F' : ℝ → L32}
    (hF : ContinuousOn F (Ico 0 1)) (hF' : ContinuousOn F' (Ico 0 1)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    glue_conv K (fun s => F s + F' s) t = glue_conv K F t + glue_conv K F' t := by
  unfold glue_conv
  simp only [map_add]
  exact intervalIntegral.integral_add ((glue_conv_basic h hF).1 t ht)
    ((glue_conv_basic h hF').1 t ht)

theorem glue_conv_smul (c : ℝ) (F : ℝ → L32) (t : ℝ) :
    glue_conv K (fun s => c • F s) t = c • glue_conv K F t := by
  unfold glue_conv
  simp only [map_smul]
  exact intervalIntegral.integral_smul c _

theorem glue_conv_sub (h : IsStokesFlow CS D vel S N K) {F F' : ℝ → L32}
    (hF : ContinuousOn F (Ico 0 1)) (hF' : ContinuousOn F' (Ico 0 1)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    glue_conv K (fun s => F s - F' s) t = glue_conv K F t - glue_conv K F' t := by
  unfold glue_conv
  simp only [map_sub]
  exact intervalIntegral.integral_sub ((glue_conv_basic h hF).1 t ht)
    ((glue_conv_basic h hF').1 t ht)

theorem glue_conv_sum (h : IsStokesFlow CS D vel S N K) {ι : Type*} (I : Finset ι)
    {F : ι → ℝ → L32} (hF : ∀ i ∈ I, ContinuousOn (F i) (Ico 0 1)) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) :
    glue_conv K (fun s => ∑ i ∈ I, F i s) t = ∑ i ∈ I, glue_conv K (F i) t := by
  unfold glue_conv
  simp only [map_sum]
  exact intervalIntegral.integral_finsetSum fun i hi => (glue_conv_basic h (hF i hi)).1 t ht

/-- The integral only sees the source on the time interval. -/
theorem glue_conv_congr {F F' : ℝ → L32} (hF : ∀ s ∈ Ico (0 : ℝ) 1, F s = F' s) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : glue_conv K F t = glue_conv K F' t := by
  unfold glue_conv
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  simp only [hF s ⟨hs.1, hs.2.trans_lt ht.2⟩]

theorem glue_conv_zero (F : ℝ → L32) : glue_conv K F 0 = 0 := by
  simp [glue_conv]

/-- The weighted bound of the time integral, with one constant for all open sets. -/
theorem glue_conv_bound {κ CS : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1 / 4) (hCS : 0 ≤ CS)
    (vel : L2G →L[ℝ] L6) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (D : Set E) S N (K : ℝ → L32 →L[ℝ] Xs D), IsStokesFlow CS D vel S N K →
      ∀ (F : ℝ → L32) (M : ℝ), 0 ≤ M →
      (∀ s ∈ Ico (0 : ℝ) 1, ‖F s‖ ≤ M * (1 - s) ^ (-(1 / 2) + κ)) →
      ∀ t ∈ Ico (0 : ℝ) 1, ‖glue_conv K F t‖ ≤ A * M * (1 - t) ^ (κ - 1 / 4) := by
  obtain ⟨A, hA, h⟩ := convolution_bound (X := L2G) (Z := L32) hκ.le hκ1 hCS
  refine ⟨A, hA, fun D S N K hS F M hM hF t ht => ?_⟩
  have h1 := h (fun t => (Xs D).subtypeL ∘L K t) F M hM (fun t ht => ?_) hF t ht
  · have h2 : (∫ s in (0 : ℝ)..t, ((Xs D).subtypeL ∘L K (t - s)) (F s))
        = ((glue_conv K F t : Xs D) : L2G) := by
      unfold glue_conv
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact (Xs D).subtypeₗᵢ.integral_comp_comm _
    rw [h2] at h1
    simpa using h1
  · refine le_trans ?_ (hS.K_norm t ht.1)
    refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun x => ?_
    exact (K t).le_opNorm x

/-- The time integral commutes with an isometry that intertwines the kernels. -/
theorem glue_conv_map {X X' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] (T : X →ₗᵢ[ℝ] X')
    {K : ℝ → L32 →L[ℝ] X} {K' : ℝ → L32 →L[ℝ] X'} {F F' : ℝ → L32} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Ioo 0 t, T (K (t - s) (F s)) = K' (t - s) (F' s)) :
    T (glue_conv K F t) = glue_conv K' F' t := by
  unfold glue_conv
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← T.integral_comp_comm]
  exact setIntegral_congr_fun measurableSet_Ioo h

end Convolution

theorem glue_weight_mul {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (p q : ℝ) :
    (1 - t) ^ p * (1 - t) ^ q = (1 - t) ^ (p + q) :=
  (Real.rpow_add (by linarith [ht.2]) p q).symm

theorem glue_Q_continuousOn' (Q : L2G →L[ℝ] L2G →L[ℝ] L32) {f g : ℝ → L2G} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => Q (f t) (g t)) s :=
  (Q.continuous.comp_continuousOn hf).clm_apply hg

/-- The source of two weighted inputs. -/
theorem glue_Q_weight (Q : L2G →L[ℝ] L2G →L[ℝ] L32) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    {f g : L2G} {A B p q : ℝ} (hf : ‖f‖ ≤ A * (1 - s) ^ p) (hg : ‖g‖ ≤ B * (1 - s) ^ q)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) : ‖Q f g‖ ≤ (‖Q‖ * A * B) * (1 - s) ^ (p + q) := by
  have h1 := (glue_rpow_pos hs p).le
  refine (Q.le_opNorm₂ f g).trans ?_
  rw [← glue_weight_mul hs]
  calc ‖Q‖ * ‖f‖ * ‖g‖ ≤ ‖Q‖ * (A * (1 - s) ^ p) * (B * (1 - s) ^ q) := by gcongr
    _ = _ := by ring

end NoSlip
