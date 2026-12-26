-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Flow.Kernel
public import NoSlip.Flow.Convolution

/-!
# Weak and mild solutions on a bounded set

On a bounded set the velocity is a bounded injective map `J` from the energy space to `L²`.
The operator `J* J` inverts the generator of the flow, and both formulations are equivalent to
the evolution equation that `J* J` integrates.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

variable {D : Set E} {vel : L2G →L[ℝ] L6} {S : ℝ → Xs D →L[ℝ] Xs D} {T : ℝ → L2 →L[ℝ] L2}
  {N : ℝ → L2 →L[ℝ] Xs D} {K : ℝ → L32 →L[ℝ] Xs D} {J : Xs D →L[ℝ] L2}

/-- The first component of an element of the closed graph is the velocity of the second. -/
theorem flow_fst_eq (hvel : IsVelocityMap vel) (hJv : ∀ x : Xs D, ⇑(J x) =ᵐ[volume] ⇑(vel x))
    {w : WithLp 2 (L2 × L2G)} (hw : w ∈ flow_graph D) (x : Xs D) (hx : (x : L2G) = w.snd) :
    w.fst = J x := by
  refine Lp.ext ((flow_graph_vel hvel hw).trans ?_)
  rw [← hx]
  exact (hJv x).symm

theorem flow_BJ (x y : Xs D) : inner ℝ ((J.adjoint ∘L J) x) y = inner ℝ (J x) (J y) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]

theorem flow_BJ_right (x y : Xs D) : inner ℝ x ((J.adjoint ∘L J) y) = inner ℝ (J x) (J y) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

theorem flow_BJ_injective (hJ : ∀ x : Xs D, WithLp.toLp 2 (J x, (x : L2G)) ∈ flow_graph D)
    (x : Xs D) (hx : (J.adjoint ∘L J) x = 0) : x = 0 := by
  have h1 : J x = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← flow_BJ, hx, inner_zero_left]
  exact Subtype.ext (flow_graph_injective (hJ x) h1)

/-- The operator `J* J` integrates the flow. -/
theorem flow_BJ_integral (hvel : IsVelocityMap vel) (hF : IsFormFlow (flow_graph D) (Xs D) S T N)
    (hJ : ∀ x : Xs D, WithLp.toLp 2 (J x, (x : L2G)) ∈ flow_graph D)
    (hJv : ∀ x : Xs D, ⇑(J x) =ᵐ[volume] ⇑(vel x)) (t : ℝ) (ht : 0 ≤ t) (x : Xs D) :
    S t ((J.adjoint ∘L J) x) = (J.adjoint ∘L J) x - ∫ s in (0 : ℝ)..t, S s x := by
  have h1 := (hF.generator (J ((J.adjoint ∘L J) x)) (- J x) ((J.adjoint ∘L J) x) (hJ _) ?_).2 t ht
  · rw [h1, sub_eq_add_neg, ← intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun s hs => ?_)
    rw [uIoc_of_le ht] at hs
    have h2 : N s (J x) = S s x := hF.N_of_mem s hs.1 _ (hJ x) x rfl
    rw [map_neg, h2]
  · intro w hw
    have h2 := flow_fst_eq hvel hJv hw ⟨w.snd, flow_graph_snd_mem hw⟩ rfl
    rw [inner_neg_left, neg_neg, h2]
    exact flow_BJ x ⟨w.snd, flow_graph_snd_mem hw⟩

/-- The flow commutes with `J* J`. -/
theorem flow_BJ_comm (hvel : IsVelocityMap vel) (hF : IsFormFlow (flow_graph D) (Xs D) S T N)
    (hJ : ∀ x : Xs D, WithLp.toLp 2 (J x, (x : L2G)) ∈ flow_graph D)
    (hJv : ∀ x : Xs D, ⇑(J x) =ᵐ[volume] ⇑(vel x)) (t : ℝ) (ht : 0 ≤ t) (x : Xs D) :
    S t ((J.adjoint ∘L J) x) = (J.adjoint ∘L J) (S t x) := by
  refine ext_inner_left ℝ fun y => ?_
  have ii : ∀ z : Xs D, IntervalIntegrable (fun s => S s z) volume 0 t := fun z =>
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht]; exact (hF.S_cont z).mono Icc_subset_Ici_self)
  have h1 : inner ℝ y (∫ s in (0 : ℝ)..t, S s x) = inner ℝ x (∫ s in (0 : ℝ)..t, S s y) := by
    have e1 := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ y) (ii x)
    have e2 := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ x) (ii y)
    simp only [innerSL_apply_apply] at e1 e2
    rw [← e1, ← e2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    change inner ℝ y (S s x) = inner ℝ x (S s y)
    rw [← hF.S_symm s hs.1, real_inner_comm]
  rw [flow_BJ_integral hvel hF hJ hJv t ht x, inner_sub_right, h1, flow_BJ_right, flow_BJ_right,
    real_inner_comm, ← flow_BJ_right, ← inner_sub_right,
    ← flow_BJ_integral hvel hF hJ hJv t ht y, ← hF.S_symm t ht, flow_BJ_right, real_inner_comm]

/-- The adjoint of `N r` on the range of `J* J`. -/
theorem flow_adj_BJ (hvel : IsVelocityMap vel) (hF : IsFormFlow (flow_graph D) (Xs D) S T N)
    (hJ : ∀ x : Xs D, WithLp.toLp 2 (J x, (x : L2G)) ∈ flow_graph D)
    (hJv : ∀ x : Xs D, ⇑(J x) =ᵐ[volume] ⇑(vel x)) (r : ℝ) (hr : 0 < r) (y : Xs D) :
    (N r).adjoint ((J.adjoint ∘L J) y) = J (S r y) := by
  refine ext_inner_left ℝ fun h => ?_
  have h1 : T r h = J (N r h) := flow_fst_eq hvel hJv (hF.mem r hr h) (N r h) rfl
  have h2 : T r (J y) = J (N r (J y)) := flow_fst_eq hvel hJv (hF.mem r hr (J y)) _ rfl
  have h3 : N r (J y) = S r y := hF.N_of_mem r hr _ (hJ y) y rfl
  rw [ContinuousLinearMap.adjoint_inner_right, flow_BJ_right, ← h1, hF.T_symm r hr.le, h2, h3]

/-- On a bounded set the weak formulation is equivalent to the integral equation. -/
theorem flow_weak_iff_mild (hvel : IsVelocityMap vel)
    (hF : IsFormFlow (flow_graph D) (Xs D) S T N) (hK : flow_IsKernel N K) {c : ℝ} (hc : 0 ≤ c)
    (hKn : ∀ t, 0 < t → ‖K t‖ ≤ c * t ^ (-(3 / 4) : ℝ)) (hD : Bornology.IsBounded D)
    (b : ℝ) (w : ℝ → Xs D) (F : ℝ → L32) (hw : ContinuousOn w (Icc 0 b))
    (hFc : ContinuousOn F (Icc 0 b)) :
    (∀ φ, IsTestField D φ → ∀ t ∈ Icc 0 b,
      (∫ x, inner ℝ (vel (w t) x) (φ x)) - ∫ x, inner ℝ (vel (w 0) x) (φ x)
        = ∫ s in (0 : ℝ)..t, ((∫ x, inner ℝ (F s x) (φ x))
            - ∫ x, inner ℝ ((w s : L2G) x) (grad φ x))) ↔
      ∀ t ∈ Icc 0 b, w t = S t (w 0) + ∫ s in (0 : ℝ)..t, K (t - s) (F s) := by
  obtain ⟨J, hJt, hJv⟩ := flow_exists_lower hvel hD (p := 2) (by simp) (by norm_num)
  obtain ⟨J₃, hJ₃t, hJ₃v⟩ := flow_exists_lower hvel hD (p := 3) (by simp) (by norm_num)
  obtain ⟨P, hP, -⟩ := flow_exists_dual J₃
  have hJ := flow_lower_mem_graph hJt
  have hf : ContinuousOn (fun s => P (F s)) (Icc 0 b) := P.continuous.comp_continuousOn hFc
  have hBK : ∀ r, 0 < r → ∀ f, (J.adjoint ∘L J) (K r f) = S r (P f) := by
    intro r hr f
    refine ext_inner_right ℝ fun y => ?_
    rw [flow_BJ, ← flow_BJ_right, hK r hr, flow_adj_BJ hvel hF hJ hJv r hr, hF.S_symm r hr.le, hP]
    refine integral_congr_ae ?_
    filter_upwards [hJv (S r y), hJ₃v (S r y)] with x h1 h2
    rw [h1, h2]
  rw [← flow_mild_iff hF.S_zero hF.S_norm hF.S_cont (flow_BJ_injective hJ)
    (flow_BJ_comm hvel hF hJ hJv) (flow_BJ_integral hvel hF hJ hJv) hw hf
    (k := fun t s => K (t - s) (F s))
    (fun t ht => flow_intervalIntegrable_singular hc (by norm_num) (by norm_num) hKn
      (flow_kernel_cont hF hK) ht.1 (hFc.mono (Icc_subset_Icc_right ht.2)))
    (fun t _ s hs => hBK (t - s) (sub_pos.2 hs.2) (F s))]
  -- the weak formulation, written in the energy space
  have key : ∀ (φ : flow_tests D), ∀ t ∈ Icc 0 b,
      ((∫ x, inner ℝ (vel (w t) x) (φ.1 x)) - ∫ x, inner ℝ (vel (w 0) x) (φ.1 x)
        = ∫ s in (0 : ℝ)..t, ((∫ x, inner ℝ (F s x) (φ.1 x))
            - ∫ x, inner ℝ ((w s : L2G) x) (grad φ.1 x))) ↔
      inner ℝ ((J.adjoint ∘L J) (w t) - (J.adjoint ∘L J) (w 0)) (flow_gradX D φ)
        = inner ℝ (∫ s in (0 : ℝ)..t, (P (F s) - w s)) (flow_gradX D φ) := by
    intro φ t ht
    have h1 : ∀ x : Xs D, ∫ y, inner ℝ (vel x y) (φ.1 y)
        = inner ℝ ((J.adjoint ∘L J) x) (flow_gradX D φ) := by
      intro x
      rw [flow_BJ, hJt, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hJv x, flow_vecL_coe 2 φ] with y h1 h2
      rw [h1, h2]
    have h2 : ∀ f : L32, ∫ y, inner ℝ (f y) (φ.1 y) = inner ℝ (P f) (flow_gradX D φ) := by
      intro f
      rw [hP, hJ₃t]
      refine integral_congr_ae ?_
      filter_upwards [flow_vecL_coe 3 φ] with y h1
      rw [h1]
    have h3 : ∀ x : Xs D, ∫ y, inner ℝ ((x : L2G) y) (grad φ.1 y)
        = inner ℝ x (flow_gradX D φ) := by
      intro x
      rw [Submodule.coe_inner, flow_gradX_coe, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [flow_gradL_coe φ] with y h1
      rw [h1]
    have h4 : IntervalIntegrable (fun s => P (F s) - w s) volume 0 t :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]; exact (hf.sub hw).mono (Icc_subset_Icc_right ht.2))
    have h5 := ContinuousLinearMap.intervalIntegral_comp_comm
      (innerSL ℝ (flow_gradX D φ)) h4
    simp only [innerSL_apply_apply] at h5
    simp only [h1, h2, h3]
    rw [real_inner_comm _ (∫ s in (0 : ℝ)..t, (P (F s) - w s)), ← h5, inner_sub_left]
    simp only [inner_sub_right, real_inner_comm (flow_gradX D φ)]
  constructor
  · intro h t ht
    exact (flow_gradX_dense D).eq_of_inner_left (𝕜 := ℝ) fun φ =>
      (key φ t ht).1 (h φ.1 φ.2 t ht)
  · intro h φ hφ t ht
    refine (key ⟨φ, hφ⟩ t ht).2 ?_
    rw [← h t ht]

end NoSlip
