-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FormFlow
public import NoSlip.Flow.Velocity

/-!
# The flow on `L^{3/2}`
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

variable {D : Set E} {vel : L2G →L[ℝ] L6} {S : ℝ → Xs D →L[ℝ] Xs D} {T : ℝ → L2 →L[ℝ] L2}
  {N : ℝ → L2 →L[ℝ] Xs D}

/-- The adjoint of `N t` maps into the closed graph, with the smoothing bounds. -/
theorem flow_adj (hF : IsFormFlow (flow_graph D) (Xs D) S T N) {t : ℝ} (ht : 0 < t) (x : Xs D) :
    ∃ w ∈ flow_graph D, w.fst = (N t).adjoint x ∧ ‖w.fst‖ ≤ t ^ (-(1 / 2) : ℝ) * ‖x‖ ∧
      ‖w.snd‖ ≤ t⁻¹ * ‖x‖ := by
  obtain ⟨w, hw, h1, h2, h3⟩ := hF.adjoint t ht x
  refine ⟨w, hw, ?_, h2, h3⟩
  refine ext_inner_left ℝ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, h1 h]

/-- Interpolation for elements of the Lebesgue spaces. -/
theorem flow_interp_Lp {a : L2} {c : L6} (h : ⇑a =ᵐ[volume] ⇑c) :
    ∃ hm : MemLp a 3 (volume : Measure E),
      ‖hm.toLp‖ ≤ ‖a‖ ^ (1 / 2 : ℝ) * ‖c‖ ^ (1 / 2 : ℝ) := by
  have h6 : MemLp a 6 (volume : Measure E) := (memLp_congr_ae h).2 (Lp.memLp c)
  obtain ⟨hm, h1⟩ := flow_interp (Lp.memLp a) h6
  refine ⟨hm, ?_⟩
  have hq : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rw [Lp.norm_toLp _ hm, Lp.norm_def a, Lp.norm_def c, ← eLpNorm_congr_ae h,
    ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono ?_ h1
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq (Lp.memLp a).eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hq h6.eLpNorm_ne_top)

/-- The adjoint of `N t` as a map into `L³`. -/
theorem flow_exists_adj3 (hvel : IsVelocityMap vel)
    (hF : IsFormFlow (flow_graph D) (Xs D) S T N) {t : ℝ} (ht : 0 < t) :
    ∃ A : Xs D →L[ℝ] flow_L3, (∀ x, ⇑(A x) =ᵐ[volume] ⇑((N t).adjoint x)) ∧
      ‖A‖ ≤ (‖vel‖ ^ (1 / 2 : ℝ) + 1) * t ^ (-(3 / 4) : ℝ) := by
  have key : ∀ x : Xs D, ∃ hm : MemLp ((N t).adjoint x) 3 (volume : Measure E),
      ‖hm.toLp‖ ≤ (‖vel‖ ^ (1 / 2 : ℝ) + 1) * t ^ (-(3 / 4) : ℝ) * ‖x‖ := by
    intro x
    obtain ⟨w, hw, h1, h2, h3⟩ := flow_adj hF ht x
    rw [← h1]
    obtain ⟨hm, h4⟩ := flow_interp_Lp (flow_graph_vel hvel hw)
    refine ⟨hm, h4.trans ?_⟩
    have h5 : ‖vel w.snd‖ ≤ ‖vel‖ * (t⁻¹ * ‖x‖) := vel.le_opNorm_of_le h3
    have hx := norm_nonneg x
    have hv := norm_nonneg vel
    have hq : (0 : ℝ) ≤ 1 / 2 := by norm_num
    calc ‖w.fst‖ ^ (1 / 2 : ℝ) * ‖vel w.snd‖ ^ (1 / 2 : ℝ)
        ≤ (t ^ (-(1 / 2) : ℝ) * ‖x‖) ^ (1 / 2 : ℝ) * (‖vel‖ * (t⁻¹ * ‖x‖)) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = ‖vel‖ ^ (1 / 2 : ℝ) * t ^ (-(3 / 4) : ℝ) * ‖x‖ := by
          have e1 : (‖x‖ ^ (1 / 2 : ℝ)) * ‖x‖ ^ (1 / 2 : ℝ) = ‖x‖ := by
            rw [← Real.rpow_add_of_nonneg hx hq hq]; norm_num
          have e2 : (t ^ (-(1 / 2) : ℝ)) ^ (1 / 2 : ℝ) * (t⁻¹) ^ (1 / 2 : ℝ)
              = t ^ (-(3 / 4) : ℝ) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
              ← Real.rpow_add ht]
            norm_num
          rw [Real.mul_rpow (by positivity) hx, Real.mul_rpow hv (by positivity),
            Real.mul_rpow (by positivity) hx, ← e2]
          calc _ = ‖vel‖ ^ (1 / 2 : ℝ) * ((t ^ (-(1 / 2) : ℝ)) ^ (1 / 2 : ℝ)
                * (t⁻¹) ^ (1 / 2 : ℝ)) * (‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ)) := by ring
            _ = _ := by rw [e1]
      _ ≤ (‖vel‖ ^ (1 / 2 : ℝ) + 1) * t ^ (-(3 / 4) : ℝ) * ‖x‖ := by
          gcongr
          linarith
  let A : Xs D →ₗ[ℝ] flow_L3 :=
    { toFun := fun x => (key x).choose.toLp
      map_add' := fun x y => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_add]
        exact Lp.coeFn_add _ _
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        rw [map_smul]
        exact Lp.coeFn_smul _ _ }
  refine ⟨A.mkContinuous _ fun x => (key x).choose_spec, fun x => ?_,
    LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
  exact MemLp.coeFn_toLp (key x).choose

/-- `K t` is the transpose of the adjoint of `N t`. -/
def flow_IsKernel (N : ℝ → L2 →L[ℝ] Xs D) (K : ℝ → L32 →L[ℝ] Xs D) : Prop :=
  ∀ t, 0 < t → ∀ (f : L32) (x : Xs D),
    inner ℝ (K t f) x = ∫ y, inner ℝ (f y) ((N t).adjoint x y)

theorem flow_exists_kernel (hvel : IsVelocityMap vel)
    (hF : IsFormFlow (flow_graph D) (Xs D) S T N) :
    ∃ K : ℝ → L32 →L[ℝ] Xs D, flow_IsKernel N K ∧
      ∀ t, 0 < t → ‖K t‖ ≤ (‖vel‖ ^ (1 / 2 : ℝ) + 1) * t ^ (-(3 / 4) : ℝ) := by
  have key : ∀ t : ℝ, ∃ K : L32 →L[ℝ] Xs D, 0 < t →
      (∀ (f : L32) (x : Xs D), inner ℝ (K f) x = ∫ y, inner ℝ (f y) ((N t).adjoint x y)) ∧
        ‖K‖ ≤ (‖vel‖ ^ (1 / 2 : ℝ) + 1) * t ^ (-(3 / 4) : ℝ) := by
    intro t
    by_cases ht : 0 < t
    · obtain ⟨A, hA, hAn⟩ := flow_exists_adj3 hvel hF ht
      obtain ⟨K, hK, hKn⟩ := flow_exists_dual A
      refine ⟨K, fun _ => ⟨fun f x => ?_, hKn.trans hAn⟩⟩
      rw [hK]
      refine integral_congr_ae ?_
      filter_upwards [hA x] with y hy
      rw [hy]
    · exact ⟨0, fun h => absurd h ht⟩
  choose K hK using key
  exact ⟨K, fun t ht => (hK t ht).1, fun t ht => (hK t ht).2⟩

variable {K : ℝ → L32 →L[ℝ] Xs D}

theorem flow_kernel_add (hF : IsFormFlow (flow_graph D) (Xs D) S T N) (hK : flow_IsKernel N K)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 < t) : K (s + t) = S s ∘L K t := by
  ext1 f
  refine ext_inner_right ℝ fun x => ?_
  have h1 : (N (s + t)).adjoint x = (N t).adjoint (S s x) := by
    refine ext_inner_left ℝ fun h => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      hF.N_add s t hs ht, ContinuousLinearMap.comp_apply, hF.S_symm s hs]
  rw [ContinuousLinearMap.comp_apply, hF.S_symm s hs, hK (s + t) (by linarith), hK t ht, h1]

theorem flow_kernel_cont (hF : IsFormFlow (flow_graph D) (Xs D) S T N) (hK : flow_IsKernel N K)
    (f : L32) : ContinuousOn (fun t => K t f) (Ioi 0) := by
  intro t ht
  rw [mem_Ioi] at ht
  have h1 : ContinuousAt (fun r => S (r - t / 2) (K (t / 2) f)) t :=
    ((hF.S_cont (K (t / 2) f)).continuousAt (x := t - t / 2)
      (Ici_mem_nhds (by linarith))).comp (f := fun r => r - t / 2) (by fun_prop)
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with r hr
  have h2 := flow_kernel_add hF hK (r - t / 2) (t / 2) (sub_nonneg.2 (le_of_lt hr)) (by linarith)
  rw [sub_add_cancel] at h2
  rw [h2, ContinuousLinearMap.comp_apply]

theorem flow_kernel_eq (hK : flow_IsKernel N K) (t : ℝ) (ht : 0 < t) (a : L2) (f : L32)
    (h : ⇑a =ᵐ[volume] f) : K t f = N t a := by
  refine ext_inner_right ℝ fun x => ?_
  rw [hK t ht, ← ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

end NoSlip
