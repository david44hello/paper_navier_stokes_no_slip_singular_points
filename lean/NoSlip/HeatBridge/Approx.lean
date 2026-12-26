-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatBridge.Truncate
public import NoSlip.HeatBridge.Joint
public import NoSlip.HeatBridge.Classes

/-!
# Variation of constants for the cutoff field

The field `curl (χ A(t))`, with the vector potential `A` of the heat flow of a field `f`, is a
path of solenoidal test fields that solves the heat equation up to a residual. The formula of
variation of constants applies to it.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-! ### Classes of test fields -/

theorem bridge_grad_memLp {D : Set E} {φ : E → E} (hφ : IsTestField D φ) (p : ℝ≥0∞) :
    MemLp (grad φ) p volume :=
  (bridge_grad_smooth hφ.smooth).continuous.memLp_of_hasCompactSupport
    ((hφ.compact.fderiv (𝕜 := ℝ)).comp_left (g := bridge_gradL) (map_zero _))

theorem bridge_test_memLp {D : Set E} {φ : E → E} (hφ : IsTestField D φ) (p : ℝ≥0∞) :
    MemLp φ p volume :=
  hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compact

theorem bridge_cls_grad_mem {φ : E → E} (hφ : IsTestField univ φ) :
    bridge_cls (grad φ) ∈ Xs univ :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨φ, hφ, bridge_cls_coe (bridge_grad_memLp hφ 2)⟩)

theorem bridge_cls_mem {φ : E → E} (hφ : IsTestField univ φ) : bridge_cls φ ∈ Hs univ :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨φ, hφ, bridge_cls_coe (bridge_test_memLp hφ 2)⟩)

/-- The gradient of a field as an element of the energy space, zero if it is not in there. -/
def bridge_xcls (φ : E → E) : Xs univ :=
  open Classical in if h : bridge_cls (grad φ) ∈ Xs univ then ⟨bridge_cls (grad φ), h⟩ else 0

theorem bridge_xcls_val {φ : E → E} (h : bridge_cls (grad φ) ∈ Xs univ) :
    (bridge_xcls φ : L2G) = bridge_cls (grad φ) := by
  rw [bridge_xcls, dite_eq_left h]

theorem bridge_xcls_coe {φ : E → E} (hφ : IsTestField univ φ) :
    ⇑(bridge_xcls φ : L2G) =ᵐ[volume] grad φ := by
  rw [bridge_xcls_val (bridge_cls_grad_mem hφ)]
  exact bridge_cls_coe (bridge_grad_memLp hφ 2)

/-! ### Joint continuity of the cutoff field -/

section joint

variable {Cp : ℝ} {f : E → E} {A : ℝ → E → E}

theorem bridge_joint_pot (hA : IsHeatPotential Cp f A) (b : ℝ) (n : ℕ) :
    bridge_Joint (Icc 0 b) n A :=
  (bridge_Joint_of_iterated (I := Ici 0) (fun t ht => hA.smooth t ht) hA.joint).mono
    Icc_subset_Ici_self

theorem bridge_joint_lap {b : ℝ} {B : ℝ → E → E} (hB : ∀ n, bridge_Joint (Icc 0 b) n B)
    (hs : ∀ t ∈ Icc 0 b, ContDiff ℝ ∞ (B t)) (n : ℕ) :
    bridge_Joint (Icc 0 b) n (fun t => lap (B t)) :=
  ((hB (n + 2)).fderiv.fderiv.clm bridge_lapL).congr fun t ht =>
    funext fun x => (bridge_lap_eq (hs t ht) x).symm

theorem bridge_joint_curl {b : ℝ} {B : ℝ → E → E} (hB : ∀ n, bridge_Joint (Icc 0 b) n B)
    (n : ℕ) : bridge_Joint (Icc 0 b) n (fun t => curl (B t)) :=
  (hB (n + 1)).fderiv.clm bridge_curlL

theorem bridge_joint_grad {b : ℝ} {B : ℝ → E → E} (hB : ∀ n, bridge_Joint (Icc 0 b) n B)
    (n : ℕ) : bridge_Joint (Icc 0 b) n (fun t => grad (B t)) :=
  (hB (n + 1)).fderiv.clm bridge_gradL

/-- **Variation of constants for the cutoff field.** -/
theorem bridge_duhamel_cut {Cf : ℝ} {vel : L2G →L[ℝ] L6} {S N K}
    (h : IsStokesFlow Cf univ vel S N K) (hA : IsHeatPotential Cp f A) {C ρ : ℝ} {χ : E → ℝ}
    (hχ : bridge_IsCutoff C ρ χ) {b : ℝ} (hb : 0 ≤ b) :
    bridge_xcls (curl fun y => χ y • A b y) = S b (bridge_xcls (curl fun y => χ y • A 0 y))
      + ∫ s in (0 : ℝ)..b, N (b - s) (bridge_cls fun x =>
          curl (fun y => χ y • lap (A s) y) x - lap (curl fun y => χ y • A s y) x) := by
  have hAs : ∀ t ∈ Icc 0 b, ContDiff ℝ ∞ (A t) := fun t ht => hA.smooth t ht.1
  have hAj := bridge_joint_pot hA b
  have hLj := bridge_joint_lap hAj hAs
  have hWj : ∀ n, bridge_Joint (Icc 0 b) n (fun t y => χ y • A t y) := fun n =>
    (bridge_Joint_const hχ.smooth).smul (hAj n)
  have hWs : ∀ t ∈ Icc 0 b, ContDiff ℝ ∞ (fun y => χ y • A t y) := fun t ht =>
    hχ.smooth.smul (hAs t ht)
  have hWLj : ∀ n, bridge_Joint (Icc 0 b) n (fun t y => χ y • lap (A t) y) := fun n =>
    (bridge_Joint_const hχ.smooth).smul (hLj n)
  have hVj := bridge_joint_curl hWj
  have hVs : ∀ t ∈ Icc 0 b, ContDiff ℝ ∞ (curl fun y => χ y • A t y) := fun t ht =>
    bridge_curl_smooth (hWs t ht)
  have hV'j := bridge_joint_curl hWLj
  have hVt : ∀ t ∈ Icc 0 b, IsTestField univ (curl fun y => χ y • A t y) := fun t ht =>
    hχ.test (hAs t ht) (subset_univ _)
  have z1 : ∀ t ∈ Icc 0 b, ∀ x, 5 / 2 * ρ < ‖x‖ → curl (fun y => χ y • A t y) x = 0 :=
    fun t _ x hx => hχ.curl_zero_outside _ hx
  have z2 : ∀ t ∈ Icc 0 b, ∀ x, 5 / 2 * ρ < ‖x‖ → curl (fun y => χ y • lap (A t) y) x = 0 :=
    fun t _ x hx => hχ.curl_zero_outside _ hx
  have zt : ∀ t, ∀ x, 5 / 2 * ρ < ‖x‖ → x ∉ tsupport (curl fun y => χ y • A t y) := by
    intro t x hx hc
    have h1 : tsupport (curl fun y => χ y • A t y) ⊆ closedBall 0 (5 / 2 * ρ) := by
      refine closure_minimal (fun y hy => ?_) isClosed_closedBall
      by_contra h2
      rw [mem_closedBall_zero_iff, not_le] at h2
      exact hy (hχ.curl_zero_outside _ h2)
    have := h1 hc
    rw [mem_closedBall_zero_iff] at this
    linarith
  have zg : ∀ t ∈ Icc 0 b, ∀ x, 5 / 2 * ρ < ‖x‖ →
      grad (curl fun y => χ y • A t y) x = 0 := fun t _ x hx => by
    rw [bridge_grad_eq, image_eq_zero_of_notMem_tsupport
      (fun h' => zt t x hx (tsupport_fderiv_subset ℝ h')), map_zero]
  have zl : ∀ t ∈ Icc 0 b, ∀ x, 5 / 2 * ρ < ‖x‖ →
      lap (curl fun y => χ y • A t y) x = 0 := fun t ht x hx => by
    rw [bridge_lap_eq (hVs t ht), image_eq_zero_of_notMem_tsupport
      (fun h' => zt t x hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h'))), map_zero]
  have hgj : ContinuousOn (fun z : ℝ × E => curl (fun y => χ y • lap (A z.1) y) z.2
      - lap (curl fun y => χ y • A z.1 y) z.2) (Icc 0 b ×ˢ univ) :=
    (hV'j 0).cont.sub (bridge_joint_lap hVj hVs 0).cont
  have zr : ∀ t ∈ Icc 0 b, ∀ x, 5 / 2 * ρ < ‖x‖ → curl (fun y => χ y • lap (A t) y) x
      - lap (curl fun y => χ y • A t y) x = 0 := fun t ht x hx => by
    rw [z2 t ht x hx, zl t ht x hx, sub_zero]
  have hderW : ∀ t ∈ Icc 0 b, ∀ x, HasDerivWithinAt (fun s => χ x • A s x)
      (χ x • lap (A t) x) (Icc 0 b) t := fun t ht x =>
    ((hA.heat_eq t ht.1 x).mono Icc_subset_Ici_self).const_smul (χ x)
  have hderV : ∀ t ∈ Icc 0 b, ∀ x, HasDerivWithinAt (fun s => curl (fun y => χ y • A s y) x)
      (curl (fun y => χ y • lap (A t) y) x) (Icc 0 b) t := fun t ht x =>
    bridge_curlL.hasFDerivAt.comp_hasDerivWithinAt t (bridge_hasDeriv_fderiv
      (fun t ht => bridge_smooth_diff (hWs t ht)) (hWLj 1) hderW t ht x)
  refine h.duhamel_smooth b (fun t => curl fun y => χ y • A t y)
    (fun t => bridge_cls (curl fun y => χ y • A t y))
    (fun t => bridge_cls (curl fun y => χ y • lap (A t) y))
    (fun s => bridge_cls fun x =>
      curl (fun y => χ y • lap (A s) y) x - lap (curl fun y => χ y • A s y) x)
    (fun t => bridge_xcls (curl fun y => χ y • A t y)) hb hVt
    (fun t ht => bridge_cls_coe (bridge_test_memLp (hVt t ht) 2))
    (bridge_cls_hasDeriv (hVj 0).cont (hV'j 0).cont z1 z2 hderV)
    (bridge_cls_continuousOn (Φ := fun s x =>
      curl (fun y => χ y • lap (A s) y) x - lap (curl fun y => χ y • A s y) x) hgj zr)
    (fun t ht => ?_) ?_ (fun t ht => bridge_xcls_coe (hVt t ht)) b ⟨hb, le_rfl⟩
  · have m1 := bridge_cls_coe (bridge_memLp_of_ball (bridge_slice (Φ := fun s x =>
      curl (fun y => χ y • lap (A s) y) x - lap (curl fun y => χ y • A s y) x) hgj ht)
      (zr t ht) 2)
    have m2 := bridge_cls_coe (bridge_memLp_of_ball (bridge_slice
      (Φ := fun s => curl fun y => χ y • lap (A s) y) (hV'j 0).cont ht) (z2 t ht) 2)
    filter_upwards [m1, m2] with x h1 h2
    rw [h1, h2]
  · have m3 := bridge_cls_continuousOn (bridge_joint_grad hVj 0).cont zg
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact m3.congr fun t ht => bridge_xcls_val (bridge_cls_grad_mem (hVt t ht))

end joint

end NoSlip
