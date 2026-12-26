-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatBridge.Limit
public import NoSlip.HeatBridge.Heat

/-!
# Pairings with gradients of test fields

The inner products of the energy space as integrals, uniqueness by testing against gradients of
solenoidal test fields, and the source operators of the flow of three-space tested against such
gradients.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace NoSlip

/-- The inner product with the class of a gradient, as an integral. -/
theorem bridge_inner_xcls (y : Xs univ) {φ : E → E} (hm : MemLp (grad φ) 2 volume)
    (hx : bridge_cls (grad φ) ∈ Xs univ) :
    inner ℝ y (bridge_xcls φ) = ∫ x, inner ℝ ((y : L2G) x) (grad φ x) := by
  rw [Submodule.coe_inner, bridge_xcls_val hx, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [bridge_cls_coe hm] with x h1
  rw [h1]

theorem bridge_inner_test (y : Xs univ) {φ : E → E} (hφ : IsTestField univ φ) :
    inner ℝ y (bridge_xcls φ) = ∫ x, inner ℝ ((y : L2G) x) (grad φ x) :=
  bridge_inner_xcls y (bridge_grad_memLp hφ 2) (bridge_cls_grad_mem hφ)

/-- Two elements of the energy space with the same pairings with all gradients of solenoidal
test fields are equal. -/
theorem bridge_ext {y z : Xs univ} (h : ∀ φ, IsTestField univ φ →
    inner ℝ y (bridge_xcls φ) = inner ℝ z (bridge_xcls φ)) : y = z := by
  have h1 : Xs univ ≤ LinearMap.ker (innerSL ℝ ((y - z : Xs univ) : L2G)).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (innerSL ℝ ((y - z : Xs univ) : L2G)).isClosed_ker
    rintro g ⟨φ, hφ, hg⟩
    have h2 : g = (bridge_xcls φ : L2G) := Lp.ext (hg.trans (bridge_xcls_coe hφ).symm)
    have h3 : inner ℝ (y - z) (bridge_xcls φ) = 0 := by
      rw [inner_sub_left, h φ hφ, sub_self]
    rw [h2]
    exact h3
  have h4 : inner ℝ ((y - z : Xs univ) : L2G) ((y - z : Xs univ) : L2G) = 0 :=
    h1 (y - z : Xs univ).2
  have h5 : y - z = 0 := Subtype.ext (inner_self_eq_zero.1 h4)
  exact sub_eq_zero.1 h5

/-- What the main results use of the heat flow of a solenoidal test field. -/
theorem bridge_heat_facts {ψ : E → E} (hψ : IsTestField univ ψ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (heat t ψ) ∧ (∀ p : ℝ≥0∞, 1 < p.toReal → MemLp (heat t ψ) p volume) ∧
      MemLp (grad (heat t ψ)) 2 volume ∧ bridge_cls (heat t ψ) ∈ Hs univ ∧
      bridge_cls (grad (heat t ψ)) ∈ Xs univ ∧
      ∀ {Cf : ℝ} {vel : L2G →L[ℝ] L6} {S N K}, IsStokesFlow Cf univ vel S N K →
        S t (bridge_xcls ψ) = bridge_xcls (heat t ψ) := by
  obtain ⟨Cp, Pot, hCp, hPot, -⟩ := exists_heatPotential
  have hA := hPot ψ hψ.smooth hψ.compact
  have he : heat t ψ = curl (Pot ψ t) :=
    funext fun x => (hA.solenoidal hψ.div_free t ht x).symm
  obtain ⟨m1, m2⟩ := bridge_heat_mem hCp.le hψ hA ht
  refine ⟨he ▸ bridge_curl_smooth (hA.smooth t ht), fun p hp => ?_, ?_, m1, m2, fun h =>
    bridge_flow_heat h hCp.le hψ hA ht⟩
  · rw [he]; exact bridge_curl_memLp hCp.le hψ.compact hA ht hp
  · rw [he]; exact bridge_grad_curl_memLp hCp.le hψ.compact hA ht

section flow

variable {Cf : ℝ} {vel : L2G →L[ℝ] L6} {S : ℝ → Xs univ →L[ℝ] Xs univ}
  {N : ℝ → L2 →L[ℝ] Xs univ} {K : ℝ → L32 →L[ℝ] Xs univ}

/-- The flow on the energy space, tested against a gradient. -/
theorem bridge_S_pairing (h : IsStokesFlow Cf univ vel S N K) {ψ : E → E}
    (hψ : IsTestField univ ψ) {t : ℝ} (ht : 0 ≤ t) (χ : Xs univ) :
    inner ℝ (S t χ) (bridge_xcls ψ) = ∫ x, inner ℝ ((χ : L2G) x) (grad (heat t ψ) x) := by
  obtain ⟨-, -, m, -, hx, hS⟩ := bridge_heat_facts hψ ht
  rw [h.S_symm t ht, hS h, bridge_inner_xcls χ m hx]

/-- The operator from `L²` to the energy space, tested against a gradient. -/
theorem bridge_N_pairing (h : IsStokesFlow Cf univ vel S N K) {ψ : E → E}
    (hψ : IsTestField univ ψ) {t : ℝ} (ht : 0 < t) (a : L2) :
    inner ℝ (N t a) (bridge_xcls ψ) = - ∫ x, inner ℝ (a x) (lap (heat t ψ) x) := by
  have hw : lap (heat t ψ) = heat t (lap ψ) :=
    funext fun x => bridge_lap_heat t hψ.smooth hψ.compact x
  obtain ⟨-, hLp, -, hH, -, -⟩ := bridge_heat_facts (bridge_lap_test hψ) ht.le
  have hs := (bridge_heat_facts hψ ht.le).1
  rw [← hw] at hLp hH
  have hw2 : ∀ a : L2, inner ℝ a (bridge_cls (lap (heat t ψ)))
      = ∫ x, inner ℝ (a x) (lap (heat t ψ) x) := fun a => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [bridge_cls_coe (hLp 2 (by simp))] with x h1
    rw [h1]
  let T : L2 →L[ℝ] ℝ := (innerSL ℝ (bridge_xcls ψ)) ∘L N t
    + innerSL ℝ (bridge_cls (lap (heat t ψ)))
  have hT : ∀ a, T a = inner ℝ (N t a) (bridge_xcls ψ)
      + inner ℝ a (bridge_cls (lap (heat t ψ))) := fun a => by
    rw [real_inner_comm (bridge_xcls ψ), real_inner_comm (bridge_cls (lap (heat t ψ)))]
    rfl
  have h1 : Hs univ ≤ LinearMap.ker T.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) T.isClosed_ker
    rintro g ⟨φ, hφ, hg⟩
    change T g = 0
    have e1 : ∫ x, inner ℝ (g x) (lap (heat t ψ) x)
        = ∫ x, inner ℝ (φ x) (lap (heat t ψ) x) := by
      refine integral_congr_ae ?_
      filter_upwards [hg] with x hx
      rw [hx]
    have e2 : ∫ x, inner ℝ ((bridge_xcls φ : L2G) x) (grad (heat t ψ) x)
        = ∫ x, inner ℝ (grad φ x) (grad (heat t ψ) x) := by
      refine integral_congr_ae ?_
      filter_upwards [bridge_xcls_coe hφ] with x hx
      rw [hx]
    rw [hT, h.N_test t ht φ hφ g (bridge_xcls φ) hg (bridge_xcls_coe hφ),
      bridge_S_pairing h hψ ht.le, hw2, e1, e2, bridge_parts hφ.smooth hφ.compact hs,
      neg_add_cancel]
  obtain ⟨y, hy, z, hz, rfl⟩ := (Hs univ).exists_add_mem_mem_orthogonal a
  have h2 : T y = 0 := h1 hy
  have h3 : N t z = 0 := by
    refine h.N_perp t ht z fun φ hφ => ?_
    have e3 : inner ℝ z (bridge_cls φ) = ∫ x, inner ℝ (z x) (φ x) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [bridge_cls_coe (bridge_test_memLp hφ 2)] with x hx
      rw [hx]
    rw [← e3]
    exact Submodule.inner_left_of_mem_orthogonal (bridge_cls_mem hφ) hz
  have h4 : T z = 0 := by
    rw [hT, h3, inner_zero_left, zero_add]
    exact Submodule.inner_left_of_mem_orthogonal hH hz
  have h5 : T (y + z) = 0 := by rw [map_add, h2, h4, add_zero]
  rw [hT, hw2] at h5
  linarith

/-- The exponents `3/2` and `3` are conjugate. -/
theorem bridge_holder : ENNReal.HolderConjugate (3 / 2) 3 where
  inv_add_inv_eq_inv := by
    rw [inv_one, ENNReal.inv_div (by simp) (by simp), ← one_div,
      ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by simp) (by simp)

/-- The pairing with a fixed field is a continuous functional on the dual Lebesgue space. -/
theorem bridge_pairing_clm {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate p q] {w : E → E} (hw : MemLp w q volume) :
    ∃ B : Lp E p (volume : Measure E) →L[ℝ] ℝ, ∀ F, B F = ∫ x, inner ℝ (F x) (w x) := by
  refine ⟨((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing volume p q).flip (hw.toLp w), fun F => ?_⟩
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp] with x hx
  rw [hx]
  rfl

/-- The operator from `L^{3/2}` to the energy space, tested against a gradient. -/
theorem bridge_K_pairing (h : IsStokesFlow Cf univ vel S N K) {ψ : E → E}
    (hψ : IsTestField univ ψ) {t : ℝ} (ht : 0 < t) (F : L32) :
    inner ℝ (K t F) (bridge_xcls ψ) = - ∫ x, inner ℝ (F x) (lap (heat t ψ) x) := by
  have hw : lap (heat t ψ) = heat t (lap ψ) :=
    funext fun x => bridge_lap_heat t hψ.smooth hψ.compact x
  obtain ⟨-, hLp, -, -, -, -⟩ := bridge_heat_facts (bridge_lap_test hψ) ht.le
  rw [← hw] at hLp
  have h3 : MemLp (lap (heat t ψ)) 3 volume := hLp 3 (by simp)
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have := bridge_holder
  obtain ⟨B, hB⟩ := bridge_pairing_clm (p := 3 / 2) h3
  let T : L32 →L[ℝ] ℝ := (innerSL ℝ (bridge_xcls ψ)) ∘L K t + B
  have hT : ∀ F, T F = inner ℝ (K t F) (bridge_xcls ψ)
      + ∫ x, inner ℝ (F x) (lap (heat t ψ) x) := fun F => by
    rw [← hB, real_inner_comm (bridge_xcls ψ)]
    rfl
  suffices hz : T F = 0 by
    rw [hT] at hz; linarith
  refine Lp.induction (p := 3 / 2) (ENNReal.div_ne_top (by simp) (by simp))
    (motive := fun F : L32 => T F = 0) (fun c s hs hμ => ?_) (fun f g hf hg _ h1 h2 => ?_)
    (isClosed_eq T.continuous continuous_const) F
  · have m2 : MemLp (s.indicator fun _ => c) 2 (volume : Measure E) :=
      memLp_indicator_const 2 hs.nullMeasurableSet c (Or.inr hμ.ne)
    have e1 : ⇑(m2.toLp _) =ᵐ[volume]
        ⇑((Lp.simpleFunc.indicatorConst (3 / 2) hs hμ.ne c : Lp.simpleFunc E (3 / 2) volume)
          : L32) := by
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact m2.coeFn_toLp.trans indicatorConstLp_coeFn.symm
    rw [hT, h.K_eq_N t ht _ _ e1, bridge_N_pairing h hψ ht]
    have e2 : ∫ x, inner ℝ ((m2.toLp _) x) (lap (heat t ψ) x)
        = ∫ x, inner ℝ (((Lp.simpleFunc.indicatorConst (3 / 2) hs hμ.ne c :
          Lp.simpleFunc E (3 / 2) volume) : L32) x) (lap (heat t ψ) x) :=
      integral_congr_ae (e1.mono fun x hx => by simp only [hx])
    rw [e2, neg_add_cancel]
  · rw [map_add, h1, h2, add_zero]

/-- The integrand of the integral equation is integrable. -/
theorem bridge_K_integrable (h : IsStokesFlow Cf univ vel S N K) {f : ℝ → L32} {t : ℝ}
    (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t)) :
    IntervalIntegrable (fun s => K (t - s) (f s)) volume 0 t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hf
  have hK : ∀ s, s < t → ‖K (t - s)‖ ≤ |Cf| * (t - s) ^ (-(3 / 4) : ℝ) := fun s hs =>
    (h.K_norm _ (sub_pos.2 hs)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (sub_pos.2 hs).le _))
  have hcont : ContinuousOn (fun s => K (t - s) (f s)) (Ico 0 t) := by
    intro s hs
    have h1 : Tendsto (fun q => K (t - q) (f s)) (𝓝[Ico 0 t] s) (𝓝 (K (t - s) (f s))) := by
      have e1 := (h.K_cont (f s)).continuousAt (Ioi_mem_nhds (sub_pos.2 hs.2))
      have e2 : ContinuousAt (fun q : ℝ => t - q) s := by fun_prop
      exact (ContinuousAt.comp (f := fun q : ℝ => t - q) (g := fun q => K q (f s)) e1
        e2).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun q => f q - f s) (𝓝[Ico 0 t] s) (𝓝 0) := by
      have := ((hf s ⟨hs.1, hs.2.le⟩).mono Ico_subset_Icc_self).tendsto.sub_const (f s)
      simpa using this
    have h3 : Tendsto (fun q => |Cf| * (t - q) ^ (-(3 / 4) : ℝ)) (𝓝[Ico 0 t] s)
        (𝓝 (|Cf| * (t - s) ^ (-(3 / 4) : ℝ))) := by
      have e3 : ContinuousAt (fun q : ℝ => |Cf| * (t - q) ^ (-(3 / 4) : ℝ)) s :=
        continuousAt_const.mul ((by fun_prop : ContinuousAt (fun q : ℝ => t - q) s).rpow_const
          (Or.inl (sub_pos.2 hs.2).ne'))
      exact e3.tendsto.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun q => K (t - q) (f q - f s)) (𝓝[Ico 0 t] s) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun q => |Cf| * (t - q) ^ (-(3 / 4) : ℝ) * ‖f q - f s‖)
        ?_ (by simpa using h3.mul h2.norm)
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact ((K (t - q)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hK q hq.2) (norm_nonneg _))
    have h5 := h4.add h1
    rw [zero_add] at h5
    exact h5.congr fun q => by rw [map_sub, sub_add_cancel]
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le ht]
  have hb : IntegrableOn (fun s : ℝ => |Cf| * (t - s) ^ (-(3 / 4) : ℝ) * M) (Ico 0 t) volume := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (r := (-(3 / 4) : ℝ)) (by norm_num)).comp_sub_left t
    have h6 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(3 / 4) : ℝ)) volume 0 t := by
      simpa using this.symm
    exact (intervalIntegrable_iff_integrableOn_Ico_of_le ht).1 ((h6.const_mul _).mul_const _)
  have : SecondCountableTopologyEither ℝ (Xs univ) := secondCountableTopologyEither_of_left ℝ _
  refine Integrable.mono' hb (hcont.aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
  exact ((K (t - s)).le_opNorm _).trans (mul_le_mul (hK s hs.2) (hM s ⟨hs.1, hs.2.le⟩)
    (norm_nonneg _) (by have := (sub_pos.2 hs.2).le; positivity))

end flow

end NoSlip
