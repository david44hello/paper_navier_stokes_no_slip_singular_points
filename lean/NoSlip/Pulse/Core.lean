-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pulse.Path
public import NoSlip.Pulse.Dense

/-!
# Comparison of the localized field with a Stokes flow

For smooth data the localized field differs little from the flow of every open set that contains
the ball of radius `3ρ`, with bounds that do not depend on the open set. With the whole space
and a radius that tends to infinity this identifies the localized field near the center.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-! ### Classes -/

theorem pulse_exists_L2 {H : Type} [NormedAddCommGroup H] {u : E → H}
    (hc : Continuous u) (hs : HasCompactSupport u) :
    ∃ a : Lp H 2 (volume : Measure E), ⇑a =ᵐ[volume] u :=
  ⟨(hc.memLp_of_hasCompactSupport hs).toLp u, MemLp.coeFn_toLp _⟩

theorem pulse_exists_Xs {D : Set E} {φ : E → E} (h : IsTestField D φ) :
    ∃ g : Xs D, ⇑(g : L2G) =ᵐ[volume] grad φ := by
  obtain ⟨a, ha⟩ := pulse_exists_L2 (pulse_contDiff_grad h.smooth).continuous
    (h.compact.mono' ((subset_tsupport _).trans (pulse_grad_support φ)))
  exact ⟨⟨a, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, h, ha⟩)⟩, ha⟩

theorem pulse_norm_of_eLpNorm {H : Type} [NormedAddCommGroup H] {u : E → H}
    {a : Lp H 2 (volume : Measure E)} (ha : ⇑a =ᵐ[volume] u) {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm u 2 volume ≤ ENNReal.ofReal c) : ‖a‖ ≤ c := by
  rw [Lp.norm_def, eLpNorm_congr_ae ha]
  exact ENNReal.toReal_le_of_le_ofReal hc h

/-- The square integral norms of the three errors. -/
theorem pulse_errors : ∃ C : ℝ, 0 < C ∧ ∀ (u : E → E) (y : E) (ρ M : ℝ), ContDiff ℝ ∞ u → 0 < ρ →
    0 ≤ M → (∀ x, 2 * ρ ≤ ‖x - y‖ → pulse_Dec 2 2 M ‖x - y‖ u x) →
      eLpNorm (fun x => pulse_V u y ρ x - curl u x) 2 volume
        ≤ ENNReal.ofReal (C * ρ ^ (-(3 / 2) : ℝ) * M) ∧
      eLpNorm (fun x => grad (pulse_V u y ρ) x - grad (curl u) x) 2 volume
        ≤ ENNReal.ofReal (C * ρ ^ (-(5 / 2) : ℝ) * M) ∧
      eLpNorm (fun x => curl (fun z => pulse_chi y ρ z • lap u z) x - lap (pulse_V u y ρ) x) 2 volume
        ≤ ENNReal.ofReal (C * ρ ^ (-(7 / 2) : ℝ) * M) := by
  obtain ⟨c, hc, hfar⟩ := pulse_far
  obtain ⟨c₃, hc₃, h₃⟩ := pulse_tail (H := E) (k := 3) le_rfl
  obtain ⟨c₄, hc₄, h₄⟩ := pulse_tail (H := G) (k := 4) (by norm_num)
  obtain ⟨c₅, hc₅, h₅⟩ := pulse_tail (H := E) (k := 5) (by norm_num)
  refine ⟨c₃ * c + c₄ * c + c₅ * c, by positivity, fun u y ρ M hu hρ hM hd => ?_⟩
  have hf := hfar u y ρ M hu hρ hM hd
  have hV := pulse_V_smooth hu y ρ
  have hw := pulse_contDiff_curl hu
  have p3 : 0 ≤ ρ ^ (-(3 / 2) : ℝ) := by positivity
  have p4 : 0 ≤ ρ ^ (-(5 / 2) : ℝ) := by positivity
  have p5 : 0 ≤ ρ ^ (-(7 / 2) : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have := h₃ y ρ (c * M) _ (hV.sub hw).continuous.aestronglyMeasurable hρ (by positivity)
      (fun x hx => (pulse_near hu hx).1) (fun x hx => (hf x hx).1)
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (3 / 2 - ((3 : ℕ) : ℝ)) = -(3 / 2) by norm_num]
    calc _ = (c₃ * c) * (ρ ^ (-(3 / 2) : ℝ) * M) := by ring
      _ ≤ (c₃ * c + c₄ * c + c₅ * c) * (ρ ^ (-(3 / 2) : ℝ) * M) := by
        gcongr; linarith [mul_pos hc₄ hc, mul_pos hc₅ hc]
      _ = _ := by ring
  · have := h₄ y ρ (c * M) _ ((pulse_contDiff_grad hV).sub
      (pulse_contDiff_grad hw)).continuous.aestronglyMeasurable hρ (by positivity)
      (fun x hx => (pulse_near hu hx).2.1) (fun x hx => (hf x hx).2.1)
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (3 / 2 - ((4 : ℕ) : ℝ)) = -(5 / 2) by norm_num]
    calc _ = (c₄ * c) * (ρ ^ (-(5 / 2) : ℝ) * M) := by ring
      _ ≤ (c₃ * c + c₄ * c + c₅ * c) * (ρ ^ (-(5 / 2) : ℝ) * M) := by
        gcongr; linarith [mul_pos hc₃ hc, mul_pos hc₅ hc]
      _ = _ := by ring
  · have := h₅ y ρ (c * M) _ ((pulse_contDiff_curl (pulse_contDiff_smul (pulse_chi_smooth y ρ)
      (pulse_contDiff_lap hu))).sub (pulse_contDiff_lap hV)).continuous.aestronglyMeasurable hρ
      (by positivity) (fun x hx => (pulse_near hu hx).2.2) (fun x hx => (hf x hx).2.2)
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show (3 / 2 - ((5 : ℕ) : ℝ)) = -(7 / 2) by norm_num]
    calc _ = (c₅ * c) * (ρ ^ (-(7 / 2) : ℝ) * M) := by ring
      _ ≤ (c₃ * c + c₄ * c + c₅ * c) * (ρ ^ (-(7 / 2) : ℝ) * M) := by
        gcongr; linarith [mul_pos hc₃ hc, mul_pos hc₄ hc]
      _ = _ := by ring

/-! ### Variation of constants -/

theorem pulse_lap_off {u : E → E} (hu : ContDiff ℝ ∞ u) {x : E} (hx : x ∉ tsupport u) :
    lap u x = 0 := by
  rw [pulse_lap_eq hu, image_eq_zero_of_notMem_tsupport (f := fderiv ℝ (fderiv ℝ u))
    (fun h => hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))), map_zero]

/-- The integral of the residual against the smoothing kernel. -/
theorem pulse_integral_bound {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℝ → Z →L[ℝ] X}
    (hN : ∀ t, 0 < t → ‖N t‖ ≤ t ^ (-(1 / 2) : ℝ)) {g : ℝ → Z} {t M : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hM : 0 ≤ M) (hg : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ M) :
    ‖∫ s in (0 : ℝ)..t, N (t - s) (g s)‖ ≤ 2 * M := by
  have hint : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2) : ℝ) * M) volume 0 t := by
    have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) volume t 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 := h1.comp_sub_left t
    rw [sub_self, sub_zero] at h2
    exact h2.mul_const M
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
    (f := fun s => N (t - s) (g s)) (g := fun s => (t - s) ^ (-(1 / 2) : ℝ) * M) ?_ hint
  · refine h1.trans ?_
    have h2 : ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2) : ℝ) = 2 * t ^ (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) t,
        sub_self, sub_zero, integral_rpow (Or.inl (by norm_num))]
      norm_num
      ring
    rw [intervalIntegral.integral_mul_const, h2]
    have h3 : t ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one ht ht1 (by norm_num)
    nlinarith
  · have h0 : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [h0] with s hst hs
    have h4 : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hs.2 hst)
    calc _ ≤ ‖N (t - s)‖ * ‖g s‖ := (N (t - s)).le_opNorm _
      _ ≤ _ := by gcongr; exacts [hN _ h4, hg s ⟨hs.1.le, hs.2⟩]

/-- The localized field is close to the flow of its initial value. -/
theorem pulse_path : ∃ C : ℝ, 0 < C ∧ ∀ {CS : ℝ} {D : Set E} {vel S N K}
    (_ : IsStokesFlow CS D vel S N K) {CA : ℝ} {f : E → E} {A : ℝ → E → E} (_ : 0 ≤ CA)
    (_ : IsHeatPotential CA f A) {y : E} {ρ : ℝ} (_ : 0 < ρ) (_ : closedBall y (3 * ρ) ⊆ D)
    (_ : tsupport f ⊆ closedBall y ρ) {t : ℝ} (_ : t ∈ Icc (0 : ℝ) 1) (v₀ v : Xs D),
    ⇑(v₀ : L2G) =ᵐ[volume] grad (pulse_V (A 0) y ρ) →
    ⇑(v : L2G) =ᵐ[volume] grad (pulse_V (A t) y ρ) →
    ‖v - S t v₀‖ ≤ C * ρ ^ (-(7 / 2) : ℝ) * (CA * ∫ z, ‖f z‖) := by
  obtain ⟨C, hC, herr⟩ := pulse_errors
  refine ⟨2 * C, by positivity, ?_⟩
  intro CS D vel S N K h CA f A hCA hA y ρ hρ hD hf t ht v₀ v hv₀ hv
  set M := CA * ∫ z, ‖f z‖
  have hM : 0 ≤ M := mul_nonneg hCA (integral_nonneg fun _ => norm_nonneg _)
  let V : ℝ → E → E := fun s => pulse_V (pulse_B A s) y ρ
  have hVs : ∀ s, ContDiff ℝ ∞ (V s) := fun s => pulse_V_smooth (pulse_B_smooth hA s) y ρ
  have hVt : ∀ s, IsTestField D (V s) := fun s => pulse_V_test (pulse_B_smooth hA s) hρ hD
  have hBc : IsCompact (closedBall y (5 / 2 * ρ)) := isCompact_closedBall _ _
  have hV0 : ∀ s, ∀ x ∉ closedBall y (5 / 2 * ρ), V s x = 0 := fun s x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (pulse_V_support _ hρ h)
  have hG0 : ∀ s, ∀ x ∉ closedBall y (5 / 2 * ρ), grad (V s) x = 0 := fun s x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (pulse_V_support _ hρ (pulse_grad_support _ h))
  have hT0 : ∀ s, ∀ x ∉ closedBall y (5 / 2 * ρ), pulse_Vt A y ρ s x = 0 := fun s x hx =>
    image_eq_zero_of_notMem_tsupport fun h =>
      hx (pulse_trunc_support _ hρ (pulse_curl_support _ h))
  have hL0 : ∀ s, ∀ x ∉ closedBall y (5 / 2 * ρ), lap (V s) x = 0 := fun s x hx =>
    pulse_lap_off (hVs s) fun h => hx (pulse_V_support _ hρ h)
  have hR0 : ∀ s, ∀ x ∉ closedBall y (5 / 2 * ρ), pulse_Vt A y ρ s x - lap (V s) x = 0 :=
    fun s x hx => by rw [hT0 s x hx, hL0 s x hx, sub_zero]
  have hcs : ∀ {H : Type} [NormedAddCommGroup H] {u : E → H},
      (∀ x ∉ closedBall y (5 / 2 * ρ), u x = 0) → HasCompactSupport u := fun hu =>
    HasCompactSupport.intro hBc hu
  -- joint continuity
  have hVj : pulse_JC 2 V := pulse_V_JC hA y ρ 2
  have hTj : pulse_JC 0 (pulse_Vt A y ρ) := pulse_Vt_JC hA y ρ 0
  have hGj : pulse_JC 1 fun s => grad (V s) := pulse_JC_grad hVj
  have hLj : pulse_JC 0 fun s => lap (V s) := pulse_JC_lap hVs hVj
  have hRc : Continuous fun z : ℝ × E => pulse_Vt A y ρ z.1 z.2 - lap (V z.1) z.2 :=
    Continuous.sub hTj hLj
  have hslice : ∀ {H : Type} [NormedAddCommGroup H] {F : ℝ → E → H},
      (Continuous fun z : ℝ × E => F z.1 z.2) → ∀ s, Continuous (F s) :=
    fun hF s => hF.comp (continuous_const.prodMk continuous_id)
  -- the classes
  choose a ha using fun s => pulse_exists_L2 (hVs s).continuous (hcs (hV0 s))
  choose a' ha' using fun s => pulse_exists_L2 (hslice hTj s) (hcs (hT0 s))
  choose g hg using fun s => pulse_exists_L2
    (hslice (F := fun s x => pulse_Vt A y ρ s x - lap (V s) x) hRc s) (hcs (hR0 s))
  choose w hw using fun s => pulse_exists_Xs (hVt s)
  have hwc : ContinuousOn w (Icc 0 1) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact pulse_class_cont (pulse_JC_cont hGj) hBc hG0 (fun s _ => hw s)
  have hgc : ContinuousOn g (Icc 0 1) := pulse_class_cont hRc hBc hR0 (fun s _ => hg s)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (a' s) (Icc 0 1) s := fun s hs =>
    pulse_class_deriv (F := V) (F' := pulse_Vt A y ρ) hTj hBc hV0 hT0
      (fun r hr x => (pulse_V_deriv hA y ρ hr.1 x).mono Icc_subset_Ici_self)
      (fun r _ => ha r) (fun r _ => ha' r) hs
  have hduh := h.duhamel_smooth 1 V a a' g w zero_le_one (fun s _ => hVt s) (fun s _ => ha s) hder
    hgc (fun s _ => by filter_upwards [hg s, ha' s] with x h1 h2; rw [h1, h2]) hwc
    (fun s _ => hw s) t ht
  have hw0 : w 0 = v₀ := by
    refine Subtype.ext (Lp.ext ?_)
    have h1 := hw 0
    simp only [V, pulse_B_eq A le_rfl] at h1
    exact h1.trans hv₀.symm
  have hwt : w t = v := by
    refine Subtype.ext (Lp.ext ?_)
    have h1 := hw t
    simp only [V, pulse_B_eq A ht.1] at h1
    exact h1.trans hv.symm
  rw [hw0, hwt] at hduh
  rw [hduh, add_sub_cancel_left]
  have hgb : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ C * ρ ^ (-(7 / 2) : ℝ) * M := by
    intro s hs
    refine pulse_norm_of_eLpNorm (hg s) (by positivity) ?_
    exact (herr (pulse_B A s) y ρ M (pulse_B_smooth hA s) hρ hM fun x hx => by
      rw [pulse_B_eq A hs.1]; exact pulse_pot_dec hA hρ hf hs.1 hx).2.2
  refine (pulse_integral_bound h.N_norm ht.1 ht.2 (by positivity) hgb).trans (le_of_eq (by ring))

end NoSlip
