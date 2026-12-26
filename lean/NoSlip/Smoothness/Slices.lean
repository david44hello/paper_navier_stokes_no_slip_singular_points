-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pressure

/-!
# Time slices of fields with compact support in space and time

A continuous field with compact support in space and time is a continuous path in every
Lebesgue space, and a smooth one is a differentiable path. Products with a field that is only
defined on an open set, and pairings of Lebesgue spaces with conjugate exponents.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The product of a field that is continuous on an open set and a field supported there is
continuous. -/
theorem smoothness_continuous_bilin {X F₁ F₂ W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set X} (hO : IsOpen O) {f : X → F₁} {g : X → F₂}
    (B : F₁ →L[ℝ] F₂ →L[ℝ] W) (hf : ContinuousOn f O) (hg : Continuous g)
    (hgO : tsupport g ⊆ O) : Continuous fun x => B (f x) (g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport g
  · exact (B.continuous.continuousAt.comp (hf.continuousAt (hO.mem_nhds (hgO hx)))).clm_apply
      hg.continuousAt
  · have h0 : (fun x => B (f x) (g x)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, map_zero]
    exact continuousAt_const.congr h0.symm

/-- The product of a field that is continuous on an open set and a field with compact support
there is integrable. -/
theorem smoothness_integrable_bilin {F₁ F₂ W : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set E} (hO : IsOpen O) {f : E → F₁} {g : E → F₂}
    (B : F₁ →L[ℝ] F₂ →L[ℝ] W) (hf : ContinuousOn f O) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgO : tsupport g ⊆ O) :
    Integrable (fun x => B (f x) (g x)) volume := by
  refine (smoothness_continuous_bilin hO B hf hg hgO).integrable_of_hasCompactSupport ?_
  refine hgc.mono fun x hx => ?_
  intro h0
  apply hx
  simp [h0]

omit [NormedSpace ℝ F] in
/-- One bounded set contains the supports of all time slices. -/
theorem smoothness_slice_compact {ψ : ℝ × E → F} (hc : HasCompactSupport ψ) :
    ∃ K : Set E, IsCompact K ∧ ∀ t x, x ∉ K → ψ (t, x) = 0 := by
  refine ⟨Prod.snd '' tsupport ψ, hc.isCompact.image continuous_snd, fun t x hx => ?_⟩
  by_contra h
  exact hx ⟨(t, x), subset_tsupport _ h, rfl⟩

omit [NormedSpace ℝ F] in
/-- A time slice of a continuous field with compact support has compact support. -/
theorem smoothness_slice_hasCompactSupport {ψ : ℝ × E → F} (hc : HasCompactSupport ψ) (t : ℝ) :
    HasCompactSupport fun x => ψ (t, x) := by
  obtain ⟨K, hK, h0⟩ := smoothness_slice_compact hc
  exact HasCompactSupport.intro hK fun x hx => h0 t x hx

/-- Time slices are in every Lebesgue space. -/
theorem smoothness_slice_memLp (p : ℝ≥0∞) {ψ : ℝ × E → F} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (t : ℝ) : MemLp (fun x => ψ (t, x)) p (volume : Measure E) :=
  (hψ.comp (by fun_prop : Continuous fun x : E => (t, x))).memLp_of_hasCompactSupport
    (smoothness_slice_hasCompactSupport hc t)

/-- The time slice as an element of a Lebesgue space. -/
def smoothness_slice (p : ℝ≥0∞) {ψ : ℝ × E → F} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (t : ℝ) : Lp F p (volume : Measure E) :=
  (smoothness_slice_memLp p hψ hc t).toLp

theorem smoothness_slice_coe (p : ℝ≥0∞) {ψ : ℝ × E → F} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) (t : ℝ) :
    ⇑(smoothness_slice p hψ hc t) =ᵐ[volume] fun x => ψ (t, x) :=
  MemLp.coeFn_toLp _

omit [NormedSpace ℝ F] in
/-- The norm of a class that is bounded by `ε` and vanishes off a compact set. -/
theorem smoothness_norm_le (p : ℝ≥0∞) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp F p (volume : Measure E)) (ε : ℝ), 0 ≤ ε →
      (∀ᵐ x ∂(volume : Measure E), ‖f x‖ ≤ ε) → (∀ᵐ x ∂(volume : Measure E), x ∉ K → f x = 0) →
      ‖f‖ ≤ C * ε := by
  have hfin : (volume : Measure E) K < ⊤ := hK.measure_lt_top
  refine ⟨((volume : Measure E) K ^ p.toReal⁻¹).toReal, ENNReal.toReal_nonneg,
    fun f ε hε hb h0 => ?_⟩
  have h1 : ⇑f =ᵐ[volume] K.indicator ⇑f := by
    filter_upwards [h0] with x hx
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK]
    · rw [indicator_of_notMem hxK, hx hxK]
  have h2 : eLpNorm (⇑f) p volume ≤ (volume : Measure E) K ^ p.toReal⁻¹ * ENNReal.ofReal ε := by
    rw [eLpNorm_congr_ae h1,
      eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet]
    refine (eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable f).restrict
      (ae_restrict_of_ae hb)).trans ?_
    rw [Measure.restrict_apply_univ]
  rw [Lp.norm_def]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (inv_nonneg.2 ENNReal.toReal_nonneg) hfin.ne) ENNReal.ofReal_ne_top) h2).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε]

/-- The time slices are a continuous path. -/
theorem smoothness_slice_continuous (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ : ℝ × E → F} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : Continuous (smoothness_slice p hψ hc) := by
  obtain ⟨K, hK, h0⟩ := smoothness_slice_compact hc
  obtain ⟨C, hC, hle⟩ := smoothness_norm_le (F := F) p hK
  have huc : UniformContinuous ψ := hc.uniformContinuous_of_continuous hψ
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 huc (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun s hs => ?_⟩
  rw [dist_eq_norm]
  have h1 : ‖smoothness_slice p hψ hc s - smoothness_slice p hψ hc t‖ ≤ C * (ε / (C + 1)) := by
    refine hle _ _ (by positivity) ?_ ?_
    · filter_upwards [Lp.coeFn_sub (smoothness_slice p hψ hc s) (smoothness_slice p hψ hc t),
        smoothness_slice_coe p hψ hc s, smoothness_slice_coe p hψ hc t] with x hx h1 h2
      rw [hx, Pi.sub_apply, h1, h2, ← dist_eq_norm]
      refine (hd ?_).le
      rw [Prod.dist_eq, dist_self]
      exact max_lt hs hδ
    · filter_upwards [Lp.coeFn_sub (smoothness_slice p hψ hc s) (smoothness_slice p hψ hc t),
        smoothness_slice_coe p hψ hc s, smoothness_slice_coe p hψ hc t] with x hx h1 h2 hxK
      rw [hx, Pi.sub_apply, h1, h2, h0 s x hxK, h0 t x hxK, sub_zero]
  refine h1.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- The time slices of a field with a continuous time derivative are a differentiable path. -/
theorem smoothness_slice_hasDerivAt (p : ℝ≥0∞) [Fact (1 ≤ p)] {ψ ψ' : ℝ × E → F}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hψ' : Continuous ψ')
    (hc' : HasCompactSupport ψ')
    (hd : ∀ t x, HasDerivAt (fun s => ψ (s, x)) (ψ' (t, x)) t) (t : ℝ) :
    HasDerivAt (smoothness_slice p hψ hc) (smoothness_slice p hψ' hc' t) t := by
  obtain ⟨K₁, hK₁, h₁⟩ := smoothness_slice_compact hc
  obtain ⟨K₂, hK₂, h₂⟩ := smoothness_slice_compact hc'
  obtain ⟨C, hC, hle⟩ := smoothness_norm_le (F := F) p (hK₁.union hK₂)
  have huc : UniformContinuous ψ' := hc'.uniformContinuous_of_continuous hψ'
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdl⟩ := Metric.uniformContinuous_iff.1 huc (ε / (C + 1)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  have key : ∀ x, ‖ψ (s, x) - ψ (t, x) - (s - t) • ψ' (t, x)‖ ≤ ε / (C + 1) * ‖s - t‖ := by
    intro x
    have h := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => ψ (r, x) - r • ψ' (t, x)) (f' := fun r => ψ' (r, x) - ψ' (t, x))
      (C := ε / (C + 1)) (x := t) (y := s)
      (fun r _ => by
        have h3 := (hd r x).sub ((hasDerivAt_id r).smul_const (ψ' (t, x)))
        rw [one_smul] at h3
        exact h3.hasDerivWithinAt)
      (fun r hr => by
        rw [← dist_eq_norm]
        refine (hdl ?_).le
        rw [Prod.dist_eq, dist_self]
        exact max_lt hr hδ) (mem_ball_self hδ) hs
    convert h using 2
    rw [sub_smul]; abel
  have h1 : ‖smoothness_slice p hψ hc s - smoothness_slice p hψ hc t
      - (s - t) • smoothness_slice p hψ' hc' t‖ ≤ C * (ε / (C + 1) * ‖s - t‖) := by
    have hae : ⇑(smoothness_slice p hψ hc s - smoothness_slice p hψ hc t
        - (s - t) • smoothness_slice p hψ' hc' t) =ᵐ[volume]
        fun x => ψ (s, x) - ψ (t, x) - (s - t) • ψ' (t, x) := by
      filter_upwards [Lp.coeFn_sub (smoothness_slice p hψ hc s - smoothness_slice p hψ hc t)
          ((s - t) • smoothness_slice p hψ' hc' t),
        Lp.coeFn_sub (smoothness_slice p hψ hc s) (smoothness_slice p hψ hc t),
        Lp.coeFn_smul (s - t) (smoothness_slice p hψ' hc' t),
        smoothness_slice_coe p hψ hc s, smoothness_slice_coe p hψ hc t,
        smoothness_slice_coe p hψ' hc' t] with x a1 a2 a3 a4 a5 a6
      rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a3, Pi.smul_apply, a4, a5, a6]
    refine hle _ _ (by positivity) ?_ ?_
    · filter_upwards [hae] with x hx
      rw [hx]; exact key x
    · filter_upwards [hae] with x hx hxK
      rw [mem_union, not_or] at hxK
      rw [hx, h₁ s x hxK.1, h₁ t x hxK.1, h₂ t x hxK.2, smul_zero, sub_zero, sub_zero]
  refine h1.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end NoSlip
