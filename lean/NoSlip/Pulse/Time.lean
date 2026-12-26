-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Time dependence in square integrable classes

A field that is jointly continuous and vanishes outside one compact set is a continuous path
of classes, and its pointwise time derivative is the derivative of that path.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ H] in
/-- The norm of a class that is bounded by `M` and vanishes off the set `B`. -/
theorem pulse_norm_le {B : Set E} (hB : MeasurableSet B) (hBv : volume B ≠ ⊤) (g : Lp H 2 (volume : Measure E))
    {u : E → H} (hg : ⇑g =ᵐ[volume] u) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ x, ‖u x‖ ≤ M)
    (h0 : ∀ x ∉ B, u x = 0) : ‖g‖ ≤ (volume B).toReal ^ (1 / 2 : ℝ) * M := by
  have h1 : eLpNorm u 2 volume ≤ volume B ^ (1 / 2 : ℝ) * ENNReal.ofReal M := by
    have : u = B.indicator u := by
      funext x
      by_cases hx : x ∈ B
      · simp [hx]
      · simp [hx, h0 x hx]
    have hm : AEStronglyMeasurable u (volume.restrict B) :=
      ((Lp.aestronglyMeasurable g).congr hg).restrict
    rw [this, eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet]
    refine (eLpNorm_le_of_ae_bound hm (Eventually.of_forall hu)).trans ?_
    simp
  rw [Lp.norm_def, eLpNorm_congr_ae hg]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [hBv]) (by simp)) h1).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_rpow]

omit [NormedSpace ℝ H] in
/-- A jointly continuous field is uniformly close to its value at one time on a compact set. -/
theorem pulse_unif {F : ℝ → E → H} (hF : Continuous fun z : ℝ × E => F z.1 z.2) {B : Set E}
    (hB : IsCompact B) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ B, ‖F s x - F t x‖ < ε := by
  have h : ∀ x ∈ B, ∀ᶠ z : E × ℝ in 𝓝 x ×ˢ 𝓝 t, ‖F z.2 z.1 - F t z.1‖ < ε := by
    intro x _
    have hc : Continuous fun z : E × ℝ => ‖F z.2 z.1 - F t z.1‖ :=
      ((hF.comp (continuous_snd.prodMk continuous_fst)).sub
        (hF.comp (continuous_const.prodMk continuous_fst))).norm
    have := hc.tendsto (x, t)
    simp only [sub_self, norm_zero] at this
    rw [nhds_prod_eq] at this
    exact this.eventually (gt_mem_nhds hε)
  refine hB.eventually_forall_of_forall_eventually (P := fun s x => ‖F s x - F t x‖ < ε)
    fun x hx => ?_
  rw [nhds_prod_eq, eventually_swap_iff]
  exact h x hx

omit [NormedSpace ℝ H] in
/-- A jointly continuous field with one compact support is a continuous path of classes. -/
theorem pulse_class_cont {F : ℝ → E → H} (hF : Continuous fun z : ℝ × E => F z.1 z.2) {B : Set E}
    (hB : IsCompact B) (h0 : ∀ s, ∀ x ∉ B, F s x = 0) {I : Set ℝ}
    {a : ℝ → Lp H 2 (volume : Measure E)} (ha : ∀ s ∈ I, ⇑(a s) =ᵐ[volume] F s) :
    ContinuousOn a I := by
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set K : ℝ := (volume B).toReal ^ (1 / 2 : ℝ)
  have hK : 0 ≤ K := by positivity
  have hd : 0 < ε / (K + 1) := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (pulse_unif hF hB t hd)
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have h1 : ⇑(a s - a t) =ᵐ[volume] fun x => F s x - F t x := by
    filter_upwards [Lp.coeFn_sub (a s) (a t), ha s hs, ha t ht] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [dist_eq_norm]
  refine (pulse_norm_le hB.measurableSet hB.measure_lt_top.ne _ h1 hd.le (fun x => ?_)
    fun x hx => by simp [h0 _ x hx]).trans_lt ?_
  · by_cases hx : x ∈ B
    · exact (h hst x hx).le
    · simp [h0 _ x hx, hd.le]
  · calc K * (ε / (K + 1)) < (K + 1) * (ε / (K + 1)) := by gcongr; linarith
      _ = ε := by field_simp

/-- The pointwise time derivative is the derivative of the path of classes. -/
theorem pulse_class_deriv {F F' : ℝ → E → H} (hF' : Continuous fun z : ℝ × E => F' z.1 z.2)
    {B : Set E} (hB : IsCompact B) (h0 : ∀ s, ∀ x ∉ B, F s x = 0) (h0' : ∀ s, ∀ x ∉ B, F' s x = 0)
    {b : ℝ} (hd : ∀ s ∈ Icc 0 b, ∀ x, HasDerivWithinAt (fun r => F r x) (F' s x) (Icc 0 b) s)
    {a a' : ℝ → Lp H 2 (volume : Measure E)} (ha : ∀ s ∈ Icc 0 b, ⇑(a s) =ᵐ[volume] F s)
    (ha' : ∀ s ∈ Icc 0 b, ⇑(a' s) =ᵐ[volume] F' s) {t : ℝ} (ht : t ∈ Icc 0 b) :
    HasDerivWithinAt a (a' t) (Icc 0 b) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set K : ℝ := (volume B).toReal ^ (1 / 2 : ℝ)
  have hK : 0 ≤ K := by positivity
  have hd' : 0 < ε / (K + 1) := by positivity
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (pulse_unif hF' hB t hd')
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hsδ hs
  have h1 : ⇑(a s - a t - (s - t) • a' t) =ᵐ[volume] fun x => F s x - F t x - (s - t) • F' t x := by
    filter_upwards [Lp.coeFn_sub (a s - a t) ((s - t) • a' t), Lp.coeFn_sub (a s) (a t),
      Lp.coeFn_smul (s - t) (a' t), ha s hs, ha t ht, ha' t ht] with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, Pi.smul_apply, h4, h5, h6]
  have h2 : ∀ x, ‖F s x - F t x - (s - t) • F' t x‖ ≤ ε / (K + 1) * ‖s - t‖ := by
    intro x
    by_cases hx : x ∈ B
    · have hsub : uIcc t s ⊆ Icc 0 b := by
        exact uIcc_subset_Icc ht hs
      have hder : ∀ r ∈ uIcc t s, HasDerivWithinAt (fun r => F r x - r • F' t x)
          (F' r x - F' t x) (uIcc t s) r := by
        intro r hr
        have h4 : HasDerivWithinAt (fun r : ℝ => r • F' t x) (F' t x) (uIcc t s) r := by
          simpa using ((hasDerivAt_id r).smul_const (F' t x)).hasDerivWithinAt (s := uIcc t s)
        exact ((hd r (hsub hr) x).mono hsub).sub h4
      have hbd : ∀ r ∈ uIcc t s, ‖F' r x - F' t x‖ ≤ ε / (K + 1) := by
        intro r hr
        refine (h ?_ x hx).le
        have h3 : |r - t| ≤ |s - t| := abs_sub_left_of_mem_uIcc hr
        rw [Real.dist_eq]
        exact h3.trans_lt (by simpa [Real.dist_eq] using hsδ)
      have := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
        left_mem_uIcc right_mem_uIcc
      refine le_trans (le_of_eq ?_) this
      congr 1
      module
    · simp only [h0 _ x hx, h0' _ x hx]
      simp
      positivity
  refine (pulse_norm_le hB.measurableSet hB.measure_lt_top.ne _ h1 (by positivity) h2
    fun x hx => by simp [h0 _ x hx, h0' _ x hx]).trans ?_
  calc K * (ε / (K + 1) * ‖s - t‖) ≤ (K + 1) * (ε / (K + 1) * ‖s - t‖) := by gcongr; linarith
      _ = ε * ‖s - t‖ := by field_simp

end NoSlip
