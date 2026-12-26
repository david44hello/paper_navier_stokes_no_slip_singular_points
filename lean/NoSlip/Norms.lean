-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Norms.Gagliardo
public import NoSlip.Norms.Scaled

/-!
# The size of the change of the initial velocity (Section 5)

The interpolation bound for the fractional Sobolev norm and the scaling of the norms.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- A `C¹` field with compact support and vanishing `L²` norm or gradient norm is zero. -/
lemma norms_eq_zero {f : E → E} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (h : eLpNorm f 2 volume = 0 ∨ eLpNorm (grad f) 2 volume = 0) : f = 0 := by
  rcases h with h | h
  · rw [eLpNorm_eq_zero_iff two_ne_zero] at h
    exact (hf.continuous.ae_eq_iff_eq volume continuous_const).1 h
  · have hgc := norms_continuous_grad hf
    rw [eLpNorm_eq_zero_iff two_ne_zero] at h
    have hg : grad f = 0 := (hgc.ae_eq_iff_eq volume continuous_const).1 h
    have hd : ∀ x, fderiv ℝ f x = 0 := fun x => by
      ext1 v
      have h1 := norms_fderiv_apply_le f x v
      rw [hg] at h1
      simpa using h1
    have hconst := is_const_of_fderiv_eq_zero (hf.differentiable one_ne_zero) hd
    obtain ⟨z, hz⟩ : ∃ z, z ∉ tsupport f := by
      by_contra hcon
      push Not at hcon
      exact noncompact_univ E (by
        rw [← eq_univ_of_forall hcon]
        exact hc)
    funext x
    rw [hconst x z, image_eq_zero_of_notMem_tsupport hz, Pi.zero_apply]

/-- The interpolation bound with the explicit constant, for `0 < s < 1`. -/
lemma norms_sobolevNorm_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {f : E → E}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (Ω : Set E) :
    sobolevNorm s Ω f ≤ ((1 + (norms_const s ^ (1 / 2 : ℝ)).toNNReal : ℝ≥0) : ℝ≥0∞) *
      ((∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        + ((∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ (1 - s) * gradNorm f ^ s) := by
  have hgc := norms_continuous_grad hf
  have hfm : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hgm : MemLp (grad f) 2 volume :=
    hgc.memLp_of_hasCompactSupport (norms_hasCompactSupport_grad hc)
  by_cases hz : eLpNorm f 2 volume = 0 ∨ eLpNorm (grad f) 2 volume = 0
  · have hf0 := norms_eq_zero hf hc hz
    have : sobolevNorm s Ω f = 0 := by
      subst hf0
      simp [sobolevNorm, sobolevSq]
    rw [this]
    exact zero_le
  push Not at hz
  have hKt : norms_const s ^ (1 / 2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (norms_const_lt_top hs0 hs1).ne).ne
  have ea := norms_sqrt_eq hfm.aestronglyMeasurable
  have eb := norms_sqrt_eq hgm.aestronglyMeasurable
  set a : ℝ := (eLpNorm f 2 volume).toReal with ha
  set b : ℝ := (eLpNorm (grad f) 2 volume).toReal with hb
  have ha0 : 0 < a := ENNReal.toReal_pos hz.1 hfm.eLpNorm_ne_top
  have hb0 : 0 < b := ENNReal.toReal_pos hz.2 hgm.eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hfm.eLpNorm_ne_top, ← ha] at ea
  rw [← ENNReal.ofReal_toReal hgm.eLpNorm_ne_top, ← hb] at eb
  have sq : ∀ {I : ℝ≥0∞} {c : ℝ}, 0 < c → I ^ (1 / 2 : ℝ) = ENNReal.ofReal c →
      I = ENNReal.ofReal (c ^ 2) := by
    intro I c hc0 h
    rw [ENNReal.ofReal_pow hc0.le, ← h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  have hG : sobolevSq s Ω f ≤ ENNReal.ofReal (a ^ 2)
      + ENNReal.ofReal (a ^ (2 - 2 * s) * b ^ (2 * s)) * norms_const s := by
    rw [sobolevSq, ite_eq_right hs0.ne']
    refine add_le_add ((setLIntegral_le_lintegral _ _).trans (sq ha0 ea).le) ?_
    refine le_trans ?_ (norms_gagliardo_le hf ha0 hb0 (sq ha0 ea).le (sq hb0 eb).le)
    exact (setLIntegral_le_lintegral _ _).trans
      (lintegral_mono fun x => setLIntegral_le_lintegral _ _)
  have e1 : ENNReal.ofReal (a ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal a := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq ha0.le]
  have e2 : ENNReal.ofReal (a ^ (2 - 2 * s) * b ^ (2 * s)) ^ (1 / 2 : ℝ)
      = ENNReal.ofReal a ^ (1 - s) * ENNReal.ofReal b ^ s := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_rpow_of_pos ha0, ENNReal.ofReal_rpow_of_pos hb0,
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul ha0.le, ← Real.rpow_mul hb0.le]
    congr 3 <;> ring
  rw [ea, gradNorm, eb, sobolevNorm]
  calc sobolevSq s Ω f ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (a ^ 2)
        + ENNReal.ofReal (a ^ (2 - 2 * s) * b ^ (2 * s)) * norms_const s) ^ (1 / 2 : ℝ) := by
        gcongr
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal a ^ (1 - s) * ENNReal.ofReal b ^ s
        * norms_const s ^ (1 / 2 : ℝ) := by
        refine (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans ?_
        rw [e1, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2]
    _ ≤ _ := by
        rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal hKt, mul_add, add_mul,
          one_mul, mul_comm (ENNReal.ofReal a ^ (1 - s) * ENNReal.ofReal b ^ s)]
        gcongr
        · exact le_self_add
        · exact le_add_self

/-- Interpolation between the `L²` norm and the gradient norm, for `0 ≤ s < 1`. -/
theorem sobolevNorm_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) : ∃ C : ℝ≥0, ∀ (Ω : Set E) (f : E → E),
    ContDiff ℝ 1 f → HasCompactSupport f →
    sobolevNorm s Ω f ≤ C * ((∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
      + ((∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ (1 - s) * gradNorm f ^ s) := by
  rcases hs.eq_or_lt with rfl | hs0
  · refine ⟨1, fun Ω f _ _ => ?_⟩
    simp only [sobolevNorm, sobolevSq, ite_true, add_zero, ENNReal.coe_one, one_mul]
    refine le_trans ?_ le_self_add
    gcongr
    exact Measure.restrict_le_self
  have hK := norms_const_lt_top hs0 hs1
  refine ⟨1 + (norms_const s ^ (1 / 2 : ℝ)).toNNReal, fun Ω f hf hc => ?_⟩
  exact norms_sobolevNorm_le hs0 hs1 hf hc Ω

/-- Rates of the two families of norms for sums of dilated fields from a bounded family. The
fractional norms contain the square integral, so their rate needs a length at most one. -/
theorem change_bounds {N : ℕ} {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A) :
    (∀ q, 1 ≤ q → ∃ C : ℝ, ∀ (Ω : Set E) (ν l : ℝ) (e : Fin N → E → E) (y : Fin N → E), 0 < ν →
      0 < l → (∀ j, ContDiff ℝ 1 (e j) ∧ tsupport (e j) ⊆ closedBall 0 R ∧
        ∀ x, ‖e j x‖ ≤ A ∧ ‖grad (e j) x‖ ≤ A) →
      eLpNorm (fun x => (ν / l) • ∑ j, e j (l⁻¹ • x - y j)) (ENNReal.ofReal q) (volume.restrict Ω)
        ≤ ENNReal.ofReal (C * ν * l ^ (3 / q - 1))) ∧
      ∀ s, 0 ≤ s → s < 1 / 2 → ∃ C : ℝ, ∀ (Ω : Set E) (ν l : ℝ) (e : Fin N → E → E)
        (y : Fin N → E), 0 < ν → 0 < l → l ≤ 1 → (∀ j, ContDiff ℝ 1 (e j) ∧
          tsupport (e j) ⊆ closedBall 0 R ∧ ∀ x, ‖e j x‖ ≤ A ∧ ‖grad (e j) x‖ ≤ A) →
        sobolevNorm s Ω (fun x => (ν / l) • ∑ j, e j (l⁻¹ • x - y j))
          ≤ ENNReal.ofReal (C * ν * l ^ (1 / 2 - s)) := by
  have hV := norms_vol_nonneg N hR
  constructor
  · intro q hq
    refine ⟨norms_vol N R ^ (1 / q) * (N * A), fun Ω ν l e y hν hl he => ?_⟩
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (norms_eLpNorm_scaled_le (g := norms_field ν l e y) hR hl hq y
      (norms_field_contDiff fun j => (he j).1).continuous
      (fun x hx => norms_field_eq_zero hl (fun j => (he j).2.1) hx)
      (norms_field_norm_le hν hl fun j x => ((he j).2.2 x).1)).trans (le_of_eq ?_)
    rw [Real.rpow_sub hl, Real.rpow_one]
    congr 1
    ring
  · intro s hs hs2
    obtain ⟨C, hC⟩ := sobolevNorm_le hs (by linarith : s < 1)
    set D : ℝ := norms_vol N R ^ (1 / 2 : ℝ) * (N * A) with hD
    have hD0 : 0 ≤ D := by positivity
    refine ⟨C * (2 * D), fun Ω ν l e y hν hl hl1 he => ?_⟩
    have hcd : ContDiff ℝ 1 (norms_field ν l e y) := norms_field_contDiff fun j => (he j).1
    have hgc := norms_continuous_grad hcd
    have h1 := hC Ω (norms_field ν l e y) hcd
      (norms_field_hasCompactSupport hl fun j => (he j).2.1)
    rw [gradNorm, norms_sqrt_eq hcd.continuous.aestronglyMeasurable,
      norms_sqrt_eq hgc.aestronglyMeasurable] at h1
    have ha : eLpNorm (norms_field ν l e y) 2 volume
        ≤ ENNReal.ofReal (D * ν * l ^ (1 / 2 : ℝ)) := by
      have h2 := norms_eLpNorm_scaled_le (g := norms_field ν l e y) hR hl one_le_two y
        hcd.continuous (fun x hx => norms_field_eq_zero hl (fun j => (he j).2.1) hx)
        (norms_field_norm_le hν hl fun j x => ((he j).2.2 x).1)
      rw [ENNReal.ofReal_ofNat] at h2
      refine h2.trans (le_of_eq ?_)
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hl, Real.rpow_one, hD]
      congr 1
      field_simp
    have hb : eLpNorm (grad (norms_field ν l e y)) 2 volume
        ≤ ENNReal.ofReal (D * ν * l ^ (-(1 / 2) : ℝ)) := by
      have h2 := norms_eLpNorm_scaled_le (g := grad (norms_field ν l e y)) hR hl one_le_two y
        hgc (fun x hx => norms_field_grad_eq_zero hl (fun j => (he j).1)
          (fun j => (he j).2.1) hx)
        (norms_field_grad_norm_le hν hl (fun j => (he j).1) fun j x => ((he j).2.2 x).2)
      rw [ENNReal.ofReal_ofNat] at h2
      refine h2.trans (le_of_eq ?_)
      rw [show (3 / 2 : ℝ) = -(1 / 2) + 1 + 1 by norm_num, Real.rpow_add hl, Real.rpow_add hl,
        Real.rpow_one, hD]
      congr 1
      field_simp
    refine h1.trans ?_
    have h3 : (D * ν * l ^ (1 / 2 : ℝ)) ^ (1 - s) * (D * ν * l ^ (-(1 / 2) : ℝ)) ^ s
        = D * ν * l ^ (1 / 2 - s) := by
      have hDν : 0 ≤ D * ν := by positivity
      rw [Real.mul_rpow hDν (by positivity), Real.mul_rpow hDν (by positivity),
        mul_mul_mul_comm, ← Real.rpow_add_of_nonneg hDν (by linarith) hs, sub_add_cancel,
        Real.rpow_one, ← Real.rpow_mul hl.le, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
      congr 2
      ring
    have h4 : l ^ (1 / 2 : ℝ) ≤ l ^ (1 / 2 - s) :=
      Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith)
    calc (C : ℝ≥0∞) * (eLpNorm (norms_field ν l e y) 2 volume
          + eLpNorm (norms_field ν l e y) 2 volume ^ (1 - s)
            * eLpNorm (grad (norms_field ν l e y)) 2 volume ^ s)
        ≤ C * (ENNReal.ofReal (D * ν * l ^ (1 / 2 : ℝ))
          + ENNReal.ofReal (D * ν * l ^ (1 / 2 : ℝ)) ^ (1 - s)
            * ENNReal.ofReal (D * ν * l ^ (-(1 / 2) : ℝ)) ^ s) := by
          have : 0 ≤ 1 - s := by linarith
          gcongr
      _ = C * ENNReal.ofReal (D * ν * l ^ (1 / 2 : ℝ) + D * ν * l ^ (1 / 2 - s)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hs,
            ← ENNReal.ofReal_mul (by positivity), h3,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (C * (2 * D) * ν * l ^ (1 / 2 - s)) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h5 : D * ν * l ^ (1 / 2 : ℝ) ≤ D * ν * l ^ (1 / 2 - s) := by gcongr
          calc (C : ℝ) * (D * ν * l ^ (1 / 2 : ℝ) + D * ν * l ^ (1 / 2 - s))
              ≤ C * (D * ν * l ^ (1 / 2 - s) + D * ν * l ^ (1 / 2 - s)) := by gcongr
            _ = _ := by ring

end NoSlip
