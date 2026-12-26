-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Interior.Levels

/-!
# Bounds up to the final time for the localized antisymmetric derivatives

The two energy estimates are closed by a Gronwall argument. The rate of the second one
contains the dissipation of the first one, which has a bounded antiderivative.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The antiderivative of the rate `(1-t)^(-4β)`. -/
def interior_prim (β t : ℝ) : ℝ := -((1 - t) ^ (1 - 4 * β) / (1 - 4 * β))

lemma interior_prim_hasDerivAt {β t : ℝ} (hβ : β < 1 / 4) (ht : t < 1) :
    HasDerivAt (interior_prim β) (((1 - t) ^ (-(2 * β))) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h0 : 0 < 1 - t := by linarith
  have e0 : 1 - 4 * β ≠ 0 := by linarith
  have h2 := ((h1.rpow_const (p := 1 - 4 * β) (Or.inl h0.ne')).div_const (1 - 4 * β)).neg
  refine h2.congr_deriv ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  have : (1 - 4 * β - 1) = -(2 * β) * ((2 : ℕ) : ℝ) := by push_cast; ring
  rw [this]
  field_simp

lemma interior_prim_bound {β t : ℝ} (hβ : β < 1 / 4) (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    |interior_prim β t| ≤ 1 / (1 - 4 * β) := by
  have h0 : 0 < 1 - t := by linarith [ht.2]
  have e0 : 0 < 1 - 4 * β := by linarith
  rw [interior_prim, abs_neg, abs_of_nonneg (by positivity)]
  gcongr
  exact Real.rpow_le_one h0.le (by linarith [ht.1]) e0.le

variable {U : Fin 3 → ℝ → E → ℝ} {P : ℝ → E → ℝ} {K : Set E} {y : E} {R : ℝ}

/-- The localized antisymmetric derivatives stay bounded in `L⁴`. -/
lemma interior_Flow.four_bounded (h : interior_Flow U P K y R) {χ θ : E → ℝ} {C C' B β : ℝ}
    (hc : interior_Cutoff θ (fun _ => 1) C y R) (hc' : interior_Cutoff χ θ C' y R) (hB : 0 < B)
    (hβ : 0 ≤ β) (hβ1 : β < 1 / 4)
    (h6 : ∀ t ∈ Ico (1 / 2 : ℝ) 1, ∀ l, ∫ x, U l t x ^ 6 ≤ (B * (1 - t) ^ (-(2 * β))) ^ 3)
    (h2 : ∀ t ∈ Ico (1 / 2 : ℝ) 1, interior_Y U (fun _ => 1) 2 t ≤ B * (1 - t) ^ (-(2 * β))) :
    ∃ M, ∀ t ∈ Ico (1 / 2 : ℝ) 1, interior_Y U χ 4 t ≤ M := by
  obtain ⟨S, hS, hSob⟩ := interior_sobolev
  obtain ⟨C₀, hC₀, H₀⟩ := h.level_two hS hSob hc hB
  obtain ⟨C₂, hC₂, H₂⟩ := h.level_four hS hSob hc' hB
  have hI : ∀ t ∈ Ico (1 / 2 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hg : ∀ t ∈ Ico (1 / 2 : ℝ) 1, 1 ≤ (1 - t) ^ (-(2 * β)) := fun t ht =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [ht.2]) (by linarith [ht.1])
      (by linarith)
  have K₀ : ∀ t, ∃ D, t ∈ Ico (1 / 2 : ℝ) 1 → HasDerivAt (interior_Y U θ 2) D t ∧
      D + 1 / 2 * interior_Z U θ t
        ≤ C₀ * ((1 - t) ^ (-(2 * β))) ^ 2 * (interior_Y U θ 2 t + 1) := by
    intro t
    by_cases ht : t ∈ Ico (1 / 2 : ℝ) 1
    · obtain ⟨D, hD⟩ := H₀ t (hI t ht) _ (hg t ht) (h6 t ht) (h2 t ht)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h ht⟩
  have K₂ : ∀ t, ∃ D, t ∈ Ico (1 / 2 : ℝ) 1 → HasDerivAt (interior_Y U χ 4) D t ∧
      D ≤ C₂ * (((1 - t) ^ (-(2 * β))) ^ 2 * interior_Y U χ 4 t
        + interior_Z U θ t * (1 + interior_Y U θ 2 t + interior_Y U χ 4 t)) := by
    intro t
    by_cases ht : t ∈ Ico (1 / 2 : ℝ) 1
    · obtain ⟨D, hD⟩ := H₂ t (hI t ht) _ (hg t ht) (h6 t ht)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose D₀ hD₀ using K₀
  choose D₂ hD₂ using K₂
  have Y0 : ∀ t, 0 ≤ interior_Y U θ 2 t := fun t => interior_Y_nonneg (by decide) t
  have Y2 : ∀ t, 0 ≤ interior_Y U χ 4 t := fun t => interior_Y_nonneg (by decide) t
  have Z0 : ∀ t, 0 ≤ interior_Z U θ t := fun t => interior_Z_nonneg θ t
  have e0 : 0 < 1 - 4 * β := by linarith
  -- the first level
  set M₁ := (interior_Y U θ 2 (1 / 2) + 1) * Real.exp (2 * (C₀ * (1 / (1 - 4 * β)))) with hM₁
  have L₁ : ∀ t ∈ Ico (1 / 2 : ℝ) 1, interior_Y U θ 2 t + 1 ≤ M₁ := by
    refine interior_gronwall (Y' := D₀) (K := fun t => C₀ * interior_prim β t)
      (K' := fun t => C₀ * ((1 - t) ^ (-(2 * β))) ^ 2) (fun t ht => (hD₀ t ht).1)
      (fun t ht => (interior_prim_hasDerivAt hβ1 ht.2).const_mul C₀) (fun t ht => ?_)
      (fun t ht => ?_) (Y0 _)
    · linarith [(hD₀ t ht).2, Z0 t]
    · rw [abs_mul, abs_of_pos hC₀]
      gcongr
      exact interior_prim_bound hβ1 ht
  have M1 : 1 ≤ M₁ := by
    have := L₁ (1 / 2) ⟨le_rfl, by norm_num⟩
    linarith [Y0 (1 / 2)]
  -- the second level
  refine ⟨(interior_Y U χ 4 (1 / 2) + 1) * Real.exp (2 * (C₂ * (1 / (1 - 4 * β)
    + 2 * M₁ * (C₀ * M₁ * (1 / (1 - 4 * β)) + M₁)))), fun t ht => ?_⟩
  have key := interior_gronwall (Y := interior_Y U χ 4) (Y' := D₂)
    (K := fun t => C₂ * (interior_prim β t
      + 2 * M₁ * (C₀ * M₁ * interior_prim β t - interior_Y U θ 2 t)))
    (K' := fun t => C₂ * (((1 - t) ^ (-(2 * β))) ^ 2
      + 2 * M₁ * (C₀ * M₁ * ((1 - t) ^ (-(2 * β))) ^ 2 - D₀ t)))
    (B := C₂ * (1 / (1 - 4 * β) + 2 * M₁ * (C₀ * M₁ * (1 / (1 - 4 * β)) + M₁)))
    (a := 1 / 2) (fun t ht => (hD₂ t ht).1) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    (Y2 _) t ht
  · linarith
  · have hp := interior_prim_hasDerivAt hβ1 ht.2
    exact (hp.add (((hp.const_mul (C₀ * M₁)).sub (hD₀ t ht).1).const_mul (2 * M₁))).const_mul C₂
  · refine (hD₂ t ht).2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₂.le
    set g := ((1 - t) ^ (-(2 * β))) ^ 2 with hgdef
    have g0 : 0 ≤ g := by positivity
    have hz : interior_Z U θ t ≤ 2 * (C₀ * M₁ * g - D₀ t) := by
      have h1 := (hD₀ t ht).2
      have h2 : C₀ * g * (interior_Y U θ 2 t + 1) ≤ C₀ * g * M₁ := by
        gcongr
        exact L₁ t ht
      linarith
    have h3 : 1 + interior_Y U θ 2 t + interior_Y U χ 4 t ≤ M₁ * (interior_Y U χ 4 t + 1) := by
      nlinarith [L₁ t ht, Y2 t, mul_nonneg (sub_nonneg.mpr M1) (Y2 t)]
    have h4 : 0 ≤ M₁ * (interior_Y U χ 4 t + 1) := by have := Y2 t; positivity
    calc _ ≤ g * (interior_Y U χ 4 t + 1)
          + 2 * (C₀ * M₁ * g - D₀ t) * (M₁ * (interior_Y U χ 4 t + 1)) := by
          refine add_le_add (by nlinarith) ?_
          exact mul_le_mul hz h3 (by linarith [Y0 t, Y2 t]) ((Z0 t).trans hz)
      _ = _ := by ring
  · have hp := abs_le.mp (interior_prim_bound hβ1 ht)
    have hy := L₁ t ht
    rw [abs_mul, abs_of_pos hC₂]
    refine mul_le_mul_of_nonneg_left ?_ hC₂.le
    refine (abs_add_le _ _).trans (add_le_add (interior_prim_bound hβ1 ht) ?_)
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by positivity)]
      gcongr
      exact interior_prim_bound hβ1 ht
    · rw [abs_of_nonneg (Y0 t)]
      linarith

end NoSlip
