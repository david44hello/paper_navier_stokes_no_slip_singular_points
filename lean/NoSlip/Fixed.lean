-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# An approximate right inverse and the nonlinear correction

The nonlinear correction at the end of Section 3 in Banach spaces, by one contraction that uses
an approximate right inverse.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- If `L ∘ A` is within `1/2` of the identity, then the equation `L w = g + B(w₂, w₂)` has a
small solution for small `g`. The bound `η` depends only on the bounds of `A` and `B`. -/
theorem exists_correction (M K : ℝ) (hM : 0 < M) (hK : 0 < K) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y Γ : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Γ] [NormedSpace ℝ Γ] (L : Γ × Y →ₗ[ℝ] Y) (A : Y →ₗ[ℝ] Γ × Y)
      (B : Y → Y → Y), (∀ g, ‖A g‖ ≤ M * ‖g‖) → (∀ g, ‖L (A g) - g‖ ≤ 1 / 2 * ‖g‖) →
      (∀ v w, ‖B v v - B w w‖ ≤ K * (‖v‖ + ‖w‖) * ‖v - w‖) → B 0 0 = 0 →
      ∀ g : Y, ‖g‖ ≤ η → ∃ w : Γ × Y, L w = g + B w.2 w.2 ∧ ‖w‖ ≤ 4 * M * ‖g‖ := by
  refine ⟨1 / (32 * K * M ^ 2), by positivity, ?_⟩
  intro Y Γ _ _ _ _ _ L A B hA hLA hB hB0 g hg
  have hsmall : K * M ^ 2 * ‖g‖ ≤ 1 / 32 := by
    rw [le_div_iff₀ (by positivity)] at hg
    linarith
  -- the unknown is `h` with `w = A h`; the equation is a fixed point equation for `h`
  set Φ : Y → Y := fun h => g + B (A h).2 (A h).2 - (L (A h) - h) with hΦ
  have hA2 : ∀ h, ‖(A h).2‖ ≤ M * ‖h‖ := fun h => (norm_snd_le _).trans (hA h)
  set S : Set Y := closedBall 0 (4 * ‖g‖) with hS
  have hdiff : ∀ h ∈ S, ∀ k ∈ S, ‖Φ h - Φ k‖ ≤ 3 / 4 * ‖h - k‖ := by
    intro h hh k hk
    rw [hS, mem_closedBall_zero_iff] at hh hk
    have e : Φ h - Φ k = (B (A h).2 (A h).2 - B (A k).2 (A k).2)
        - (L (A (h - k)) - (h - k)) := by
      simp only [hΦ, map_sub]
      abel
    have h1 : ‖B (A h).2 (A h).2 - B (A k).2 (A k).2‖ ≤ 1 / 4 * ‖h - k‖ := by
      refine (hB _ _).trans ?_
      have h2 : ‖(A h).2 - (A k).2‖ ≤ M * ‖h - k‖ := by
        have := hA2 (h - k)
        rwa [map_sub, Prod.snd_sub] at this
      have h3 : ‖(A h).2‖ + ‖(A k).2‖ ≤ M * (8 * ‖g‖) := by
        have := hA2 h
        have := hA2 k
        nlinarith
      calc K * (‖(A h).2‖ + ‖(A k).2‖) * ‖(A h).2 - (A k).2‖
          ≤ K * (M * (8 * ‖g‖)) * (M * ‖h - k‖) := by gcongr
        _ = 8 * (K * M ^ 2 * ‖g‖) * ‖h - k‖ := by ring
        _ ≤ 8 * (1 / 32) * ‖h - k‖ := by gcongr
        _ = 1 / 4 * ‖h - k‖ := by ring
    rw [e]
    linarith [norm_sub_le (B (A h).2 (A h).2 - B (A k).2 (A k).2)
      (L (A (h - k)) - (h - k)), hLA (h - k)]
  have h0S : (0 : Y) ∈ S := by simp [hS]
  have hΦ0 : Φ 0 = g := by simp [hΦ, hB0]
  have hmaps : MapsTo Φ S S := by
    intro h hh
    have h1 := hdiff h hh 0 h0S
    rw [hΦ0, sub_zero] at h1
    rw [hS, mem_closedBall_zero_iff] at hh ⊢
    have h2 := norm_add_le (Φ h - g) g
    rw [sub_add_cancel] at h2
    linarith
  have hcontr : ContractingWith (3 / 4) (hmaps.restrict Φ S S) := by
    refine ⟨by rw [div_lt_one (by norm_num)]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro h k
    have := hdiff h h.2 k k.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨h, hhS, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    h0S (edist_ne_top _ _)
  have hfix' : Φ h = h := hfix
  refine ⟨A h, ?_, ?_⟩
  · simp only [hΦ] at hfix'
    have h1 : g + B (A h).2 (A h).2 - (L (A h) - h) - h = 0 := sub_eq_zero.2 hfix'
    have h2 : g + B (A h).2 (A h).2 - (L (A h) - h) - h
        = (g + B (A h).2 (A h).2) - L (A h) := by abel
    rw [h2] at h1
    exact (sub_eq_zero.1 h1).symm
  · rw [hS, mem_closedBall_zero_iff] at hhS
    calc ‖A h‖ ≤ M * ‖h‖ := hA h
      _ ≤ M * (4 * ‖g‖) := by gcongr
      _ = 4 * M * ‖g‖ := by ring

end NoSlip
