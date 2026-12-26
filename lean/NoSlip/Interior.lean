-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces
public import NoSlip.Interior.Localize

/-!
# Interior points other than the centers (Section 4)

A uniform local bound of the velocity in `L²`, together with a subcritical rate for the velocity
in `L⁶` and the gradient in `L²`, gives a bound up to the final time in a smaller ball.

The velocity is multiplied by a cutoff. Its antisymmetric derivatives solve a heat equation
without pressure. Two energy estimates on concentric balls bound them in `L²` and then in `L⁴`
up to the final time, and a regularized Newton potential gives the pointwise bound.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Taking a root out of a bound of a lower integral. -/
lemma interior_root {X : ℝ≥0∞} {a : ℝ} {n : ℕ} (hn : n ≠ 0)
    (h : X ^ (1 / (n : ℝ)) ≤ ENNReal.ofReal a) : X ≤ ENNReal.ofReal (|a| ^ n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc X = (X ^ (1 / (n : ℝ))) ^ n := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hn', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal a ^ n := by gcongr
    _ ≤ ENNReal.ofReal |a| ^ n := by gcongr; exact le_abs_self a
    _ = _ := (ENNReal.ofReal_pow (abs_nonneg a) n).symm

lemma interior_norm_le_sum (v : E) : ‖v‖ ≤ ∑ k, |v k| := by
  refine (sq_le_sq₀ (norm_nonneg v) (Finset.sum_nonneg fun k _ => abs_nonneg _)).mp ?_
  rw [interior_norm_sq, Fin.sum_univ_three, Fin.sum_univ_three, ← sq_abs (v 0), ← sq_abs (v 1),
    ← sq_abs (v 2)]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

/-- Local boundedness up to the final time at an interior point. -/
theorem interior_bounded {u : ℝ → E → E} {p : ℝ → E → ℝ} {y : E} {r C β : ℝ} (hr : 0 < r)
    (hβ : 0 ≤ β) (hβ1 : β < 1 / 4)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × E => u z.1 z.2) (Ioo 0 1 ×ˢ ball y r))
    (hp : ContDiffOn ℝ ∞ (fun z : ℝ × E => p z.1 z.2) (Ioo 0 1 ×ˢ ball y r))
    (hNS : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball y r,
      deriv (fun s => u s x) t + adv (u t) (u t) x - lap (u t) x + gradient (p t) x = 0)
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball y r, divg (u t) x = 0)
    (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x in ball y r, ‖u t x‖ₑ ^ 2 ≤ ENNReal.ofReal C)
    (h6 : ∀ t ∈ Ioo (0 : ℝ) 1, (∫⁻ x in ball y r, ‖u t x‖ₑ ^ 6) ^ (1 / 6 : ℝ)
      ≤ ENNReal.ofReal (C * (1 - t) ^ (-β)))
    (hgrad : ∀ t ∈ Ioo (0 : ℝ) 1, (∫⁻ x in ball y r, ‖grad (u t) x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal (C * (1 - t) ^ (-β))) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ t ∈ Ioo (1 - ρ ^ 2) 1, ∀ x ∈ ball y ρ, ‖u t x‖ ≤ M := by
  -- the radii and the three cutoffs
  set R := min r 1 / 2 with hR
  have hR0 : 0 < R := by positivity
  have hRr : R ≤ r / 2 := by rw [hR]; linarith [min_le_left r 1]
  have hR1 : R ≤ 1 / 2 := by rw [hR]; linarith [min_le_right r 1]
  have hone : ContDiff ℝ ∞ fun _ : E => (1 : ℝ) := contDiff_const
  obtain ⟨ψ, D, -, hψ, ψ1, ψ0, ψle, ψd, ψs⟩ := interior_exists_cutoff (y := y) (R := 2 * R)
    (a := R) (b := 3 * R / 2) hR0 (by linarith) (by linarith) hone (fun _ => zero_le_one)
    (fun _ _ => rfl)
  obtain ⟨χ₁, C₁, -, hχ₁, χ₁1, χ₁0, -, -, -⟩ := interior_exists_cutoff (y := y) (R := R)
    (a := R / 2) (b := 3 * R / 4) (by positivity) (by linarith) (by linarith) hone
    (fun _ => zero_le_one) (fun _ _ => rfl)
  obtain ⟨χ₂, C₂, hC₂, hχ₂, χ₂1, -, -, χ₂d, χ₂s⟩ := interior_exists_cutoff (y := y) (R := R)
    (a := R / 4) (b := 3 * R / 8) (by positivity) (by linarith) (by linarith) hχ₁.smooth χ₁0
    (fun x hx => χ₁1 x (closedBall_subset_closedBall (by linarith) hx))
  -- the localized flow and its bounds
  have hbr : 3 * R / 2 < r := by linarith
  have hF := interior_flow_of_ball hu hp hNS hdiv hψ.smooth ψs hbr (show R ≤ r by linarith)
    fun x hx => ψ1 x (ball_subset_closedBall hx)
  have hrate : ∀ t : ℝ, t < 1 → |C * (1 - t) ^ (-β)| ^ 2 = C ^ 2 * (1 - t) ^ (-(2 * β)) := by
    intro t ht
    have h0 : 0 < 1 - t := by linarith
    rw [sq_abs, mul_pow, ← Real.rpow_natCast ((1 - t) ^ (-β)) 2, ← Real.rpow_mul h0.le]
    congr 2
    push_cast
    ring
  have b2 : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x in ball y r, ‖u t x‖ₑ ^ 2 ≤ ENNReal.ofReal |C| := fun t ht =>
    (h2 t ht).trans (ENNReal.ofReal_le_ofReal (le_abs_self C))
  have b6 : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x in ball y r, ‖u t x‖ₑ ^ 6
      ≤ ENNReal.ofReal ((C ^ 2 * (1 - t) ^ (-(2 * β))) ^ 3) := by
    intro t ht
    have := interior_root (n := 6) (by norm_num) (by exact_mod_cast h6 t ht)
    rwa [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hrate t ht.2] at this
  have bg : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x in ball y r, ‖grad (u t) x‖ₑ ^ 2
      ≤ ENNReal.ofReal (C ^ 2 * (1 - t) ^ (-(2 * β))) := by
    intro t ht
    have := interior_root (n := 2) (by norm_num) (by exact_mod_cast hgrad t ht)
    rwa [hrate t ht.2] at this
  have hI : ∀ t ∈ Ico (1 / 2 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hslice : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffOn ℝ ∞ (u t) (ball y r) := fun t ht =>
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨ht, hx⟩
  set B := 72 * D ^ 2 * |C| + 72 * C ^ 2 + C ^ 2 + 1 with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨M₁, hM₁⟩ := hF.four_bounded hχ₁ hχ₂ hB0 hβ hβ1
    (fun t ht l => by
      have hg : 0 ≤ (1 - t) ^ (-(2 * β)) := Real.rpow_nonneg (by linarith [ht.2]) _
      refine (interior_comp_pow hF hbr ψ0 ψle (hI t ht) (n := 6) (by decide) (by norm_num)
        (by positivity) (b6 t (hI t ht)) l).trans ?_
      gcongr
      rw [hB]
      nlinarith [mul_nonneg (sq_nonneg D) (abs_nonneg C), sq_nonneg C])
    (fun t ht => by
      have hg : 1 ≤ (1 - t) ^ (-(2 * β)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
        (by linarith [ht.2]) (by linarith [ht.1]) (by linarith)
      refine (interior_comp_vort hF hbr hψ.smooth ψ0 ψle ψd (hslice t (hI t ht)) (hI t ht)
        (abs_nonneg C) (by positivity) (b2 t (hI t ht)) (bg t (hI t ht))).trans ?_
      have q : 0 ≤ 72 * D ^ 2 * |C| := by positivity
      rw [hB]
      nlinarith [mul_nonneg q (sub_nonneg.mpr hg), mul_nonneg (sq_nonneg C)
        (zero_le_one.trans hg)])
  -- the pointwise bound
  set A := 3 * (∫ x in ball (0 : E) 1, ‖x‖ ^ (-(8 / 3) : ℝ)) + M₁
      + 9 * (4 * C₂ / (R / 4) ^ 2) * (volume.real (ball (0 : E) 1) + 3 * |C|) with hA
  refine ⟨R / 8, 3 * (A / interior_mass), by positivity, by linarith, fun t ht x hx => ?_⟩
  have ht2 : t ∈ Ico (1 / 2 : ℝ) 1 := by
    refine ⟨?_, ht.2⟩
    have : (R / 8) ^ 2 ≤ 1 / 2 := by nlinarith
    linarith [ht.1]
  have hk : ∀ k, |u t x k| ≤ A / interior_mass := by
    intro k
    have h := hF.sup hχ₂.smooth (a := R / 4) (b := 3 * R / 8) (by positivity) (by linarith)
      (by linarith) hC₂ χ₂1 χ₂d χ₂s (hI t ht2) (hM₁ t ht2)
      (fun l => interior_comp_pow hF hbr ψ0 ψle (hI t ht2) (n := 2) (by decide) two_ne_zero
        (abs_nonneg C) (b2 t (hI t ht2)) l) k (x₀ := x)
      (by rwa [show R / 4 / 2 = R / 8 by ring])
    have e : interior_comp ψ u k t x = u t x k := by
      rw [interior_comp, ψ1 x (ball_subset_closedBall (ball_subset_ball (by linarith) hx)), one_mul]
    rw [e] at h
    rw [le_div_iff₀ interior_mass_pos, mul_comm]
    exact h
  calc ‖u t x‖ ≤ ∑ k, |u t x k| := interior_norm_le_sum _
    _ ≤ ∑ _k : Fin 3, A / interior_mass := Finset.sum_le_sum fun k _ => hk k
    _ = _ := by simp

end NoSlip
