-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Interior.Vorticity

/-!
# The energy inequality for even powers

For a function with compact support that solves a heat equation with a source in divergence
form, the integral of an even power decreases up to the size of the source.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Continuous functions that vanish outside the set `K`. -/
structure interior_CC (K : Set E) (f : E → ℝ) : Prop where
  cont : Continuous f
  zero : ∀ x ∉ K, f x = 0

namespace interior_CC

variable {K : Set E} {f g : E → ℝ}

lemma hcs (hf : interior_CC K f) (hK : IsCompact K) : HasCompactSupport f :=
  HasCompactSupport.intro hK hf.zero

lemma int (hf : interior_CC K f) (hK : IsCompact K) : Integrable f :=
  hf.cont.integrable_of_hasCompactSupport (hf.hcs hK)

lemma mul (hf : interior_CC K f) (hg : Continuous g) : interior_CC K fun x => f x * g x :=
  ⟨hf.cont.mul hg, fun x hx => by simp [hf.zero x hx]⟩

lemma mul' (hf : interior_CC K f) (hg : Continuous g) : interior_CC K fun x => g x * f x :=
  ⟨hg.mul hf.cont, fun x hx => by simp [hf.zero x hx]⟩

lemma add (hf : interior_CC K f) (hg : interior_CC K g) : interior_CC K fun x => f x + g x :=
  ⟨hf.cont.add hg.cont, fun x hx => by simp [hf.zero x hx, hg.zero x hx]⟩

lemma pow (hf : interior_CC K f) {n : ℕ} (hn : n ≠ 0) : interior_CC K fun x => f x ^ n :=
  ⟨hf.cont.pow n, fun x hx => by simp [hf.zero x hx, hn]⟩

lemma sum {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, interior_CC K (f i)) :
    interior_CC K fun x => ∑ i ∈ s, f i x :=
  ⟨continuous_finsetSum _ fun i hi => (hf i hi).cont,
    fun x hx => Finset.sum_eq_zero fun i hi => (hf i hi).zero x hx⟩

end interior_CC

/-- The energy inequality for the power `n + 2`, `n` even, at a fixed time. -/
lemma interior_energy {n : ℕ} (hn : Even n) {w wt H Q : E → ℝ} {G : Fin 3 → E → ℝ} {K : Set E}
    (hK : IsCompact K) (hw : ContDiff ℝ ∞ w) (hw0 : ∀ x ∉ K, w x = 0)
    (hG : ∀ l, ContDiff ℝ ∞ (G l)) (hH : Continuous H) (hQ : interior_CC K Q)
    (heq : ∀ x, wt x = interior_lap w x + (∑ l, interior_pd l (G l) x) + H x)
    (hGQ : ∀ x, ∑ l, G l x ^ 2 ≤ Q x) (hHQ : ∀ x, H x * w x ≤ Q x) :
    ∫ x, (n + 2 : ℝ) * w x ^ (n + 1) * wt x
      ≤ -((n + 2 : ℝ) * (n + 1) / 2) * (∫ x, w x ^ n * interior_gsq w x)
        + (n + 2 : ℝ) ^ 2 * ∫ x, w x ^ n * Q x := by
  have cw : interior_CC K w := ⟨hw.continuous, hw0⟩
  have sw := cw.hcs hK
  have hpw : ContDiff ℝ ∞ fun x => w x ^ (n + 1) := hw.pow _
  have cpw : interior_CC K fun x => w x ^ (n + 1) := cw.pow (by simp)
  have dw : ∀ l, ContDiff ℝ ∞ (interior_pd l w) := fun l => interior_pd_smooth hw l
  have cg : ∀ l, ContDiff ℝ ∞ (fun x => interior_pd l w x + G l x) := fun l => (dw l).add (hG l)
  have ibp : ∀ l, ∫ x, interior_pd l (fun x => interior_pd l w x + G l x) x * w x ^ (n + 1)
      = ∫ x, -((interior_pd l w x + G l x) * ((n + 1) * w x ^ n * interior_pd l w x)) := by
    intro l
    rw [interior_parts (cg l) hpw (cpw.hcs hK) l, integral_neg]
    congr 2
    funext x
    rw [interior_pd_pow hw]
  have ccpd : ∀ l, interior_CC (tsupport w) (interior_pd l w) := fun l =>
    ⟨(dw l).continuous, fun x hx => by
      by_contra h2
      exact hx (interior_pd_tsupport w l h2)⟩
  have ht : IsCompact (tsupport w) := sw
  have i1 : ∀ l, Integrable fun x =>
      interior_pd l (fun x => interior_pd l w x + G l x) x * w x ^ (n + 1) := fun l =>
    (cpw.mul' (interior_pd_smooth (cg l) l).continuous).int hK
  have i2 : ∀ l, Integrable fun x =>
      -((interior_pd l w x + G l x) * ((n + 1) * w x ^ n * interior_pd l w x)) := fun l =>
    (((ccpd l).mul' (continuous_const.mul (hw.continuous.pow n))).mul' (cg l).continuous).int ht
      |>.neg
  have i3 : Integrable fun x => H x * w x ^ (n + 1) := (cpw.mul' hH).int hK
  have i4 : Integrable fun x => w x ^ n * interior_gsq w x :=
    ((interior_CC.mk (interior_gsq_continuous hw) fun x hx => by
      simp [interior_gsq, fun l => (ccpd l).zero x hx] :
        interior_CC (tsupport w) (interior_gsq w)).mul' (hw.continuous.pow n)).int ht
  have i5 : Integrable fun x => w x ^ n * Q x := (hQ.mul' (hw.continuous.pow n)).int hK
  have e1 : ∫ x, (n + 2 : ℝ) * w x ^ (n + 1) * wt x
      = (n + 2 : ℝ) * ((∑ l, ∫ x, interior_pd l (fun x => interior_pd l w x + G l x) x
          * w x ^ (n + 1)) + ∫ x, H x * w x ^ (n + 1)) := by
    rw [← integral_finsetSum _ fun l _ => i1 l, ← integral_add (integrable_finsetSum _ fun l _ => i1 l)
      i3, ← integral_const_mul]
    congr 1
    funext x
    have : ∀ l, interior_pd l (fun x => interior_pd l w x + G l x) x
        = interior_pd l (interior_pd l w) x + interior_pd l (G l) x := fun l =>
      interior_pd_add (dw l) (hG l) l x
    simp only [this, heq, interior_lap, ← Finset.sum_mul, Finset.sum_add_distrib]
    ring
  rw [e1]
  simp only [ibp]
  rw [← integral_finsetSum _ fun l _ => i2 l, ← integral_add (integrable_finsetSum _ fun l _ => i2 l)
    i3, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i4.const_mul _) (i5.const_mul _)]
  refine integral_mono (((integrable_finsetSum _ fun l _ => i2 l).add i3).const_mul _)
    ((i4.const_mul _).add (i5.const_mul _)) fun x => ?_
  have p0 : 0 ≤ w x ^ n := hn.pow_nonneg _
  have h1 : ∑ l, -((interior_pd l w x + G l x) * ((n + 1) * w x ^ n * interior_pd l w x))
      ≤ (n + 1) * w x ^ n * ((Q x - interior_gsq w x) / 2) := by
    have : ∑ l, -((interior_pd l w x + G l x) * ((n + 1) * w x ^ n * interior_pd l w x))
        ≤ ∑ l, (n + 1) * w x ^ n * ((G l x ^ 2 - interior_pd l w x ^ 2) / 2) := by
      refine Finset.sum_le_sum fun l _ => ?_
      have hp : 0 ≤ ((n : ℝ) + 1) * w x ^ n := by positivity
      nlinarith [mul_nonneg hp (sq_nonneg (interior_pd l w x + G l x))]
    refine this.trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib]
    have := hGQ x
    simp only [interior_gsq]
    gcongr
  have h2 : H x * w x ^ (n + 1) ≤ w x ^ n * Q x := by
    calc H x * w x ^ (n + 1) = w x ^ n * (H x * w x) := by ring
      _ ≤ _ := by gcongr; exact hHQ x
  have q0 : 0 ≤ w x ^ n * Q x :=
    mul_nonneg p0 ((Finset.sum_nonneg fun l _ => sq_nonneg (G l x)).trans (hGQ x))
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n + 2 : ℝ) * (∑ l, -((interior_pd l w x + G l x) * ((n + 1) * w x ^ n * interior_pd l w x))
        + H x * w x ^ (n + 1))
      ≤ (n + 2 : ℝ) * ((n + 1) * w x ^ n * ((Q x - interior_gsq w x) / 2) + w x ^ n * Q x) := by
        gcongr
    _ ≤ _ := by nlinarith [mul_nonneg n0 q0, mul_nonneg n0 (mul_nonneg n0 q0)]

/-- The pointwise bounds of flux and source. -/
lemma interior_pointwise (a : Fin 3 × Fin 3 → ℝ) (u d : Fin 3 → ℝ) {c θ L C : ℝ}
    (hd : ∀ l, |d l| ≤ C * θ) (hL : |L| ≤ C * θ) (m : Fin 3 × Fin 3) :
    (∑ l, (-2 * d l * a m + ((if l = m.1 then (-1 : ℝ) else 0) * (c * ∑ i, u i * a (i, m.2))
        + (if l = m.2 then (1 : ℝ) else 0) * (c * ∑ i, u i * a (i, m.1)))) ^ 2
      ≤ (36 * C ^ 2 + 18) * ((∑ m, (θ * a m) ^ 2) + (1 + ∑ l, u l ^ 2) * ∑ m, (c * a m) ^ 2)) ∧
    (L * a m + d m.1 * (∑ i, u i * a (i, m.2)) - d m.2 * ∑ i, u i * a (i, m.1)) * (c * a m)
      ≤ (36 * C ^ 2 + 18) * ((∑ m, (θ * a m) ^ 2) + (1 + ∑ l, u l ^ 2) * ∑ m, (c * a m) ^ 2) := by
  set X := ∑ m, (θ * a m) ^ 2 with hX
  set W := ∑ m, (c * a m) ^ 2 with hW
  set V := ∑ l, u l ^ 2 with hV
  have X0 : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have W0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have V0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have VW : 0 ≤ V * W := mul_nonneg V0 W0
  have hXm : (θ * a m) ^ 2 ≤ X :=
    Finset.single_le_sum (f := fun m => (θ * a m) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
  have hWm : (c * a m) ^ 2 ≤ W :=
    Finset.single_le_sum (f := fun m => (c * a m) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
  -- the Lamb vector times a cutoff
  have hB : ∀ (e : ℝ) (k : Fin 3), (e * ∑ i, u i * a (i, k)) ^ 2 ≤ V * ∑ m, (e * a m) ^ 2 := by
    intro e k
    have h1 : (∑ i, u i * a (i, k)) ^ 2 ≤ V * ∑ i, a (i, k) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h2 : ∑ i, a (i, k) ^ 2 ≤ ∑ m, a m ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun k => a (i, k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have h3 : ∑ m, (e * a m) ^ 2 = e ^ 2 * ∑ m, a m ^ 2 := by
      rw [Finset.mul_sum]; simp only [mul_pow]
    rw [mul_pow, h3]
    calc e ^ 2 * (∑ i, u i * a (i, k)) ^ 2 ≤ e ^ 2 * (V * ∑ m, a m ^ 2) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by ring
  have hda : ∀ (e : ℝ), |e| ≤ C * θ → (e * a m) ^ 2 ≤ C ^ 2 * X := by
    intro e he
    have : e ^ 2 ≤ (C * θ) ^ 2 := sq_le_sq' (by linarith [neg_abs_le e]) ((le_abs_self e).trans he)
    calc (e * a m) ^ 2 = e ^ 2 * a m ^ 2 := by ring
      _ ≤ (C * θ) ^ 2 * a m ^ 2 := by gcongr
      _ = C ^ 2 * (θ * a m) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hdb : ∀ (e : ℝ) (k : Fin 3), |e| ≤ C * θ → (e * ∑ i, u i * a (i, k)) ^ 2 ≤ C ^ 2 * (V * X) := by
    intro e k he
    have : e ^ 2 ≤ (C * θ) ^ 2 := sq_le_sq' (by linarith [neg_abs_le e]) ((le_abs_self e).trans he)
    calc (e * ∑ i, u i * a (i, k)) ^ 2 = e ^ 2 * (∑ i, u i * a (i, k)) ^ 2 := by ring
      _ ≤ (C * θ) ^ 2 * (∑ i, u i * a (i, k)) ^ 2 := by gcongr
      _ = C ^ 2 * (θ * ∑ i, u i * a (i, k)) ^ 2 := by ring
      _ ≤ _ := by gcongr; exact hB θ k
  have hCX : 0 ≤ C ^ 2 * X := by positivity
  constructor
  · have h1 : ∀ l, (-2 * d l * a m + ((if l = m.1 then (-1 : ℝ) else 0) * (c * ∑ i, u i * a (i, m.2))
        + (if l = m.2 then (1 : ℝ) else 0) * (c * ∑ i, u i * a (i, m.1)))) ^ 2
        ≤ 12 * (C ^ 2 * X) + 6 * (V * W) := by
      intro l
      set p := -2 * d l * a m with hp
      set q := (if l = m.1 then (-1 : ℝ) else 0) * (c * ∑ i, u i * a (i, m.2)) with hq
      set r := (if l = m.2 then (1 : ℝ) else 0) * (c * ∑ i, u i * a (i, m.1)) with hr
      have h2 : p ^ 2 ≤ 4 * (C ^ 2 * X) := by
        have := hda (d l) (hd l)
        calc p ^ 2 = 4 * (d l * a m) ^ 2 := by rw [hp]; ring
          _ ≤ _ := by linarith
      have h3 : q ^ 2 ≤ V * W := by
        rw [hq]
        split_ifs
        · have := hB c m.2
          calc _ = (c * ∑ i, u i * a (i, m.2)) ^ 2 := by ring
            _ ≤ _ := this
        · simpa using VW
      have h4 : r ^ 2 ≤ V * W := by
        rw [hr]
        split_ifs
        · have := hB c m.1
          calc _ = (c * ∑ i, u i * a (i, m.1)) ^ 2 := by ring
            _ ≤ _ := this
        · simpa using VW
      nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (q - r)]
    calc _ ≤ ∑ _l : Fin 3, (12 * (C ^ 2 * X) + 6 * (V * W)) := Finset.sum_le_sum fun l _ => h1 l
      _ = 36 * (C ^ 2 * X) + 18 * (V * W) := by simp; ring
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) VW, mul_nonneg (sq_nonneg C) W0]
  · have hp : ∀ (e : ℝ) (k : Fin 3), |e| ≤ C * θ →
        |(e * ∑ i, u i * a (i, k)) * (c * a m)| ≤ (C ^ 2 * X + V * W) / 2 := by
      intro e k he
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      calc ((e * ∑ i, u i * a (i, k)) * (c * a m)) ^ 2
          = (e * ∑ i, u i * a (i, k)) ^ 2 * (c * a m) ^ 2 := by ring
        _ ≤ C ^ 2 * (V * X) * W := by gcongr; exact hdb e k he
        _ ≤ _ := by nlinarith [sq_nonneg (C ^ 2 * X - V * W)]
    have h1 := (abs_le.mp (hp (d m.1) m.2 (hd _))).2
    have h2 := (abs_le.mp (hp (d m.2) m.1 (hd _))).1
    have h3 : (L * a m) * (c * a m) ≤ (C ^ 2 * X + W) / 2 := by
      nlinarith [sq_nonneg (L * a m - c * a m), hda L hL]
    calc _ = (L * a m) * (c * a m) + (d m.1 * ∑ i, u i * a (i, m.2)) * (c * a m)
          - (d m.2 * ∑ i, u i * a (i, m.1)) * (c * a m) := by ring
      _ ≤ (C ^ 2 * X + W) / 2 + (C ^ 2 * X + V * W) / 2 + (C ^ 2 * X + V * W) / 2 := by linarith
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) VW, mul_nonneg (sq_nonneg C) W0]

end NoSlip
