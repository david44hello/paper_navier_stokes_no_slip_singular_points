-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Interior.Energy

/-!
# Two energy estimates for the localized antisymmetric derivatives

The square integral and the integral of the fourth power, on two concentric balls: their
derivatives in time are controlled by a subcritical rate of the velocity in `L⁶`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The localized antisymmetric derivative. -/
def interior_cut (U : Fin 3 → ℝ → E → ℝ) (χ : E → ℝ) (m : Fin 3 × Fin 3) (t : ℝ) (x : E) : ℝ :=
  χ x * interior_vort U m t x

/-- The sum of the integrals of a power of the localized derivatives. -/
def interior_Y (U : Fin 3 → ℝ → E → ℝ) (χ : E → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m, ∫ x, interior_cut U χ m t x ^ n

/-- The dissipation of the localized derivatives. -/
def interior_Z (U : Fin 3 → ℝ → E → ℝ) (χ : E → ℝ) (t : ℝ) : ℝ :=
  ∑ m, ∫ x, interior_gsq (interior_cut U χ m t) x

/-- The bound of flux and source. -/
def interior_Q (U : Fin 3 → ℝ → E → ℝ) (χ θ : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  (∑ m, interior_cut U θ m t x ^ 2) + (1 + ∑ l, U l t x ^ 2) * ∑ m, interior_cut U χ m t x ^ 2

/-- A cutoff `χ` whose derivatives are controlled by the outer cutoff `θ`. -/
structure interior_Cutoff (χ θ : E → ℝ) (C : ℝ) (y : E) (R : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  smooth' : ContDiff ℝ ∞ θ
  support : tsupport χ ⊆ ball y R
  le : ∀ x, |χ x| ≤ θ x
  d1 : ∀ l x, |interior_pd l χ x| ≤ C * θ x
  d2 : ∀ x, |interior_lap χ x| ≤ C * θ x

variable {U : Fin 3 → ℝ → E → ℝ} {P : ℝ → E → ℝ} {K : Set E} {y : E} {R : ℝ}

lemma interior_Flow.vort_zero (h : interior_Flow U P K y R) (m : Fin 3 × Fin 3) (t : ℝ) {x : E}
    (hx : x ∉ K) : interior_vort U m t x = 0 := by
  have h1 : ∀ i k, interior_pd i (U k t) x = 0 := by
    intro i k
    rw [interior_pd_congr (g := fun _ => 0) h.compact.isClosed.isOpen_compl
      (fun z hz => h.zero k t z hz) i hx]
    simp [interior_pd]
  simp [interior_vort, h1]

lemma interior_Flow.smCut (h : interior_Flow U P K y R) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (m : Fin 3 × Fin 3) : interior_Sm (interior_cut U χ m) :=
  (interior_Sm.space hχ).mul (h.smVort m)

lemma interior_Flow.ccCut (h : interior_Flow U P K y R) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (m : Fin 3 × Fin 3) :
    interior_CC K (interior_cut U χ m t) :=
  ⟨((h.smCut hχ m).slice ht).continuous, fun x hx => by
    simp [interior_cut, h.vort_zero m t hx]⟩

lemma interior_Flow.ccU (h : interior_Flow U P K y R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (l : Fin 3) : interior_CC K (U l t) :=
  ⟨((h.smU l).slice ht).continuous, fun x hx => h.zero l t x hx⟩

lemma interior_Flow.ccQ (h : interior_Flow U P K y R) {χ θ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hθ : ContDiff ℝ ∞ θ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    interior_CC K (interior_Q U χ θ t) :=
  (interior_CC.sum fun m _ => (h.ccCut hθ ht m).pow two_ne_zero).add
    ((interior_CC.sum fun m _ => (h.ccCut hχ ht m).pow two_ne_zero).mul'
      (continuous_const.add (interior_CC.sum fun l _ => (h.ccU ht l).pow two_ne_zero).cont))

/-- The derivative in time of the integral of an even power. -/
lemma interior_Flow.level (h : interior_Flow U P K y R) {χ θ : E → ℝ} {C : ℝ}
    (hc : interior_Cutoff χ θ C y R) {n : ℕ} (hn : Even n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (m : Fin 3 × Fin 3) : ∃ D, HasDerivAt (fun s => ∫ x, interior_cut U χ m s x ^ (n + 2)) D t ∧
      D ≤ -((n + 2 : ℝ) * (n + 1) / 2)
          * (∫ x, interior_cut U χ m t x ^ n * interior_gsq (interior_cut U χ m t) x)
        + (n + 2 : ℝ) ^ 2 * (36 * C ^ 2 + 18)
          * ∫ x, interior_cut U χ m t x ^ n * interior_Q U χ θ t x := by
  have sw := h.smCut hc.smooth m
  have cw := h.ccCut hc.smooth ht m
  refine ⟨_, interior_hasDerivAt_integral (sw.pow (n + 2)) h.compact
    (fun s x hx => by simp [interior_cut, h.vort_zero m s hx]) ht, ?_⟩
  have e1 : ∀ x, interior_dt (fun s z => interior_cut U χ m s z ^ (n + 2)) t x
      = (n + 2 : ℝ) * interior_cut U χ m t x ^ (n + 1)
        * interior_dt (fun s z => interior_cut U χ m s z) t x := by
    intro x
    have := ((sw.hasDerivAt ht x).pow (n + 2)).deriv
    rw [interior_dt]
    refine this.trans ?_
    push_cast
    simp
  simp only [e1]
  have hr : Continuous (interior_rest U χ m t) := by
    have c1 := ((h.smVort m).slice ht).continuous
    have c2 : ∀ l, Continuous (interior_lamb U l t) := fun l => ((h.smLamb l).slice ht).continuous
    have c3 : ∀ l, Continuous (interior_pd l χ) := fun l =>
      (interior_pd_smooth hc.smooth l).continuous
    exact (((interior_lap_smooth hc.smooth).continuous.mul c1).add ((c3 _).mul (c2 _))).sub
      ((c3 _).mul (c2 _))
  have hp := fun x => interior_pointwise (fun m => interior_vort U m t x) (fun l => U l t x)
    (fun l => interior_pd l χ x) (c := χ x) (θ := θ x) (L := interior_lap χ x) (C := C)
    (fun l => hc.d1 l x) (hc.d2 x) m
  have key := interior_energy (Q := fun x => (36 * C ^ 2 + 18) * interior_Q U χ θ t x)
    (wt := interior_dt (fun s z => interior_cut U χ m s z) t) hn h.compact (sw.slice ht) cw.zero
    (fun l => h.smFlux hc.smooth ht m l) hr ((h.ccQ hc.smooth hc.smooth' ht).mul' continuous_const)
    (fun x => h.cut_eq hc.smooth hc.support ht m x) (fun x => (hp x).1) (fun x => (hp x).2)
  refine key.trans (le_of_eq ?_)
  have e2 : ∀ x, interior_cut U χ m t x ^ n * ((36 * C ^ 2 + 18) * interior_Q U χ θ t x)
      = (36 * C ^ 2 + 18) * (interior_cut U χ m t x ^ n * interior_Q U χ θ t x) := fun x => by ring
  simp only [e2, integral_const_mul]
  ring

/-- The Sobolev inequality as a hypothesis on the constant. -/
def interior_IsSob (S : ℝ) : Prop := ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
  ∫ x, f x ^ 6 ≤ (S * ∫ x, interior_gsq f x) ^ 3

/-- The products of the velocity with nine functions, controlled by a small part of their
gradients. -/
lemma interior_Flow.products (h : interior_Flow U P K y R) {S : ℝ} (hS : 0 < S)
    (hSob : interior_IsSob S) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (h6 : ∀ l, ∫ x, U l t x ^ 6 ≤ b ^ 3) {f : Fin 3 × Fin 3 → E → ℝ}
    (hf : ∀ m, ContDiff ℝ ∞ (f m)) (hf0 : ∀ m, interior_CC K (f m)) :
    ∫ x, (1 + ∑ l, U l t x ^ 2) * ∑ m, f m x ^ 2
      ≤ 3 * (ε * S) * (∑ m, ∫ x, interior_gsq (f m) x)
        + (1 + 3 * (b ^ 2 / (4 * ε))) * ∑ m, ∫ x, f m x ^ 2 := by
  have i1 : ∀ m, Integrable fun x => f m x ^ 2 := fun m => ((hf0 m).pow two_ne_zero).int h.compact
  have i2 : ∀ l m, Integrable fun x => f m x ^ 2 * U l t x ^ 2 := fun l m =>
    (((hf0 m).pow two_ne_zero).mul ((h.ccU ht l).cont.pow 2)).int h.compact
  have e1 : ∫ x, (1 + ∑ l, U l t x ^ 2) * ∑ m, f m x ^ 2
      = (∑ m, ∫ x, f m x ^ 2) + ∑ l, ∑ m, ∫ x, f m x ^ 2 * U l t x ^ 2 := by
    have : ∀ l, ∑ m, ∫ x, f m x ^ 2 * U l t x ^ 2 = ∫ x, ∑ m, f m x ^ 2 * U l t x ^ 2 := fun l =>
      (integral_finsetSum _ fun m _ => i2 l m).symm
    simp only [this]
    rw [← integral_finsetSum _ fun m _ => i1 m,
      ← integral_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i2 l m,
      ← integral_add (integrable_finsetSum _ fun m _ => i1 m)
        (integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun m _ => i2 l m)]
    congr 1
    funext x
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [e1]
  have h1 : ∑ l, ∑ m, ∫ x, f m x ^ 2 * U l t x ^ 2
      ≤ ∑ _l : Fin 3, ∑ m, (ε * S * (∫ x, interior_gsq (f m) x)
        + b ^ 2 / (4 * ε) * ∫ x, f m x ^ 2) :=
    Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ =>
      interior_absorb hS hSob (hf m) ((hf0 m).hcs h.compact) (h.ccU ht l).cont
        ((h.ccU ht l).hcs h.compact) hb hε (h6 l)
  refine (add_le_add le_rfl h1).trans (le_of_eq ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma interior_Y_nonneg {χ : E → ℝ} {n : ℕ} (hn : Even n) (t : ℝ) : 0 ≤ interior_Y U χ n t :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => hn.pow_nonneg _

lemma interior_Z_nonneg (χ : E → ℝ) (t : ℝ) : 0 ≤ interior_Z U χ t :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => interior_gsq_nonneg _ _

/-- The square integral: derivative in time, with half of the dissipation left. -/
lemma interior_Flow.level_two (h : interior_Flow U P K y R) {S : ℝ} (hS : 0 < S)
    (hSob : interior_IsSob S) {χ : E → ℝ} {C B : ℝ} (hc : interior_Cutoff χ (fun _ => 1) C y R)
    (hB : 0 < B) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ g : ℝ, 1 ≤ g →
      (∀ l, ∫ x, U l t x ^ 6 ≤ (B * g) ^ 3) → interior_Y U (fun _ => 1) 2 t ≤ B * g →
      ∃ D, HasDerivAt (interior_Y U χ 2) D t ∧
        D + 1 / 2 * interior_Z U χ t ≤ C₀ * g ^ 2 * (interior_Y U χ 2 t + 1) := by
  set c := 36 * C ^ 2 + 18 with hc0
  have c0 : 0 < c := by positivity
  set ε := 1 / (216 * c * S) with hε
  have ε0 : 0 < ε := by positivity
  refine ⟨36 * c * (B + 1 + 3 * (B ^ 2 / (4 * ε))), by positivity, fun t ht g hg h6 hX => ?_⟩
  choose D hD hDle using fun m => h.level hc (n := 0) (by simp) ht m
  refine ⟨∑ m, D m, HasDerivAt.fun_sum fun m _ => hD m, ?_⟩
  have cX := fun m => (h.ccCut (contDiff_const (c := (1 : ℝ))) ht m).pow (n := 2) two_ne_zero
  have cW := fun m => h.ccCut hc.smooth ht m
  have hQ : ∫ x, interior_Q U χ (fun _ => 1) t x
      ≤ B * g + (3 * (ε * S) * interior_Z U χ t
        + (1 + 3 * ((B * g) ^ 2 / (4 * ε))) * interior_Y U χ 2 t) := by
    have hp := h.products hS hSob ht (b := B * g) (by positivity) ε0 h6
      (fun m => (h.smCut hc.smooth m).slice ht) cW
    have e : ∫ x, interior_Q U χ (fun _ => 1) t x = interior_Y U (fun _ => 1) 2 t
        + ∫ x, (1 + ∑ l, U l t x ^ 2) * ∑ m, interior_cut U χ m t x ^ 2 := by
      rw [interior_Y, ← integral_finsetSum _ fun m _ => (cX m).int h.compact,
        ← integral_add (integrable_finsetSum _ fun m _ => (cX m).int h.compact)]
      · rfl
      · exact ((interior_CC.sum fun m _ => (cW m).pow two_ne_zero).mul' (continuous_const.add
          (interior_CC.sum fun l _ => (h.ccU ht l).pow two_ne_zero).cont)).int h.compact
    rw [e]
    exact add_le_add hX hp
  have hsum : ∑ m, D m ≤ -interior_Z U χ t + 36 * c * ∫ x, interior_Q U χ (fun _ => 1) t x := by
    calc ∑ m, D m ≤ ∑ m : Fin 3 × Fin 3, (-(∫ x, interior_gsq (interior_cut U χ m t) x)
          + 4 * c * ∫ x, interior_Q U χ (fun _ => 1) t x) := by
          refine Finset.sum_le_sum fun m _ => (hDle m).trans (le_of_eq ?_)
          simp only [pow_zero, one_mul]
          push_cast
          ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
          simp [interior_Z]
          ring
  have Y0 := interior_Y_nonneg (U := U) (χ := χ) (n := 2) (by decide) t
  set Y := interior_Y U χ 2 t
  set Z := interior_Z U χ t
  have hg2 : g ≤ g ^ 2 := by nlinarith
  have hg3 : 1 ≤ g ^ 2 := hg.trans hg2
  have hεS : 36 * c * (3 * (ε * S)) = 1 / 2 := by rw [hε]; field_simp; norm_num
  have f0 : 0 ≤ B ^ 2 / (4 * ε) := by positivity
  calc ∑ m, D m + 1 / 2 * Z
      ≤ -Z + 36 * c * (B * g + (3 * (ε * S) * Z + (1 + 3 * ((B * g) ^ 2 / (4 * ε))) * Y))
        + 1 / 2 * Z := by gcongr; exact hsum.trans (by gcongr)
    _ = 36 * c * (B * g + (1 + 3 * (B ^ 2 / (4 * ε)) * g ^ 2) * Y)
        + (36 * c * (3 * (ε * S)) - 1 / 2) * Z := by ring
    _ = 36 * c * (B * g + (1 + 3 * (B ^ 2 / (4 * ε)) * g ^ 2) * Y) := by rw [hεS]; ring
    _ ≤ 36 * c * (B * g ^ 2 + (g ^ 2 + 3 * (B ^ 2 / (4 * ε)) * g ^ 2) * Y) := by gcongr
    _ ≤ 36 * c * ((B + 1 + 3 * (B ^ 2 / (4 * ε))) * g ^ 2 * (Y + 1)) := by
        gcongr
        have : 0 ≤ g ^ 2 := by positivity
        nlinarith [mul_nonneg (mul_nonneg hB.le this) Y0, mul_nonneg f0 this]
    _ = _ := by ring

/-- The gradient of the square of a function. -/
lemma interior_gsq_sq {w : E → ℝ} (hw : ContDiff ℝ ∞ w) (x : E) :
    interior_gsq (fun z => w z ^ 2) x = 4 * (w x ^ 2 * interior_gsq w x) := by
  simp only [interior_gsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [interior_pd_pow hw 1 l x]
  push_cast
  ring

/-- The integral of the fourth power on a smaller ball: derivative in time. -/
lemma interior_Flow.level_four (h : interior_Flow U P K y R) {S : ℝ} (hS : 0 < S)
    (hSob : interior_IsSob S) {χ θ : E → ℝ} {C B : ℝ} (hc : interior_Cutoff χ θ C y R)
    (hB : 0 < B) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ g : ℝ, 1 ≤ g →
      (∀ l, ∫ x, U l t x ^ 6 ≤ (B * g) ^ 3) →
      ∃ D, HasDerivAt (interior_Y U χ 4) D t ∧
        D ≤ C₀ * (g ^ 2 * interior_Y U χ 4 t
          + interior_Z U θ t * (1 + interior_Y U θ 2 t + interior_Y U χ 4 t)) := by
  set c := 36 * C ^ 2 + 18 with hc0
  have c0 : 0 < c := by positivity
  set ε := 1 / (432 * c * S) with hε
  have ε0 : 0 < ε := by positivity
  refine ⟨16 * c * (9 * S + 9 * (1 + 3 * (B ^ 2 / (4 * ε)))), by positivity,
    fun t ht g hg h6 => ?_⟩
  choose D hD hDle using fun m => h.level hc (n := 2) (by decide) ht m
  refine ⟨∑ m, D m, HasDerivAt.fun_sum fun m _ => hD m, ?_⟩
  have cX := fun m => h.ccCut hc.smooth' ht m
  have cW := fun m => h.ccCut hc.smooth ht m
  have sX := fun m => (h.smCut hc.smooth' m).slice ht
  have sW := fun m => (h.smCut hc.smooth m).slice ht
  have Y0 := interior_Y_nonneg (U := U) (χ := χ) (n := 4) (by decide) t
  have Y1 := interior_Y_nonneg (U := U) (χ := θ) (n := 2) (by decide) t
  have Z0 := interior_Z_nonneg (U := U) θ t
  -- the products with the outer cutoff
  have hcross : ∑ m, ∑ m', ∫ x, interior_cut U θ m' t x ^ 2 * interior_cut U χ m t x ^ 2
      ≤ 9 * S * (interior_Z U θ t * (1 + interior_Y U θ 2 t + interior_Y U χ 4 t)) := by
    have h1 : ∀ m m', ∫ x, interior_cut U θ m' t x ^ 2 * interior_cut U χ m t x ^ 2
        ≤ S * (∫ x, interior_gsq (interior_cut U θ m' t) x)
          * (1 + interior_Y U θ 2 t + interior_Y U χ 4 t) := by
      intro m m'
      refine (interior_cross hS hSob (sX m') ((cX m').hcs h.compact) (cW m).cont
        ((cW m).hcs h.compact)).trans ?_
      have a1 : ∫ x, interior_cut U χ m t x ^ 2 ≤ interior_Y U θ 2 t := by
        refine le_trans (integral_mono (((cW m).pow two_ne_zero).int h.compact)
          (((cX m).pow two_ne_zero).int h.compact) fun x => ?_)
          (Finset.single_le_sum (f := fun m => ∫ x, interior_cut U θ m t x ^ 2)
            (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ m))
        simp only [interior_cut, mul_pow]
        have := hc.le x
        have : χ x ^ 2 ≤ θ x ^ 2 := sq_le_sq' (by linarith [neg_abs_le (χ x)])
          ((le_abs_self _).trans this)
        gcongr
      have a2 : ∫ x, interior_cut U χ m t x ^ 4 ≤ interior_Y U χ 4 t :=
        Finset.single_le_sum (f := fun m => ∫ x, interior_cut U χ m t x ^ 4)
          (fun _ _ => integral_nonneg fun _ => (show Even 4 by decide).pow_nonneg _)
          (Finset.mem_univ m)
      have a3 : 0 ≤ ∫ x, interior_gsq (interior_cut U θ m' t) x :=
        integral_nonneg fun _ => interior_gsq_nonneg _ _
      gcongr
    calc _ ≤ ∑ _m : Fin 3 × Fin 3, ∑ m', S * (∫ x, interior_gsq (interior_cut U θ m' t) x)
          * (1 + interior_Y U θ 2 t + interior_Y U χ 4 t) :=
          Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun m' _ => h1 m m'
      _ = _ := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          rw [interior_Z]
          push_cast
          ring
  -- the products with the velocity
  have hvel : ∫ x, (1 + ∑ l, U l t x ^ 2) * ∑ m, (interior_cut U χ m t x ^ 2) ^ 2
      ≤ 3 * (ε * S) * (4 * ∑ m, ∫ x, interior_cut U χ m t x ^ 2
          * interior_gsq (interior_cut U χ m t) x)
        + (1 + 3 * ((B * g) ^ 2 / (4 * ε))) * interior_Y U χ 4 t := by
    have hp := h.products hS hSob ht (b := B * g) (by positivity) ε0 h6
      (f := fun m x => interior_cut U χ m t x ^ 2)
      (fun m => (sW m).pow 2) (fun m => (cW m).pow two_ne_zero)
    simp only [interior_gsq_sq (sW _), integral_const_mul, ← Finset.mul_sum] at hp
    refine hp.trans (le_of_eq ?_)
    simp only [interior_Y, ← pow_mul]
  set T := ∑ m, ∫ x, interior_cut U χ m t x ^ 2 * interior_gsq (interior_cut U χ m t) x with hT
  have T0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (sq_nonneg _) (interior_gsq_nonneg _ _)
  have ccV : interior_CC K fun x =>
      (1 + ∑ l, U l t x ^ 2) * ∑ m, (interior_cut U χ m t x ^ 2) ^ 2 :=
    (interior_CC.sum fun m _ => ((cW m).pow two_ne_zero).pow two_ne_zero).mul'
      (continuous_const.add (interior_CC.sum fun l _ => (h.ccU ht l).pow two_ne_zero).cont)
  have ccX : ∀ m m', interior_CC K fun x =>
      interior_cut U θ m' t x ^ 2 * interior_cut U χ m t x ^ 2 := fun m m' =>
    ((cX m').pow two_ne_zero).mul ((cW m).cont.pow 2)
  have hQ : ∑ m, ∫ x, interior_cut U χ m t x ^ 2 * interior_Q U χ θ t x
      ≤ (∑ m, ∑ m', ∫ x, interior_cut U θ m' t x ^ 2 * interior_cut U χ m t x ^ 2)
        + 9 * ∫ x, (1 + ∑ l, U l t x ^ 2) * ∑ m, (interior_cut U χ m t x ^ 2) ^ 2 := by
    have cQ : ∀ m, interior_CC K fun x => interior_cut U χ m t x ^ 2 * interior_Q U χ θ t x :=
      fun m => (h.ccQ hc.smooth hc.smooth' ht).mul' ((cW m).cont.pow 2)
    have e : ∀ m, ∑ m', ∫ x, interior_cut U θ m' t x ^ 2 * interior_cut U χ m t x ^ 2
        = ∫ x, ∑ m', interior_cut U θ m' t x ^ 2 * interior_cut U χ m t x ^ 2 := fun m =>
      (integral_finsetSum _ fun m' _ => (ccX m m').int h.compact).symm
    simp only [e]
    rw [← integral_finsetSum _ fun m _ => (cQ m).int h.compact,
      ← integral_finsetSum _ fun m _ => (interior_CC.sum fun m' _ => ccX m m').int h.compact,
      ← integral_const_mul, ← integral_add
        ((interior_CC.sum fun m _ => interior_CC.sum fun m' _ => ccX m m').int h.compact)
        ((ccV.int h.compact).const_mul 9)]
    refine integral_mono ((interior_CC.sum fun m _ => cQ m).int h.compact)
      (((interior_CC.sum fun m _ => interior_CC.sum fun m' _ => ccX m m').int h.compact).add
        ((ccV.int h.compact).const_mul 9)) fun x => ?_
    have h1 : (∑ m, interior_cut U χ m t x ^ 2) ^ 2
        ≤ 9 * ∑ m, (interior_cut U χ m t x ^ 2) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
        (f := fun m => interior_cut U χ m t x ^ 2)
      simpa using this
    have h2 : 0 ≤ 1 + ∑ l, U l t x ^ 2 :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [← Finset.sum_mul, ← Finset.mul_sum, interior_Q]
    calc _ = (∑ m, interior_cut U θ m t x ^ 2) * (∑ m, interior_cut U χ m t x ^ 2)
          + (1 + ∑ l, U l t x ^ 2) * (∑ m, interior_cut U χ m t x ^ 2) ^ 2 := by ring
      _ ≤ (∑ m, interior_cut U θ m t x ^ 2) * (∑ m, interior_cut U χ m t x ^ 2)
          + (1 + ∑ l, U l t x ^ 2) * (9 * ∑ m, (interior_cut U χ m t x ^ 2) ^ 2) := by gcongr
      _ = _ := by ring
  have hsum : ∑ m, D m ≤ -6 * T
      + 16 * c * ∑ m, ∫ x, interior_cut U χ m t x ^ 2 * interior_Q U χ θ t x := by
    calc ∑ m, D m ≤ ∑ m, (-6 * (∫ x, interior_cut U χ m t x ^ 2
          * interior_gsq (interior_cut U χ m t) x)
          + 16 * c * ∫ x, interior_cut U χ m t x ^ 2 * interior_Q U χ θ t x) := by
          refine Finset.sum_le_sum fun m _ => (hDle m).trans (le_of_eq ?_)
          push_cast
          ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  set Y := interior_Y U χ 4 t
  set V := interior_Z U θ t * (1 + interior_Y U θ 2 t + Y) with hV
  have V0 : 0 ≤ V := by positivity
  have hg2 : 1 ≤ g ^ 2 := by nlinarith
  have hεS : 16 * c * (9 * (3 * (ε * S) * 4)) = 4 := by rw [hε]; field_simp; norm_num
  have f0 : 0 ≤ B ^ 2 / (4 * ε) := by positivity
  calc ∑ m, D m ≤ -6 * T + 16 * c * (9 * S * V + 9 * (3 * (ε * S) * (4 * T)
        + (1 + 3 * ((B * g) ^ 2 / (4 * ε))) * Y)) := by
        refine hsum.trans ?_
        gcongr
        refine hQ.trans ?_
        gcongr
    _ = (16 * c * (9 * (3 * (ε * S) * 4)) - 6) * T + 16 * c * (9 * S * V
        + 9 * ((1 + 3 * (B ^ 2 / (4 * ε)) * g ^ 2) * Y)) := by ring
    _ ≤ 0 + 16 * c * (9 * S * V + 9 * ((g ^ 2 + 3 * (B ^ 2 / (4 * ε)) * g ^ 2) * Y)) := by
        rw [hεS]
        gcongr
        linarith
    _ ≤ 16 * c * ((9 * S + 9 * (1 + 3 * (B ^ 2 / (4 * ε)))) * (g ^ 2 * Y + V)) := by
        rw [zero_add]
        gcongr
        have : 0 ≤ g ^ 2 * Y := by positivity
        nlinarith [mul_nonneg hS.le this, mul_nonneg f0 V0]
    _ = _ := by ring

end NoSlip
