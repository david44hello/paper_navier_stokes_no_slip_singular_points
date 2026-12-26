-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Interior.Ineq

/-!
# The equation for the antisymmetric part of the velocity gradient

The antisymmetric derivatives `∂ⱼ uₖ - ∂ₖ uⱼ` satisfy a heat equation without pressure whose
source is in divergence form. A cutoff in space keeps this form.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- Smooth components of a velocity that vanish outside a compact set, and a smooth pressure, that
solve the Navier-Stokes equations in a ball. -/
structure interior_Flow (U : Fin 3 → ℝ → E → ℝ) (P : ℝ → E → ℝ) (K : Set E) (y : E) (R : ℝ) :
    Prop where
  smU : ∀ k, interior_Sm (U k)
  smP : interior_Sm P
  compact : IsCompact K
  zero : ∀ k t x, x ∉ K → U k t x = 0
  mom : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball y R, interior_dt (U k) t x
    + ∑ l, U l t x * interior_pd l (U k t) x - ∑ l, interior_pd l (interior_pd l (U k t)) x
    + interior_pd k (P t) x = 0
  div : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ ball y R, ∑ l, interior_pd l (U l t) x = 0

/-- The antisymmetric derivative `∂ⱼ uₖ - ∂ₖ uⱼ`. -/
def interior_vort (U : Fin 3 → ℝ → E → ℝ) (m : Fin 3 × Fin 3) (t : ℝ) (x : E) : ℝ :=
  interior_pd m.1 (U m.2 t) x - interior_pd m.2 (U m.1 t) x

/-- The Lamb vector. -/
def interior_lamb (U : Fin 3 → ℝ → E → ℝ) (k : Fin 3) (t : ℝ) (x : E) : ℝ :=
  ∑ l, U l t x * interior_vort U (l, k) t x

/-- The Laplacian of a scalar function. -/
def interior_lap (f : E → ℝ) (x : E) : ℝ := ∑ l, interior_pd l (interior_pd l f) x

lemma interior_lap_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (interior_lap f) :=
  ContDiff.sum fun l _ => interior_pd_smooth (interior_pd_smooth hf l) l

lemma interior_pd_lap {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) (x : E) :
    interior_pd j (interior_lap f) x = interior_lap (interior_pd j f) x := by
  have h1 : interior_pd j (interior_lap f) x
      = ∑ l, interior_pd j (interior_pd l (interior_pd l f)) x :=
    interior_pd_sum (fun l _ => interior_pd_smooth (interior_pd_smooth hf l) l) j x
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [interior_pd_pd (interior_pd_smooth hf l) j l x]
  congr 1
  funext z
  exact interior_pd_pd hf j l z

lemma interior_lap_sub {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    interior_lap (fun y => f y - g y) x = interior_lap f x - interior_lap g x := by
  simp only [interior_lap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : interior_pd l (fun y => f y - g y) = fun y => interior_pd l f y - interior_pd l g y :=
    funext fun z => interior_pd_sub hf hg l z
  rw [this, interior_pd_sub (interior_pd_smooth hf l) (interior_pd_smooth hg l)]

/-- The Laplacian of a product, with the first derivatives in divergence form. -/
lemma interior_lap_mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    f x * interior_lap g x = interior_lap (fun y => f y * g y) x
      + (∑ l, interior_pd l (fun y => -2 * interior_pd l f y * g y) x) + interior_lap f x * g x := by
  simp only [interior_lap, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hdf := interior_pd_smooth hf l
  have hdg := interior_pd_smooth hg l
  have h1 : interior_pd l (fun y => f y * g y)
      = fun y => interior_pd l f y * g y + f y * interior_pd l g y :=
    funext fun z => interior_pd_mul hf hg l z
  have h2 : interior_pd l (fun y => -2 * interior_pd l f y) x
      = -2 * interior_pd l (interior_pd l f) x := by
    rw [interior_pd_mul contDiff_const hdf]
    simp [interior_pd]
  rw [h1, interior_pd_add (hdf.mul hg) (hf.mul hdg), interior_pd_mul hdf hg, interior_pd_mul hf hdg,
    interior_pd_mul (contDiff_const.mul hdf) hg, h2]
  ring

variable {U : Fin 3 → ℝ → E → ℝ} {P : ℝ → E → ℝ} {K : Set E} {y : E} {R : ℝ}

lemma interior_Flow.smVort (h : interior_Flow U P K y R) (m : Fin 3 × Fin 3) :
    interior_Sm (interior_vort U m) := ((h.smU m.2).pd m.1).sub ((h.smU m.1).pd m.2)

lemma interior_Flow.smLamb (h : interior_Flow U P K y R) (k : Fin 3) :
    interior_Sm (interior_lamb U k) :=
  interior_Sm.sum fun l _ => (h.smU l).mul (h.smVort (l, k))

/-- The momentum equation with the Lamb vector and the total pressure. -/
lemma interior_Flow.mom' (h : interior_Flow U P K y R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (k : Fin 3)
    {x : E} (hx : x ∈ ball y R) : interior_dt (U k) t x = interior_lap (U k t) x
      - interior_lamb U k t x
      - interior_pd k (fun z => P t z + ∑ l, (1 / 2 * U l t z) * U l t z) x := by
  have sU : ∀ l, ContDiff ℝ ∞ (U l t) := fun l => (h.smU l).slice ht
  have sU2 : ∀ l, ContDiff ℝ ∞ fun z => (1 / 2 : ℝ) * U l t z := fun l => contDiff_const.mul (sU l)
  have h1 : interior_pd k (fun z => P t z + ∑ l, (1 / 2 * U l t z) * U l t z) x
      = interior_pd k (P t) x + ∑ l, U l t x * interior_pd k (U l t) x := by
    rw [interior_pd_add (h.smP.slice ht) (ContDiff.sum fun l _ => (sU2 l).mul (sU l)),
      interior_pd_sum fun l _ => (sU2 l).mul (sU l)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [interior_pd_mul (sU2 l) (sU l), interior_pd_mul contDiff_const (sU l)]
    simp only [interior_pd, fderiv_fun_const]
    simp
    ring
  have h2 := h.mom k t ht x hx
  have h3 : interior_lamb U k t x = ∑ l, U l t x * interior_pd l (U k t) x
      - ∑ l, U l t x * interior_pd k (U l t) x := by
    simp only [interior_lamb, interior_vort, mul_sub, Finset.sum_sub_distrib]
  rw [h1, h3, interior_lap]
  linarith

/-- The heat equation of the antisymmetric derivatives. -/
lemma interior_Flow.vort_eq (h : interior_Flow U P K y R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (m : Fin 3 × Fin 3) {x : E} (hx : x ∈ ball y R) :
    interior_dt (interior_vort U m) t x = interior_lap (interior_vort U m t) x
      - interior_pd m.1 (interior_lamb U m.2 t) x + interior_pd m.2 (interior_lamb U m.1 t) x := by
  obtain ⟨j, k⟩ := m
  have sU : ∀ l, ContDiff ℝ ∞ (U l t) := fun l => (h.smU l).slice ht
  have sL : ∀ l, ContDiff ℝ ∞ (interior_lap (U l t)) := fun l => interior_lap_smooth (sU l)
  have sB : ∀ l, ContDiff ℝ ∞ (interior_lamb U l t) := fun l => (h.smLamb l).slice ht
  set q : E → ℝ := fun z => P t z + ∑ l, (1 / 2 * U l t z) * U l t z with hq
  have sq : ContDiff ℝ ∞ q := (h.smP.slice ht).add
    (ContDiff.sum fun l _ => (contDiff_const.mul (sU l)).mul (sU l))
  have h1 : ∀ i l, interior_pd i (interior_dt (U l) t) x = interior_lap (interior_pd i (U l t)) x
      - interior_pd i (interior_lamb U l t) x - interior_pd i (interior_pd l q) x := by
    intro i l
    rw [interior_pd_congr isOpen_ball (fun z hz => h.mom' ht l hz) i hx,
      interior_pd_sub ((sL l).sub (sB l)) (interior_pd_smooth sq l),
      interior_pd_sub (sL l) (sB l), interior_pd_lap (sU l)]
  have h2 : interior_dt (interior_vort U (j, k)) t x
      = interior_pd j (interior_dt (U k) t) x - interior_pd k (interior_dt (U j) t) x := by
    rw [← interior_dt_pd (h.smU k) ht, ← interior_dt_pd (h.smU j) ht]
    exact ((((h.smU k).pd j).hasDerivAt ht x).sub (((h.smU j).pd k).hasDerivAt ht x)).deriv
  have h3 : interior_lap (interior_vort U (j, k) t) x = interior_lap (interior_pd j (U k t)) x
      - interior_lap (interior_pd k (U j t)) x :=
    interior_lap_sub (interior_pd_smooth (sU k) j) (interior_pd_smooth (sU j) k) x
  rw [h2, h1, h1, h3, interior_pd_pd sq j k]
  ring

/-- The flux of the localized equation. -/
def interior_flux (U : Fin 3 → ℝ → E → ℝ) (χ : E → ℝ) (m : Fin 3 × Fin 3) (t : ℝ) (l : Fin 3)
    (x : E) : ℝ :=
  -2 * interior_pd l χ x * interior_vort U m t x
    + ((if l = m.1 then (-1 : ℝ) else 0) * (χ x * interior_lamb U m.2 t x)
      + (if l = m.2 then (1 : ℝ) else 0) * (χ x * interior_lamb U m.1 t x))

/-- The remaining source of the localized equation. -/
def interior_rest (U : Fin 3 → ℝ → E → ℝ) (χ : E → ℝ) (m : Fin 3 × Fin 3) (t : ℝ) (x : E) : ℝ :=
  interior_lap χ x * interior_vort U m t x + interior_pd m.1 χ x * interior_lamb U m.2 t x
    - interior_pd m.2 χ x * interior_lamb U m.1 t x

lemma interior_Flow.smFlux (h : interior_Flow U P K y R) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (m : Fin 3 × Fin 3) (l : Fin 3) :
    ContDiff ℝ ∞ (interior_flux U χ m t l) := by
  have sB : ∀ l, ContDiff ℝ ∞ (interior_lamb U l t) := fun l => (h.smLamb l).slice ht
  exact ((contDiff_const.mul (interior_pd_smooth hχ l)).mul ((h.smVort m).slice ht)).add
    ((contDiff_const.mul (hχ.mul (sB _))).add (contDiff_const.mul (hχ.mul (sB _))))

/-- The localized equation on the whole space. -/
lemma interior_Flow.cut_eq (h : interior_Flow U P K y R) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ ball y R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (m : Fin 3 × Fin 3) (x : E) :
    interior_dt (fun s z => χ z * interior_vort U m s z) t x
      = interior_lap (fun z => χ z * interior_vort U m t z) x
        + (∑ l, interior_pd l (interior_flux U χ m t l) x) + interior_rest U χ m t x := by
  have sA := (h.smVort m).slice ht
  have sB : ∀ l, ContDiff ℝ ∞ (interior_lamb U l t) := fun l => (h.smLamb l).slice ht
  have h1 : interior_dt (fun s z => χ z * interior_vort U m s z) t x
      = χ x * interior_dt (interior_vort U m) t x :=
    (((h.smVort m).hasDerivAt ht x).const_mul (χ x)).deriv
  have h2 : ∑ l, interior_pd l (interior_flux U χ m t l) x
      = (∑ l, interior_pd l (fun z => -2 * interior_pd l χ z * interior_vort U m t z) x)
        - (interior_pd m.1 χ x * interior_lamb U m.2 t x
          + χ x * interior_pd m.1 (interior_lamb U m.2 t) x)
        + (interior_pd m.2 χ x * interior_lamb U m.1 t x
          + χ x * interior_pd m.2 (interior_lamb U m.1 t) x) := by
    have e : ∀ l, interior_pd l (interior_flux U χ m t l) x
        = interior_pd l (fun z => -2 * interior_pd l χ z * interior_vort U m t z) x
          + ((if l = m.1 then (-1 : ℝ) else 0) * (interior_pd l χ x * interior_lamb U m.2 t x
            + χ x * interior_pd l (interior_lamb U m.2 t) x)
          + (if l = m.2 then (1 : ℝ) else 0) * (interior_pd l χ x * interior_lamb U m.1 t x
            + χ x * interior_pd l (interior_lamb U m.1 t) x)) := by
      intro l
      unfold interior_flux
      rw [interior_pd_add ((contDiff_const.mul (interior_pd_smooth hχ l)).mul sA)
        ((contDiff_const.mul (hχ.mul (sB _))).add (contDiff_const.mul (hχ.mul (sB _)))),
        interior_pd_add (contDiff_const.mul (hχ.mul (sB _))) (contDiff_const.mul (hχ.mul (sB _))),
        interior_pd_mul contDiff_const (hχ.mul (sB _)),
        interior_pd_mul contDiff_const (hχ.mul (sB _)),
        interior_pd_mul hχ (sB _), interior_pd_mul hχ (sB _)]
      simp only [interior_pd, fderiv_fun_const]
      simp
    simp only [e, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    ring
  have h3 : χ x * interior_dt (interior_vort U m) t x = χ x * (interior_lap (interior_vort U m t) x
      - interior_pd m.1 (interior_lamb U m.2 t) x + interior_pd m.2 (interior_lamb U m.1 t) x) := by
    by_cases hx : x ∈ tsupport χ
    · rw [h.vort_eq ht m (hs hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [h1, h3, h2, interior_rest]
  have h4 := interior_lap_mul hχ sA x
  linear_combination h4

end NoSlip
