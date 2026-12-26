-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.Pieces

/-!
# Partial derivatives of functions of time and space

Scalar functions of time in `(0,1)` and of a point of three-space, their partial derivatives,
integration by parts, and differentiation under the integral.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

/-- The `i`-th partial derivative of a scalar function. -/
def interior_pd (i : Fin 3) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x (ee i)

/-- The time derivative of a scalar function. -/
def interior_dt (f : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ := deriv (fun s => f s x) t

/-- Smooth functions of time in `(0,1)` and space. -/
def interior_Sm (f : ℝ → E → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun z : ℝ × E => f z.1 z.2) (Ioo 0 1 ×ˢ univ)

lemma interior_isOpen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ

lemma interior_Sm.contDiffAt {f : ℝ → E → ℝ} (hf : interior_Sm f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (x : E) : ContDiffAt ℝ ∞ (fun z : ℝ × E => f z.1 z.2) (t, x) :=
  ContDiffOn.contDiffAt hf (interior_isOpen.mem_nhds ⟨ht, mem_univ _⟩)

lemma interior_Sm.slice {f : ℝ → E → ℝ} (hf : interior_Sm f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ ∞ (f t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (hf.contDiffAt ht x).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma interior_Sm.add {f g : ℝ → E → ℝ} (hf : interior_Sm f) (hg : interior_Sm g) :
    interior_Sm (fun t x => f t x + g t x) := ContDiffOn.add hf hg

lemma interior_Sm.sub {f g : ℝ → E → ℝ} (hf : interior_Sm f) (hg : interior_Sm g) :
    interior_Sm (fun t x => f t x - g t x) := ContDiffOn.sub hf hg

lemma interior_Sm.mul {f g : ℝ → E → ℝ} (hf : interior_Sm f) (hg : interior_Sm g) :
    interior_Sm (fun t x => f t x * g t x) := ContDiffOn.mul hf hg

lemma interior_Sm.pow {f : ℝ → E → ℝ} (hf : interior_Sm f) (n : ℕ) :
    interior_Sm (fun t x => f t x ^ n) := ContDiffOn.pow hf n

lemma interior_Sm.sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → E → ℝ}
    (hf : ∀ i ∈ s, interior_Sm (f i)) : interior_Sm (fun t x => ∑ i ∈ s, f i t x) :=
  ContDiffOn.sum hf

lemma interior_Sm.space {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : interior_Sm (fun _ => f) :=
  (hf.comp contDiff_snd).contDiffOn

lemma interior_pd_eq {f : ℝ → E → ℝ} (hf : interior_Sm f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (i : Fin 3) (x : E) :
    interior_pd i (f t) x = fderiv ℝ (fun z : ℝ × E => f z.1 z.2) (t, x) (0, ee i) := by
  have h1 : HasFDerivAt (fun z : ℝ × E => f z.1 z.2)
      (fderiv ℝ (fun z : ℝ × E => f z.1 z.2) (t, x)) (t, x) :=
    ((hf.contDiffAt ht x).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hasFDerivAt_prodMk_right t x
  have h3 := h1.comp x h2
  have h4 : fderiv ℝ (f t) x = _ := h3.fderiv
  rw [interior_pd, h4]
  simp

lemma interior_dt_hasDerivAt {f : ℝ → E → ℝ} (hf : interior_Sm f) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (x : E) : HasDerivAt (fun s => f s x)
      (fderiv ℝ (fun z : ℝ × E => f z.1 z.2) (t, x) (1, 0)) t := by
  have h1 : HasFDerivAt (fun z : ℝ × E => f z.1 z.2)
      (fderiv ℝ (fun z : ℝ × E => f z.1 z.2) (t, x)) (t, x) :=
    ((hf.contDiffAt ht x).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun s : ℝ => (s, x)) (ContinuousLinearMap.inl ℝ ℝ E) t :=
    hasFDerivAt_prodMk_left t x
  have h3 := (h1.comp t h2).hasDerivAt
  have e : ((fderiv ℝ (fun z : ℝ × E => f z.1 z.2) (t, x)).comp
      (ContinuousLinearMap.inl ℝ ℝ E)) 1 = fderiv ℝ (fun z : ℝ × E => f z.1 z.2) (t, x) (1, 0) := by
    simp
  rw [e] at h3
  exact h3

lemma interior_dt_eq {f : ℝ → E → ℝ} (hf : interior_Sm f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (x : E) : interior_dt f t x = fderiv ℝ (fun z : ℝ × E => f z.1 z.2) (t, x) (1, 0) :=
  (interior_dt_hasDerivAt hf ht x).deriv

lemma interior_Sm.hasDerivAt {f : ℝ → E → ℝ} (hf : interior_Sm f) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (x : E) : HasDerivAt (fun s => f s x) (interior_dt f t x) t := by
  rw [interior_dt_eq hf ht]
  exact interior_dt_hasDerivAt hf ht x

lemma interior_Sm.fderiv_apply {f : ℝ → E → ℝ} (hf : interior_Sm f) (v : ℝ × E) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => fderiv ℝ (fun z : ℝ × E => f z.1 z.2) z v)
      (Ioo 0 1 ×ˢ univ) :=
  (ContDiffOn.fderiv_of_isOpen hf interior_isOpen (by simp)).clm_apply contDiffOn_const

lemma interior_Sm.pd {f : ℝ → E → ℝ} (hf : interior_Sm f) (i : Fin 3) :
    interior_Sm (fun t => interior_pd i (f t)) :=
  (hf.fderiv_apply (0, ee i)).congr fun z hz => interior_pd_eq hf hz.1 i z.2

lemma interior_Sm.dt {f : ℝ → E → ℝ} (hf : interior_Sm f) : interior_Sm (interior_dt f) :=
  (hf.fderiv_apply (1, 0)).congr fun z hz => interior_dt_eq hf hz.1 z.2

lemma interior_fderiv_fderiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {F : H → ℝ}
    {z : H} (hF : ContDiffAt ℝ ∞ F z) (v w : H) :
    fderiv ℝ (fun y => fderiv ℝ F y v) z w = fderiv ℝ (fun y => fderiv ℝ F y w) z v := by
  have hsym : IsSymmSndFDerivAt ℝ F z := hF.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h1 : ∀ v : H, fderiv ℝ (fun y => fderiv ℝ F y v) z = (fderiv ℝ (fderiv ℝ F) z).flip v := by
    intro v
    ext w
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  rw [h1, h1]
  simpa using hsym.eq w v

/-- Time and space derivatives commute. -/
lemma interior_dt_pd {f : ℝ → E → ℝ} (hf : interior_Sm f) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (i : Fin 3) (x : E) :
    interior_dt (fun s => interior_pd i (f s)) t x = interior_pd i (interior_dt f t) x := by
  rw [interior_dt_eq (hf.pd i) ht, interior_pd_eq hf.dt ht]
  have hn : Ioo (0 : ℝ) 1 ×ˢ (univ : Set E) ∈ 𝓝 (t, x) := interior_isOpen.mem_nhds ⟨ht, mem_univ _⟩
  have e1 : (fun z : ℝ × E => interior_pd i (f z.1) z.2) =ᶠ[𝓝 (t, x)]
      fun z => fderiv ℝ (fun z : ℝ × E => f z.1 z.2) z (0, ee i) := by
    filter_upwards [hn] with z hz using interior_pd_eq hf hz.1 i z.2
  have e2 : (fun z : ℝ × E => interior_dt f z.1 z.2) =ᶠ[𝓝 (t, x)]
      fun z => fderiv ℝ (fun z : ℝ × E => f z.1 z.2) z (1, 0) := by
    filter_upwards [hn] with z hz using interior_dt_eq hf hz.1 z.2
  rw [e1.fderiv_eq, e2.fderiv_eq]
  exact interior_fderiv_fderiv (hf.contDiffAt ht x) _ _

/-- Second partial derivatives commute. -/
lemma interior_pd_pd {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : E) :
    interior_pd i (interior_pd j f) x = interior_pd j (interior_pd i f) x :=
  interior_fderiv_fderiv hf.contDiffAt _ _

lemma interior_pd_smooth {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (interior_pd i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma interior_pd_add {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3)
    (x : E) : interior_pd i (fun y => f y + g y) x = interior_pd i f x + interior_pd i g x := by
  simp only [interior_pd]
  rw [fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma interior_pd_sub {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3)
    (x : E) : interior_pd i (fun y => f y - g y) x = interior_pd i f x - interior_pd i g x := by
  simp only [interior_pd]
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

lemma interior_pd_mul {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 3)
    (x : E) : interior_pd i (fun y => f y * g y) x
      = interior_pd i f x * g x + f x * interior_pd i g x := by
  simp only [interior_pd]
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  simp
  ring

lemma interior_pd_sum {ι : Type*} {s : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (i : Fin 3) (x : E) :
    interior_pd i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, interior_pd i (f k) x := by
  simp only [interior_pd]
  rw [fderiv_fun_sum fun k hk => (hf k hk).differentiable (by simp) x]
  simp

lemma interior_pd_pow {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (i : Fin 3) (x : E) :
    interior_pd i (fun y => f y ^ (n + 1)) x = (n + 1) * f x ^ n * interior_pd i f x := by
  simp only [interior_pd]
  rw [fderiv_fun_pow (n + 1) (hf.differentiable (by simp) x)]
  simp

lemma interior_pd_congr {f g : E → ℝ} {U : Set E} (hU : IsOpen U) (h : ∀ x ∈ U, f x = g x)
    (i : Fin 3) {x : E} (hx : x ∈ U) : interior_pd i f x = interior_pd i g x := by
  have : f =ᶠ[𝓝 x] g := by filter_upwards [hU.mem_nhds hx] with y hy using h y hy
  rw [interior_pd, interior_pd, this.fderiv_eq]

lemma interior_pd_support {f : E → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (interior_pd i f) := hf.fderiv_apply ℝ (ee i)

lemma interior_pd_tsupport (f : E → ℝ) (i : Fin 3) :
    Function.support (interior_pd i f) ⊆ tsupport f := by
  intro x hx
  by_contra h
  apply hx
  have := fderiv_of_notMem_tsupport (𝕜 := ℝ) h
  simp [interior_pd, this]

/-- Integration by parts. -/
lemma interior_parts {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (i : Fin 3) :
    ∫ x, interior_pd i f x * g x = -∫ x, f x * interior_pd i g x := by
  have cf := hf.continuous
  have cg := hg.continuous
  have cdf := (interior_pd_smooth hf i).continuous
  have cdg := (interior_pd_smooth hg i).continuous
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := f) (g := g) (v := ee i)
    ((cdf.mul cg).integrable_of_hasCompactSupport hs.mul_left)
    ((cf.mul cdg).integrable_of_hasCompactSupport (interior_pd_support hs i).mul_left)
    ((cf.mul cg).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hg.differentiable (by simp) x)
  simp only [interior_pd]
  rw [h, neg_neg]

/-- Differentiation in time under the integral over space. -/
lemma interior_hasDerivAt_integral {f : ℝ → E → ℝ} (hf : interior_Sm f) {K : Set E}
    (hK : IsCompact K) (hs : ∀ t x, x ∉ K → f t x = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => ∫ x, f s x) (∫ x, interior_dt f t x) t := by
  have e1 : ∀ s, ∫ x, f s x = ∫ x in K, f s x := fun s =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hs s x hx).symm
  have e2 : ∫ x, interior_dt f t x = ∫ x in K, interior_dt f t x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have : (fun s => f s x) = fun _ => 0 := funext fun s => hs s x hx
    simp [interior_dt, this]
  simp only [e1, e2]
  have h := (hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := (volume : Measure E)) (f := f)
    (isOpen_Ioo.mem_nhds ht) hK hK.measure_lt_top.ne subset_rfl
    ((ContDiffOn.of_le hf (by simp)).mono (prod_mono_right (subset_univ K)))).hasDerivAt
  convert h using 1
  have hi : IntegrableOn (fun x => fderiv ℝ (fun s => f s x) t) K volume := by
    have : (fun x => fderiv ℝ (fun s => f s x) t)
        = fun x => ContinuousLinearMap.toSpanSingleton ℝ (interior_dt f t x) := by
      funext x
      ext
      simp [interior_dt]
    rw [this]
    refine ContinuousOn.integrableOn_compact hK (Continuous.continuousOn ?_)
    exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
      (hf.dt.slice ht).continuous
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

end NoSlip
