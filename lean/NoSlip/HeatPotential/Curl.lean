-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.HeatPotential.Newton

/-!
# The curl of the time integral of the flow

The identity `curl curl = grad div - Δ`, and the relation of `curl (-Δ)⁻¹ e^{tΔ} curl f` to the
heat flow of `f` and to a gradient.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

namespace NoSlip

attribute [local instance] heatPot_completeSpace_clm

/-- The curl as a linear function of the derivative. -/
def heatPot_curlL : (E →L[ℝ] E) →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := fun D => WithLp.toLp 2 ![D (ee 1) 2 - D (ee 2) 1, D (ee 2) 0 - D (ee 0) 2,
      D (ee 0) 1 - D (ee 1) 0]
    map_add' := fun D D' => by
      ext j; fin_cases j <;> simp <;> ring
    map_smul' := fun c D => by
      ext j; fin_cases j <;> simp <;> ring }

theorem heatPot_curl_eq (u : E → E) (x : E) : curl u x = heatPot_curlL (fderiv ℝ u x) := rfl

/-- The divergence as a linear function of the derivative. -/
def heatPot_divL : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ∑ i, (EuclideanSpace.proj i : E →L[ℝ] ℝ) ∘L ContinuousLinearMap.apply ℝ E (ee i)

theorem heatPot_divg_eq (u : E → E) (x : E) : divg u x = heatPot_divL (fderiv ℝ u x) := by
  simp [heatPot_divL, divg]

/-- The gradient of a scalar function, by partial derivatives. -/
def heatPot_gradS (p : E → ℝ) (x : E) : E := WithLp.toLp 2 fun i => fderiv ℝ p x (ee i)

/-- The vector with given partial derivatives as a linear function of the derivative. -/
def heatPot_gradL : (E →L[ℝ] ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap
  { toFun := fun D => WithLp.toLp 2 fun i => D (ee i)
    map_add' := fun D D' => by ext j; simp
    map_smul' := fun c D => by ext j; simp }

theorem heatPot_gradS_eq (p : E → ℝ) (x : E) :
    heatPot_gradS p x = heatPot_gradL (fderiv ℝ p x) := rfl

namespace heatPot_Test

variable {f : E → E}

theorem curl (hf : heatPot_Test f) : heatPot_Test (curl f) := hf.fderiv.clm heatPot_curlL

theorem divg (hf : heatPot_Test f) : heatPot_Test (divg f) := by
  have h := hf.fderiv.clm heatPot_divL
  rwa [show (fun x => heatPot_divL (_root_.fderiv ℝ f x)) = NoSlip.divg f from
    funext fun x => (heatPot_divg_eq f x).symm] at h

theorem gradS {p : E → ℝ} (hp : heatPot_Test p) : heatPot_Test (heatPot_gradS p) :=
  hp.fderiv.clm heatPot_gradL

end heatPot_Test

/-- The curl falls on the field. -/
theorem heatPot_curl_newton {f : E → E} (hf : heatPot_Test f) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    curl (heatPot_newton f t) x = heatPot_newton (curl f) t x := by
  rw [heatPot_curl_eq, heatPot_newton_fderiv hf ht]
  exact (heatPot_newton_clm hf.fderiv heatPot_curlL ht x).symm

theorem heatPot_gradS_newton {p : E → ℝ} (hp : heatPot_Test p) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    heatPot_gradS (heatPot_newton p t) x = heatPot_newton (heatPot_gradS p) t x := by
  rw [heatPot_gradS_eq, heatPot_newton_fderiv hp ht]
  exact (heatPot_newton_clm hp.fderiv heatPot_gradL ht x).symm

/-- `curl curl = grad div - Δ`. -/
theorem heatPot_curl_curl {f : E → E} (hf : heatPot_Test f) (x : E) :
    curl (curl f) x = heatPot_gradS (divg f) x + (-1 : ℝ) • heatPot_lap f x := by
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hf.fderiv.smooth.differentiable (by simp) x).hasFDerivAt
  set D := fderiv ℝ (fderiv ℝ f) x with hD
  have hsymm : ∀ u v, D u v = D v u := fun u v =>
    (hf.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  have h1 : fderiv ℝ (curl f) x = heatPot_curlL ∘L D :=
    (heatPot_curlL.hasFDerivAt.comp x hd).fderiv
  have h2 : fderiv ℝ (divg f) x = heatPot_divL ∘L D := by
    rw [show divg f = fun y => heatPot_divL (fderiv ℝ f y) from funext (heatPot_divg_eq f)]
    exact (heatPot_divL.hasFDerivAt.comp x hd).fderiv
  have h3 : ∀ i, fderiv ℝ (fun y => fderiv ℝ f y (ee i)) x (ee i) = D (ee i) (ee i) := by
    intro i
    have := ((ContinuousLinearMap.apply ℝ E (ee i)).hasFDerivAt.comp x hd).fderiv
    change fderiv ℝ (fun y => fderiv ℝ f y (ee i)) x = _ at this
    rw [this]; rfl
  rw [heatPot_curl_eq, h1, heatPot_gradS_eq, h2, heatPot_lap]
  simp only [h3]
  have h01 := hsymm (ee 0) (ee 1)
  have h02 := hsymm (ee 0) (ee 2)
  have h12 := hsymm (ee 1) (ee 2)
  ext j
  fin_cases j <;>
    simp [heatPot_curlL, heatPot_gradL, heatPot_divL, Fin.sum_univ_three, h01, h02, h12] <;> ring

/-- The curl of the potential is the heat flow up to a gradient. -/
theorem heatPot_curl_potential {f : E → E} (hf : heatPot_Test f) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    curl (heatPot_newton (curl f) t) x =
      heatPot_gradS (heatPot_newton (divg f) t) x + heatPot_flow t f x := by
  rw [heatPot_curl_newton hf.curl ht, heatPot_gradS_newton hf.divg ht,
    show curl (curl f) = fun x => heatPot_gradS (divg f) x + (-1 : ℝ) • heatPot_lap f x from
      funext (heatPot_curl_curl hf),
    heatPot_newton_add hf.divg.gradS (hf.lap.const_smul (-1)) ht]
  congr 1
  have h := heatPot_newton_clm hf.lap ((-1 : ℝ) • ContinuousLinearMap.id ℝ E) ht x
  refine h.trans ?_
  rw [heatPot_newton_of_lap hf ht]
  simp

/-- A gradient is orthogonal to the solenoidal test fields. -/
theorem heatPot_gradS_orthogonal {P : E → ℝ} (hP : ContDiff ℝ ∞ P) {ψ : E → E}
    (hψ : IsTestField univ ψ) : ∫ x, inner ℝ (heatPot_gradS P x) (ψ x) = 0 := by
  have hT : heatPot_Test ψ := ⟨hψ.smooth, hψ.compact⟩
  have hcomp : ∀ i, heatPot_Test (fun x => ψ x i) := fun i =>
    hT.clm (EuclideanSpace.proj i : E →L[ℝ] ℝ)
  have hPc := hP.continuous
  have hPd : ∀ i, Continuous (fun x => fderiv ℝ P x (ee i)) := fun i =>
    (hP.continuous_fderiv (by simp)).clm_apply continuous_const
  have hder : ∀ i x, fderiv ℝ (fun x => ψ x i) x (ee i) = fderiv ℝ ψ x (ee i) i := by
    intro i x
    have h := ((EuclideanSpace.proj i : E →L[ℝ] ℝ).hasFDerivAt.comp x
      (hψ.smooth.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (fun x => ψ x i) x = _ at h
    rw [h]; rfl
  have hint1 : ∀ i, Integrable (fun x => fderiv ℝ P x (ee i) * ψ x i) (volume : Measure E) :=
    fun i => ((hPd i).mul (hcomp i).continuous).integrable_of_hasCompactSupport
      (hcomp i).compact.mul_left
  have hint2 : ∀ i, Integrable (fun x => P x * fderiv ℝ (fun x => ψ x i) x (ee i))
      (volume : Measure E) := fun i =>
    (hPc.mul ((hcomp i).pderiv (ee i)).continuous).integrable_of_hasCompactSupport
      ((hcomp i).pderiv (ee i)).compact.mul_left
  have hint3 : ∀ i, Integrable (fun x => P x * ψ x i) (volume : Measure E) := fun i =>
    (hPc.mul (hcomp i).continuous).integrable_of_hasCompactSupport (hcomp i).compact.mul_left
  have hparts : ∀ i, ∫ x, fderiv ℝ P x (ee i) * ψ x i =
      -∫ x, P x * fderiv ℝ (fun x => ψ x i) x (ee i) := by
    intro i
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint1 i) (hint2 i) (hint3 i)
      (fun x _ => hP.differentiable (by simp) x)
      (fun x _ => (hcomp i).smooth.differentiable (by simp) x), neg_neg]
  have hinner : ∀ x, inner ℝ (heatPot_gradS P x) (ψ x) =
      ∑ i, fderiv ℝ P x (ee i) * ψ x i := by
    intro x
    simp [PiLp.inner_apply, heatPot_gradS, mul_comm]
  simp only [hinner]
  rw [integral_finsetSum _ fun i _ => hint1 i]
  simp only [hparts, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => hint2 i, neg_eq_zero]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  have h := hψ.div_free x
  simp only [hder, ← Finset.mul_sum]
  rw [divg] at h
  simp [h]

end NoSlip
