-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NoSlip.FormFlow.Semigroup

/-!
# The two resolvents of a graph

`V` is a Hilbert space with two maps `p : V → H` and `q : V → K` such that
`‖v‖² = ‖p v‖² + ‖q v‖²` and `p v = 0` implies `q v = 0`: the graph of a closed operator `d`,
with its coordinate maps. Then `p p*` is `(1 + d* d)⁻¹` and `1 - q q*` is `(1 + d d*)⁻¹`,
and `q p*` is `d (1 + d* d)⁻¹`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

noncomputable section

namespace NoSlip

variable {H K V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- `V` with the maps `p`, `q` is the graph of a closed operator. -/
structure formFlow_IsGraph (p : V →L[ℝ] H) (q : V →L[ℝ] K) : Prop where
  inner_add : ∀ v w, inner ℝ (p v) (p w) + inner ℝ (q v) (q w) = inner ℝ v w
  inj : ∀ v, p v = 0 → q v = 0

/-- The adjoint of a bounded operator. -/
def formFlow_adj (p : V →L[ℝ] H) : H →L[ℝ] V := ContinuousLinearMap.adjoint p

theorem formFlow_adj_left (p : V →L[ℝ] H) (x : H) (v : V) :
    inner ℝ (formFlow_adj p x) v = inner ℝ x (p v) :=
  ContinuousLinearMap.adjoint_inner_left p v x

theorem formFlow_adj_right (p : V →L[ℝ] H) (x : H) (v : V) :
    inner ℝ v (formFlow_adj p x) = inner ℝ (p v) x :=
  ContinuousLinearMap.adjoint_inner_right p v x

/-- `(1 + d* d)⁻¹`. -/
def formFlow_R (p : V →L[ℝ] H) : H →L[ℝ] H := p ∘L formFlow_adj p

/-- `(1 + d d*)⁻¹`. -/
def formFlow_Q (q : V →L[ℝ] K) : K →L[ℝ] K := 1 - q ∘L formFlow_adj q

/-- `d (1 + d* d)⁻¹`. -/
def formFlow_B (p : V →L[ℝ] H) (q : V →L[ℝ] K) : H →L[ℝ] K := q ∘L formFlow_adj p

theorem formFlow_R_apply (p : V →L[ℝ] H) (x : H) :
    formFlow_R p x = p (formFlow_adj p x) := rfl

theorem formFlow_Q_apply (q : V →L[ℝ] K) (y : K) :
    formFlow_Q q y = y - q (formFlow_adj q y) := rfl

omit [CompleteSpace K] in
theorem formFlow_B_apply (p : V →L[ℝ] H) (q : V →L[ℝ] K) (x : H) :
    formFlow_B p q x = q (formFlow_adj p x) := rfl

variable {p : V →L[ℝ] H} {q : V →L[ℝ] K} (h : formFlow_IsGraph p q)

include h

omit [CompleteSpace H] [CompleteSpace K] [CompleteSpace V] in
theorem formFlow_norm_sq (v : V) : ‖p v‖ ^ 2 + ‖q v‖ ^ 2 = ‖v‖ ^ 2 := by
  have := h.inner_add v v
  simpa only [real_inner_self_eq_norm_sq] using this

theorem formFlow_adj_add (v : V) : formFlow_adj p (p v) + formFlow_adj q (q v) = v := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_add_left, formFlow_adj_left, formFlow_adj_left, h.inner_add]

omit [CompleteSpace K] in
theorem formFlow_adj_p_norm (x : H) : ‖formFlow_adj p x‖ ≤ ‖x‖ := by
  have h1 : ‖formFlow_adj p x‖ ^ 2 ≤ ‖x‖ * ‖formFlow_adj p x‖ := by
    rw [← real_inner_self_eq_norm_sq, formFlow_adj_left]
    refine (real_inner_le_norm _ _).trans ?_
    have h2 : ‖p (formFlow_adj p x)‖ ≤ ‖formFlow_adj p x‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      nlinarith [formFlow_norm_sq h (formFlow_adj p x), sq_nonneg ‖q (formFlow_adj p x)‖]
    gcongr
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg x]

omit [CompleteSpace H] in
theorem formFlow_adj_q_norm (y : K) : ‖formFlow_adj q y‖ ≤ ‖y‖ := by
  have h1 : ‖formFlow_adj q y‖ ^ 2 ≤ ‖y‖ * ‖formFlow_adj q y‖ := by
    rw [← real_inner_self_eq_norm_sq, formFlow_adj_left]
    refine (real_inner_le_norm _ _).trans ?_
    have h2 : ‖q (formFlow_adj q y)‖ ≤ ‖formFlow_adj q y‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      nlinarith [formFlow_norm_sq h (formFlow_adj q y), sq_nonneg ‖p (formFlow_adj q y)‖]
    gcongr
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg y]

omit [CompleteSpace K] in
theorem formFlow_R_isRes : formFlow_IsRes (formFlow_R p) where
  symm x y := (formFlow_adj_right p y (formFlow_adj p x)).symm.trans
    (formFlow_adj_left p x (formFlow_adj p y))
  nonneg x := by
    rw [formFlow_R_apply, ← formFlow_adj_right, real_inner_self_eq_norm_sq]; positivity
  le_one x := by
    rw [formFlow_R_apply, ← formFlow_adj_right, real_inner_self_eq_norm_sq]
    have := formFlow_adj_p_norm h x
    gcongr

omit [CompleteSpace H] in
theorem formFlow_Q_isRes : formFlow_IsRes (formFlow_Q q) where
  symm x y := by
    rw [formFlow_Q_apply, formFlow_Q_apply, inner_sub_left, inner_sub_right,
      ← formFlow_adj_right, formFlow_adj_left]
  nonneg x := by
    rw [formFlow_Q_apply, inner_sub_left, ← formFlow_adj_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, sub_nonneg]
    have := formFlow_adj_q_norm h x
    gcongr
  le_one x := by
    rw [formFlow_Q_apply, inner_sub_left, ← formFlow_adj_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖formFlow_adj q x‖]

/-- `(1 + d d*)⁻¹ d = d (1 + d* d)⁻¹` on the domain. -/
theorem formFlow_Q_q (v : V) : formFlow_Q q (q v) = formFlow_B p q (p v) := by
  have h1 : formFlow_adj p (p v) = v - formFlow_adj q (q v) :=
    eq_sub_of_add_eq (formFlow_adj_add h v)
  rw [formFlow_Q_apply, formFlow_B_apply, h1, map_sub]

/-- The intertwining of the two resolvents. -/
theorem formFlow_B_R :
    formFlow_B p q ∘L formFlow_R p = formFlow_Q q ∘L formFlow_B p q := by
  ext x
  exact (formFlow_Q_q h (formFlow_adj p x)).symm

omit [CompleteSpace H] in
/-- The kernel of `(1 + d d*)⁻¹` is zero. -/
theorem formFlow_Q_ker (y : K) (hy : formFlow_Q q y = 0) : y = 0 := by
  have h1 : q (formFlow_adj q y) = y := (sub_eq_zero.mp hy).symm
  have h2 : ‖formFlow_adj q y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, formFlow_adj_left, h1, real_inner_self_eq_norm_sq]
  have h3 : ‖p (formFlow_adj q y)‖ ^ 2 = 0 := by
    have := formFlow_norm_sq h (formFlow_adj q y)
    rw [h1, h2] at this
    linarith
  rw [← h1, h.inj _ (by simpa using h3)]

omit [CompleteSpace H] in
theorem formFlow_E_Q_zero {t : ℝ} (ht : t ≤ 0) : formFlow_E (formFlow_Q q) t = 1 := by
  ext y
  rw [formFlow_E_nonpos _ ht]
  exact formFlow_P_eq _ _ fun z hz => by rw [formFlow_Q_ker h z hz, inner_zero_left]

omit h in
theorem formFlow_adj_eq_zero (x : H) (hx : formFlow_R p x = 0) : formFlow_adj p x = 0 := by
  have : ‖formFlow_adj p x‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, formFlow_adj_right, ← formFlow_R_apply, hx,
      inner_zero_left]
  simpa using this

omit h in
theorem formFlow_E_R_zero {t : ℝ} (ht : t ≤ 0) (v : V) :
    formFlow_E (formFlow_R p) t (p v) = p v := by
  rw [formFlow_E_nonpos _ ht]
  exact formFlow_P_eq _ _ fun x hx => by
    rw [← formFlow_adj_left, formFlow_adj_eq_zero x hx, inner_zero_left]

/-- The gradient flow `d e^{-t d* d}` for `t > 0`, with values in `K`. -/
def formFlow_N (p : V →L[ℝ] H) (q : V →L[ℝ] K) (t : ℝ) : H →L[ℝ] K :=
  formFlow_B p q ∘L formFlow_calc (formFlow_R p) (formFlow_g t)

/-- The gradient flow in terms of the calculus on `K`. -/
theorem formFlow_N_eq (t : ℝ) (x : H) :
    formFlow_N p q t x = formFlow_calc (formFlow_Q q) (formFlow_g t) (formFlow_B p q x) :=
  DFunLike.congr_fun (formFlow_calc_comm (formFlow_R_isRes h) (formFlow_Q_isRes h) _
    (formFlow_B_R h) (formFlow_g t)) x

omit h [CompleteSpace K] in
theorem formFlow_N_apply (t : ℝ) (x : H) :
    formFlow_N p q t x = q (formFlow_adj p (formFlow_calc (formFlow_R p) (formFlow_g t) x)) :=
  rfl

omit [CompleteSpace K] in
theorem formFlow_E_R_apply {t : ℝ} (ht : 0 < t) (x : H) : formFlow_E (formFlow_R p) t x
    = p (formFlow_adj p (formFlow_calc (formFlow_R p) (formFlow_g t) x)) := by
  rw [formFlow_E_pos _ ht, formFlow_calc_f' (formFlow_R_isRes h), formFlow_R_apply]

theorem formFlow_N_of_mem {t : ℝ} (ht : 0 < t) (v : V) :
    formFlow_N p q t (p v) = formFlow_E (formFlow_Q q) t (q v) := by
  rw [formFlow_N_eq h, formFlow_E_pos _ ht, formFlow_calc_f (formFlow_Q_isRes h),
    formFlow_Q_q h]

theorem formFlow_N_ker (t : ℝ) (x : H) (hx : formFlow_R p x = 0) : formFlow_N p q t x = 0 := by
  rw [formFlow_N_eq h, formFlow_B_apply, formFlow_adj_eq_zero x hx, map_zero, map_zero]

theorem formFlow_N_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (x : H) :
    formFlow_N p q (s + t) x = formFlow_E (formFlow_Q q) s (formFlow_N p q t x) := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0, zero_add, formFlow_E_Q_zero h le_rfl]; rfl
  · rw [formFlow_N_eq h, formFlow_N_eq h, ← formFlow_f_mul_g h0 ht, formFlow_E_pos _ h0,
      formFlow_calc_mul_apply (formFlow_Q_isRes h)]

theorem formFlow_N_add' {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (x : H) :
    formFlow_N p q (s + t) x = formFlow_N p q s (formFlow_E (formFlow_R p) t x) := by
  rcases ht.eq_or_lt with h0 | h0
  · have := formFlow_N_ker h s _ (formFlow_sub_P (formFlow_R p) x)
    rw [map_sub, sub_eq_zero] at this
    rw [← h0, add_zero, formFlow_E_nonpos _ le_rfl, this]
  · rw [formFlow_N, formFlow_N, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      add_comm, ← formFlow_f_mul_g h0 hs, mul_comm, formFlow_E_pos _ h0,
      formFlow_calc_mul_apply (formFlow_R_isRes h)]

omit [CompleteSpace K] in
/-- `‖d (1 + d* d)⁻¹ x‖² = ⟨(r - r²)(R) x, x⟩`. -/
theorem formFlow_B_norm_sq (x : H) : ‖formFlow_B p q x‖ ^ 2
    = inner ℝ (formFlow_calc (formFlow_R p) (formFlow_id * (1 - formFlow_id)) x) x := by
  have hR := formFlow_R_isRes h
  have h1 := formFlow_norm_sq h (formFlow_adj p x)
  rw [← formFlow_B_apply p q, ← formFlow_R_apply] at h1
  have h2 : ‖formFlow_adj p x‖ ^ 2 = inner ℝ (formFlow_R p x) x := by
    rw [← real_inner_self_eq_norm_sq, formFlow_adj_right, ← formFlow_R_apply]
  have h3 : ‖formFlow_R p x‖ ^ 2 = inner ℝ (formFlow_R p (formFlow_R p x)) x := by
    rw [hR.symm, real_inner_self_eq_norm_sq]
  rw [mul_sub, mul_one, map_sub, sub_apply, formFlow_calc_mul_apply hR,
    formFlow_calc_id hR, inner_sub_left, ← h2, ← h3]
  linarith

omit [CompleteSpace K] in
theorem formFlow_N_norm {t : ℝ} (ht : 0 < t) : ‖formFlow_N p q t‖ ≤ t ^ (-(1 / 2) : ℝ) := by
  have hR := formFlow_R_isRes h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : (t ^ (-(1 / 2) : ℝ)) ^ 2 = t⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg_one]; norm_num
  rw [mul_pow, h1]
  change ‖formFlow_B p q (formFlow_calc (formFlow_R p) (formFlow_g t) x)‖ ^ 2 ≤ _
  rw [formFlow_B_norm_sq h, ← formFlow_calc_mul_apply hR, ← formFlow_calc_symm hR,
    ← formFlow_calc_mul_apply hR]
  have h2 : formFlow_g t * (formFlow_id * (1 - formFlow_id) * formFlow_g t)
      = formFlow_f t * ((1 - formFlow_id) * formFlow_g t) := by rw [formFlow_f]; ring
  rw [h2]
  refine (real_inner_le_norm _ _).trans ?_
  have h3 := ((formFlow_calc (formFlow_R p) _).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((formFlow_calc_norm hR _).trans (formFlow_gg_bound ht))
      (norm_nonneg x))
  calc _ ≤ t⁻¹ * ‖x‖ * ‖x‖ := by gcongr
    _ = t⁻¹ * ‖x‖ ^ 2 := by ring

omit h [CompleteSpace K] in
theorem formFlow_N_cont (x : H) : ContinuousOn (fun t => formFlow_N p q t x) (Ioi 0) := by
  have h1 : ContinuousOn (fun t => formFlow_calc (formFlow_R p) (formFlow_g t)) (Ioi 0) :=
    (formFlow_calc (formFlow_R p)).continuous.comp_continuousOn formFlow_g_cont
  exact (formFlow_B p q).continuous.comp_continuousOn (h1.clm_apply continuousOn_const)

theorem formFlow_N_diff (x : H) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun s => formFlow_N p q s x) t := by
  have ht2 : 0 < t / 2 := by positivity
  have h1 := formFlow_E_deriv (R := formFlow_Q q) (t := t - t / 2) (by linarith)
  have h2 := (h1.comp_sub_const t (t / 2)).clm_apply
    (hasDerivAt_const t (formFlow_N p q (t / 2) x))
  refine (h2.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with s hs
  have hs' : t / 2 < s := hs
  rw [← formFlow_N_add h (by linarith) ht2, sub_add_cancel]

/-- If `ψ = - d* y` then `e^{-t d d*} y` has derivative `d e^{-t d* d} ψ`. -/
theorem formFlow_generator (ψ : H) (y : K)
    (hy : ∀ v, inner ℝ y (q v) = - inner ℝ ψ (p v)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => formFlow_E (formFlow_Q q) s y) (formFlow_N p q t ψ) t := by
  have hQ := formFlow_Q_isRes h
  have h1 : formFlow_adj q y = - formFlow_adj p ψ := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_neg_left, formFlow_adj_left, formFlow_adj_left, hy]
  have h2 : y - formFlow_Q q y = - formFlow_B p q ψ := by
    rw [formFlow_Q_apply, sub_sub_cancel, h1, map_neg, formFlow_B_apply]
  have h3 := (formFlow_E_deriv (R := formFlow_Q q) ht).clm_apply (hasDerivAt_const t y)
  refine h3.congr_deriv ?_
  rw [map_zero, add_zero, map_neg, mul_comm, neg_apply,
    formFlow_calc_mul_apply hQ, map_sub, sub_apply, formFlow_calc_one hQ,
    formFlow_calc_id hQ, one_apply_eq_self, h2, map_neg, neg_neg, formFlow_N_eq h]

/-- The adjoint of the gradient flow maps into the domain. -/
theorem formFlow_adjoint {t : ℝ} (ht : 0 < t) (y : K) : ∃ v : V,
    (∀ x, inner ℝ (formFlow_N p q t x) y = inner ℝ x (p v)) ∧
      ‖p v‖ ≤ t ^ (-(1 / 2) : ℝ) * ‖y‖ ∧ ‖q v‖ ≤ t⁻¹ * ‖y‖ := by
  have hQ := formFlow_Q_isRes h
  set z := formFlow_calc (formFlow_Q q) (formFlow_g t) y with hz
  have h1 : ∀ x, inner ℝ (formFlow_N p q t x) y = inner ℝ x (p (formFlow_adj q z)) := by
    intro x
    rw [formFlow_N_eq h, formFlow_calc_symm hQ, formFlow_B_apply, ← formFlow_adj_right,
      formFlow_adj_left]
  refine ⟨formFlow_adj q z, h1, ?_, ?_⟩
  · set w := p (formFlow_adj q z) with hw
    have h2 : ‖w‖ * ‖w‖ ≤ (t ^ (-(1 / 2) : ℝ) * ‖y‖) * ‖w‖ := by
      rw [← real_inner_self_eq_norm_mul_norm, ← h1 w]
      refine (real_inner_le_norm _ _).trans ?_
      have h3 := ((formFlow_N p q t).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (formFlow_N_norm h ht) (norm_nonneg w))
      calc _ ≤ t ^ (-(1 / 2) : ℝ) * ‖w‖ * ‖y‖ := by gcongr
        _ = _ := by ring
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right h2 h0
  · have h2 : q (formFlow_adj q z)
        = formFlow_calc (formFlow_Q q) ((1 - formFlow_id) * formFlow_g t) y := by
      rw [formFlow_calc_mul_apply hQ, ← hz, map_sub, sub_apply,
        formFlow_calc_one hQ, formFlow_calc_id hQ, one_apply_eq_self,
        formFlow_Q_apply, sub_sub_cancel]
    rw [h2]
    exact ((formFlow_calc (formFlow_Q q) _).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right ((formFlow_calc_norm hQ _).trans (formFlow_g_bound ht))
        (norm_nonneg y))

end NoSlip
