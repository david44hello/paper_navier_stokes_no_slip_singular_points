-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import NoSlip.FormFlow.Graph

/-!
# The semigroup of a closed nonnegative form

For a closed subspace `V` of `H × K` that is the graph of a closed operator `d`, the
semigroup of `d* d` on `H`, the semigroup of `d d*` on the closure of the range of `d`, and the
smoothing bounds that the spectral theorem gives.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

noncomputable section

namespace NoSlip

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- The flows of a closed operator given by its graph `V`: `S t = e^{-t d d*}` on `X`, the
closure of the range, `T t = e^{-t d* d}` composed with the projection onto the closure of the
domain, and `N t = d T t` for `t > 0`. -/
structure IsFormFlow (V : Submodule ℝ (WithLp 2 (H × K))) (X : Submodule ℝ K)
    (S : ℝ → X →L[ℝ] X) (T : ℝ → H →L[ℝ] H) (N : ℝ → H →L[ℝ] X) : Prop where
  S_zero : S 0 = 1
  S_add : ∀ s t, 0 ≤ s → 0 ≤ t → S (s + t) = S s ∘L S t
  S_norm : ∀ t, 0 ≤ t → ‖S t‖ ≤ 1
  S_cont : ∀ x, ContinuousOn (fun t => S t x) (Ici 0)
  S_symm : ∀ t, 0 ≤ t → ∀ x y : X, inner ℝ (S t x) y = inner ℝ x (S t y)
  T_norm : ∀ t, 0 ≤ t → ‖T t‖ ≤ 1
  T_symm : ∀ t, 0 ≤ t → ∀ x y : H, inner ℝ (T t x) y = inner ℝ x (T t y)
  T_add : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s ∘L T t
  T_cont : ∀ x, ContinuousOn (fun t => T t x) (Ici 0)
  T_zero : ∀ w ∈ V, T 0 w.fst = w.fst
  N_norm : ∀ t, 0 < t → ‖N t‖ ≤ t ^ (-(1 / 2) : ℝ)
  N_add : ∀ s t, 0 ≤ s → 0 < t → N (s + t) = S s ∘L N t
  N_add' : ∀ s t, 0 < s → 0 ≤ t → N (s + t) = N s ∘L T t
  N_cont : ∀ x, ContinuousOn (fun t => N t x) (Ioi 0)
  mem : ∀ t, 0 < t → ∀ h : H, WithLp.toLp 2 (T t h, (N t h : K)) ∈ V
  perp : ∀ t, 0 < t → ∀ h : H, (∀ w ∈ V, inner ℝ h w.fst = 0) → N t h = 0 ∧ T t h = 0
  N_of_mem : ∀ t, 0 < t → ∀ w ∈ V, ∀ x : X, (x : K) = w.snd → N t w.fst = S t x
  /-- the adjoint of `N t` maps into the form domain, with the smoothing bounds -/
  adjoint : ∀ t, 0 < t → ∀ x : X, ∃ w ∈ V, (∀ h : H, inner ℝ (N t h) x = inner ℝ h w.fst) ∧
    ‖w.fst‖ ≤ t ^ (-(1 / 2) : ℝ) * ‖x‖ ∧ ‖w.snd‖ ≤ t⁻¹ * ‖x‖
  /-- `ψ = - d* d φ` weakly, then the flow of `d φ` has derivative `N t ψ` -/
  generator : ∀ (φ ψ : H) (g : X), WithLp.toLp 2 (φ, (g : K)) ∈ V →
    (∀ w ∈ V, inner ℝ (g : K) w.snd = - inner ℝ ψ w.fst) →
    (∀ t, 0 < t → HasDerivAt (fun s => S s g) (N t ψ) t) ∧
      ∀ t, 0 ≤ t → S t g = g + ∫ s in (0 : ℝ)..t, N s ψ
  /-- for positive times `N t h` is differentiable in time -/
  N_deriv : ∀ (h : H) (t : ℝ), 0 < t → DifferentiableAt ℝ (fun s => N s h) t

/-- The first coordinate on the graph. -/
def formFlow_fst (V : Submodule ℝ (WithLp 2 (H × K))) : V →L[ℝ] H :=
  WithLp.fstL 2 ℝ H K ∘L V.subtypeL

/-- The second coordinate on the graph. -/
def formFlow_snd (V : Submodule ℝ (WithLp 2 (H × K))) : V →L[ℝ] K :=
  WithLp.sndL 2 ℝ H K ∘L V.subtypeL

omit [CompleteSpace H] [CompleteSpace K] in
theorem formFlow_fst_apply (V : Submodule ℝ (WithLp 2 (H × K))) (v : V) :
    formFlow_fst V v = (v : WithLp 2 (H × K)).fst := rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem formFlow_snd_apply (V : Submodule ℝ (WithLp 2 (H × K))) (v : V) :
    formFlow_snd V v = (v : WithLp 2 (H × K)).snd := rfl

omit [CompleteSpace H] [CompleteSpace K] in
theorem formFlow_isGraph (V : Submodule ℝ (WithLp 2 (H × K)))
    (hgraph : ∀ w ∈ V, w.fst = 0 → w.snd = 0) :
    formFlow_IsGraph (formFlow_fst V) (formFlow_snd V) where
  inner_add v w := (WithLp.prod_inner_apply (𝕜 := ℝ) (v : WithLp 2 (H × K)) w).symm
  inj v hv := hgraph v v.2 hv

/-- The flows exist for the graph of every closed operator. -/
theorem exists_formFlow (V : Submodule ℝ (WithLp 2 (H × K))) (hV : IsClosed (V : Set (WithLp 2 (H × K))))
    (hgraph : ∀ w ∈ V, w.fst = 0 → w.snd = 0) (X : Submodule ℝ K)
    (hX : (X : Set K) = closure {k | ∃ w ∈ V, w.snd = k}) : ∃ S T N, IsFormFlow V X S T N := by
  have : CompleteSpace V := hV.completeSpace_coe
  have hXc : IsClosed (X : Set K) := by rw [hX]; exact isClosed_closure
  have : CompleteSpace X := hXc.completeSpace_coe
  have h := formFlow_isGraph V hgraph
  set p := formFlow_fst V with hp
  set q := formFlow_snd V with hq
  have hR := formFlow_R_isRes h
  have hQ := formFlow_Q_isRes h
  have hqX : ∀ v : V, q v ∈ X := fun v => by
    rw [← SetLike.mem_coe, hX]
    exact subset_closure ⟨v, v.2, rfl⟩
  have hNX : ∀ t x, formFlow_N p q t x ∈ X := fun t x => hqX _
  have hSX : ∀ t, ∀ x ∈ X, formFlow_E (formFlow_Q q) t x ∈ X := by
    intro t x hx
    rcases le_or_gt t 0 with ht | ht
    · rw [formFlow_E_Q_zero h ht]; exact hx
    · have h1 : MapsTo (formFlow_E (formFlow_Q q) t) {k | ∃ w ∈ V, w.snd = k} X := by
        rintro _ ⟨w, hw, rfl⟩
        have := formFlow_N_of_mem h ht ⟨w, hw⟩
        rw [formFlow_snd_apply] at this
        rw [← this]
        exact hNX _ _
      have h2 := h1.closure (formFlow_E (formFlow_Q q) t).continuous
      rw [hXc.closure_eq, ← hX] at h2
      exact h2 hx
  let π : K →L[ℝ] X := X.orthogonalProjectionOnto
  have hπ : ∀ x ∈ X, ((π x : X) : K) = x := fun x hx =>
    Submodule.starProjection_eq_self_iff.mpr hx
  let S : ℝ → X →L[ℝ] X := fun t => π ∘L formFlow_E (formFlow_Q q) t ∘L X.subtypeL
  let N : ℝ → H →L[ℝ] X := fun t => π ∘L formFlow_N p q t
  have hS : ∀ t (x : X), ((S t x : X) : K) = formFlow_E (formFlow_Q q) t x := fun t x =>
    hπ _ (hSX t x x.2)
  have hN : ∀ t x, ((N t x : X) : K) = formFlow_N p q t x := fun t x => hπ _ (hNX t x)
  have hNnorm : ∀ t, 0 < t → ‖N t‖ ≤ t ^ (-(1 / 2) : ℝ) := fun t ht =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      change ‖((N t x : X) : K)‖ ≤ _
      rw [hN]
      exact ((formFlow_N p q t).le_opNorm x).trans (by gcongr; exact formFlow_N_norm h ht)
  have hScont : ∀ x, ContinuousOn (fun t => S t x) (Ici 0) := fun x =>
    π.continuous.comp_continuousOn (formFlow_E_cont hQ (x : K))
  have hNcont : ∀ x, ContinuousOn (fun t => N t x) (Ioi 0) := fun x =>
    π.continuous.comp_continuousOn (formFlow_N_cont x)
  refine ⟨S, formFlow_E (formFlow_R p), N, ?_⟩
  constructor
  case S_zero =>
    ext x
    rw [hS, formFlow_E_Q_zero h le_rfl]; rfl
  case S_add =>
    intro s t hs ht
    ext x
    change ((S (s + t) x : X) : K) = (S s (S t x) : X)
    rw [hS, hS, hS, formFlow_E_add hQ hs ht]; rfl
  case S_norm =>
    intro t _
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖((S t x : X) : K)‖ ≤ _
    rw [hS]
    exact ((formFlow_E (formFlow_Q q) t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (formFlow_E_norm hQ t) (norm_nonneg _))
  case S_cont => exact hScont
  case S_symm =>
    intro t _ x y
    rw [Submodule.coe_inner, Submodule.coe_inner, hS, hS, formFlow_E_symm hQ]
  case T_norm => exact fun t _ => formFlow_E_norm hR t
  case T_symm => exact fun t _ => formFlow_E_symm hR t
  case T_add => exact fun s t hs ht => formFlow_E_add hR hs ht
  case T_cont => exact formFlow_E_cont hR
  case T_zero => exact fun w hw => formFlow_E_R_zero le_rfl (⟨w, hw⟩ : V)
  case N_norm => exact hNnorm
  case N_add =>
    intro s t hs ht
    ext x
    change ((N (s + t) x : X) : K) = (S s (N t x) : X)
    rw [hS, hN, hN, formFlow_N_add h hs ht]
  case N_add' =>
    intro s t hs ht
    ext x
    change ((N (s + t) x : X) : K) = (N s (formFlow_E (formFlow_R p) t x) : X)
    rw [hN, hN, formFlow_N_add' h hs ht]
  case N_cont => exact hNcont
  case mem =>
    intro t ht x
    rw [hN, formFlow_E_R_apply h ht, formFlow_N_apply]
    exact (formFlow_adj p (formFlow_calc (formFlow_R p) (formFlow_g t) x)).2
  case perp =>
    intro t ht x hx
    have h1 : formFlow_adj p x = 0 := by
      refine ext_inner_right ℝ fun v => ?_
      rw [formFlow_adj_left, inner_zero_left]
      exact hx v v.2
    have h2 : formFlow_R p x = 0 := by rw [formFlow_R_apply, h1, map_zero]
    constructor
    · ext
      rw [hN, formFlow_N_ker h t x h2]; rfl
    · rw [formFlow_E_pos _ ht, formFlow_calc_f_ker hR t h2]
  case N_of_mem =>
    intro t ht w hw x hx
    ext
    rw [hN, hS, hx]
    exact formFlow_N_of_mem h ht ⟨w, hw⟩
  case adjoint =>
    intro t ht x
    obtain ⟨v, h1, h2, h3⟩ := formFlow_adjoint h ht (x : K)
    refine ⟨v, v.2, fun y => ?_, h2, h3⟩
    rw [Submodule.coe_inner, hN]
    exact h1 y
  case generator =>
    intro φ ψ g _ hg
    have hd : ∀ t, 0 < t → HasDerivAt (fun s => S s g) (N t ψ) t := fun t ht =>
      π.hasFDerivAt.comp_hasDerivAt t
        (formFlow_generator h ψ (g : K) (fun v => hg v v.2) ht)
    refine ⟨hd, fun t ht => ?_⟩
    have hint : IntervalIntegrable (fun s => N s ψ) volume 0 t := by
      have h1 : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * ‖ψ‖) volume 0 t :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_const _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at h1 ⊢
      have h2 : ContinuousOn (fun s => N s ψ) (Ioc 0 t) := (hNcont ψ).mono Ioc_subset_Ioi_self
      refine Integrable.mono' h1 (h2.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact ((N s).le_opNorm ψ).trans (by gcongr; exact hNnorm s hs.1)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((hScont g).mono Icc_subset_Ici_self) (fun s hs => hd s hs.1) hint
    have h3 : S 0 g = g := by
      ext
      rw [hS, formFlow_E_Q_zero h le_rfl]; rfl
    rw [h2, h3]; abel
  case N_deriv =>
    exact fun x t ht => π.differentiableAt.comp t (formFlow_N_diff h x ht)

end NoSlip
