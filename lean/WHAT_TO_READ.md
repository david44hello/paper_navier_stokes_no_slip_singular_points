# Proof Guide: Prescribed Finite Blowup Sets for No-Slip Navier–Stokes Flow, Given a Profile (Version 1)

Theorem numbers follow version 1 of the paper *The Alpöge–Buckmaster Profile Would Let Us Prescribe the Exact Finite Blowup Set for No-Slip Navier–Stokes Flow in Any Smooth Bounded 3D Container* by Dave Goel (`doi:10.5281/zenodo.25647337`; all versions `doi:10.5281/zenodo.25647336`).

## Note on library comments

The comment above the compared theorem names all its hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The definitions of the statement

All definitions that Theorem 1.2 uses stand in one file, `NoSlip/Defs.lean`, and once more in `RegistryChallenge.lean`.

**The objects of the theorem**

- `E` is Euclidean three-space. `grad u x` holds the three partial derivatives of a vector field with the Euclidean (Frobenius) norm. `divg`, `lap` and `adv u v` are the divergence, the Laplacian and `(u · ∇) v`.
- `IsSmoothBoundedDomain Ω`: a bounded connected open set. Near each boundary point it is the region where a smooth function with nonzero derivative is negative.
- `Profile`: Hypothesis 1.1, with the velocity `W`, the pressure `q`, the period `s₀`, the orthogonal map `O` and the decay constant `C`. `Profile.U` is the field `U(t, x) = (1 - t)^(-1/2) W(-log(1 - t), x / √(1 - t))`.
- `IsNoSlipField Ω b`: smooth on the closed domain, solenoidal in `Ω`, zero on the wall.
- `IsNoSlipSolution ν T Ω u₀ u p`: velocity and pressure are smooth on the closed domain for `0 < t < T`, the equations and the divergence condition hold in `Ω`, the velocity vanishes on the wall for `0 ≤ t < T`, it starts from `u₀`, and it is continuous into `H¹` on `[0, T)`, time zero included.
- `IsSingularAt Ω T u x`: the velocity is unbounded in `(T - r², T) × (Ω ∩ B_r(x))` for every `0 < r < √T`, as in the paper.
- `sobolevNorm s Ω`: the norm of `H^s(Ω)` for `0 ≤ s < 1`, by the square integral and, for `s > 0`, the Gagliardo double integral. `gradSq Ω f` is the square integral of the gradient.

Derivatives in the equations are taken only at interior points and times where the fields are smooth. The norms and gradient integrals of the theorem are integrals of nonnegative functions with values in `[0, ∞]`, so no value is filled in where an integral diverges. The tested equations in the cited results also have ordinary integrals. They converge for the fields that occur there.

**The energy space and the heat flow,** needed to state the two results of Alpöge and Buckmaster

- `IsTestField D φ`: smooth, compactly supported in `D`, divergence free.
- `Xs D`: the closure in `L²` of the gradients of these fields. An element is the gradient of a field, and its norm is the `L²` norm of the gradient. The elements for a domain `D` vanish off `D`.
- `IsVelocityMap vel`: `vel` recovers the velocity, an element of `L⁶`, from an element of `Xs` of the whole space, and it is zero on the orthogonal complement. The library proves that such a map exists (`NoSlip.exists_velocityMap`), so the hypotheses that speak about every velocity map are not empty.
- `heat`, `source`, `pathSource`, `ev`: the Gaussian heat flow, the quadratic source `-((v · ∇) w + (w · ∇) v) / 2`, and the value at time `t` of a path in the weighted space.
- `IsMildOnSpace r χ F v`: the integral equation `v(t) = r(t) + e^{tΔ} χ + ∫₀ᵗ e^{(t-s)Δ} P F(s) ds`, tested against the gradients of solenoidal test fields. It is used for sources that are continuous in time with values in `L^(3/2)`. Then both sides lie in the energy space, and the pairings determine the solution. The conversion to an equation in the energy space is `NoSlip.mild_of_onSpace`.

**The five cited results** are the propositions `AlpogeBuckmaster_4_1_and_4_2`, `AlpogeBuckmaster_4_3`, `Solonnikov_1_1`, `SereginShilkinSolonnikov_1_2` and `Galdi_5_2`. `lean/README.md` gives the source of each. Some remarks on their form:

- `Solonnikov_1_1` is the estimate of the source for one pair of exponents and for fields that are smooth up to the wall. The constant depends on the domain and not on the length of the time interval, as in the source.
- `IsBoundarySuitable` is Definition 1.1 of Seregin, Shilkin and Solonnikov for fields that are smooth up to the wall before the final time. `SereginShilkinSolonnikov_1_2` takes the smallness condition (1.7), the upper limit of the scaled gradient integral, at the final time. The source asks for uniform graph charts of the boundary, which a compact smooth boundary has.
- `Galdi_5_2` is stated for viscosity one, zero force, and weak solutions that are continuous in time into the energy space. That is stronger than continuity into `L³`, which the source asks for. Its conclusion is about the velocity alone.

## What replaces the paper's argument for smoothness

The first part of the proof of Proposition 4.1 has two steps. Solonnikov's estimate gives square integrable second derivatives down to time zero. Lean leaves this step out, because Theorem 1.2 does not need it. A contraction in complex time and elliptic estimates for the stationary Stokes system then give smoothness up to the wall for positive times. The Lean proof takes Galdi's published theorem in place of this second step. From the velocity of that theorem the files `Smoothness` and `Pressure` derive the divergence condition, the boundary values, a pressure that is smooth up to the wall, and the equation.

## The order of the proof

1. **Tools.** `Spaces` and `Pieces` (definitions that several steps share), `Source` (the quadratic source as a bilinear map into `L^(3/2)`), `Evolution` (time integrals with a singular kernel), `Fixed` (the nonlinear correction by one contraction, with an approximate right inverse), `Parts` (integration by parts on a smooth bounded domain), `Poincare` (the Poincaré inequality for functions with mean zero that are smooth on the closure of a smooth bounded domain, for the exponent `3/2`).
2. **Lemma 2.1.** `FormFlow` (the semigroup of a closed form in a real Hilbert space, with its smoothing bounds) and `Flow` (the Stokes flow of an arbitrary open set, the velocity map, and for bounded sets the equivalence of the integral equation and the weak formulation).
3. **Lemma 2.2.** `HeatPotential` (Gaussian estimates and the vector potential of the projected heat flow), `HeatBridge` (the flow of the whole space is the Gaussian heat flow), `Pulse` (the localized response and its two comparisons). `Pulse/Initial` has the `L²` bound of the initial projection error, which the abstract names and the main theorem does not use.
4. **Proposition 3.1.** `Cutoff` (the solenoidal cutoff of the profile), `Response` (localized responses to a path of sources), `Glue` (an approximate right inverse on the domain and the nonlinear correction).
5. **Proposition 4.1.** `Weak`, `Smoothness`, `Pressure` and `Regular` (integral solutions are classical solutions, uniqueness), `Growth` (concentration of the profile at its center), `Interior` (the vorticity argument at other interior points), `Wall` (boundary suitability and the criterion at the wall), `Scaled` (the theorem in rescaled variables).
6. **Section 5.** `FieldSpace` (smooth no-slip fields lie in the energy space), `Norms` (the size of the change of the initial velocity), `Scaling` and `Dilation` (return to physical variables).
7. **The theorem.** `Paper/Statements` proves Theorem 1.2. `Paper/Abstract` derives the form of the abstract for one fixed set of points. `Examples` applies the theorem to a swirling background in the unit ball, `b x = (1 - |x|²) (-x₂, x₁, 0)`, with the center as the prescribed point. This shows that the conditions on the domain, the background and the points can be met with a background that is not at rest. That the singular flow exists still rests on the profile and the five cited results.

## The checks

- `./scripts/check.sh` compares the hashes of the statement files, scans all Lean files for open proofs, axioms and unsafe constructs (only `RegistryChallenge.lean` has one open proof, on purpose), builds the library, and confirms the axioms of every declaration in the claim map.
- `lake comparator --config comparator.json` checks with Lean's kernel that `RegistrySolution` proves the statement of `RegistryChallenge.lean`, with the same definitions and only the three standard axioms. With `--paranoid` it also runs the independent checkers nanoda, con-leche and con-ron.
- The axiom list of the theorem does not show its hypotheses. The five cited results and the profile stand in the statement itself, before the colon.
