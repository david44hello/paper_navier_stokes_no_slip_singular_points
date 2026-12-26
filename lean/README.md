<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The main theorem of the paper, Theorem 1.2, is proved given five cited results from the literature, listed below, and under the paper's own Hypothesis 1.1, the existence of a profile. The cited results are hypotheses of the Lean theorem, and no axiom is added to Lean's three standard ones.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard axioms | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the theorem that is proved is exactly the one we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_navier_stokes_no_slip_singular_points/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: The Alpöge-Buckmaster Profile Would Let Us Prescribe the Exact Finite Blowup Set for No-Slip Navier-Stokes Flow in Any Smooth Bounded 3D Container

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_navier_stokes_no_slip_singular_points).

## What is proved

**Theorem 1.2**, as one Lean theorem, `NoSlip.theorem_1_2` in `NoSlip/Paper/Statements.lean`. Let a profile as in Hypothesis 1.1 and a number `N ≥ 1` be given. There are `K ≥ 1`, `0 < θ < 1` and two positive comparison constants that depend only on the profile and on `N`, such that the following holds for every bounded connected open set `Ω` in three-space with smooth boundary, every viscosity `ν > 0`, and every smooth solenoidal field `b` on the closed domain that vanishes on the wall. There is `T₀ > 0` such that for all `0 < T < T₀` and all points `x₁, …, x_N` of `Ω` at distance at least `K √(ν T)` from the wall and from each other there is an initial velocity `u₀`, smooth on the closed domain, solenoidal and zero on the wall, with these properties:

1. The unforced Navier–Stokes equations with zero velocity on the wall have a solution on `[0, T)` with initial velocity `u₀`. It is continuous into `H¹`, time zero included, velocity and pressure are smooth up to the wall for `0 < t < T`, and its velocity is unique among the solutions with these properties.
2. The points of the closed domain that are singular at time `T` are exactly `x₁, …, x_N`.
3. The support of `u₀ - b` lies in the balls of radius `K √(ν T) / 4` about these points.
4. With `ℓ = √(ν T)`, the norm of `u₀ - b` in `L^p` is at most `C_p ν ℓ^(3/p - 1)` for `1 ≤ p < 3`, and in `H^s` at most `C_s ν ℓ^(1/2 - s)` for `0 ≤ s < 1/2`. In Lean the constants `C_p` and `C_s` are chosen before the domain, the viscosity and the background.
5. For `θ T ≤ t < T` the `L²` norm of the velocity gradient lies between two constant multiples of `ν^(3/4) (T - t)^(-1/4)`.

The file `RegistryChallenge.lean` has this statement together with every definition that it uses. Its proof is left open there on purpose, the library has it.

The library also proves, from the same hypotheses, the form in the abstract (`NoSlip.prescribed_points` in `NoSlip/Paper/Abstract.lean`): for one fixed nonempty finite set of interior points and all small `T`, the initial velocities agree with the background on the closed domain outside balls of radius `K √(ν T) / 4` and converge to it in `L^p` for `1 ≤ p < 3` as `T` decreases to zero.

## What is assumed

**The profile.** Hypothesis 1.1 is the assumption of the paper: there is a nonzero smooth backward discretely self-similar profile, up to an orthogonal map at each return, with the stated decay. In Lean it is the structure `NoSlip.Profile`. Neither the paper nor this library proves that a profile exists.

**Five results of others, cited here.** Each is a named hypothesis of the theorem, written out in `NoSlip/Defs.lean`. The paper cites the first four for the same steps. It does not cite Galdi:

1. `AlpogeBuckmaster_4_1_and_4_2`: L. Alpöge and T. Buckmaster, *Finite-time blow-up for the Navier–Stokes equations* (November 20, 2026), Proposition 4.1 and Lemma 4.2. The velocity field of a profile is a mild solution on `[0, 1)` in the energy space of three-space, and its gradient norm is comparable to `(1 - t)^(-1/4)`.
2. `AlpogeBuckmaster_4_3`: the same paper, Proposition 4.3. The equation linearized about this field has a bounded linear right inverse in a weighted space, after a correction of the initial velocity from a finite-dimensional space of solenoidal test fields.
3. `Solonnikov_1_1`: V. A. Solonnikov, Russian Math. Surveys 58 (2003), 331–365, Theorem 1.1, as an estimate of the time derivative, the second space derivatives and the pressure gradient by the force, for the exponents `q = r = 3/2` and solenoidal solutions of the Stokes equations with viscosity one, zero initial velocity and zero velocity on the wall that are smooth up to the wall on the closed time interval.
4. `SereginShilkinSolonnikov_1_2`: G. A. Seregin, T. N. Shilkin and V. A. Solonnikov, Zap. Nauchn. Sem. POMI 310 (2004), 158–190, Theorem 1.2 with condition (1.7), at the final time, for boundary suitable weak solutions in a smooth bounded domain that are smooth up to the wall before the final time.
5. `Galdi_5_2`: G. P. Galdi, *An introduction to the Navier–Stokes initial-boundary value problem*, in *Fundamental Directions in Mathematical Fluid Mechanics* (Birkhäuser, 2000), 1–70, Theorem 5.2 (ii). In Lean: for viscosity one and zero force, a weak solution on `[0, T]` in a smooth bounded domain that is continuous in time with values in the energy space has a velocity that is smooth on the closed domain for `0 < t ≤ T`. The source asks only for continuity with values in `L³`.

**One step of the paper is replaced by a cited theorem.** In the proof of Proposition 4.1 the paper argues itself that the velocity is smooth up to the wall for positive times, by estimates of Solonnikov, a contraction in complex time, and elliptic estimates for the stationary Stokes system. The Lean proof does not follow this argument. It uses Galdi's published theorem in its place, and proves from it the divergence condition, the boundary values, the equation and a pressure that is smooth up to the wall. Given the other four cited results, Lean proves everything else that Theorem 1.2 needs, in some places by other arguments and without some intermediate results of the paper. The next two sections name them.

## Where else the Lean proof differs from the printed one

- The paper takes the cutoff of the profile from Alpöge and Buckmaster and derives its pointwise bounds briefly. Lean proves both.
- In the proof of Proposition 3.1 the paper makes the approximate right inverse on the domain exact by a Neumann series. Lean uses the approximate one directly, in one contraction that also solves the nonlinear equation.
- At interior points other than the prescribed ones the paper iterates heat kernel estimates for the vorticity. Lean has a local vorticity argument with two energy estimates and a regularized Newton potential.
- That smooth solenoidal no-slip fields lie in the energy space is proved by a direct construction with an inward push and a mollification.
- The Poincaré inequality, which the paper uses without a reference when it normalizes the pressure, is proved in Lean.
- Uniqueness of the velocity is proved for solutions in the class of item 1.

## What is not in Lean

- The existence of a profile, and any numerical certificate for one.
- The five cited results.
- The paper's own argument for smoothness up to the wall at positive times, see above.
- Parts of Proposition 4.1 that Theorem 1.2 does not state and that the Lean proof does not need: square integrable second derivatives, time derivative and pressure gradient down to time zero, with the steps that lead to them; the bounds with exponent `3/2` and the boundary suitability on the whole time interval (Lean has them on its second half); the lower bound of the local `L⁶` norm of the solution near the prescribed points at all late times; and the normalization of the pressure to mean zero as part of the statement.
- Two details of Lemma 2.2. Lean has one family of localized responses for sources and one for smooth solenoidal data and does not state that they agree on common inputs. It states that the responses vanish almost everywhere outside the open ball of radius `3R`, and not that one compact subset of this ball contains all supports.
- Some intermediate steps of the paper in the form in which they are printed, where the Lean proof goes another way, for example the exact right inverse by a Neumann series in the proof of Proposition 3.1.
- The remarks on earlier work in Section 1.

## Guide and claim map

[`WHAT_TO_READ.md`](WHAT_TO_READ.md) explains the definitions, the inputs, the order of the files and the checks. [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) puts the conditions and conclusions of Theorem 1.2 and the steps of its proof beside their places in Lean.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.1`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To verify that `RegistrySolution` proves exactly the statement in `RegistryChallenge.lean`:

```bash
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

Expected final line from each command:

```text
Your solution is okay!
```

To see the statement and its axioms:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE` and `../NOTICE`. Three short proofs in `NoSlip/HeatPotential/Gaussian.lean` are adapted from the library `ClassicalAnalysis`, copyright (c) 2026 Michael Brackx, Apache License 2.0.
