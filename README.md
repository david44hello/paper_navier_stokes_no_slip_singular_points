# The Alpöge-Buckmaster Profile Would Let Us Prescribe the Exact Finite Blowup Set for No-Slip Navier-Stokes Flow in Any Smooth Bounded 3D Container

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/CBRWB.QFVVW  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25651212  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25647336

## Abstract

Assume a nonzero backward discretely self-similar profile, allowing an orthogonal transformation at each return, with the decay in Alpöge and Buckmaster's transfer theorem. In every smooth bounded domain in three dimensions, we prescribe any nonempty finite set of interior points as the entire singular set at the first singular time T for the unforced incompressible Navier-Stokes equations with zero velocity on the boundary. For each fixed set of points and smooth solenoidal no-slip background, T can be any sufficiently small positive number. The initial velocity can agree with the background outside balls of radius comparable to the diffusion length √(νT), where ν is the viscosity, and converge to it in every L^p with 1 ≤ p < 3 as T ↓ 0. We adapt Chen's periodic construction to stationary walls by localizing the projected heat flow through a vector potential. Domain-independent energy estimates control the initial projection error in L² and its effect at positive times in the gradient norm.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_navier_stokes_no_slip_singular_points/tree/v1.01/lean (also available at [`main/lean`](lean/README.md); checked with `lake comparator` using `nanoda` 0.4.32). The main result, Theorem 1.2 (`NoSlip.theorem_1_2`, and the fixed-set form in the abstract, `NoSlip.prescribed_points`), is formally proved using only Lean's three standard axioms, with no custom axioms, no assumed computer checks, and no steps of this paper's own proof assumed, given the paper's own Hypothesis 1.1 (existence of the profile `NoSlip.Profile`) and five named published results passed as explicit hypotheses (Alpöge and Buckmaster Proposition 4.1/Lemma 4.2 and Proposition 4.3; Solonnikov Theorem 1.1; Seregin, Shilkin and Solonnikov Theorem 1.2; and Galdi Theorem 5.2(ii), which replaces the paper's own proof of positive-time velocity smoothness in Proposition 4.1). Not formalized: existence of a profile or any numerical certificate for one, the five cited results, the paper's own positive-time velocity smoothness argument, parts of Proposition 4.1 not stated in Theorem 1.2, two details of Lemma 2.2, intermediate steps where Lean uses a different proof route, and the remarks on earlier work in Section 1. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md).

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_navier_stokes_no_slip_singular_points/

## Contents

- `paper/navier_stokes_no_slip_singular_points_v2.pdf`: the paper (v2, 9 pages).
- `paper/navier_stokes_no_slip_singular_points_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_navier_stokes_no_slip_singular_points/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_navier_stokes_no_slip_singular_points/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 05:15:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981649** (`2026-12-26 05:33:16 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_navier_stokes_no_slip_singular_points/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_navier_stokes_no_slip_singular_points/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 08:48:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981670** (`2026-12-26 09:32:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
