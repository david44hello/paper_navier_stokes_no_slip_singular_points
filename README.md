# The Alpöge-Buckmaster Profile Would Let Us Prescribe the Exact Finite Blowup Set for No-Slip Navier-Stokes Flow in Any Smooth Bounded 3D Container

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/CBRWB.QFVVW  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25647337  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25647336

## Abstract

Assume a nonzero backward discretely self-similar profile, allowing an orthogonal transformation at each return, with the decay in Alpöge and Buckmaster's transfer theorem. In every smooth bounded domain in three dimensions, we prescribe any nonempty finite set of interior points as the entire singular set at the first singular time T for the unforced incompressible Navier-Stokes equations with zero velocity on the boundary. For each fixed set of points and smooth solenoidal no-slip background, T can be any sufficiently small positive number. The initial velocity can agree with the background outside balls of radius comparable to the diffusion length √(νT), where ν is the viscosity, and converge to it in every L^p with 1 ≤ p < 3 as T ↓ 0. We adapt Chen's periodic construction to stationary walls by localizing the projected heat flow through a vector potential. Domain-independent energy estimates control the initial projection error in L² and its effect at positive times in the gradient norm.

## Contents

- `paper/navier_stokes_no_slip_singular_points_v1.pdf`: the paper (v1, 9 pages).
- `paper/navier_stokes_no_slip_singular_points_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 05:15:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981649** (`2026-12-26 05:33:16 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
