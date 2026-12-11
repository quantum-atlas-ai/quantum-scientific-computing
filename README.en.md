# QuantumScientificComputing

Lean 4 formalization of the quantum scientific computing research line: quantum algorithms for partial differential equations and uncertainty quantification, including Galerkin goal certificates, a quantum coarse space for a high-contrast elliptic problem, a linear solve on a wet–dry strip, arithmetic certificates for mixed and mortar finite elements, and several exact rational certificates for wave, transport and kinetic models. This is a public snapshot exported from the QuantumAtlas open-question research repository. It contains only Lean sources, strict consumers and a short formalization note — no question cards, research drafts or internal review records.

- Package: `QuantumScientificComputing`; test library: `QuantumScientificComputingTests`.
- Toolchain: `leanprover/lean4:v4.35.0`, `autoImplicit = false`.
- Dependency: the public [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) library pinned at `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7` (with its transitive dependencies Mathlib, Physlib, …). No private dependency.
- License: Apache-2.0; provenance and the exact export changes are in [NOTICE](NOTICE).

## Contents

169 library modules and 41 strict consumer files in 19 research units:

| Unit | Modules | Contents |
| --- | ---: | --- |
| `ConservativeThinFilmQuantumMLMC` | 1 | Moment inequalities for thin-film bridge defects (`BridgeMoments`) |
| `ContactReactionConicCertificates` | 4 | Conic certificates for contact reaction: counted coherent searches over actual contact row violations, short dense witnesses on a template with a worst-case size obstruction, uniform capacity from a common region of the Coulomb feature measure, and one-sided contact certificates with exact force intervals |
| `CyclicElastoplasticDissipationRearrangement` | 2 | Rearrangement in cyclic elastoplastic dissipation: a finite-vector identity for the total slide under a two-mask exchange, and strong-coupling fixed-point estimates for local cyclic dissipation |
| `ElasticWaveCrossing` | 2 | Elastic wave crossing: Bloch determinant and optical energy certificates, and a Nyquist projection bound |
| `EllipticExceedance` | 1 | Elliptic exceedance: strict cut threshold and exact-count gap for an elliptic exceedance family |
| `GalerkinQuantumGoalCertificates` | 55 | Quantum Galerkin goal certificates: goal and directional error identities, continuous weak forms and tensor elements on the fitted mesh, interpolation and Sobolev error tails and the Neumann iteration; material and load words on a raw XOR oracle, the coherent realization of layered tapes, SELECT and observations, a counted rational median, and quantum and randomized adaptive query lower bounds for calibrated pair readouts |
| `GoalAfemQuantumSourceDiscovery` | 1 | Goal-oriented AFEM quantum source discovery: the mass-conservation obstruction for RT0 product certificates |
| `HighContrastEllipticQuantumCoarseSpace` | 16 | Quantum coarse space for a high-contrast elliptic problem: impedance and unit flow on the grounded half grid, thin-screen capacity and aligned aperture flow, exact response and calibration of the asymmetric and symmetric crossing strips, query hybrids and disjoint-mask lower bounds, classical and quantum precision query lower bounds for a hidden weak section, and strong-component coarse spaces with contracted readouts |
| `HighFrequencyAcoustoelasticEnergy` | 1 | High-frequency acoustoelastic energy: rational certificates for the staggered acoustic symbol and normal transmission |
| `HotNeutronCollisionMomentClosure` | 1 | Hot-neutron collision moment closure: finite rational certificates for folded spectra and shared sector bounds |
| `LayeredBasinSeismicReceiverScaling` | 1 | Layered-basin seismic receiver scaling: algebraic interface cancellation, one-sided area bias and separated receiver bands |
| `MixedFEMQuantumInfSup` | 1 | Quantum inf-sup for mixed finite elements: integer arithmetic for Biot Schur storage and hanging nodes (local midpoint interpolation and the denominator-cleared algebra of the modal storage bound) |
| `MortarPenaltyRobustQuantumCondensation` | 2 | Mortar-penalty-robust quantum condensation: integer energy bounds for the coupled mortar assembly and arithmetic certificates for the mortar trace inverse |
| `NearshoreTsunamiWarningCorrection` | 1 | Nearshore tsunami warning correction: hydrostatic at-rest certificates and exact warning masses for two grid resolutions |
| `OpenNeutrinoFlavorFluxLogWindow` | 2 | Log window for the open neutrino flavor flux: exact rational coefficients for the zero-diffusion three-beam critical window, three-beam pulse identities and quartic phase and seed coefficients |
| `PostShockEntropyFrontQuantumComplexity` | 2 | Quantum complexity of the post-shock entropy front: the shock entropy numerator identity, the agreement cone and the post-shock entropy derivative |
| `SchrodingerPoissonCoarseObservableFeedback` | 1 | Coarse observable feedback for Schrödinger–Poisson: rational certificates for the two-band density source and the revival example, and an additive bound for hybrid query steps |
| `VlasovFeedbackQuantumPropagation` | 2 | Quantum propagation of Vlasov feedback: an exact rational window certificate for a cubic Vlasov feedback path, and error budgets for the feedback and masked trajectories |
| `WetDryQuantumInverseScale` | 73 | Quantum inverse scale for a linear solve on a wet–dry strip: the three-column stencil of the periodic strip and its physical weak solve, the cylinder spectrum and Fourier modes, doubling merges of segment records with rotation stability, charged bit arithmetic and square roots, phase and frequency generation, rounded Schur updates with a verified single-mark Grover readout, and a randomized query lower bound for an empty input against a single mark |

The modules and the scope of each unit are in [docs/formalization.md](docs/formalization.md). `verification/QuantumScientificComputingTests/` holds the strict consumers: independent modules that import the library interfaces and check public theorem types, definitional unfolding and small-instance conclusions. `AxiomAudit.lean` audits the axiom closure of every theorem in the library at compile time; only `propext`, `Classical.choice` and `Quot.sound` are allowed, and any other axiom fails the build.

## Build

```bash
lake exe get_cache   # fetch the prebuilt outputs of the public library and its dependencies
lake build           # build the library and all strict consumers (including the axiom audit)
```

## Optional remote verification

For a small, complete module closure, [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) can run a remote build and independent axiom audit. Follow the [shared guide](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/en/verification.md#remote-verifier) to compare this repository's Qatlib `rev` with the actual revision reported by the service's `/healthz`; submit only when they agree. A run counts as passed only when it reports `passed` and its diagnostics contain `AXIOM_AUDIT_OK`; a remote result does not replace the full build above or the CI of this repository.

## Maintenance

This repository began as a public snapshot of one research line, exported from the QuantumAtlas open-question research repository; the source commit and every change made during the export are recorded in `NOTICE`. The source repository has since removed the Lean sources and strict consumers of the units held here, and they are maintained in this repository: changes are proposed as pull requests to this repository and judged by its GitHub Actions, while question cards and research drafts stay in the source repository. Module paths and namespaces were renamed as described in `NOTICE`; use the source commit when comparing the snapshot with the source repository.
