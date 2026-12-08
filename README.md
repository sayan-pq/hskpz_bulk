# Half-space KPZ equation in the bulk

[![Verify Lean proofs](https://github.com/sayan-pq/hskpz_bulk/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/sayan-pq/hskpz_bulk/actions/workflows/build.yml)

A Lean 4 formalization of [*Half-space KPZ equation in the bulk*](HSKPZ_bulk.pdf) by **Sayan Das, Jimmy He, and Ran Tao**.

The paper studies the half-space KPZ sheet far from the boundary. Under the scaling in Theorem 1.3, the sheet converges in law to the directed landscape. Theorem 1.4 describes the transition from GUE Tracy–Widom to Gaussian one-point fluctuations as the polymer duration crosses a critical value.

## Main results in Lean

| Manuscript result | Lean declaration |
| --- | --- |
| Theorem 1.3 — convergence to the directed landscape | [`theorem1_3`](integration/AHTheorem13.lean) |
| Theorem 1.4 — subcritical, supercritical, and critical fluctuations | [`theorem1_4a`, `theorem1_4b`, `theorem1_4c`](HalfSpaceKPZ/Polymer/KPZTheorem14.lean) |
| Theorem 2.1, Eq. (2.7) — joint finite-dimensional convergence | [`tendstoInDistribution_jointLogGammaPolymer`](HalfSpaceKPZ/Polymer/JointPolymerLimit.lean) |
| Theorem 2.1, Eq. (2.8) — joint compact-open convergence of the interpolated sheets | [`exists_jointLogGammaPolymerSheetLimit`](HalfSpaceKPZ/Polymer/JointPolymerSheetTightness.lean) |
| Proposition 4.2, Lemma 4.3, and Corollary 4.4 — quenched bridge comparison, positive-path identity, and uniform height bound | [`exists_manuscript_quenchedBridge_comparison`](HalfSpaceKPZ/Polymer/PolymerManuscriptComparison.lean) |
| Proposition 5.1 — shift invariance for the half-space stochastic heat equation | [`exists_continuousSHE_shift`](HalfSpaceKPZ/Polymer/PolymerShift.lean) |

The [manuscript audit](blueprint.md#revised-manuscript-result-audit) maps all 13 numbered results to their Lean proofs. The [Airy sheet stabilization theorem](HalfSpaceKPZ/Polymer/AirySheetStabilization.lean) and [Dauvergne–Ortmann–Virág Theorem 6.3](HalfSpaceKPZ/Polymer/AiryLastPassageDOV63.lean) are proved in the library.

**Theorem 1.3 is proved unconditionally in Lean.** Both formulations pass the transitive axiom audit with only `propext`, `Classical.choice`, and `Quot.sound`. The proof uses the ported variance-two Aggarwal–Huang characterization for a uniformly tight parabolically centered top curve and verifies that the six-vertex Gibbs and Airy laws agree with the KPZ definitions. [Reviewer guide](REVIEW.md) · [Lean proof](integration/AHTheorem13.lean) · [Upstream characterization](https://github.com/YCL95/six-vertex-airy-lean/blob/9e6b8dd11ea50337a49209352a9624c0ba61f7a5/SixVertexJams/BrownianEdgeIdentification.lean)

## Building and checking the proofs

Install [elan](https://github.com/leanprover/elan), then run these commands from the repository root.

```sh
bash scripts/setup-mathlib.sh
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

The [toolchain](lean-toolchain) pins Lean to `v4.37.0-rc2`. The setup script checks out [Mathlib at `0c200c9`](https://github.com/leanprover-community/mathlib4/commit/0c200c9b54fe785fbaeea52be8f47c60245788bc) into the local `mathlib4/` directory. The [Lake manifest](lake-manifest.json) pins the transitive dependencies.

The [axiom audit](scripts/Axioms.lean) reports the transitive kernel axioms of the manuscript results and supporting Airy sheet theorems. It fails if a checked declaration uses an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. [GitHub Actions](https://github.com/sayan-pq/hskpz_bulk/actions/workflows/build.yml) runs the build and audit.

Run `bash integration/check.sh` to build the pinned six-vertex port and audit Theorem 1.3 with AHCHAR proved. The audit checks the Gibbs and Airy law equivalences and both formulations of Theorem 1.3, including the one that supplies the continuous Robin SHE versions from their existence theorem.

## Repository layout

| Path | Contents |
| --- | --- |
| [`HSKPZ_bulk.pdf`](HSKPZ_bulk.pdf) | The manuscript used by the formalization. |
| [`HalfSpaceKPZ.lean`](HalfSpaceKPZ.lean) | Root import for the Lean library. |
| [`HalfSpaceKPZ/Polymer/`](HalfSpaceKPZ/Polymer) | Discrete and continuum polymers, Airy processes, and the KPZ limit theorems. |
| [`HalfSpaceKPZ/Probability/`](HalfSpaceKPZ/Probability) | White noise, Wiener chaos, Brownian motion, and stochastic heat equation constructions. |
| [`HalfSpaceKPZ/Heat/`](HalfSpaceKPZ/Heat) | Full-space and half-line heat kernels and related estimates. |
| [`blueprint.md`](blueprint.md) | The result audit, proof dependencies, and literature references. |
| [`integration/`](integration) | Six-vertex characterization port and Theorem 1.3 audit. |
| [`scripts/`](scripts) | Mathlib setup and the Lean axiom audit. |

## Citation

Please cite the manuscript by Sayan Das, Jimmy He, and Ran Tao. [Citation metadata](CITATION.cff) · [Manuscript](HSKPZ_bulk.pdf)
