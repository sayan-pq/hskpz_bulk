# Arctic edge fluctuations of the domain-wall six-vertex model

Lean 4.24.0 companion to Yuchen Liao and Jianan Zhang's `six_vertex_arctic_1206_clean.tex`, SHA-256 `6b2984a97fc465ca979d267b976199f9daefe0112581d3fe83fdba1d8f73ad6e`. The Lake manifest pins Mathlib at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The table uses the numbering of this TeX file. Earlier numbers in historical proof comments refer to earlier manuscript drafts.

## Manuscript statements

All identifiers in the table are relative to the namespace `SixVertexJams`.

| Manuscript | Lean declaration | Mathematical content |
| --- | --- | --- |
| (1.1), Definition 1.1 | `Spectral.exists_parameters_probabilityMeasure_eq` | Every positive admissible triple is a positive multiple of a spectral triple. The two domain-wall measures agree on the entire configuration space for every size. |
| (1.12) | `LineEnsemble.paperArcticEnsemble_apply_of_rank_lt`, `LineEnsemble.paperArcticEnsemble_of_rank_ge` | Physical row interpolation, constant extension of positions and zero padding of absent rescaled curves. |
| Theorem 1.2 | `exists_paperEnsembleLimit_of_admissible` | One spectral normalization for each raw triple, the explicit finite pushforward of its configuration law at each corner, and weak convergence for every deterministic sequence of tilts in a compact subset of the positive ray. |
| Corollary 1.3 | `ArcticCorner.normalizedRowLaw_eq_map_configuration`, `ArcticCorner.tendsto_normalizedRowLaw_tracyWidom`, `LineEnsemble.tracyWidomGUELaw_cdf` | The reflected one-point law converges at the inverse tilt of the actual row, with the GUE CDF given by the Airy Fredholm series. The uniform shape conclusion is in Corollary 6.6 below. |
| Theorem 1.4, first display | `ArcticCorner.exists_twoSided_row_tail` | Two-sided bound for every size, eligible row and nonnegative deviation. |
| Theorem 1.4, second display | `ArcticCorner.exists_sharp_upper_row_tail` | Sharp upper bound with coefficient 4/3, finite-size prefactor, error term of order M^(5/2)/N^(2/3) and moderate-deviation range. Each of the two displayed estimates has its own positive constants, which can be enlarged to common constants. |
| Theorem 1.5, (1.13)–(1.14) | `ArcticCorner.tendsto_integerRow_logTail_tangentIntegral`, `ArcticCorner.eventually_fixedRowLogTail_arcticRate_uniform`, `Probe.arcticRate_eq_tangentArea` | The actual reflected integer upper-tail event has log probability divided by the side length N tending to minus the integral between the two tangent tilts. The error is eventually uniform on each compact subset of the open frozen corner. |
| Corollary 6.6 | `ArcticCorner.exists_integerShape_tail`, `ArcticCorner.interpolatedShape_tendsto_zero` | The finite lattice bound with its factor of square size and convergence in probability of the interpolated outer path on compact subsets. |
| Theorem 7.6, Proposition 7.7 | `LineEnsemble.aggarwalHuang_characterization`, `WindowLowerTail.arcticEnsembleLimit_ordered_Gibbs_compact_tilts`, `LineEnsemble.exists_parabolicAiryShift_of_gibbs` | Diffusivity-one characterization, diffusivity-two Gibbs subsequential limits and classification up to an independent additive shift. |
| (8.1)–(8.2) | `LineEnsemble.lintegral_stationaryAiryProbe_eq_one` | The stationary parabolically shifted Airy law gives mean one for the manuscript probe for every positive tilt. |
| Lemma 8.2, (8.5) | `ArcticCorner.probabilityMeasure_reflection` | The pushforward by the reflection has the appropriate straight weights interchanged at SW and NE. |

Square size is `n + 1`. A discrete row or threshold `i : Fin (n + 1)` in the integer LDP corresponds to physical index `i.val + 1`. Rank zero is the top path. The ensemble type is a countable product of continuous real paths with the compact-open topology. The limiting law is specified by the extended Airy kernel on every finite set of times via `Airy.IsStationaryAiryLaw`. Existence and uniqueness are `Airy.exists_stationaryAiryLaw` and `Airy.stationaryAiryLaw_unique`.

`Inhomogeneous.partition_eq_izergin` gives the determinant quotient for real shifts with nonzero vertex products and denominator. `Inhomogeneous.partition_mul_denominator_eq_numerator` also covers real shifts at which the quotient is singular, in cleared form. For complex spectral shifts, `Inhomogeneous.ComplexShift.partition_mul_denominator_eq_det` proves the cleared identity for all shift pairs, including collisions and cell zeros. `Inhomogeneous.ComplexShift.partition_eq_izergin` gives the ordinary quotient wherever the Vandermonde product and every cell product are nonzero.

For the Aggarwal–Huang results the declarations `AggarwalHuang.strongCharacterization`, `AggarwalHuang.characterization_atCurvature` and `AggarwalHuang.characterization_atCurvatureAndSlope` are in `AggarwalHuang/CharacterizationCompleted.lean`. The six-vertex specialization uses diffusivity one and a tight parabolically centered top curve. [Aggarwal and Huang, Theorem 2.9 and Corollary 2.11](https://arxiv.org/html/2308.11908v2)

## Reproduce the checks

Run from the extracted directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean VerifyUnconditional.lean
lake env lean --run ReplayProject.lean
```

The build checks the two project libraries. The `VerifyUnconditional.lean` command checks the module inventory against the imported environment, collects all declarations by their originating project module (including private declarations), checks all 421 entries of `AxiomAudit.lean` and 4,906 entries of `Audit.lean`, traverses proof and type dependencies, and fails if it encounters an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. It also prints the axiom sets of individual headline declarations.

The replay command starts with the external imports and submits the project's safe, total kernel declarations in dependency order. The delivered run covered 3,337 library modules and accepted 36,975 declarations. It encountered 193 repeated entries and excluded 72 unsafe or partial executable helpers from logical replay. The separate axiom audit examined the dependencies of all 36,854 project declarations by module of origin and visited 110,794 distinct declarations, returning only the three axioms above.

The `verification` directory contains the original and revised audit logs, independent kernel replay and elaboration logs, and a run record. Run `python verification/exact_probe.py` for an additional exact finite-square check of the deletion identity.

For the individual target lists, run `lake env lean AxiomAudit.lean` and `lake env lean Audit.lean`. These commands report dependencies for the designated constants. The correspondence table and definitions identify which mathematical statements these constants express. The hypotheses in the paper (admissible weights, interior observation points and compactness where specified) are explicit in the Lean statements.

