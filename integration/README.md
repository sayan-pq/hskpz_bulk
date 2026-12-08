# Theorem 1.3 and the six-vertex characterization

Run `bash integration/check.sh` from the repository root after preparing the pinned Mathlib checkout. The script requires Python 3 to generate the combined Lean import table. The script builds the six-vertex characterization on Lean `v4.37.0-rc2` and checks the Gibbs and Airy law transfers. It audits both formulations of Theorem 1.3 and rejects any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

The script builds `SixVertexJams.BrownianEdgeIdentification` from bundled six-vertex revision `9e6b8dd11ea50337a49209352a9624c0ba61f7a5` with the compatibility patch applied, using the same Mathlib checkout as the half-space KPZ library. An optional first argument supplies an original upstream Git clone, to which the script applies the patch. [Bundled source provenance](vendor/six-vertex-airy-lean/SOURCE.md) · [Compatibility patch](six-vertex-ahchar.patch)

The GitHub source ZIP includes the bundled six-vertex checkout. The theorem audit follows the imported proof transitively, including the characterization. GitHub Actions runs `integration/check.sh` in its Theorem 1.3 job. [Reviewer guide](../REVIEW.md) · [GitHub workflow](../.github/workflows/build.yml)

The archived integration run used the pinned source from a bundled ZIP and Lake’s build cache. Both forms of Theorem 1.3 passed the transitive axiom audit. [Bundled-source audit log](bundled-ahchar-audit.log)

- [AHReferenceLaws.lean](AHReferenceLaws.lean) identifies the Brownian reference laws and extended Airy kernels.
- [AHGibbs.lean](AHGibbs.lean) proves equivalence of the variance-two Gibbs formulations for strictly ordered ensembles.
- [AHAiryCountLaw.lean](AHAiryCountLaw.lean) identifies the ranked Airy path laws through finite-time correlations and Fredholm generating functions.
- [AHAggarwalHuangTransfer.lean](AHAggarwalHuangTransfer.lean) connects the characterization for a uniformly tight parabolically centered top curve to the KPZ proof.
- [AHTheorem13.lean](AHTheorem13.lean) applies the ported characterization and audits `theorem1_3` and `theorem1_3_exists_version`. The second formulation supplies the continuous Robin SHE versions from their existence theorem.
