# Reviewing Theorem 1.3

Theorem 1.3 obtains AHCHAR from the six-vertex proof bundled in this GitHub source archive. The source is at revision `9e6b8dd11ea50337a49209352a9624c0ba61f7a5` with the compatibility patch applied. [Bundled source provenance](integration/vendor/six-vertex-airy-lean/SOURCE.md)

- `sixVertexVarianceTwoCharacterization` applies the bundled theorem `SixVertexJams.LineEnsemble.exists_parabolicAiryShift_of_gibbs`. Theorem 1.3 then uses this proved characterization. [Theorem 1.3 and its axiom audit](integration/AHTheorem13.lean) · [Bundled characterization](integration/vendor/six-vertex-airy-lean/SixVertexJams/BrownianEdgeIdentification.lean) · [Aggarwal–Huang proof](integration/vendor/six-vertex-airy-lean/AggarwalHuang/CharacterizationCompleted.lean)
- The saved log records a successful verification run from the archive that bundled the patched upstream source. It used Lake’s build cache. Both `theorem1_3` and `theorem1_3_exists_version` report only `propext`, `Classical.choice`, and `Quot.sound`. [Saved audit log](integration/bundled-ahchar-audit.log)

## Reproduce the audit

With elan and Python 3 installed, run these commands from the extracted repository directory.

```sh
bash scripts/setup-mathlib.sh
lake exe cache get
bash integration/check.sh
```

The script builds the bundled six-vertex project and runs the transitive axiom audit for the final Lean proofs. The GitHub Actions job runs the same script. [Integration instructions](integration/README.md) · [GitHub Actions runs](https://github.com/sayan-pq/hskpz_bulk/actions/workflows/build.yml)
