import SixVertexJams
import AggarwalHuang
import Lean
import Lean.Util.CollectAxioms

/-!
# Kernel axiom audit for the six-vertex and Aggarwal–Huang declarations

This audit module imports the full `SixVertexJams` and `AggarwalHuang` libraries and verifies:
1. `SixVertexJams.LineEnsemble.aggarwalHuang_characterization` is a kernel-checked `theorem` (not an `axiom`).
2. Neither `SixVertexJams` nor `AggarwalHuang` declares any custom `axiom`.
3. Every declaration originating in an imported project module, including private declarations
   and declarations made in other namespaces (and every
   target listed in `AxiomAudit.lean` and `Audit.lean`), together with its full transitive kernel
   dependency closure, exists in `env.toKernelEnv` and depends exclusively on subsets of Lean's
   three standard logical axioms `[propext, Classical.choice, Quot.sound]`.
-/

open Lean Elab Command

private def parsePrintAxiomTargets (contents : String) : IO (Array Name) := do
  let mut targets : Array Name := #[]
  for (raw, i) in (contents.splitOn "\n").zipIdx do
    let line := raw.trim
    if line.isEmpty then continue
    let words := (line.splitOn " ").filter (· != "")
    match words with
    | ["import", _] => pure ()
    | ["#print", "axioms", name] => targets := targets.push name.toName
    | _ => throw <| IO.userError s!"Unexpected line {i + 1}: {line}"
  return targets

private def checkSourceCoverage (env : Environment) : CommandElabM Unit := do
  let mut imported : NameSet := {}
  for name in env.allImportedModuleNames do
    imported := imported.insert name
  for root in [`SixVertexJams, `AggarwalHuang] do
    unless imported.contains root do throwError s!"Missing library import: {root}"
    for entry in ← System.FilePath.readDir root.toString do
      if entry.path.extension == some "lean" then
        let some stem := entry.path.fileStem | throwError s!"Invalid path: {entry.path}"
        let name := Name.str root stem
        unless imported.contains name do throwError s!"Missing source module: {name}"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let kenv := env.toKernelEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  checkSourceCoverage env

  -- 1. Verify bridge theorem status (must be TheoremInfo, not AxiomInfo)
  match kenv.find? ``SixVertexJams.LineEnsemble.aggarwalHuang_characterization with
  | some (.thmInfo _) =>
    IO.println "PASS [1/4]: SixVertexJams.LineEnsemble.aggarwalHuang_characterization is a kernel TheoremInfo."
  | some _ =>
    throwError "FAIL: aggarwalHuang_characterization is not a TheoremInfo!"
  | none =>
    throwError "FAIL: aggarwalHuang_characterization not found in kernel environment!"

  -- 2. Enumerate all project declarations and check for any custom axioms
  let mut svjDecls : Array Name := #[]
  let mut ahDecls : Array Name := #[]
  let mut customProjectAxioms : Array Name := #[]
  let owners := env.allImportedModuleNames
  for (name, cinfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := owners[idx.toNat]!
    let isSVJ := (`SixVertexJams).isPrefixOf owner
    let isAH := (`AggarwalHuang).isPrefixOf owner
    if isSVJ then svjDecls := svjDecls.push name
    if isAH then ahDecls := ahDecls.push name
    if (isSVJ || isAH) then
      if let .axiomInfo _ := cinfo then
        customProjectAxioms := customProjectAxioms.push name
  unless customProjectAxioms.isEmpty do
    throwError s!"FAIL: Custom project axioms found: {customProjectAxioms}"
  IO.println s!"PASS [2/4]: 0 custom project axioms across {svjDecls.size} SixVertexJams and {ahDecls.size} AggarwalHuang declarations."

  -- 3. Parse AxiomAudit.lean and Audit.lean targets and verify all exist in kernel env
  let svjTargets ← liftIO <| parsePrintAxiomTargets (← IO.FS.readFile "AxiomAudit.lean")
  let ahTargets ← liftIO <| parsePrintAxiomTargets (← IO.FS.readFile "Audit.lean")
  for n in svjTargets ++ ahTargets do
    unless (kenv.find? n).isSome do
      throwError s!"FAIL: Listed audit target missing from kernel env: {n}"
  IO.println s!"PASS [3/4]: All {svjTargets.size} AxiomAudit.lean targets and {ahTargets.size} Audit.lean targets exist in kernel env."

  -- 4. Run official CollectAxioms with shared state over ALL project declarations + all audit targets
  let allTargets := svjDecls ++ ahDecls ++ svjTargets ++ ahTargets
  let collectAll : CollectAxioms.M Unit := do
    for n in allTargets do
      CollectAxioms.collect n
  let (_, state) := (collectAll.run env).run {}
  for n in state.visited do
    unless (kenv.find? n).isSome do
      throwError s!"FAIL: Visited dependency missing from kernel env: {n}"
  for ax in state.axioms do
    unless allowed.contains ax do
      throwError s!"FAIL: Disallowed axiom in dependency closure: {ax}"
  IO.println s!"PASS [4/4]: Visited {state.visited.toList.length} kernel declarations. Axiom union: {state.axioms}."

-- Headline unconditional Six-Vertex Airy Limit & Tracy–Widom theorems:
#print axioms SixVertexJams.LineEnsemble.aggarwalHuang_characterization
#print axioms SixVertexJams.Airy.exists_stationaryAiryLaw
#print axioms SixVertexJams.Airy.stationaryAiryLaw_unique
#print axioms SixVertexJams.LineEnsemble.lintegral_stationaryAiryProbe_eq_one
#print axioms SixVertexJams.LineEnsemble.exists_parabolicAiryShift_of_gibbs
#print axioms SixVertexJams.LineEnsemble.tendsto_arcticEnsemble
#print axioms SixVertexJams.ArcticCorner.tendsto_ensembleLaw
#print axioms SixVertexJams.ArcticCorner.tendsto_paperEnsembleLaw
#print axioms SixVertexJams.LineEnsemble.tendsto_normalizedArcticRowLaw_tracyWidom
#print axioms SixVertexJams.LineEnsemble.tracyWidomGUELaw_cdf
#print axioms SixVertexJams.ArcticCorner.interpolatedShape_tendsto_zero
#print axioms SixVertexJams.WindowLowerTail.exists_arctic_row_twoSided_tail
#print axioms SixVertexJams.ArcticCorner.tendsto_fixedRowLogTail_arcticRate
#print axioms SixVertexJams.Inhomogeneous.partition_eq_izergin
#print axioms SixVertexJams.Spectral.exists_parameters_probabilityMeasure_eq
#print axioms SixVertexJams.exists_paperEnsembleLimit_of_admissible
#print axioms SixVertexJams.ArcticCorner.normalizedRowLaw_eq_map_configuration
#print axioms SixVertexJams.ArcticCorner.tendsto_normalizedRowLaw_tracyWidom
#print axioms SixVertexJams.ArcticCorner.exists_twoSided_row_tail
#print axioms SixVertexJams.ArcticCorner.exists_sharp_upper_row_tail
#print axioms SixVertexJams.ArcticCorner.tendsto_integerRow_logTail_tangentIntegral
#print axioms SixVertexJams.ArcticCorner.eventually_fixedRowLogTail_arcticRate_uniform
#print axioms SixVertexJams.ArcticCorner.exists_integerShape_tail

-- Headline unconditional Aggarwal–Huang Strong Characterization theorems:
#print axioms AggarwalHuang.strongCharacterization
#print axioms AggarwalHuang.characterization_atCurvature
#print axioms AggarwalHuang.characterization_atSlope
#print axioms AggarwalHuang.zeroSlopeCharacterization
#print axioms AggarwalHuang.characterization_atCurvatureAndSlope
#print axioms AggarwalHuang.sixVertexCharacterization

#print axioms SixVertexJams.Inhomogeneous.ComplexShift.partition_mul_denominator_eq_det
#print axioms SixVertexJams.Inhomogeneous.ComplexShift.partition_eq_izergin
