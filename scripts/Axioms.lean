import HalfSpaceKPZ
import Lean.Util.CollectAxioms

open Lean HalfSpaceKPZ HalfSpaceKPZ.Polymer

-- Audit the kernel dependencies of the manuscript results and the Airy sheet inputs.
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let declarations := #[
    ``theorem1_3_of_aggarwalHuang,
    ``theorem1_3_of_aggarwalHuang_tightTop,
    ``theorem1_4a,
    ``theorem1_4b,
    ``theorem1_4c,
    ``tendstoInDistribution_jointLogGammaPolymer,
    ``exists_jointLogGammaPolymerSheetLimit,
    ``nonempty_continuousSHEVersion_full,
    ``nonempty_continuousSHEVersion_dirichlet,
    ``nonempty_continuousSHEVersion_robin,
    ``ContinuousSHEVersion.ae_compose_full_apply,
    ``ContinuousSHEVersion.ae_compose_dirichlet_interior,
    ``ContinuousSHEVersion.ae_compose_robin_interior,
    ``ae_continuousSHEVersion_order,
    ``exists_measurable_robinSHEKernel_antitone_version,
    ``ContinuousSHEVersion.ae_pos_full,
    ``ContinuousSHEVersion.ae_pos_dirichlet,
    ``robinWallUpperTightness_atTop_manuscript,
    ``unboundWindow_extrema_atTop_manuscript,
    ``tendstoInDistribution_unboundIntegratedHeight_manuscript,
    ``tendstoInDistribution_boundPhase_manuscript,
    ``ae_full_touching_mul_le,
    ``ae_robin_touching_mul_le,
    ``exists_manuscript_quenchedBridge_comparison,
    ``exists_continuousSHE_shift,
    ``airyLastPassageDOV63,
    ``airySheetStabilization]
  for decl in declarations do
    let axioms ← collectAxioms decl
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "{decl} uses unexpected axioms {unexpected}"
    logInfo m!"{decl} uses {axioms}"
  logInfo m!"Axiom audit passed for {declarations.size} declarations."
