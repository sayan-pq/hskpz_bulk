import AHAggarwalHuangTransfer
import Lean.Util.CollectAxioms

open Lean HalfSpaceKPZ.Polymer

run_cmd do
  let allowed := #[``propext,``Classical.choice,``Quot.sound]
  for decl in #[``hasBrownianGibbs_two_iff_nearestBlockGibbs,
      ``map_ranked_evaluations_eq_airyRankedFiniteLaw,
      ``stationaryAiryLaw_eq_airyRankedContinuousPathLaw,
      ``aggarwalHuangTightTop_of_sixVertex,``theorem1_3_of_sixVertex] do
    let axioms ← Lean.collectAxioms decl
    for assumption in axioms do
      unless allowed.contains assumption do
        throwError m!"{decl} depends on the unexpected axiom {assumption}"
    logInfo m!"{decl} depends on {axioms}"
