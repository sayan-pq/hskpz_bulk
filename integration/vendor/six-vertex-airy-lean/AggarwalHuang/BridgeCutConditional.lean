import AggarwalHuang.BridgeWallCut
import AggarwalHuang.BridgeUnitTransforms
import AggarwalHuang.SectionConditionPositive

/-!
# The exact conditional interior of an avoiding bridge
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

def bridgeResidualAcceptance {n : ℕ} {a b : UnitTime} (hab : a ≤ b) (l : UnitTime → EReal) :
    Set (ExteriorBridgeFamily n × BridgeFamily n) :=
  {z | z.1 ∈ bridgeExteriorAvoidance a b l ∧ reconstructBridgeInterior z.1 z.2 ∈
    unitBridgeAvoidanceEvent (bridgeCutWall a b hab l) (fun _ => ⊤)}

theorem measurableSet_bridgeResidualAcceptance {n : ℕ} {a b : UnitTime} (hab : a ≤ b)
    {l : UnitTime → EReal} (hl : Continuous l) :
    MeasurableSet (bridgeResidualAcceptance (n := n) hab l) :=
  (measurable_fst (measurableSet_bridgeExteriorAvoidance a b hl)).inter
    (continuous_reconstructBridgeInterior.measurable
      (measurableSet_unitBridgeAvoidanceEvent (continuous_bridgeCutWall hab hl) continuous_const))

private def bridgeCutResidualKernel {n : ℕ} {a b : UnitTime} (hab : a ≤ b)
    {l : UnitTime → EReal} (hl : Continuous l) : Kernel (ExteriorBridgeFamily n) (BridgeFamily n) :=
  sectionConditionKernel (scaledCenteredBridgeFamily n ((b:ℝ)-a))
    (bridgeResidualAcceptance hab l) (measurableSet_bridgeResidualAcceptance hab hl) 0

private instance bridgeCutResidualKernel_isMarkov {n : ℕ} {a b : UnitTime} (hab : a ≤ b)
    {l : UnitTime → EReal} (hl : Continuous l) :
    IsMarkovKernel (bridgeCutResidualKernel (n := n) hab hl) := by
  unfold bridgeCutResidualKernel
  infer_instance

/-- The interior kernel reconstructs the bridges from their cut endpoints
and their conditionally sampled centered residuals. -/
def bridgeCutInteriorKernel {n : ℕ} {a b : UnitTime} (hab : a ≤ b)
    {l : UnitTime → EReal} (hl : Continuous l) : Kernel (ExteriorBridgeFamily n) (BridgeFamily n) :=
  (Kernel.id ×ₖ bridgeCutResidualKernel hab hl).map (fun p => reconstructBridgeInterior p.1 p.2)

instance bridgeCutInteriorKernel_isMarkov {n : ℕ} {a b : UnitTime} (hab : a ≤ b)
    {l : UnitTime → EReal} (hl : Continuous l) :
    IsMarkovKernel (bridgeCutInteriorKernel (n := n) hab hl) := by
  unfold bridgeCutInteriorKernel
  exact Kernel.IsMarkovKernel.map _ continuous_reconstructBridgeInterior.measurable

set_option maxHeartbeats 750000 in
theorem bridgeCutInteriorKernel_apply_of_nonzero {n : ℕ} {a b : UnitTime} (hab : a ≤ b)
    {l : UnitTime → EReal} (hl : Continuous l) (o : ExteriorBridgeFamily n)
    (hMass : scaledCenteredBridgeFamily n ((b:ℝ)-a)
      (Prod.mk o ⁻¹' bridgeResidualAcceptance hab l) ≠ 0) :
    bridgeCutInteriorKernel hab hl o =
      normalizedRestriction (segmentIndependentBridgeMeasure ((b:ℝ)-a) o)
        (unitBridgeAvoidanceEvent (bridgeCutWall a b hab l) (fun _ => ⊤)) := by
  let θ := scaledCenteredBridgeFamily n ((b:ℝ)-a)
  let W := bridgeResidualAcceptance (n := n) hab l
  let I := unitBridgeAvoidanceEvent (n := n) (bridgeCutWall a b hab l) (fun _ => ⊤)
  let F := reconstructBridgeInterior o
  have hO : o ∈ bridgeExteriorAvoidance a b l := by
    by_contra h
    have hEmpty : Prod.mk o ⁻¹' W = ∅ := by
      ext p
      simp [W,bridgeResidualAcceptance,h]
    exact hMass (by rw [hEmpty,measure_empty])
  have hEq : Prod.mk o ⁻¹' W = F ⁻¹' I := by
    ext p
    exact and_iff_right hO
  have hF : Measurable F :=
    continuous_reconstructBridgeInterior.measurable.comp measurable_prodMk_left
  have hI : MeasurableSet I := measurableSet_unitBridgeAvoidanceEvent
    (continuous_bridgeCutWall hab hl) continuous_const
  have hKernel : bridgeCutInteriorKernel hab hl o = (bridgeCutResidualKernel hab hl o).map F := by
    ext s hs
    rw [bridgeCutInteriorKernel,Kernel.map_apply' _ continuous_reconstructBridgeInterior.measurable _ hs,
      Kernel.id_prod_apply' _ _ (continuous_reconstructBridgeInterior.measurable hs),
      Measure.map_apply hF hs]
    rfl
  rw [hKernel,bridgeCutResidualKernel,sectionConditionKernel_apply_of_ne_zero _ _ hMass,hEq]
  change (normalizedRestriction θ (F ⁻¹' I)).map F = normalizedRestriction (θ.map F) I
  exact normalizedRestriction_map hF θ hI

/-- The law of the cut interior is the mixture of the interior kernel
over the actual cut exterior, with full conditioning on the lower wall. -/
theorem avoidingUnitBridge_interior_eq_mixture {n : ℕ} (x y : Fin n → ℝ)
    {a b : UnitTime} (hab : a < b) {l : UnitTime → EReal} (hl : Continuous l) :
    let Q := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent l (fun _ => ⊤))
    Q.map (bridgeFamilyInterior a b hab.le) =
      (bridgeCutInteriorKernel hab.le hl) ∘ₘ (Q.map (bridgeFamilyExterior a b)) := by
  intro Q
  let O := bridgeFamilyExterior (n := n) a b
  let R := bridgeFamilyResidual (n := n) a b hab.le
  let M := Q.map (fun p => (O p,R p))
  let F (z : ExteriorBridgeFamily n × BridgeFamily n) := reconstructBridgeInterior z.1 z.2
  let K := bridgeCutResidualKernel (n := n) hab.le hl
  have hF : Measurable F := continuous_reconstructBridgeInterior.measurable
  have hJ : Measurable (fun p => (O p,R p)) :=
    (continuous_bridgeFamilyExterior _ _).measurable.prodMk
      (continuous_bridgeFamilyResidual _ _ _).measurable
  have hCut := avoidingUnitBridge_cut_law x y hab hl
  change M = normalizedRestriction _ (bridgeResidualAcceptance hab.le l) at hCut
  have hComp : M = M.fst ⊗ₘ K := by
    rw [hCut]
    exact cond_prod_eq_sectionConditionKernel (measurableSet_bridgeResidualAcceptance hab.le hl) 0
  have hFst : M.fst = Q.map O := by
    change (Q.map (fun p => (O p,R p))).map Prod.fst = Q.map O
    rw [Measure.map_map measurable_fst hJ]
    rfl
  have hS : Q.map (bridgeFamilyInterior a b hab.le) = M.map F := by
    change _ = (Q.map (fun p => (O p,R p))).map F
    rw [Measure.map_map hF hJ]
    congr 1
    funext p
    exact bridgeFamilyInterior_eq_reconstruct a b hab.le p
  haveI : IsFiniteMeasure Q := ⟨(normalizedRestriction_univ_le_one
    (independentUnitBridges x y) (unitBridgeAvoidanceEvent l (fun _ => ⊤))).trans_lt
      ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure M.fst := by
    rw [hFst]
    exact Measure.isFiniteMeasure_map _ _
  calc
    _ = M.map F := hS
    _ = (M.fst ⊗ₘ K).map F := congrArg (fun τ : Measure _ => τ.map F) hComp
    _ = _ := by
      rw [Measure.compProd_eq_comp_prod,Measure.map_comp _ _ hF]
      exact congrArg (fun τ => bridgeCutInteriorKernel hab.le hl ∘ₘ τ) hFst

/-- Almost surely the cut is a genuine bridge with the exterior cut
endpoints, so the conditional kernel has the expected wall. -/
theorem bridgeCutInteriorKernel_ae_eq_avoidance {n : ℕ} (x y : Fin n → ℝ)
    {a b : UnitTime} (hab : a < b) {l : UnitTime → EReal} (hl : Continuous l) :
    let Q := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent l (fun _ => ⊤))
    ∀ᵐ o ∂Q.map (bridgeFamilyExterior a b), bridgeCutInteriorKernel hab.le hl o =
      normalizedRestriction (segmentIndependentBridgeMeasure ((b:ℝ)-a) o)
        (unitBridgeAvoidanceEvent (bridgeCutWall a b hab.le l) (fun _ => ⊤)) := by
  intro Q
  let P := independentUnitBridges x y
  let O := bridgeFamilyExterior (n := n) a b
  let R := bridgeFamilyResidual (n := n) a b hab.le
  let W := bridgeResidualAcceptance (n := n) hab.le l
  let θ := scaledCenteredBridgeFamily n ((b:ℝ)-a)
  let M := Q.map (fun p => (O p,R p))
  have hJ : Measurable (fun p => (O p,R p)) :=
    (continuous_bridgeFamilyExterior _ _).measurable.prodMk
      (continuous_bridgeFamilyResidual _ _ _).measurable
  have hM := avoidingUnitBridge_cut_law x y hab hl
  change M = (P.map O |>.prod θ)[|W] at hM
  have hFst : M.fst = Q.map O := by
    change (Q.map (fun p => (O p,R p))).map Prod.fst = Q.map O
    rw [Measure.map_map measurable_fst hJ]
    rfl
  have hAE := ae_nonzero_section_of_conditioned_prod_fst (P.map O) θ
    (measurableSet_bridgeResidualAcceptance (n := n) hab.le hl)
  change ∀ᵐ o ∂(((P.map O |>.prod θ)[|W]).fst), θ (Prod.mk o ⁻¹' W) ≠ 0 at hAE
  rw [← hM,hFst] at hAE
  exact hAE.mono fun o ho => bridgeCutInteriorKernel_apply_of_nonzero hab.le hl o ho

end
end AggarwalHuang
