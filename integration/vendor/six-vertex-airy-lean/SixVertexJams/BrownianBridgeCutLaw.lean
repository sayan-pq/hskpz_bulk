import AHPortCompat
import SixVertexJams.BrownianBridgeCutTests
import SixVertexJams.UnitPathFamilyMeasureExt

/-!
# Exact Brownian bridge independence across an interior cut
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

/-- The left and right exterior paths, each parametrized on the unit interval. -/
def bridgeCutExterior (a b : UnitTime) (p : UnitPath) : UnitPath × UnitPath :=
  (bridgeCutPath unitTimeZero a a.property.1 p, bridgeCutPath b unitTimeOne b.property.2 p)

theorem continuous_bridgeCutExterior (a b : UnitTime) : Continuous (bridgeCutExterior a b) :=
  (continuous_bridgeCutPath _ _ _).prodMk (continuous_bridgeCutPath _ _ _)

private def packCut (p : (UnitPath × UnitPath) × UnitPath) : Fin 3 → UnitPath :=
  ![p.1.1, p.1.2, p.2]

private theorem continuous_packCut : Continuous packCut := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst
  · exact continuous_snd

/-- The centered interior path is independent of the full exterior. Its
law is the centered unit bridge scaled by the square root of the duration. -/
theorem brownianUnitBridgeFromTo_cut_law (a b : UnitTime) (hab : a ≤ b) (x y : ℝ) :
    (brownianUnitBridgeFromTo x y).map (fun p => (bridgeCutExterior a b p, bridgeCutResidual a b hab p)) =
      ((brownianUnitBridgeFromTo x y).map (bridgeCutExterior a b)).prod
        (brownianUnitBridgeMeasure.map (fun f : UnitPath => Real.sqrt ((b : ℝ) - a) • f)) := by
  let O := bridgeCutExterior a b
  let R := bridgeCutResidual a b hab
  let C (p : UnitPath) := (O p, R p)
  let S (f : UnitPath) := Real.sqrt ((b : ℝ) - a) • f
  let μ := brownianUnitBridgeFromTo x y
  let ν := μ.map O
  let θ := brownianUnitBridgeMeasure.map S
  have hO : Measurable O := (continuous_bridgeCutExterior a b).measurable
  have hR : Measurable R := (continuous_bridgeCutResidual a b hab).measurable
  have hC : Measurable C := hO.prodMk hR
  have hS : Measurable S := by unfold S; fun_prop
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hO.aemeasurable
  haveI : IsProbabilityMeasure θ := Measure.isProbabilityMeasure_map hS.aemeasurable
  haveI : IsProbabilityMeasure (μ.map C) := Measure.isProbabilityMeasure_map hC.aemeasurable
  have hPack := continuous_packCut.measurable
  have hPacked : ((μ.map C).map packCut) = ((ν.prod θ).map packCut) := by
    apply unitPathFamilyMeasure_ext_of_linear_evaluations
    intro ι _ t w
    let L : BridgeEvaluation ι :=
      ⟨fun i => bridgeCutTime unitTimeZero a a.property.1 (t i 0), fun i => w i 0⟩
    let U : BridgeEvaluation ι :=
      ⟨fun i => bridgeCutTime b unitTimeOne b.property.2 (t i 1), fun i => w i 1⟩
    let A := L.join U
    let B : BridgeEvaluation ι := ⟨fun i => t i 2, fun i => w i 2⟩
    let H (p : Fin 3 → UnitPath) := ∑ i, ∑ j, w i j * p j (t i j)
    let G (p : UnitPath × UnitPath) :=
      (∑ i, w i 0 * p.1 (t i 0)) + ∑ i, w i 1 * p.2 (t i 1)
    have hG : Measurable G := ((continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_eval_const (x := t i 0)).comp continuous_fst)).add
      (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_eval_const (x := t i 1)).comp continuous_snd))).measurable
    have hH : Measurable H := (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_eval_const (x := t i j)).comp (continuous_apply j))).measurable
    have hOut : ∀ i, A.time i ≤ a ∨ b ≤ A.time i := by
      intro i
      cases i with
      | inl i => exact Or.inl (bridgeCutTime_bounds _ _ _ _).2
      | inr i => exact Or.inr (bridgeCutTime_bounds _ _ _ _).1
    have hGO : G ∘ O = A.apply := by
      funext p
      rw [BridgeEvaluation.join_apply]
      rfl
    have hTest : H ∘ packCut = fun p => G p.1 + B.apply p.2 := by
      funext p
      simp only [Function.comp_apply, H, packCut, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        G, B, BridgeEvaluation.apply, Finset.sum_add_distrib, add_assoc]
      rfl
    change (((μ.map C).map packCut).map H) = (((ν.prod θ).map packCut).map H)
    rw [Measure.map_map hH hPack, Measure.map_map hH hPack, hTest]
    have hTestC : (fun p : (UnitPath × UnitPath) × UnitPath => G p.1 + B.apply p.2) ∘ C =
        (fun p => A.apply p + B.apply (R p)) := by
      funext p
      exact congrArg (fun z : ℝ => z + B.apply (R p)) (congrFun hGO p)
    have hT : Measurable (fun p : (UnitPath × UnitPath) × UnitPath => G p.1 + B.apply p.2) :=
      (hG.comp measurable_fst).add (B.continuous_apply.measurable.comp measurable_snd)
    rw [Measure.map_map hT hC, hTestC, BridgeEvaluation.map_outer_add_cut _ _ _ _ _ hOut]
    let addReal (z : ℝ × ℝ) := z.1 + z.2
    have hAdd : Measurable addReal := measurable_fst.add measurable_snd
    change _ = (ν.prod θ).map (addReal ∘ Prod.map G B.apply)
    rw [← Measure.map_map hAdd (hG.prodMap B.continuous_apply.measurable),
      ← Measure.map_prod_map ν θ hG B.continuous_apply.measurable]
    have hν : ν.map G = gaussianReal (A.apply (unitChord x y)) (A.covariance A).toNNReal := by
      rw [show ν = μ.map O from rfl, Measure.map_map hG hO, hGO, BridgeEvaluation.map_apply]
    have hθ : θ.map B.apply = gaussianReal 0 (((b : ℝ) - a) * B.covariance B).toNNReal :=
      BridgeEvaluation.map_apply_scaled B (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab))
    rw [hν, hθ]
    simpa [addReal] using (gaussianReal_prod_map_linear (A.apply (unitChord x y)) 0
      (A.covariance A).toNNReal (((b : ℝ) - a) * B.covariance B).toNNReal 1 1).symm
  let unpack (z : Fin 3 → UnitPath) := ((z 0, z 1), z 2)
  have hUnpack : Measurable unpack :=
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).prodMk (measurable_pi_apply 2)
  have hBack : unpack ∘ packCut = id := by
    funext p
    rfl
  have h := congrArg (fun ρ : Measure (Fin 3 → UnitPath) => ρ.map unpack) hPacked
  simpa only [Measure.map_map hUnpack hPack, hBack, Measure.map_id] using h

end

end SixVertexJams.Brownian
