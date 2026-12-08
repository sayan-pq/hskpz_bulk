import AHPortCompat
import SixVertexJams.BrownianBridge
import SixVertexJams.UnitPathMeasureExt

/-!
# Linear combinations of independent unit bridges
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory SixVertexJams.Brownian
open scoped BigOperators NNReal

noncomputable section

/-- Combine finitely many continuous unit paths with real weights. -/
def bridgeLinearCombination {I : Type*} [Fintype I] (a : I → ℝ) (p : I → UnitPath) : UnitPath :=
  ∑ i, a i • p i

theorem continuous_bridgeLinearCombination {I : Type*} [Fintype I] (a : I → ℝ) :
    Continuous (bridgeLinearCombination a) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).const_smul (a i))

/-- A unit Euclidean combination of independent standard bridges has
the standard path law. -/
theorem map_bridgeLinearCombination_of_sq_sum_one {I : Type*} [Fintype I]
    (a : I → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    (Measure.pi (fun _ : I => brownianUnitBridgeMeasure)).map (bridgeLinearCombination a) =
      brownianUnitBridgeMeasure := by
  let μ := Measure.pi (fun _ : I => brownianUnitBridgeMeasure)
  let G := bridgeLinearCombination a
  have hG : Measurable G := (continuous_bridgeLinearCombination a).measurable
  letI : IsProbabilityMeasure (μ.map G) := Measure.isProbabilityMeasure_map hG.aemeasurable
  change μ.map G = _
  apply unitPathMeasure_ext_of_linear_evaluations
  intro J _ t c
  let H (p : UnitPath) := ∑ j, c j * p (t j)
  let v := (∑ i, ∑ j,
    (c i * c j) * (min (t i : ℝ) (t j : ℝ) - (t i : ℝ) * (t j : ℝ))).toNNReal
  have hH : Measurable H :=
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_eval_const (t j))).measurable
  have hLaw : brownianUnitBridgeMeasure.map H = gaussianReal 0 v :=
    brownianUnitBridgeMeasure_linearCombination_gaussian t c
  let X (i : I) (p : I → UnitPath) := H (p i)
  have hX (i : I) : Measurable (X i) := hH.comp (measurable_pi_apply i)
  have hI : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : I => brownianUnitBridgeMeasure) (X := fun _ => H)
      (fun _ => hH.aemeasurable)
  have hXi (i : I) : μ.map (X i) = gaussianReal 0 v := by
    have hEval := measurePreserving_eval (fun _ : I => brownianUnitBridgeMeasure) i
    change μ.map (H ∘ fun p => p i) = _
    rw [← Measure.map_map hH hEval.measurable]
    change ((Measure.pi fun _ : I => brownianUnitBridgeMeasure).map _).map H = _
    rw [hEval.map_eq, hLaw]
  have he : H ∘ G = fun p => ∑ i, a i * X i p := by
    funext p
    simp only [H, G, X, bridgeLinearCombination, Function.comp_apply, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (μ.map G).map H = _
  rw [Measure.map_map hH hG, he, hLaw,
    gaussianReal_sum_independent_centered hI hX (fun _ => v) hXi]
  congr 1
  apply NNReal.eq
  change ((∑ i, (a i ^ 2).toNNReal * v : ℝ≥0) : ℝ) = (v : ℝ)
  simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
    ← Finset.sum_mul, ha, one_mul]

end

end AggarwalHuang
