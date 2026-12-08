import SixVertexJams.BrownianBridgeCutCovariance

/-!
# Finite Gaussian tests of an exterior path and the centered interior segment
-/

namespace SixVertexJams.Brownian

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

/-- A linear functional given by finitely many evaluations. -/
structure BridgeEvaluation (I : Type*) where
  time : I → UnitTime
  weight : I → ℝ

namespace BridgeEvaluation

def apply {I : Type*} [Fintype I] (A : BridgeEvaluation I) (p : UnitPath) : ℝ :=
  ∑ i, A.weight i * p (A.time i)

theorem continuous_apply {I : Type*} [Fintype I] (A : BridgeEvaluation I) :
    Continuous A.apply := continuous_finsetSum _ fun i _ =>
  continuous_const.mul (continuous_eval_const (x := A.time i))

def covariance {I J : Type*} [Fintype I] [Fintype J]
    (A : BridgeEvaluation I) (B : BridgeEvaluation J) : ℝ :=
  ∑ i, ∑ j, (A.weight i * B.weight j) * bridgeCovariance (A.time i) (B.time j)

theorem covariance_comm {I J : Type*} [Fintype I] [Fintype J]
    (A : BridgeEvaluation I) (B : BridgeEvaluation J) :
    A.covariance B = B.covariance A := by
  rw [covariance, covariance, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [bridgeCovariance_comm, mul_comm (A.weight i)]

theorem covariance_self_nonneg {I : Type*} [Fintype I] (A : BridgeEvaluation I) :
    0 ≤ A.covariance A := bridgeTestVariance_nonneg A.time A.weight

theorem map_apply {I : Type*} [Fintype I] (A : BridgeEvaluation I) (x y : ℝ) :
    (brownianUnitBridgeFromTo x y).map A.apply =
      gaussianReal (A.apply (unitChord x y)) (A.covariance A).toNNReal :=
  brownianUnitBridgeFromTo_linearCombination_gaussian x y _ _

def join {I J : Type*} (A : BridgeEvaluation I) (B : BridgeEvaluation J) : BridgeEvaluation (I ⊕ J) :=
  ⟨Sum.elim A.time B.time, Sum.elim A.weight B.weight⟩

theorem join_apply {I J : Type*} [Fintype I] [Fintype J]
    (A : BridgeEvaluation I) (B : BridgeEvaluation J) (p : UnitPath) :
    (A.join B).apply p = A.apply p + B.apply p := by
  simp [apply, join, Fintype.sum_sum_type]

theorem join_covariance_self {I J : Type*} [Fintype I] [Fintype J]
    (A : BridgeEvaluation I) (B : BridgeEvaluation J) :
    (A.join B).covariance (A.join B) =
      A.covariance A + A.covariance B + B.covariance A + B.covariance B := by
  simp [covariance, join, Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]
  abel

/-- The evaluations of the centered cut as one functional of the original path. -/
def cut {I : Type*} (A : BridgeEvaluation I) (a b : UnitTime) (hab : a ≤ b) :
    BridgeEvaluation (I × Fin 3) :=
  ⟨fun i => bridgeCutAtoms a b hab (A.time i.1) i.2,
    fun i => A.weight i.1 * bridgeCutCoefficients (A.time i.1) i.2⟩

theorem cut_apply {I : Type*} [Fintype I] (A : BridgeEvaluation I) (a b : UnitTime)
    (hab : a ≤ b) (p : UnitPath) :
    (A.cut a b hab).apply p = A.apply (bridgeCutResidual a b hab p) := by
  simp only [apply, Fintype.sum_prod_type, cut, bridgeCutResidual_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cut_chord {I : Type*} [Fintype I] (A : BridgeEvaluation I) (a b : UnitTime)
    (hab : a ≤ b) (x y : ℝ) : (A.cut a b hab).apply (unitChord x y) = 0 := by
  rw [apply, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  calc
    (∑ j : Fin 3, (A.cut a b hab).weight (i, j) * unitChord x y ((A.cut a b hab).time (i, j))) =
      A.weight i * (∑ j : Fin 3, bridgeCutCoefficients (A.time i) j *
        unitChord x y (bridgeCutAtoms a b hab (A.time i) j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [cut]
      ring
    _ = 0 := by rw [sum_bridgeCutCoefficients_affine, mul_zero]

theorem covariance_cut_zero {I J : Type*} [Fintype I] [Fintype J]
    (A : BridgeEvaluation I) (B : BridgeEvaluation J) (a b : UnitTime) (hab : a ≤ b)
    (hA : ∀ i, A.time i ≤ a ∨ b ≤ A.time i) :
    A.covariance (B.cut a b hab) = 0 := by
  rw [covariance]
  apply Finset.sum_eq_zero
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro j _
  calc
    (∑ k : Fin 3, (A.weight i * (B.cut a b hab).weight (j, k)) *
      bridgeCovariance (A.time i) ((B.cut a b hab).time (j, k))) =
      (A.weight i * B.weight j) * (∑ k : Fin 3, bridgeCutCoefficients (B.time j) k *
        bridgeCovariance (A.time i) (bridgeCutAtoms a b hab (B.time j) k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [cut]
      ring
    _ = 0 := by rw [sum_bridgeCutCoefficients_covariance_outer _ _ _ _ _ (hA i), mul_zero]

theorem covariance_cut_self {I : Type*} [Fintype I]
    (A : BridgeEvaluation I) (a b : UnitTime) (hab : a ≤ b) :
    (A.cut a b hab).covariance (A.cut a b hab) = ((b : ℝ) - a) * A.covariance A := by
  simp only [covariance, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    (∑ k : Fin 3, ∑ l : Fin 3,
      ((A.cut a b hab).weight (i, k) * (A.cut a b hab).weight (j, l)) *
        bridgeCovariance ((A.cut a b hab).time (i, k)) ((A.cut a b hab).time (j, l))) =
      (A.weight i * A.weight j) * (∑ k : Fin 3, ∑ l : Fin 3,
        (bridgeCutCoefficients (A.time i) k * bridgeCutCoefficients (A.time j) l) *
          bridgeCovariance (bridgeCutAtoms a b hab (A.time i) k)
            (bridgeCutAtoms a b hab (A.time j) l)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      dsimp [cut]
      ring
    _ = ((b : ℝ) - a) * ((A.weight i * A.weight j) * bridgeCovariance (A.time i) (A.time j)) := by
      rw [sum_bridgeCutCoefficients_covariance_inner]
      ring

theorem map_apply_scaled {I : Type*} [Fintype I] (A : BridgeEvaluation I)
    {d : ℝ} (hd : 0 ≤ d) :
    (brownianUnitBridgeMeasure.map (fun f : UnitPath => Real.sqrt d • f)).map A.apply =
      gaussianReal 0 (d * A.covariance A).toNNReal := by
  let S (f : UnitPath) := Real.sqrt d • f
  have hS : Measurable S := by unfold S; fun_prop
  rw [Measure.map_map A.continuous_apply.measurable hS]
  have he : A.apply ∘ S = (fun z : ℝ => Real.sqrt d * z) ∘ A.apply := by
    funext f
    simp only [Function.comp_apply, apply, S, ContinuousMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm (Real.sqrt d)]
  have hT : Measurable (fun z : ℝ => Real.sqrt d * z) := measurable_const.mul measurable_id
  rw [he, ← Measure.map_map hT A.continuous_apply.measurable]
  have h := brownianUnitBridgeMeasure_linearCombination_gaussian A.time A.weight
  change brownianUnitBridgeMeasure.map A.apply = gaussianReal 0 (A.covariance A).toNNReal at h
  rw [h, gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  change (Real.sqrt d) ^ 2 * ↑(A.covariance A).toNNReal = ↑(d * A.covariance A).toNNReal
  rw [Real.sq_sqrt hd, Real.coe_toNNReal _ A.covariance_self_nonneg,
    Real.coe_toNNReal _ (mul_nonneg hd A.covariance_self_nonneg)]

/-- An arbitrary exterior linear test plus a linear test of the cut residual
has the Gaussian variance obtained by adding the two independent variances. -/
theorem map_outer_add_cut {I J : Type*} [Fintype I] [Fintype J]
    (A : BridgeEvaluation I) (B : BridgeEvaluation J) (a b : UnitTime) (hab : a ≤ b)
    (hA : ∀ i, A.time i ≤ a ∨ b ≤ A.time i) (x y : ℝ) :
    (brownianUnitBridgeFromTo x y).map (fun p => A.apply p + B.apply (bridgeCutResidual a b hab p)) =
      gaussianReal (A.apply (unitChord x y))
        ((A.covariance A).toNNReal + (((b : ℝ) - a) * B.covariance B).toNNReal) := by
  have he : (fun p => A.apply p + B.apply (bridgeCutResidual a b hab p)) =
      (A.join (B.cut a b hab)).apply := by
    funext p
    rw [join_apply, cut_apply]
  rw [he, map_apply, join_apply, cut_chord, add_zero, join_covariance_self,
    covariance_comm (B.cut a b hab) A, covariance_cut_zero _ _ _ _ _ hA, add_zero, add_zero,
    covariance_cut_self, Real.toNNReal_add A.covariance_self_nonneg
    (mul_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)) B.covariance_self_nonneg)]

end BridgeEvaluation

end

end SixVertexJams.Brownian
