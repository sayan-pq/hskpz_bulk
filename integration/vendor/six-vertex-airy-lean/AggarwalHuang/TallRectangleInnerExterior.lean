import AggarwalHuang.TallRectangleBoundaryCouplings
import AggarwalHuang.TallRectangleEndpointRestriction
import AggarwalHuang.TallRectangleExterior

/-!
# The exterior events in Section 16.3

Both inner location and endpoint GAP conditions are determined by
data outside the open resampling block. The remaining probabilistic
inputs are the completed-rectangle estimate and boundary removal.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

/-- The location part of (16.22). -/
def tallInnerLocationEvent (k m : ℕ) (B : ℝ) : Set Ensemble :=
  {X | ∀ i < m+1, ∀ t ∈ onScaleEndpoints k 2, X i t ∈ tallRectangleLocation k i B}

theorem measurableSet_tallInnerLocationEvent (k m : ℕ) (B : ℝ) :
    MeasurableSet[exteriorSigma 0 m (-2*onScaleTime k) (2*onScaleTime k)]
      (tallInnerLocationEvent k m B) := by
  let a := -2*onScaleTime k
  let b := 2*onScaleTime k
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m a b
  have hMeasA (i : ℕ) : Measurable (fun X : Ensemble => X i a) :=
    measurable_eval_exterior 0 m i a b a (fun h => (lt_irrefl _ h.2.1))
  have hMeasB (i : ℕ) : Measurable (fun X : Ensemble => X i b) :=
    measurable_eval_exterior 0 m i a b b (fun h => (lt_irrefl _ h.2.2))
  have he : tallInnerLocationEvent k m B = ⋂ i : Fin (m+1),
      {X : Ensemble | X i.val a ∈ tallRectangleLocation k i.val B} ∩
        {X : Ensemble | X i.val b ∈ tallRectangleLocation k i.val B} := by
    ext X
    simp only [tallInnerLocationEvent,mem_setOf_eq,mem_iInter,mem_inter_iff]
    have hT : ∀ i : ℕ, (∀ t ∈ onScaleEndpoints k 2, X i t ∈ tallRectangleLocation k i B) ↔
        X i a ∈ tallRectangleLocation k i B ∧ X i b ∈ tallRectangleLocation k i B := by
      intro i
      change (∀ t ∈ ({a,b} : Set ℝ), _) ↔ _
      simp
    constructor
    · exact fun h i => (hT i).mp (h i i.isLt)
    · exact fun h i hi => (hT i).mpr (h ⟨i,hi⟩)
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (hMeasA _ measurableSet_Icc).inter (hMeasB _ measurableSet_Icc)

theorem measurableSet_tallEndpointGap_exterior (N k m : ℕ) (R : ℝ) :
    MeasurableSet[exteriorSigma 0 m (-2*onScaleTime k) (2*onScaleTime k)]
      (onScaleGapEvent N (onScaleEndpoints k 2) R) := by
  let a := -2*onScaleTime k
  let b := 2*onScaleTime k
  letI : MeasurableSpace Ensemble := exteriorSigma 0 m a b
  let I := {ij : ℕ × ℕ // ij.1 < ij.2 ∧ ij.2 < N}
  have hA (i : ℕ) : Measurable (fun X : Ensemble => X i a) :=
    measurable_eval_exterior 0 m i a b a (fun h => (lt_irrefl _ h.2.1))
  have hB (i : ℕ) : Measurable (fun X : Ensemble => X i b) :=
    measurable_eval_exterior 0 m i a b b (fun h => (lt_irrefl _ h.2.2))
  have he : onScaleGapEvent N (onScaleEndpoints k 2) R = ⋂ ij : I,
      {X : Ensemble | X ij.val.1 a-X ij.val.2 a ≤ gapAllowance N R ij.val.1 ij.val.2} ∩
        {X : Ensemble | X ij.val.1 b-X ij.val.2 b ≤ gapAllowance N R ij.val.1 ij.val.2} := by
    ext X
    simp only [onScaleGapEvent,mem_setOf_eq,mem_iInter,mem_inter_iff]
    have hT {i j : ℕ} : (∀ t ∈ onScaleEndpoints k 2, X i t-X j t ≤ gapAllowance N R i j) ↔
        X i a-X j a ≤ gapAllowance N R i j ∧ X i b-X j b ≤ gapAllowance N R i j := by
      change (∀ t ∈ ({a,b} : Set ℝ), _) ↔ _
      simp
    exact ⟨fun h ij => hT.mp (h _ _ ij.2.1 ij.2.2),fun h i j hij hj => hT.mpr (h ⟨(i,j),hij,hj⟩)⟩
  rw [he]
  exact MeasurableSet.iInter fun ij =>
    (measurableSet_le ((hA _).sub (hA _)) measurable_const).inter
      (measurableSet_le ((hB _).sub (hB _)) measurable_const)

theorem tallEndpointGap_of_fullGap {X : Ensemble} {N k : ℕ} {R : ℝ}
    (hG : X ∈ onScaleGapEvent N (onScaleInterval k 4) R) :
    X ∈ onScaleGapEvent N (onScaleEndpoints k 2) R := by
  intro i j hij hj t ht
  apply hG i j hij hj t
  have hT : 0 ≤ onScaleTime k := Real.rpow_nonneg (Nat.cast_nonneg _) _
  change t ∈ ({-2*onScaleTime k,2*onScaleTime k} : Set ℝ) at ht
  rcases (mem_insert_iff.mp ht) with h | h
  · subst t
    exact ⟨by linarith only [hT],by linarith only [hT]⟩
  · obtain rfl : t = 2*onScaleTime k := mem_singleton_iff.mp h
    exact ⟨by linarith only [hT],by linarith only [hT]⟩

/-- The application of Lemma 12.6 needed for the inner endpoints in (16.22).
The eventual form uses the superpolynomial decay asserted there. -/
def HasTallInnerLocationEstimate (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∃ C > 1, ∀ δ > 0, ∀ q : ℕ, 1 ≤ q → C ≤ tallExactAspect q →
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, m+1 = q^((2:ℕ)^1001)*k →
      let N := (tallExactAspectRoot q)^3*k
      let E := boundaryTallRectangleEvent N k 4 B (tallExactAspect q)
      0 < μ E → μ (E \ tallInnerLocationEvent k m (192*B^3)) ≤ ENNReal.ofReal δ

/-- The exact-ratio application of the two conditional couplings in Theorem 12.4.
The error uses the weaker scale required by the profile argument. -/
def HasTallBoundaryRemovalEstimate (μ : Measure Ensemble) : Prop :=
  ∀ B ≥ 1, ∃ C > 1, ∀ δ > 0, ∀ q : ℕ, 1 ≤ q → C ≤ tallExactAspect q →
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, m+1 = q^((2:ℕ)^1001)*k →
      let N := (tallExactAspectRoot q)^3*k
      let E := boundaryTallRectangleEvent N k 4 B (tallExactAspect q)
      let a := -2*onScaleTime k
      let b := 2*onScaleTime k
      0 < μ E →
      ∃ A : Set Ensemble, A ⊆ E ∧ MeasurableSet[exteriorSigma 0 m a b] A ∧
        μ (E \ A) ≤ ENNReal.ofReal δ ∧
        ∀ᵐ X ∂μ.restrict A,
          TallBlockComparisons k (q^2*k) (tallRectangleCouplingError (tallExactAspect q)) δ
            (avoidanceBlockMeasure 1 a b 0 m X)
            (freeOrderedBridgeMeasure (fun i => X i.val a/tallBridgeUnitScale k)
              (fun i => X i.val b/tallBridgeUnitScale k))

end

end AggarwalHuang
