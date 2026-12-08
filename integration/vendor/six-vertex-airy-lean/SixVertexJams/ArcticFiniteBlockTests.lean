import SixVertexJams.ArcticRoundedExterior
import SixVertexJams.FiniteGibbsTestIntegrals
import SixVertexJams.ArcticBlockLimit

/-!
# Exact finite Gibbs tests for inward-rounded arctic blocks
-/

namespace SixVertexJams.WindowLowerTail

open Set Filter MeasureTheory Spectral Probe LineEnsemble
open scoped BoundedContinuousFunction Topology

noncomputable section

theorem arcticEnsemble_injective (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    Function.Injective (fun σ : Configuration (n + 1) => arcticEnsemble P σ u) := by
  intro σ τ he
  apply (Configuration.pathCoordinatesEquiv (n + 1)).injective
  apply PathCoordinates.ext
  funext r j
  have hr : r.val ≤ n + 1 := Nat.le_of_lt_succ r.isLt
  have h := congrArg (fun L : Ensemble => L j.val (probeGridTime
    (probeTimeScale P n u) (probeRowCenter P n u) r.val)) he
  change arcticEnsemble P σ u j.val _ = arcticEnsemble P τ u j.val _ at h
  rw [arcticEnsemble_grid P σ j.val hu hr, arcticEnsemble_grid P τ j.val hu hr] at h
  have hQ : probeVerticalScale P n u ≠ 0 := (probeVerticalScale_pos P n hu).ne'
  field_simp [hQ] at h
  have hRank : (rankPosition σ j.val r.val : ℝ) = (rankPosition τ j.val r.val : ℝ) := by
    linarith only [h]
  have hRow : j.val < r.val ∧ r.val ≤ n + 1 := ⟨j.isLt, hr⟩
  simp only [rankPosition, dif_pos hRow, Int.cast_add, Int.cast_natCast, Int.cast_one] at hRank
  apply Fin.ext
  have hEq : ((Resampling.coordinate (Configuration.pathCoordinatesEquiv (n + 1) σ) hr j.isLt).val : ℝ) =
      ((Resampling.coordinate (Configuration.pathCoordinatesEquiv (n + 1) τ) hr j.isLt).val : ℝ) := by
    linarith only [hRank]
  exact_mod_cast hEq

set_option maxHeartbeats 2000000 in
theorem arcticBlock_continuous_test_identity {n m d k : ℕ} (B : Resampling.Block (n + 1) m d)
    (P : Parameters) {u a b : ℝ} (hu : 0 < u) (hd : 0 < d)
    (I : Finset (ExteriorIndex k m a b)) (ψ : ((I → ℝ) × Block m) →ᵇ ℝ)
    (hK : B.firstRank = k) (hL : B.firstRow = firstRowAfter P n u a)
    (hR : B.endRow = lastRowAtOrBefore P n u b)
    (hB : 0 ≤ arcticRowTime P n u b)
    (hT : ∀ i : I, 0 ≤ arcticRowTime P n u i.val.val.2 ∧ arcticRowTime P n u i.val.val.2 < n + 1) :
    let E (σ : Configuration (n + 1)) := exteriorEvaluations I (arcticEnsemble P σ u)
    let a' := arcticGridTime P n u B.firstRow
    let b' := arcticGridTime P n u B.endRow
    (∫ σ, ψ (E σ, extractBlock a' b' B.firstRank m (arcticEnsemble P σ u))
      ∂Configuration.probabilityMeasure P.weights (n + 1)) =
      ∫ σ, (∫ z, ψ (E σ, z) ∂(arcticBlockBridgeLaw B P σ u : Measure (Block m)))
        ∂Configuration.probabilityMeasure P.weights (n + 1) := by
  intro E a' b'
  classical
  let F (e : B.ExteriorPoint → Fin (n + 1)) : I → ℝ :=
    if h : ∃ σ : Configuration (n + 1), B.configurationExterior σ = e
    then E h.choose else 0
  have hEq (σ : Configuration (n + 1)) : F (B.configurationExterior σ) = E σ := by
    have hS : ∃ τ : Configuration (n + 1), B.configurationExterior τ = B.configurationExterior σ := ⟨σ, rfl⟩
    simp only [F, dif_pos hS]
    exact exteriorEvaluations_eq_of_rounded_exterior B P hu I hK hL hR hB hT hS.choose_spec
  let g (e : B.ExteriorPoint → Fin (n + 1)) (z : Block m) := ψ (F e, z)
  have hg (e : B.ExteriorPoint → Fin (n + 1)) : Measurable (g e) :=
    ψ.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have h := B.integral_rescaledBridge_of_exterior P.weights
    (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u)
    (probeVerticalScale P n u) g hg
  dsimp only at h
  change (∫ σ, ψ (F (B.configurationExterior σ), RowBridge.rescaledArray 0
      (arcticBlockIntercept P n u B.firstRow) (stepMean P.weights u) (probeVerticalScale P n u)
      (B.extract (Configuration.pathCoordinatesEquiv (n + 1) σ)))
      ∂Configuration.probabilityMeasure P.weights (n + 1)) =
    ∫ σ, (∫ z, ψ (F (B.configurationExterior σ), z)
      ∂(arcticBlockBridgeLaw B P σ u : Measure (Block m)))
      ∂Configuration.probabilityMeasure P.weights (n + 1) at h
  simp_rw [hEq, arcticRescaledArray_eq_extractBlock B P _ hu hd] at h
  exact h

end

end SixVertexJams.WindowLowerTail
