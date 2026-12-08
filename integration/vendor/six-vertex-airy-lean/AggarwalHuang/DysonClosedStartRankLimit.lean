import AggarwalHuang.DysonLawStrictApproximation
import AggarwalHuang.FiniteDysonSaddleContinuity
import AggarwalHuang.DysonLawParameterMapping

/-!
# The full ordered soft-edge law for closed Dyson initial data
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson SixVertexJams.LineEnsemble SixVertexJams.Airy
open scoped Topology

noncomputable section

private def centeredDysonTopObservation {m : ℕ} {t : ℝ} (ht : 0 < t) (ell : ℝ) (k : ℕ)
    (X : closedChamber (m+1)) (y : Fin (m+1) → ℝ) : Fin k → ℝ :=
  finiteTopRankObservation k
    (dysonAiryObservation (finiteDysonRightCenter ht X.val) ((t/criticalCount m)/dysonSaddleStep m*ell) y)

private theorem continuous_centeredDysonTopObservation {m : ℕ} {t : ℝ} (ht : 0 < t) (ell : ℝ) (k : ℕ) :
    Continuous (fun p : closedChamber (m+1) × (Fin (m+1) → ℝ) => centeredDysonTopObservation ht ell k p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val < m+1
  · simp only [centeredDysonTopObservation,finiteTopRankObservation,dif_pos hi,dysonAiryObservation]
    exact (((continuous_apply _).comp continuous_snd).sub
      ((continuous_finiteDysonRightCenter ht).comp (continuous_subtype_val.comp continuous_fst))).div_const _
  · simp only [centeredDysonTopObservation,finiteTopRankObservation,dif_neg hi]
    exact continuous_const

/-- The actual centered and Airy-scaled top-rank law, permitting equal initial coordinates. -/
def closedDysonAiryTopRankLaw {m : ℕ} {t : ℝ} (ht : 0 < t) (ell : ℝ) (k : ℕ)
    (X : closedChamber (m+1)) : ProbabilityMeasure (Fin k → ℝ) :=
  let Z := scaleChamberPoint (criticalCount m)⁻¹ (inv_nonneg.mpr (criticalCount_pos m).le) X
  (dysonMotionLaw (div_pos ht (criticalCount_pos m)) Z).map
    (f := centeredDysonTopObservation ht ell k Z)
    ((continuous_centeredDysonTopObservation ht ell k).comp
      (continuous_const.prodMk continuous_id)).measurable.aemeasurable

theorem continuous_closedDysonAiryTopRankLaw {m : ℕ} {t : ℝ} (ht : 0 < t) (ell : ℝ) (k : ℕ) :
    Continuous (closedDysonAiryTopRankLaw (m := m) ht ell k) := by
  exact (continuous_dysonMotionLaw_map_parameter (div_pos ht (criticalCount_pos m))
    (centeredDysonTopObservation ht ell k) (continuous_centeredDysonTopObservation ht ell k)).comp
    (continuous_scaleChamberPoint _ _)

theorem tendsto_closedDysonAiryTopRankLaw
    {m : ℕ → ℕ} {η : ℕ → ℝ} (hm : Tendsto m atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (X : ∀ j, closedChamber (m j+1)) (hX : ∀ j, HasSquareRootDysonEmpirical (η j) (X j).val)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hRoot : squareRootDysonReciprocalMoment a 2 = t⁻¹)
    (A : ProbabilityMeasure Ensemble) (hA : IsStationaryAiryLaw (A : Measure Ensemble)) (k : ℕ) :
    let ell := (squareRootDysonReciprocalMoment a 3)^(1/3:ℝ)
    Tendsto (fun j => closedDysonAiryTopRankLaw ht ell k (X j)) atTop (𝓝 (airyTopRankLaw A 0 k)) := by
  intro ell
  apply tendsto_squareRootDysonLaw_of_strict
    (F := fun j => closedDysonAiryTopRankLaw (m := m j) ht ell k)
    (fun _ => continuous_closedDysonAiryTopRankLaw ht ell k) ?_ hη X hX
  intro ζ y hζ hy
  let z (j : ℕ) (i : Fin (m j+1)) := (y j).val i/criticalCount (m j)
  let b (j : ℕ) := finiteDysonRightSaddle ht (z j)
  have hz (j : ℕ) : StrictMono (z j) := fun _ _ hi =>
    div_lt_div_of_pos_right ((y j).property hi) (criticalCount_pos _)
  have hb (j : ℕ) : (∀ i, z j i < b j) ∧
      finiteDysonReciprocalMoment (z j) (b j) 2 = criticalCount (m j)/t :=
    finiteDysonRightSaddle_spec ht (z j)
  have hL := tendsto_dysonAiryTopRankLaw hm hζ hy (fun j => (y j).property) ht ha hRoot b hb A hA k
  apply hL.congr
  intro j
  apply Subtype.ext
  change ((dysonMotionMeasure (t/criticalCount (m j)) ⟨z j,(hz j).monotone⟩).map
    (dysonAiryObservation (b j+(t/criticalCount (m j))*finiteDysonReciprocalMoment (z j) (b j) 1)
      ((t/criticalCount (m j))/dysonSaddleStep (m j)*ell))).map (finiteTopRankObservation k) = _
  rw [Measure.map_map (measurable_finiteTopRankObservation _ _) (measurable_dysonAiryObservation _ _ _)]
  simp only [closedDysonAiryTopRankLaw,ProbabilityMeasure.map,dysonMotionLaw,
    scaleChamberPoint,div_eq_mul_inv,z,b,mul_comm]
  congr 1

end
end AggarwalHuang
