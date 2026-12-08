import AggarwalHuang.DysonCappedGraphCountLogRegularity
import AggarwalHuang.DysonDividedDifferenceNegConjugate

/-! # RIGHT endpoint logarithms retain the reversed original argument in their norm -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.negConj_reverse_endpoint_log_integrable_and_mass_eq
    {a b : ℝ} (hab : a≤b) (U : DysonContourArc a b) (H : ℂ→ℂ) (hH : Measurable H) (z : ℂ)
    (hI : IntervalIntegrable (fun q=>U.velocity q*(H (U.path q)*Complex.log (z-U.path q))) volume a b) :
    IntervalIntegrable (fun q=>U.negConj.velocity q*(dysonNegConjugateFunction H (U.negConj.path q)*
      Complex.log (U.negConj.path q- -conj z))) volume a b ∧
    (∫q in a..b,‖U.negConj.velocity q*(dysonNegConjugateFunction H (U.negConj.path q)*
      Complex.log (U.negConj.path q- -conj z))‖)=
      ∫q in a..b,‖U.velocity q*(H (U.path q)*Complex.log (z-U.path q))‖ := by
  let F := fun q=>U.negConj.velocity q*(dysonNegConjugateFunction H (U.negConj.path q)*
      Complex.log (U.negConj.path q- -conj z))
  have hEq (q : ℝ) : ‖F q‖=‖U.velocity q*(H (U.path q)*Complex.log (z-U.path q))‖ := by
    dsimp only [F]
    rw [U.negConj_velocity,U.negConj_path,dysonNegConjugateFunction_neg_conj]
    rw [show -conj (U.path q)- -conj z=conj (z-U.path q) by simp only [map_sub];ring]
    simp only [norm_mul,norm_neg,Complex.norm_conj,norm_complex_log_conj]
  have hPathM : AEMeasurable U.negConj.path (volume.restrict (uIoc a b)) := by
    apply (U.negConj.continuousOn_path.mono ?_).aestronglyMeasurable measurableSet_uIoc |>.aemeasurable
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  have hHN : Measurable (dysonNegConjugateFunction H) :=
    (Complex.continuous_conj.measurable.comp (hH.comp Complex.continuous_conj.neg.measurable)).neg
  have hVelM : AEStronglyMeasurable U.negConj.velocity (volume.restrict (uIoc a b)) := by
    rw [uIoc_of_le hab]
    exact U.negConj.intervalIntegrable_velocity.aestronglyMeasurable
  have hFM : AEStronglyMeasurable F (volume.restrict (uIoc a b)) :=
    hVelM.mul
      ((hHN.comp_aemeasurable hPathM).aestronglyMeasurable.mul
        ((Complex.measurable_log.comp_aemeasurable (hPathM.sub aemeasurable_const)).aestronglyMeasurable))
  refine ⟨hI.mono_fun hFM (ae_of_all _ fun q=>(hEq q).le),?_⟩
  exact intervalIntegral.integral_congr fun q _=>hEq q

end
end AggarwalHuang
