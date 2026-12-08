import AggarwalHuang.DysonExteriorRightCoupledReflection
import AggarwalHuang.DysonRightReflectedBranchCorrection

/-! # The coupled right branch correction has its exact reflected left transform -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem nativeRightReflectedBranchCorrectionPair_right_coupled_source_reflection
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E cL cR : ℝ)
    {a b j k : ℝ} (hab : a ≤ b) (hjk : j ≤ k)
    (U : DysonContourArc a b) (V : DysonContourArc j k)
    (hU : ∀ z ∈ U.path '' Icc a b,cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ))
    (hV : ∀ z ∈ V.path '' Icc j k,cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ)) :
    nativeRightReflectedBranchCorrectionPair U V
      (fun z => I*dysonVerticalCountKernel x t E cR z-(2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E z)=
      conj (nativeReflectedBranchCorrectionPair U.negConj V.negConj
        (fun w => I*dysonVerticalCountKernel (fun i => -x i) t (-E) (-cL) w)) := by
  let R := fun z => I*dysonVerticalCountKernel x t E cR z-(2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E z
  let QN := fun w => I*dysonVerticalCountKernel (fun i => -x i) t (-E) (-cL) w
  have hReflect (z : ℂ) (hz : cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ)) :
      QN (-conj z)= -conj (R z) := by
    have h := congrArg (fun w : ℂ => -conj w)
      (dyson_exterior_right_coupled_eq_reflected_left x ht E cL cR hz.1 hz.2.1 hz.2.2)
    simpa only [R,QN,dysonNegConjugateFunction,map_neg,Complex.conj_conj,neg_neg] using h.symm
  have hConj (z : ℂ) (hz : cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ)) :
      cL < (conj z).re ∧ (conj z).re < cR ∧ ∀ i,conj z ≠ (x i:ℂ) := by
    refine ⟨hz.1,hz.2.1,?_⟩
    intro i he
    apply hz.2.2 i
    simpa only [Complex.conj_conj,Complex.conj_ofReal] using congrArg (fun w : ℂ => conj w) he
  have h := nativeReflectedBranchCorrectionPair_negConj_eq_conj_right U V R QN
    (fun q hq => hReflect _ (hU _ (mem_image_of_mem _ (by simpa only [uIcc_of_le hab] using hq))))
    (fun q hq => hReflect _ (hConj _ (hU _ (mem_image_of_mem _ (by simpa only [uIcc_of_le hab] using hq)))))
    (fun q hq => hReflect _ (hV _ (mem_image_of_mem _ (by simpa only [uIcc_of_le hjk] using hq))))
    (fun q hq => hReflect _ (hConj _ (hV _ (mem_image_of_mem _ (by simpa only [uIcc_of_le hjk] using hq)))))
  simpa only [R,QN,Complex.conj_conj] using (congrArg (fun w : ℂ => conj w) h).symm

end
end AggarwalHuang
