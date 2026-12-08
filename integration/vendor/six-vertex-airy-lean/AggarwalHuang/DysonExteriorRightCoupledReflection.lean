import AggarwalHuang.DysonGraphCountSourceReflection
import AggarwalHuang.DysonGaussianLogDerivativeOffNodes
import AggarwalHuang.DysonDividedDifferenceNegConjugate
import AggarwalHuang.DysonMorseComplementGradientInfinity
import AggarwalHuang.DysonLeftGraphCountDividedDifferencePair
import AggarwalHuang.DysonSourceWeightedSelfPair

/-! # The complete right exterior count and phase jump form one reflected left transform -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_exterior_right_coupled_eq_reflected_left {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E cL cR : ℝ) {z : ℂ}
    (hL : cL < z.re) (hR : z.re < cR) (hNodes : ∀ i,z ≠ (x i:ℂ)) :
    I*dysonVerticalCountKernel x t E cR z-(2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E z=
      dysonNegConjugateFunction (fun w => I*dysonVerticalCountKernel (fun i => -x i) t (-E) (-cL) w) z := by
  let G := VerticalGraph.vertical (z.re-1)
  have hB : ∀ y,|(G.path y).re| ≤ |z.re-1| := by
    intro y
    simp only [G,VerticalGraph.vertical,verticalLinePoint_re,le_refl]
  have hV : AEStronglyMeasurable G.velocity volume := aestronglyMeasurable_const
  have hM : ∀ y,‖G.velocity y‖ ≤ 1 := by intro y;exact (Complex.norm_I.le)
  have hRight : (G.path z.im).re < z.re := by
    simpa only [G,VerticalGraph.vertical,verticalLinePoint_re] using (show z.re-1 < z.re by linarith)
  have hMirror : (-conj z).re < (G.negConj.path (-conj z).im).re := by
    simpa only [G.negConj_path,Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re] using
      neg_lt_neg hRight
  have hH := dysonGraphCountIntegrand_neg_conj_source x ht E G hB hV hM hRight.ne
  have hMirrorQ := dysonGraphCountIntegrand_eq_verticalKernel_of_left (fun i => -x i) ht (-E) (-cL)
    G.negConj (G.negConj_real_bound hB) (G.negConj_velocity_aestronglyMeasurable hV)
    (G.negConj_velocity_bound hM) hMirror (by simpa only [Complex.neg_re,Complex.conj_re] using neg_lt_neg hL)
  have hOrig := dysonGraphCountIntegrand_eq_extension_of_separated x ht E cR G hB hV hM hRight.ne hR
  have hLog := gaussianInverseHeat_log_derivative_off_nodes x ht E hNodes
  dsimp only at hLog
  dsimp only [dysonGraphCountExtension,dysonGraphCutLogDerivative] at hOrig
  rw [if_pos hRight] at hOrig
  change dysonGraphCountIntegrand x t E G z=
    I*dysonVerticalCountKernel x t E cR z-(2*Real.pi*I:ℂ)*
      ((gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z)⁻¹*
        deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) z) at hOrig
  rw [hLog] at hOrig
  change dysonGraphCountIntegrand x t E G z=
    I*dysonVerticalCountKernel x t E cR z-(2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E z at hOrig
  rw [hMirrorQ] at hH
  have h := congrArg (fun v : ℂ => -conj v) hH
  simp only [map_neg,Complex.conj_conj,neg_neg] at h
  exact hOrig.symm.trans h.symm

theorem nativeReflectedDividedDifferencePair_right_coupled_source_reflection
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E cL cR : ℝ)
    {a b j k : ℝ} (hab : a ≤ b) (hjk : j ≤ k)
    (U : DysonContourArc a b) (V : DysonContourArc j k)
    (hU : ∀ z ∈ U.path '' Icc a b,cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ))
    (hV : ∀ z ∈ V.path '' Icc j k,cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ)) :
    nativeReflectedDividedDifferencePair U V
      (fun z => I*dysonVerticalCountKernel x t E cR z-(2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E z)=
      conj (nativeReflectedDividedDifferencePair U.negConj V.negConj
        (fun w => I*dysonVerticalCountKernel (fun i => -x i) t (-E) (-cL) w)) := by
  let R := fun z => I*dysonVerticalCountKernel x t E cR z-(2*Real.pi*I:ℂ)*finiteDysonPhaseGradient x t E z
  let QN := fun w => I*dysonVerticalCountKernel (fun i => -x i) t (-E) (-cL) w
  let S := {z : ℂ | cL < z.re ∧ z.re < cR ∧ ∀ i,z ≠ (x i:ℂ)}
  have hOpen : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter (by
      simpa only [Set.iInter_setOf,id_eq] using isOpen_iInter_of_finite (fun i : Fin n =>
        isOpen_ne_fun continuous_id (continuous_const : Continuous (fun _ : ℂ => (x i:ℂ))))))
  have hEq (z : ℂ) (hz : z ∈ S) : R =ᶠ[𝓝 z] dysonNegConjugateFunction QN := by
    filter_upwards [hOpen.mem_nhds hz] with w hw
    exact dyson_exterior_right_coupled_eq_reflected_left x ht E cL cR hw.1 hw.2.1 hw.2.2
  have hConj {l r : ℝ} (A : DysonContourArc l r)
      (hA : A.path '' Icc l r ⊆ S) : A.conjugate.path '' Icc l r ⊆ S := by
    rintro z ⟨q,hq,rfl⟩
    have h := hA (mem_image_of_mem _ hq)
    refine ⟨by simpa only [DysonContourArc.conjugate,Complex.conj_re] using h.1,
      by simpa only [DysonContourArc.conjugate,Complex.conj_re] using h.2.1,?_⟩
    intro i he
    apply h.2.2 i
    have h' := congrArg (starRingEnd ℂ) he
    simpa only [DysonContourArc.conjugate,Complex.conj_conj,Complex.conj_ofReal] using h'
  have hUC := hConj U hU
  have hVC := hConj V hV
  have hPair {l r p q : ℝ} (hlr : l ≤ r) (hpq : p ≤ q)
      (A : DysonContourArc l r) (B : DysonContourArc p q)
      (hA : A.path '' Icc l r ⊆ S) (hB : B.path '' Icc p q ⊆ S) :
      nativeDividedDifferencePair A B R=nativeDividedDifferencePair A B (dysonNegConjugateFunction QN) := by
    apply nativeDividedDifferencePair_congr_on_paths hlr hpq A B
    intro z hz w hw
    exact dslope_congr_of_eventuallyEq (hEq z (hA hz)) (hEq w (hB hw))
  have hRef : nativeReflectedDividedDifferencePair U V R=
      nativeReflectedDividedDifferencePair U V (dysonNegConjugateFunction QN) := by
    unfold nativeReflectedDividedDifferencePair
    rw [hPair hab hjk U V hU hV,hPair hab hjk U V.conjugate hU hVC,
      hPair hab hjk U.conjugate V hUC hV,hPair hab hjk U.conjugate V.conjugate hUC hVC]
  have hT := nativeReflectedDividedDifferencePair_negConj U V (dysonNegConjugateFunction QN)
  rw [dysonNegConjugateFunction_involution] at hT
  have hTC := congrArg (starRingEnd ℂ) hT
  simp only [Complex.conj_conj] at hTC
  exact hRef.trans hTC.symm

end
end AggarwalHuang
