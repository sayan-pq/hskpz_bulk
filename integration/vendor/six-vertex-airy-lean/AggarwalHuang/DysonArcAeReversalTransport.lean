import AggarwalHuang.DysonCappedFarSourceReflection
import AggarwalHuang.DysonDividedDifferenceNegConjugate

/-! # Integral reversal from genuine almost-everywhere native velocities -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonContourArc.integral_eq_neg_negConj_of_ae_reversal
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hStart : -b=c) (hEnd : -a=d)
    (hPath : ∀ q ∈ Icc a b,U.path q= -conj (V.path (-q)))
    (hVel : ∀ᵐ q : ℝ ∂volume.restrict (Icc a b),U.velocity q=conj (V.velocity (-q)))
    (F : ℂ → ℂ) : U.integral F= -V.negConj.integral F := by
  unfold DysonContourArc.integral
  calc
    _ = ∫ q in a..b,conj (V.velocity (-q))*F (-conj (V.path (-q))) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict hVel] with q hq hI
      rw [uIoc_of_le hab] at hI
      rw [hq ⟨hI.1.le,hI.2⟩,hPath q ⟨hI.1.le,hI.2⟩]
    _ = -(∫ q in a..b,V.negConj.velocity (-q)*F (V.negConj.path (-q))) := by
      simp only [DysonContourArc.negConj_velocity,DysonContourArc.negConj_path,neg_mul,
        intervalIntegral.integral_neg,neg_neg]
    _ = _ := by
      have h := intervalIntegral.integral_comp_neg (a:=a) (b:=b)
        (fun q => V.negConj.velocity q*F (V.negConj.path q))
      simpa only [hStart,hEnd] using congrArg (fun z : ℂ => -z) h

theorem DysonContourArc.integral_conjugate_eq_neg_negConj_of_ae_reversal
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hab : a ≤ b) (hStart : -b=c) (hEnd : -a=d)
    (hPath : ∀ q ∈ Icc a b,U.path q= -conj (V.path (-q)))
    (hVel : ∀ᵐ q : ℝ ∂volume.restrict (Icc a b),U.velocity q=conj (V.velocity (-q)))
    (F : ℂ → ℂ) : U.conjugate.integral F= -V.negConj.conjugate.integral F := by
  unfold DysonContourArc.integral
  calc
    _ = ∫ q in a..b,V.velocity (-q)*F (-V.path (-q)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict hVel] with q hq hI
      rw [uIoc_of_le hab] at hI
      change conj (U.velocity q)*F (conj (U.path q))=_
      rw [hq ⟨hI.1.le,hI.2⟩,hPath q ⟨hI.1.le,hI.2⟩]
      simp only [map_neg,Complex.conj_conj]
    _ = -(∫ q in a..b,V.negConj.conjugate.velocity (-q)*F (V.negConj.conjugate.path (-q))) := by
      simp only [DysonContourArc.conjugate,DysonContourArc.negConj_velocity,DysonContourArc.negConj_path,
        map_neg,Complex.conj_conj,neg_mul,intervalIntegral.integral_neg,neg_neg]
    _ = _ := by
      have h := intervalIntegral.integral_comp_neg (a:=a) (b:=b)
        (fun q => V.negConj.conjugate.velocity q*F (V.negConj.conjugate.path q))
      simpa only [hStart,hEnd] using congrArg (fun z : ℂ => -z) h

private theorem integral_neg_kernel {a b : ℝ} (U : DysonContourArc a b) (F : ℂ → ℂ) :
    U.integral (fun z => -F z)= -U.integral F := by
  unfold DysonContourArc.integral
  simp_rw [mul_neg]
  exact intervalIntegral.integral_neg

theorem nativeReflectedDividedDifferencePair_eq_of_negative_integrals
    {a b c d a' b' c' d' : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (U' : DysonContourArc a' b') (V' : DysonContourArc c' d')
    (hU : ∀ F,U.integral F= -U'.integral F)
    (hUC : ∀ F,U.conjugate.integral F= -U'.conjugate.integral F)
    (hV : ∀ F,V.integral F= -V'.integral F)
    (hVC : ∀ F,V.conjugate.integral F= -V'.conjugate.integral F) (H : ℂ → ℂ) :
    nativeReflectedDividedDifferencePair U V H=nativeReflectedDividedDifferencePair U' V' H := by
  unfold nativeReflectedDividedDifferencePair nativeDividedDifferencePair
  simp_rw [hU,hUC,hV,hVC,integral_neg_kernel,neg_neg]

theorem DysonContourArc.reflected_log_defect_eq_neg_of_negative_integrals
    {a b c d : ℝ} (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hU : ∀ F,U.integral F= -V.integral F)
    (hUC : ∀ F,U.conjugate.integral F= -V.conjugate.integral F)
    (hStart : U.path a=V.path d) (hEnd : U.path b=V.path c) (z : ℂ) :
    nativeReflectedSimplePoleLogDefect U z= -nativeReflectedSimplePoleLogDefect V z := by
  unfold nativeReflectedSimplePoleLogDefect
  rw [hU,hUC,hStart,hEnd]
  ring

theorem nativeReflectedBranchCorrectionPair_eq_of_negative_integrals
    {a b c d a' b' c' d' : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (U' : DysonContourArc a' b') (V' : DysonContourArc c' d')
    (hU : ∀ F,U.integral F= -U'.integral F)
    (hUC : ∀ F,U.conjugate.integral F= -U'.conjugate.integral F)
    (hV : ∀ F,V.integral F= -V'.integral F)
    (hVC : ∀ F,V.conjugate.integral F= -V'.conjugate.integral F)
    (hUS : U.path a=U'.path b') (hUE : U.path b=U'.path a')
    (hVS : V.path c=V'.path d') (hVE : V.path d=V'.path c') (H : ℂ → ℂ) :
    nativeReflectedBranchCorrectionPair U V H=nativeReflectedBranchCorrectionPair U' V' H := by
  have hDU := U.reflected_log_defect_eq_neg_of_negative_integrals U' hU hUC hUS hUE
  have hDV := V.reflected_log_defect_eq_neg_of_negative_integrals V' hV hVC hVS hVE
  unfold nativeReflectedBranchCorrectionPair
  simp_rw [hDU,hDV,mul_neg,hU,hUC,hV,hVC,integral_neg_kernel,neg_neg]

theorem DysonRealCappedFarArcPair.integrals_negConj_reversed
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (hS : Differentiable ℝ S)
    (Cm : DysonRealCappedFarArcPair (fun q => -conj (S (-q))) GA.negConj GB.negConj r T)
    (hL : ∀ q ∈ Icc (-T-1) (-r),Cm.leftArc.path q= -conj (C.rightArc.path (-q)))
    (hR : ∀ q ∈ Icc r (T+1),Cm.rightArc.path q= -conj (C.leftArc.path (-q))) :
    (∀ F,Cm.leftArc.integral F= -C.rightArc.negConj.integral F) ∧
    (∀ F,Cm.leftArc.conjugate.integral F= -C.rightArc.negConj.conjugate.integral F) ∧
    (∀ F,Cm.rightArc.integral F= -C.leftArc.negConj.integral F) ∧
    (∀ F,Cm.rightArc.conjugate.integral F= -C.leftArc.negConj.conjugate.integral F) := by
  obtain ⟨hLV,hRV⟩ := C.ae_velocity_negConj_reversed hS Cm hL hR
  have hOL : -T-1 ≤ -r := by linarith only [C.order]
  have hOR : r ≤ T+1 := by linarith only [C.order]
  exact ⟨fun F => Cm.leftArc.integral_eq_neg_negConj_of_ae_reversal C.rightArc hOL (by ring) (by ring) hL hLV F,
    fun F => Cm.leftArc.integral_conjugate_eq_neg_negConj_of_ae_reversal C.rightArc hOL (by ring) (by ring) hL hLV F,
    fun F => Cm.rightArc.integral_eq_neg_negConj_of_ae_reversal C.leftArc hOR (by ring) (by ring) hR hRV F,
    fun F => Cm.rightArc.integral_conjugate_eq_neg_negConj_of_ae_reversal C.leftArc hOR (by ring) (by ring) hR hRV F⟩

private theorem reversed_radial_hasDeriv (S : ℝ → ℂ) (hS : Differentiable ℝ S) (q : ℝ) :
    HasDerivAt (fun p => -conj (S (-p))) (conj (deriv S (-q))) q := by
  have h := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt q
    ((hS (-q)).hasDerivAt.scomp q (hasDerivAt_neg q))).neg
  simpa only [Function.comp_def,Pi.neg_def,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,neg_mul,map_neg,neg_neg,neg_smul,one_smul] using h

theorem c1DysonContourArc_integrals_negConj_reversed
    (S : ℝ → ℂ) (hS : Differentiable ℝ S) (hSD : Continuous (deriv S))
    {r : ℝ} (hr : 0 ≤ r)
    (hSm : Differentiable ℝ (fun q => -conj (S (-q))))
    (hSmD : Continuous (deriv (fun q => -conj (S (-q))))) :
    let U := c1DysonContourArc (fun q => -conj (S (-q))) hSm hSmD (-r) r
    let V := c1DysonContourArc S hS hSD (-r) r
    (∀ F,U.integral F= -V.negConj.integral F) ∧
    (∀ F,U.conjugate.integral F= -V.negConj.conjugate.integral F) := by
  intro U V
  have hVel : ∀ᵐ q : ℝ ∂volume.restrict (Icc (-r) r),U.velocity q=conj (V.velocity (-q)) := by
    exact Filter.Eventually.of_forall (fun q => (reversed_radial_hasDeriv S hS q).deriv)
  have hP : ∀ q ∈ Icc (-r) r,U.path q= -conj (V.path (-q)) := fun _ _ => rfl
  have hOrd : -r ≤ r := by linarith only [hr]
  exact ⟨fun F => U.integral_eq_neg_negConj_of_ae_reversal V hOrd rfl (by ring) hP hVel F,
    fun F => U.integral_conjugate_eq_neg_negConj_of_ae_reversal V hOrd rfl (by ring) hP hVel F⟩

theorem DysonRealCappedFarArcPair.core_left_pairs_negConj_reversed
    {S : ℝ → ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T)
    (hS : Differentiable ℝ S) (hSD : Continuous (deriv S)) (hr : 0 ≤ r)
    (hSm : Differentiable ℝ (fun q => -conj (S (-q))))
    (hSmD : Continuous (deriv (fun q => -conj (S (-q)))))
    (Cm : DysonRealCappedFarArcPair (fun q => -conj (S (-q))) GA.negConj GB.negConj r T)
    (hL : ∀ q ∈ Icc (-T-1) (-r),Cm.leftArc.path q= -conj (C.rightArc.path (-q)))
    (hR : ∀ q ∈ Icc r (T+1),Cm.rightArc.path q= -conj (C.leftArc.path (-q)))
    (H : ℂ → ℂ) :
    let U := c1DysonContourArc (fun q => -conj (S (-q))) hSm hSmD (-r) r
    let V := c1DysonContourArc S hS hSD (-r) r
    nativeReflectedDividedDifferencePair U Cm.leftArc H=
      nativeReflectedDividedDifferencePair V.negConj C.rightArc.negConj H ∧
    nativeReflectedBranchCorrectionPair U Cm.leftArc H=
      nativeReflectedBranchCorrectionPair V.negConj C.rightArc.negConj H := by
  intro U V
  obtain ⟨hU,hUC⟩ := c1DysonContourArc_integrals_negConj_reversed S hS hSD hr hSm hSmD
  obtain ⟨hC,hCC,_⟩ := C.integrals_negConj_reversed hS Cm hL hR
  constructor
  · exact nativeReflectedDividedDifferencePair_eq_of_negative_integrals U Cm.leftArc V.negConj C.rightArc.negConj
      hU hUC hC hCC H
  · apply nativeReflectedBranchCorrectionPair_eq_of_negative_integrals U Cm.leftArc V.negConj C.rightArc.negConj
      hU hUC hC hCC
    · change -conj (S (-(-r)))= -conj (S r)
      rw [neg_neg]
    · rfl
    · have h := hL (-T-1) ⟨le_rfl,by linarith only [C.order]⟩
      rw [show -(-T-1)=T+1 by ring] at h
      exact h
    · simpa only [DysonContourArc.negConj_path,neg_neg] using hL (-r) ⟨by linarith only [C.order],le_rfl⟩

end
end AggarwalHuang
