import AggarwalHuang.DysonSourceNativeExponentialAnnulusPhaseIntegral
import AggarwalHuang.DysonNativeExponentialGraphTransfer
import AggarwalHuang.DysonNativeCoreCutDiscrepancyBinding

/-! # Source-only original exponential cut-discrepancy bounds on the full native far region -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 3200000

theorem DysonDescentGraphPhaseData.native_exponential_annulus_graph_cut_discrepancy_integrable_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (_hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s,0 < (Sa s).im)
    (hPhaseA : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb)
    (_hZeroB : Sb 0=stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s,0 < (Sb s).im)
    (hPhaseB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ)) (f g : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb (dysonForeignRadialCutDiscrepancy DB.graph Sa g) f g
    IntegrableOn K (Icc (-ra) ra ×ˢ (Icc (-(10*rb)) (10*rb) ∩ {s : ℝ | rb ≤ |s|}))
      (volume.prod volume) ∧
      (∫ p in Icc (-ra) ra ×ˢ (Icc (-(10*rb)) (10*rb) ∩ {s : ℝ | rb ≤ |s|}),‖K p‖
        ∂volume.prod volume) ≤ (4*10^20:ℝ)*(Real.log P)^3 := by
  intro ra rb K
  let J := Icc (-ra) ra
  let U := Icc (-(10*rb)) (10*rb) ∩ {s : ℝ | rb ≤ |s|}
  let τ := dysonForeignRadialCutDiscrepancy DB.graph Sa g
  let α := (volume : Measure ℝ).restrict J
  let β := (volume : Measure ℝ).restrict (Ioi 0)
  let γ := (volume : Measure ℝ).restrict U
  have hRates (l e : Bool) := D.native_annulus_cut_phase_integrable_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hCenters
    Sa Sb hDiffA hDiffB hUpperA hUpperB hPhaseA hPhaseB hOwn hRight hLeft l e f g
  have hI (l e : Bool) : Integrable (dysonNativeExponentialCutPhaseKernel x t
      (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) Sa Sb (D.sheet l)
        (stieltjesSpectralPoint u₁ v₁) τ e f g) (α.prod (β.prod γ)) := by
    simpa only [α,β,γ,J,U,τ,IntegrableOn,threeParameterVolume,Measure.prod_restrict] using (hRates l e).1
  have hB (l e : Bool) : (∫ p,‖dysonNativeExponentialCutPhaseKernel x t
      (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) Sa Sb (D.sheet l)
        (stieltjesSpectralPoint u₁ v₁) τ e f g p‖ ∂α.prod (β.prod γ)) ≤ (10^20:ℝ)*(Real.log P)^3 := by
    simpa only [α,β,γ,J,U,τ,threeParameterVolume,Measure.prod_restrict] using (hRates l e).2
  have hAvoid := D.ae_native_exponential_graph_avoidance hv₂ hObs Sa Sb
    hDiffA.continuous hDiffB.continuous hUpperA hUpperB hPhaseA hPhaseB J U f g
  have hTransfer := D.native_exponential_graph_transfer_of_ae_avoidance Sa Sb τ J U
    ((10^20:ℝ)*(Real.log P)^3) f g hAvoid hI hB
  have hOut : Integrable K (α.prod γ) ∧ (∫ p,‖K p‖ ∂α.prod γ) ≤ (4*10^20:ℝ)*(Real.log P)^3 := by
    refine ⟨hTransfer.1,?_⟩
    exact hTransfer.2.1.trans_eq (by ring)
  simpa only [α,γ,J,U,IntegrableOn,Measure.prod_restrict] using hOut

theorem DysonDescentGraphPhaseData.native_exponential_full_far_cut_discrepancy_integrable_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s,0 < (Sa s).im)
    (hPhaseA : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb)
    (hZeroB : Sb 0=stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s,0 < (Sb s).im)
    (hPhaseB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ)) (f g : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb (dysonForeignRadialCutDiscrepancy DB.graph Sa g) f g
    IntegrableOn K (Icc (-ra) ra ×ˢ {s : ℝ | rb ≤ |s|}) (volume.prod volume) ∧
      (∫ p in Icc (-ra) ra ×ˢ {s : ℝ | rb ≤ |s|},‖K p‖ ∂volume.prod volume) ≤
        (10^25:ℝ)*(Real.log P)^4 := by
  intro ra rb K
  let J := Icc (-ra) ra
  let U := Icc (-(10*rb)) (10*rb) ∩ {s : ℝ | rb ≤ |s|}
  let L := radialFarArm (10*rb) true
  let R := radialFarArm (10*rb) false
  have hP0 : 0 < P := by linarith only [hP]
  have hrb : 0 < rb := (dysonResidueRadialCutoff_properties x u₂ hv₂ hP0).1
  have hAnn := D.native_exponential_annulus_graph_cut_discrepancy_integrable_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft Sb hDiffB hZeroB hUpperB hPhaseB f g
  have hLeftFar := D.native_exponential_far_graph_cut_discrepancy_integrable_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft Sb hDiffB hZeroB hUpperB hPhaseB f g true
  have hRightFar := D.native_exponential_far_graph_cut_discrepancy_integrable_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft Sb hDiffB hZeroB hUpperB hPhaseB f g false
  have hU : (U ∪ L) ∪ R={s : ℝ | rb ≤ |s|} := by
    ext s
    constructor
    · rintro ((hs | hs) | hs)
      · exact hs.2
      · have h : s < -(10*rb) := hs
        exact (show rb ≤ -s by linarith only [h,hrb]).trans (neg_le_abs s)
      · have h : 10*rb < s := hs
        exact (show rb ≤ s by linarith only [h,hrb]).trans (le_abs_self s)
    · intro hs
      by_cases hL : s < -(10*rb)
      · exact Or.inl (Or.inr hL)
      · by_cases hR : 10*rb < s
        · exact Or.inr hR
        · exact Or.inl (Or.inl ⟨⟨le_of_not_gt hL,le_of_not_gt hR⟩,hs⟩)
  have hT : ((J ×ˢ U) ∪ (J ×ˢ L)) ∪ (J ×ˢ R)=J ×ˢ {s : ℝ | rb ≤ |s|} := by
    rw [←Set.prod_union,←Set.prod_union,hU]
  have hDisj₁ : Disjoint (J ×ˢ U) (J ×ˢ L) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hL : p.2 < -(10*rb) := hq.2
    exact hL.not_ge hp.2.1.1
  have hDisj₂ : Disjoint ((J ×ˢ U) ∪ (J ×ˢ L)) (J ×ˢ R) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hR : 10*rb < p.2 := hq.2
    rcases hp with hp | hp
    · exact hR.not_ge hp.2.1.2
    · have hL : p.2 < -(10*rb) := hp.2
      linarith only [hL,hR,hrb]
  have hML : MeasurableSet (J ×ˢ L) := measurableSet_Icc.prod (measurableSet_radialFarArm _ _)
  have hMR : MeasurableSet (J ×ˢ R) := measurableSet_Icc.prod (measurableSet_radialFarArm _ _)
  have hKI : IntegrableOn K (J ×ˢ {s : ℝ | rb ≤ |s|}) (volume.prod volume) := by
    rw [←hT]
    exact (hAnn.1.union hLeftFar.1).union hRightFar.1
  have hInt : (∫ p in J ×ˢ {s : ℝ | rb ≤ |s|},‖K p‖ ∂volume.prod volume)=
      ((∫ p in J ×ˢ U,‖K p‖ ∂volume.prod volume)+(∫ p in J ×ˢ L,‖K p‖ ∂volume.prod volume))+
        (∫ p in J ×ˢ R,‖K p‖ ∂volume.prod volume) := by
    rw [←hT,setIntegral_union hDisj₂ hMR (hAnn.1.union hLeftFar.1).norm hRightFar.1.norm,
      setIntegral_union hDisj₁ hML hAnn.1.norm hLeftFar.1.norm]
  refine ⟨hKI,?_⟩
  rw [hInt]
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr
    (by linarith only [hP,Real.exp_one_lt_d9])
  have hPow : (Real.log P)^3 ≤ (Real.log P)^4 := by
    calc
      _ = (Real.log P)^3*1 := by ring
      _ ≤ (Real.log P)^3*Real.log P := mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = _ := by ring
  have hAnnB := hAnn.2.trans (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ) ≤ 4*10^20))
  have hLB := hLeftFar.2
  have hRB := hRightFar.2
  nlinarith only [hAnnB,hLB,hRB,show 0 ≤ (Real.log P)^4 by positivity]


theorem DysonDescentGraphPhaseData.scaled_native_own_core_cut_discrepancy_full_far_integrable_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u₁ v₁ u₂ v₂ A P : ℝ}
    {ht : 0 < t} {hv₁ : 0 < v₁} {hv₂ : 0 < v₂}
    {hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹} {hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤
      8*P*|dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂|)
    (Sa : ℝ → ℂ) (hDiffA : Differentiable ℝ Sa) (hDerivA : Continuous (deriv Sa))
    (hUpperA : ∀ s,0 < (Sa s).im)
    (hPhaseA : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (Sa s).im).re < (Sa s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (Sa s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (Sa s).re) atBot atBot)
    (Sb : ℝ → ℂ) (hDiffB : Differentiable ℝ Sb)
    (hZeroB : Sb 0=stieltjesSpectralPoint u₂ v₂) (hUpperB : ∀ s,0 < (Sb s).im)
    (hPhaseB : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb s)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*s^2/2:ℝ):ℂ)) (first f g : Bool) :
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let K := dysonScaledNativeOwnCoreCutDiscrepancy x D.graph DB.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) Sa Sb first f g
    IntegrableOn K (Icc (-ra) ra ×ˢ {s : ℝ | rb ≤ |s|}) (volume.prod volume) ∧
      (∫ p in Icc (-ra) ra ×ˢ {s : ℝ | rb ≤ |s|},‖K p‖ ∂volume.prod volume) ≤
        (10^25:ℝ)*(Real.log P)^4 := by
  intro ra rb K
  let F := dysonNativeExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
    (dysonGraphEdge t x u₂ v₂) Sa Sb (dysonForeignRadialCutDiscrepancy DB.graph Sa g) f g
  let C := dysonCovarianceOuterPrefactor t*((2*Real.pi*I:ℂ)*(t:ℂ)^2)
  have hSource := D.native_exponential_full_far_cut_discrepancy_integrable_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters
    Sa hDiffA hDerivA hUpperA hPhaseA hOwn hRight hLeft Sb hDiffB hZeroB hUpperB hPhaseB f g
  have hEq : K=(fun p : ℝ×ℝ => C*F p) := by
    funext p
    exact D.scaled_native_own_core_cut_discrepancy_eq DB.graph (dysonGraphEdge t x u₂ v₂)
      Sa Sb hOwn first f g p
  rw [hEq]
  refine ⟨hSource.1.const_mul C,?_⟩
  simp_rw [norm_mul]
  rw [integral_const_mul]
  have hC : ‖C‖ ≤ 1 := norm_dysonCovarianceOuterPrefactor_mul_single_residue_le_one ht
  calc
    _ ≤ 1*(∫ p in Icc (-ra) ra ×ˢ {s : ℝ | rb ≤ |s|},‖F p‖ ∂volume.prod volume) :=
      mul_le_mul_of_nonneg_right hC (integral_nonneg (fun p => norm_nonneg (F p)))
    _ = _ := one_mul _
    _ ≤ _ := hSource.2

end
end AggarwalHuang
