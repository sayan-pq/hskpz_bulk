import AggarwalHuang.DysonExponentialCoreFarGraphTransfer
import AggarwalHuang.DysonExponentialCoreFarPhaseIntegral
import AggarwalHuang.FourPhaseCellAggregation
import AggarwalHuang.DysonForeignRadialCutSupport

/-! # The actual whole-graph cut error against the far ascent

The local and far descent regions cover the positive phase axis up to its
null separating point.  Both source estimates feed the exact four-sheet
whole-graph transfer.  The output is the original exponential two-pole
graph factor with the genuine foreign-minus-own cut discrepancy.
-/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem DysonDescentGraphPhaseData.exponential_far_outer_cut_discrepancy_graph_integrable_bound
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
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ s,0 < (S s).im)
    (hPhase : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (S s).im).re < (S s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (S s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (S s).re) atBot atBot)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ q,0 < (Z q).im)
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) (f g : Bool) :
    let r := dysonResidueRadialCutoff x u₁ v₁ P
    let Q := 100*(P^2)⁻¹
    let F := dysonExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) S Z (stieltjesSpectralPoint u₂ v₂)
        (dysonForeignRadialCutDiscrepancy DB.graph S g) f g
    IntegrableOn F (Icc (-(r/30)) (r/30) ×ˢ Ioi Q) (volume.prod volume) ∧
      (∫ p in Icc (-(r/30)) (r/30) ×ˢ Ioi Q,‖F p‖ ∂volume.prod volume) ≤
        (2*10^24:ℝ)*(Real.log P)^4 := by
  intro r Q F
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let τ := dysonForeignRadialCutDiscrepancy DB.graph S g
  let α := (volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))
  let β := (volume : Measure ℝ).restrict (Ioi 0)
  let βL := (volume : Measure ℝ).restrict (Ioo 0 Q)
  let γ := (volume : Measure ℝ).restrict (Ioi Q)
  let K := fun (l e : Bool) (p : ℝ×(ℝ×ℝ)) => τ p.1*
    dysonExponentialCoreFarPhaseKernel x t a b S (D.sheet l) Z
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g p
  have hP0 : 0 < P := by linarith only [hP]
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hLog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le hP0).mpr
    (by linarith only [hP,Real.exp_one_lt_d9])
  have hLog0 : 0 ≤ Real.log P := by linarith only [hLog]
  have hPow : (Real.log P)^3 ≤ (Real.log P)^4 := by
    calc
      _ = (Real.log P)^3*1 := by ring
      _ ≤ (Real.log P)^3*Real.log P := mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = _ := by ring
  have hKM (l e : Bool) : Measurable (K l e) :=
    ((measurable_dysonForeignRadialCutDiscrepancy DB.graph S hDiff.continuous g).comp measurable_fst).mul
      (measurable_dysonExponentialCoreFarPhaseKernel x t a b S hDiff.continuous (D.sheet l) Z
        (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g)
  have hSplit : α.prod (β.prod γ)=α.prod (βL.prod γ)+α.prod (γ.prod γ) := by
    dsimp only [β,βL]
    rw [positivePhaseMeasure_eq_local_add_far hQ.le,Measure.add_prod,Measure.prod_add]
  have hLocal (l e : Bool) : Integrable (K l e) (α.prod (βL.prod γ)) ∧
      (∫ p,‖K l e p‖ ∂α.prod (βL.prod γ)) ≤ (2*10^23:ℝ)*(Real.log P)^3 := by
    have h := D.local_phase_tiny_native_far_cut_discrepancy_integrable_bound DB k₁ k₂
      hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift S hDiff hUpper hPhase hOwn hRight hLeft
      Z hZUpper hZPhase l e f g
    change IntegrableOn (K l e) (Icc (-(r/30)) (r/30) ×ˢ (Ioo 0 Q ×ˢ Ioi Q))
      threeParameterVolume ∧
      (∫ p in Icc (-(r/30)) (r/30) ×ˢ (Ioo 0 Q ×ˢ Ioi Q),‖K l e p‖ ∂threeParameterVolume) ≤
        200000000000000000000000*(Real.log P)^3 at h
    refine ⟨?_,?_⟩
    · simpa only [α,βL,γ,IntegrableOn,threeParameterVolume,Measure.prod_restrict] using h.1
    · have h' : (∫ p,‖K l e p‖ ∂α.prod (βL.prod γ)) ≤
          200000000000000000000000*(Real.log P)^3 := by
        simpa only [α,βL,γ,threeParameterVolume,Measure.prod_restrict] using h.2
      convert h' using 1
      norm_num
  have hFar (l e : Bool) : Integrable (K l e) (α.prod (γ.prod γ)) ∧
      (∫ p,‖K l e p‖ ∂α.prod (γ.prod γ)) ≤ (36*10^18:ℝ)*(Real.log P)^4 := by
    let U := dysonExponentialCoreFarPhaseKernel x t a b S (D.sheet l) Z
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g
    have h := D.exponential_core_far_phase_integrable_bound (hv₂:=hv₂) (hMass₂:=hMass₂)
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv
      hA hAP hX ha hb hShift hCenters S hDiff hDeriv hUpper hPhase Z hZUpper hZPhase hZEndpoint l e f g
    have hUI : Integrable U (α.prod (γ.prod γ)) := by
      simpa only [U,a,b,α,γ,Q,IntegrableOn,Measure.prod_restrict] using h.1
    have hUB : (∫ p,‖U p‖ ∂α.prod (γ.prod γ)) ≤ (36*10^18:ℝ)*(Real.log P)^4 := by
      simpa only [U,a,b,α,γ,Q,Measure.prod_restrict] using h.2
    have hDom (p : ℝ×(ℝ×ℝ)) : ‖K l e p‖ ≤ ‖U p‖ := by
      change ‖τ p.1*U p‖ ≤ ‖U p‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_dysonForeignRadialCutDiscrepancy_le_one DB.graph S g _)
    have hKI : Integrable (K l e) (α.prod (γ.prod γ)) :=
      hUI.norm.mono' (hKM l e).aestronglyMeasurable (ae_of_all _ hDom)
    refine ⟨hKI,?_⟩
    exact (integral_mono hKI.norm hUI.norm hDom).trans hUB
  have hFull (l e : Bool) : Integrable (K l e) (α.prod (β.prod γ)) ∧
      (∫ p,‖K l e p‖ ∂α.prod (β.prod γ)) ≤ (3*10^23:ℝ)*(Real.log P)^4 := by
    rw [hSplit]
    refine ⟨(integrable_add_measure.mpr ⟨(hLocal l e).1,(hFar l e).1⟩),?_⟩
    rw [integral_add_measure (hLocal l e).1.norm (hFar l e).1.norm]
    have hL := (hLocal l e).2
    have hF := (hFar l e).2
    have hL' : (∫ p,‖K l e p‖ ∂α.prod (βL.prod γ)) ≤ (2*10^23:ℝ)*(Real.log P)^4 :=
      hL.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))
    nlinarith only [hL',hF,show 0 ≤ (Real.log P)^4 by positivity]
  have hAvoid := D.ae_native_core_far_graph_avoidance (r:=r/30) hQ hObs S hDiff.continuous hUpper hPhase
    Z (stieltjesSpectralPoint u₂ v₂)
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) hZUpper hZPhase g f
  have hTransfer := D.exponential_core_far_graph_transfer_of_ae_avoidance S Z
    (stieltjesSpectralPoint u₂ v₂) τ (Icc (-(r/30)) (r/30)) Q ((3*10^23:ℝ)*(Real.log P)^4) f g
      hAvoid (fun l e => (hFull l e).1) (fun l e => (hFull l e).2)
  have hFI : Integrable F (α.prod γ) := hTransfer.1
  have hFB : (∫ p,‖F p‖ ∂α.prod γ) ≤ (2*10^24:ℝ)*(Real.log P)^4 := by
    have hB := hTransfer.2.1
    change (∫ p,‖F p‖ ∂α.prod γ) ≤ 4*((3*10^23:ℝ)*(Real.log P)^4) at hB
    nlinarith only [hB,show 0 ≤ (Real.log P)^4 by positivity]
  simpa only [α,γ,IntegrableOn,Measure.prod_restrict] using And.intro hFI hFB


theorem DysonDescentGraphPhaseData.exponential_far_outer_cut_discrepancy_graph_full_core_integrable_bound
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
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ s,0 < (S s).im)
    (hPhase : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (S s).im).re < (S s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (S s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (S s).re) atBot atBot)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ q,0 < (Z q).im)
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u₂ v₂))) (f g : Bool) :
    let r := dysonResidueRadialCutoff x u₁ v₁ P
    let Q := 100*(P^2)⁻¹
    let F := dysonExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) S Z (stieltjesSpectralPoint u₂ v₂)
        (dysonForeignRadialCutDiscrepancy DB.graph S g) f g
    IntegrableOn F (Icc (-r) r ×ˢ Ioi Q) (volume.prod volume) ∧
      (∫ p in Icc (-r) r ×ˢ Ioi Q,‖F p‖ ∂volume.prod volume) ≤
        (2*10^24:ℝ)*(Real.log P)^4 := by
  intro r Q F
  let τ := dysonForeignRadialCutDiscrepancy DB.graph S g
  let K := dysonExponentialCoreFarGraphKernel x D.graph t (dysonGraphEdge t x u₁ v₁)
    (dysonGraphEdge t x u₂ v₂) S Z (stieltjesSpectralPoint u₂ v₂) (fun _ => 1) f g
  have hEq : F=(fun p : ℝ×ℝ => τ p.1*K p) := by
    funext p
    dsimp only [F,K,τ,dysonExponentialCoreFarGraphKernel]
    ring
  have hSmall := D.exponential_far_outer_cut_discrepancy_graph_integrable_bound DB k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift hObs hCenters S hDiff hDeriv hUpper hPhase
      hOwn hRight hLeft Z hZUpper hZPhase hZEndpoint f g
  change IntegrableOn F (Icc (-(r/30)) (r/30) ×ˢ Ioi Q) (volume.prod volume) ∧
    (∫ p in Icc (-(r/30)) (r/30) ×ˢ Ioi Q,‖F p‖ ∂volume.prod volume) ≤
      (2*10^24:ℝ)*(Real.log P)^4 at hSmall
  rw [hEq] at hSmall
  have hP0 : 0 < P := by linarith only [hP]
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u₁ hv₁ hP0).1
  have hSupport (s : ℝ) (hs : τ s ≠ 0) : |s| < r/30 :=
    (D.foreign_radial_cut_discrepancy_support DB hP hN hT hInv hA hAP hX ha hb hShift
      S hDiff.continuous hUpper hPhase hOwn hRight hLeft g hs).2
  have hExt := cut_weighted_product_extend_from_tiny_interval (by linarith only [hr] : r/30 ≤ r)
    (volume : Measure ℝ) volume measurableSet_Ioi τ K hSupport hSmall.1
  have hOut := And.intro hExt.1 (hExt.2.1.trans_le hSmall.2)
  rw [hEq]
  exact hOut

end
end AggarwalHuang
