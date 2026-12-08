import AggarwalHuang.DysonLocalPhaseTinyNativeFarExponentialIntegral
import AggarwalHuang.DysonExponentialCoreFarPhaseKernel
import AggarwalHuang.DysonResidueStripDiscrepancy
import AggarwalHuang.DysonMorseSmallPhaseScale
import AggarwalHuang.DysonSteepDirectionComponents
import AggarwalHuang.DysonGraphResidueJumpKernel

/-! # The actual foreign-cut discrepancy on the local-descent QE cell -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory Filter
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 6500000

def dysonForeignRadialCutDiscrepancy (G : VerticalGraph) (S : ℝ → ℂ) (f : Bool) (s : ℝ) : ℂ :=
  verticalGraphCutValue G (dysonConjugateIf f (S s))-(if 0 < s then 1 else 0)

theorem measurable_dysonForeignRadialCutDiscrepancy (G : VerticalGraph) (S : ℝ → ℂ)
    (hS : Continuous S) (f : Bool) : Measurable (dysonForeignRadialCutDiscrepancy G S f) := by
  exact ((measurable_verticalGraphCutValue G).comp
    ((continuous_dysonConjugateIf f).measurable.comp hS.measurable)).sub
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem norm_dysonForeignRadialCutDiscrepancy_le_one (G : VerticalGraph) (S : ℝ → ℂ)
    (f : Bool) (s : ℝ) : ‖dysonForeignRadialCutDiscrepancy G S f s‖ ≤ 1 := by
  by_cases hG : (G.path (dysonConjugateIf f (S s)).im).re < (dysonConjugateIf f (S s)).re <;>
    by_cases hs : 0 < s <;> simp [dysonForeignRadialCutDiscrepancy,verticalGraphCutValue,hG,hs]

def dysonExponentialLocalTinyFarCutPhaseKernel {n : ℕ} (x : Fin n → ℝ) (GB : VerticalGraph)
    (t a b : ℝ) (S : ℝ → ℂ) (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ : ℂ)
    (e f g : Bool) (p : ThreeParameterPoint) : ℂ :=
  dysonForeignRadialCutDiscrepancy GB S g p.1*
    dysonExponentialCoreFarPhaseKernel x t a b S W Z s₁ s₂ e f g p

def swapFirstTwoRealCoordinates : ThreeParameterPoint ≃ᵐ ThreeParameterPoint :=
  (MeasurableEquiv.prodAssoc : ((ℝ×ℝ)×ℝ) ≃ᵐ ThreeParameterPoint).symm |>.trans
    ((MeasurableEquiv.prodComm : (ℝ×ℝ) ≃ᵐ (ℝ×ℝ)).prodCongr (MeasurableEquiv.refl ℝ)) |>.trans
      (MeasurableEquiv.prodAssoc : ((ℝ×ℝ)×ℝ) ≃ᵐ ThreeParameterPoint)

theorem measurePreserving_swapFirstTwoRealCoordinates (μ ν ρ : Measure ℝ) [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving swapFirstTwoRealCoordinates (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) := by
  exact (measurePreserving_prodAssoc ν μ ρ).comp
    (((Measure.measurePreserving_swap (μ:=μ) (ν:=ν)).prod (MeasurePreserving.id ρ)).comp
      ((measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc))

theorem norm_exponentialLocalTinyFarCutPhaseKernel_eq_swapped_native {m : ℕ}
    (x : Fin (m+1) → ℝ) (GB : VerticalGraph) (t u₁ v₁ u₂ v₂ : ℝ)
    (S : ℝ → ℂ) (W Z : C(Ioi (0:ℝ),ℂ)) (e f g : Bool) (p : ThreeParameterPoint) :
    ‖dysonExponentialLocalTinyFarCutPhaseKernel x GB t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) S W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g p‖=
      ‖dysonLocalPhaseTinyNativeFarExponentialKernel x t u₁ v₁ u₂ v₂ W S Z
        (fun q => dysonForeignRadialCutDiscrepancy GB S g q.2.1) e g f (swapFirstTwoRealCoordinates p)‖ := by
  rcases p with ⟨s,q,r⟩
  have hSwap : swapFirstTwoRealCoordinates (s,(q,r))=(q,(s,r)) := rfl
  rw [hSwap]
  have hNeg (z : ℂ) : dysonConjugateIf e (-z)= -dysonConjugateIf e z := by
    cases e <;> simp [dysonConjugateIf]
  simp only [dysonExponentialLocalTinyFarCutPhaseKernel,dysonExponentialCoreFarPhaseKernel,
    dysonLocalPhaseTinyNativeFarExponentialKernel,hNeg,norm_mul,norm_div,norm_neg]
  ring

theorem DysonDescentGraphPhaseData.local_phase_tiny_native_far_cut_discrepancy_integrable_bound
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
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hUpper : ∀ s,0 < (S s).im)
    (hPhase : ∀ s,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S s)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*s^2/2:ℝ):ℂ))
    (hOwn : ∀ s,(D.graph.path (S s).im).re < (S s).re ↔ 0 < s)
    (hRight : Tendsto (fun s => (S s).re) atTop atTop)
    (hLeft : Tendsto (fun s => (S s).re) atBot atBot)
    (Z : C(Ioi (0:ℝ),ℂ)) (hZUpper : ∀ q,0 < (Z q).im)
    (hZPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (l e f g : Bool) :
    let r := dysonResidueRadialCutoff x u₁ v₁ P
    let Q := 100*(P^2)⁻¹
    let T := Icc (-(r/30)) (r/30) ×ˢ (Ioo 0 Q ×ˢ Ioi Q)
    let K := dysonExponentialLocalTinyFarCutPhaseKernel x DB.graph t (dysonGraphEdge t x u₁ v₁)
      (dysonGraphEdge t x u₂ v₂) S (D.sheet l) Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) e f g
    IntegrableOn K T threeParameterVolume ∧
      (∫ p in T,‖K p‖ ∂threeParameterVolume) ≤ 200000000000000000000000*(Real.log P)^3 := by
  intro r Q T K
  let κ := ‖dysonSaddleHessian x u₁ v₁‖
  let τ := fun p : ThreeParameterPoint => dysonForeignRadialCutDiscrepancy DB.graph S g p.2.1
  let F := dysonLocalPhaseTinyNativeFarExponentialKernel x t u₁ v₁ u₂ v₂ (D.sheet l) S Z τ e g f
  have hP0 : 0 < P := by linarith only [hP]
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u₁ hv₁).trans_le (Complex.re_le_norm _)
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u₁ hv₁ hP0
  change 0 < r at hr
  change κ*r^2/2=(P^2)⁻¹ at hScale
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv₁ hMass₁
  obtain ⟨d,_,hd,_,hDirection,-,-,-,-⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u₁ v₁) (dysonSaddleHessian_re_pos x u₁ hv₁)
  have hNormHalf : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖=κ/2 := by
    simp only [norm_div,norm_mul,norm_pow,hd,one_pow,mul_one,Complex.norm_ofNat,κ]
  have hInv10 : ((P/10)^2)⁻¹=100*(P^2)⁻¹ := by field_simp [hP0.ne'];ring
  have hScale10 : ‖dysonSaddleHessian x u₁ v₁*d^2/2‖*(10*r)^2=((P/10)^2)⁻¹ := by
    rw [hNormHalf,hInv10]
    nlinarith only [hScale]
  have hSmall10 := dysonMorse_scaled_radius_le_height_div_25600 x ht hv₁ k₁
    (show 100000 ≤ P/10 by linarith only [hP])
    (show (6/7:ℝ) ≤ ‖d‖ by rw [hd];norm_num)
    (hBand₁.trans (by norm_num : (1/4:ℝ) ≤ 1/2)) hScale10
  have hSmall : 10*r ≤ v₁/6400 := by linarith only [hSmall10,hv₁]
  have hτM : Measurable τ := (measurable_dysonForeignRadialCutDiscrepancy DB.graph S hDiff.continuous g).comp measurable_snd.fst
  have hτB : ∀ p,‖τ p‖ ≤ 1 := fun p => norm_dysonForeignRadialCutDiscrepancy_le_one DB.graph S g p.2.1
  have hEven (y : ℝ) : (DB.graph.path (-y)).re=(DB.graph.path y).re := by rw [DB.reflection];rfl
  have hSupport (p : ThreeParameterPoint)
      (_hp : p ∈ Ioo 0 (100*(P^2)⁻¹) ×ˢ (Icc (-(r/30)) (r/30) ×ˢ Ioi (100*(P^2)⁻¹)))
      (hNe : τ p ≠ 0) : κ*p.2.1^2/2 ≤ (P^2)⁻¹/1000 := by
    have hOwnValue : verticalGraphCutValue D.graph (S p.2.1)=(if 0 < p.2.1 then 1 else 0) := by
      unfold verticalGraphCutValue
      simp only [hOwn]
    have hDiffCuts : ((DB.graph.path (S p.2.1).im).re < (S p.2.1).re) ≠
        ((D.graph.path (S p.2.1).im).re < (S p.2.1).re) := by
      intro hEq
      have hValues : verticalGraphCutValue DB.graph (S p.2.1)=verticalGraphCutValue D.graph (S p.2.1) := by
        unfold verticalGraphCutValue
        simp only [hEq]
      apply hNe
      dsimp only [τ,dysonForeignRadialCutDiscrepancy]
      rw [verticalGraphCutValue_dysonConjugateIf DB.graph hEven,hValues,hOwnValue,sub_self]
    have hSmallPhase := dyson_radial_different_mixed_cuts_implies_small_phase x ht hv₂ hv₁ hMass₂ hMass₁
      hP hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift)
      DB.graph D.graph DB.bounded_re D.bounded_re DB.phase D.phase S hDiff.continuous hUpper hPhase hRight hLeft hDiffCuts
    exact hSmallPhase.le
  have hSource := dyson_local_phase_tiny_native_far_exponential_integrable_of_mask_support x ht hv₁ hv₂ hMass₁ hMass₂
    k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift G hG hSrc hTarget d hd hr hκ hDirection hScale hSmall
    (D.sheet l) (D.sheet_upper l) (D.sheet_phase l) S hDiff hUpper hPhase Z hZUpper hZPhase τ hτM hτB hSupport e g f
  let μ := (volume : Measure ℝ).restrict (Icc (-(r/30)) (r/30))
  let ν := (volume : Measure ℝ).restrict (Ioo 0 Q)
  let ρ := (volume : Measure ℝ).restrict (Ioi Q)
  have hMP := measurePreserving_swapFirstTwoRealCoordinates μ ν ρ
  have hFI : Integrable F (ν.prod (μ.prod ρ)) := by
    simpa only [F,μ,ν,ρ,Q,IntegrableOn,threeParameterVolume,Measure.prod_restrict] using hSource.1
  have hFB : (∫ p,‖F p‖ ∂ν.prod (μ.prod ρ)) ≤ 200000000000000000000000*(Real.log P)^3 := by
    simpa only [F,μ,ν,ρ,Q,threeParameterVolume,Measure.prod_restrict] using hSource.2
  have hPull := hMP.integrable_comp_of_integrable hFI
  have hKM : Measurable K :=
    ((measurable_dysonForeignRadialCutDiscrepancy DB.graph S hDiff.continuous g).comp measurable_fst).mul
      (measurable_dysonExponentialCoreFarPhaseKernel x t _ _ S hDiff.continuous (D.sheet l) Z _ _ e f g)
  have hNorm (p : ThreeParameterPoint) : ‖K p‖=‖F (swapFirstTwoRealCoordinates p)‖ :=
    norm_exponentialLocalTinyFarCutPhaseKernel_eq_swapped_native x DB.graph t u₁ v₁ u₂ v₂ S (D.sheet l) Z e f g p
  have hKI : Integrable K (μ.prod (ν.prod ρ)) :=
    hPull.norm.mono' hKM.aestronglyMeasurable (ae_of_all _ fun p => (hNorm p).le)
  have hKB : (∫ p,‖K p‖ ∂μ.prod (ν.prod ρ)) ≤ 200000000000000000000000*(Real.log P)^3 := by
    rw [integral_congr_ae (ae_of_all _ hNorm),hMP.integral_comp' (fun p => ‖F p‖)]
    exact hFB
  simpa only [μ,ν,ρ,Q,T,IntegrableOn,threeParameterVolume,Measure.prod_restrict] using And.intro hKI hKB

end
end AggarwalHuang
