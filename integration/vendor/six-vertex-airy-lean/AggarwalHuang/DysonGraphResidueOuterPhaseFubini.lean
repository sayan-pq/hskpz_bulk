import AggarwalHuang.DysonFarInnerLocalOuterPhaseIntegral
import AggarwalHuang.DysonDescentGraphPhaseDataAvoidance
import AggarwalHuang.DysonCovarianceCrossResidueAlgebra

/-! # The whole descent graph inherits the genuine four-sheet graph–residue phase bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000

section
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]

theorem finite_inner_phase_integrable_integral_norm_le
    (K : ι → X×Y → ℂ) (c : ι → ℂ) (hc : ∀ i,‖c i‖=1)
    (hK : ∀ i,Integrable (K i) (μ.prod ν)) :
    Integrable (fun y => ∑ i,c i*(∫ x,K i (x,y) ∂μ)) ν ∧
      (∫ y,‖∑ i,c i*(∫ x,K i (x,y) ∂μ)‖ ∂ν) ≤
        ∑ i,∫ p,‖K i p‖ ∂μ.prod ν := by
  let F := fun i y => c i*(∫ x,K i (x,y) ∂μ)
  have hI (i : ι) : Integrable (F i) ν := (hK i).integral_prod_right.const_mul (c i)
  have hIB (i : ι) : (∫ y,‖F i y‖ ∂ν) ≤ ∫ p,‖K i p‖ ∂μ.prod ν := by
    calc
      _ ≤ ∫ y,(∫ x,‖K i (x,y)‖ ∂μ) ∂ν :=
        integral_mono (hI i).norm (hK i).norm.integral_prod_right (fun y => by
          dsimp only [F]
          rw [norm_mul,hc,one_mul]
          exact norm_integral_le_integral_norm _)
      _ = _ := (integral_prod_symm _ (hK i).norm).symm
  have hSumI : Integrable (fun y => ∑ i,F i y) ν := integrable_finsetSum _ (fun i _ => hI i)
  have hSumNormI : Integrable (fun y => ∑ i,‖F i y‖) ν := integrable_finsetSum _ (fun i _ => (hI i).norm)
  refine ⟨hSumI,?_⟩
  calc
    _ ≤ ∫ y,(∑ i,‖F i y‖) ∂ν := integral_mono hSumI.norm hSumNormI (fun _ => norm_sum_le _ _)
    _ = ∑ i,∫ y,‖F i y‖ ∂ν := integral_finsetSum _ (fun i _ => (hI i).norm)
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hIB i)

end

def dysonSignedGraphResidueOuterPhaseKernel {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cL : ℝ) (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ) (f₁ f₂ : Bool) (p : ℝ×ℝ) : ℂ :=
  let z₁ := positiveCurveExtension Z₁ sᵦ p.1
  let z₂ := positiveCurveExtension Z₂ sₐ p.2
  let v₁ := dysonConjugateIf f₁ ((deriv (finiteDysonPhase t b x) z₁)⁻¹)
  let v₂ := dysonConjugateIf f₂ ((deriv (finiteDysonPhase t a x) z₂)⁻¹)
  let z₁f := dysonConjugateIf f₁ z₁
  let z₂f := dysonConjugateIf f₂ z₂
  v₁*v₂*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b z₁f*
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a z₂f)⁻¹*
    gaussianTwoPoleGraphIntegral GA (dysonStartingPolynomial x) t a z₁f z₂f*
    gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL z₁f z₂f

theorem dyson_graph_residue_outer_phase_integrable_integral_norm_le_of_sheet_products
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v b cL Q B : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (GB : VerticalGraph)
    (hab : dysonGraphEdge t x u v ≠ b)
    (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sᵦ cᵦ : ℂ)
    (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hZ₁P : ∀ q,finiteDysonPhase t b x (Z₁ q)=cᵦ+(q.val:ℂ))
    (hZ₂P : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z₂ q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (f₁ f₂ : Bool)
    (hI : ∀ low eW : Bool,IntegrableOn
      (dysonSignedOriginalGraphResiduePhaseKernel x GB t (dysonGraphEdge t x u v) b cL
        (dysonDescentPhaseSheet D.high D.low low) Z₁ Z₂ (stieltjesSpectralPoint u v) sᵦ eW f₁ f₂)
      (Ioi 0 ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume)
    (hB : ∀ low eW : Bool,(∫ p in Ioi 0 ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),
      ‖dysonSignedOriginalGraphResiduePhaseKernel x GB t (dysonGraphEdge t x u v) b cL
        (dysonDescentPhaseSheet D.high D.low low) Z₁ Z₂ (stieltjesSpectralPoint u v) sᵦ eW f₁ f₂ p‖
          ∂threeParameterVolume) ≤ B) :
    let F := dysonSignedGraphResidueOuterPhaseKernel x D.graph GB t (dysonGraphEdge t x u v) b cL
      Z₁ Z₂ (stieltjesSpectralPoint u v) sᵦ f₁ f₂
    IntegrableOn F (Ioo 0 Q ×ˢ Ioo 0 Q) (volume.prod volume) ∧
      (∫ p in Ioo 0 Q ×ˢ Ioo 0 Q,‖F p‖ ∂volume.prod volume) ≤ 4*B := by
  intro F
  let a := dysonGraphEdge t x u v
  let sₐ := stieltjesSpectralPoint u v
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let σ := (volume : Measure ℝ).restrict (Ioo 0 Q)
  let ν : Measure (ℝ×ℝ) := σ.prod σ
  let K := fun (i : Bool×Bool) => dysonSignedOriginalGraphResiduePhaseKernel x GB t a b cL
    (dysonDescentPhaseSheet D.high D.low i.1) Z₁ Z₂ sₐ sᵦ i.2 f₁ f₂
  let Z₁₀ := positiveCurveExtension Z₁ sᵦ
  let Z₂₀ := positiveCurveExtension Z₂ sₐ
  let C := fun p : ℝ×ℝ =>
    dysonConjugateIf f₁ ((deriv (finiteDysonPhase t b x) (Z₁₀ p.1))⁻¹)*
    dysonConjugateIf f₂ ((deriv (finiteDysonPhase t a x) (Z₂₀ p.2))⁻¹)*
      (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t b (dysonConjugateIf f₁ (Z₁₀ p.1))*
       gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t a (dysonConjugateIf f₂ (Z₂₀ p.2)))⁻¹*
      gaussianTwoPoleResidueDifference GB (dysonStartingPolynomial x) t b cL
        (dysonConjugateIf f₁ (Z₁₀ p.1)) (dysonConjugateIf f₂ (Z₂₀ p.2))
  have hKi (i : Bool×Bool) : Integrable (K i) (μ.prod ν) := by
    simpa only [K,a,sₐ,μ,ν,σ,IntegrableOn,threeParameterVolume,Measure.prod_restrict] using hI i.1 i.2
  have hKiB (i : Bool×Bool) : (∫ p,‖K i p‖ ∂μ.prod ν) ≤ B := by
    simpa only [K,a,sₐ,μ,ν,σ,threeParameterVolume,Measure.prod_restrict] using hB i.1 i.2
  have hFactor (i : Bool×Bool) (q : ℝ) (p : ℝ×ℝ) : K i (q,p)=C p*
      dysonSignedDescentTwoPolePhaseIntegrand x t u v (dysonDescentPhaseSheet D.high D.low i.1)
        (Z₁₀ p.1) (Z₂₀ p.2) i.2 f₁ f₂ q := by
    rw [dysonSignedDescentTwoPolePhaseIntegrand_eq]
    dsimp only [K,C,Z₁₀,Z₂₀,a,sₐ,dysonSignedOriginalGraphResiduePhaseKernel,
      dysonSignedOriginalGraphResiduePointKernel,dysonOriginalGraphResiduePointKernel]
    ring
  have hAv₁ : ∀ᵐ q ∂σ,(D.graph.path (dysonConjugateIf f₁ (Z₁₀ q)).im).re ≠
      (dysonConjugateIf f₁ (Z₁₀ q)).re :=
    ae_restrict_of_ae_restrict_of_subset (fun _ h => h.1)
      (D.ae_avoids_other_ascent hab Z₁ cᵦ sᵦ hZ₁U hZ₁P f₁)
  have hAv₂ : ∀ᵐ q ∂σ,(D.graph.path (dysonConjugateIf f₂ (Z₂₀ q)).im).re ≠
      (dysonConjugateIf f₂ (Z₂₀ q)).re :=
    ae_restrict_of_ae_restrict_of_subset (fun _ h => h.1)
      (D.ae_avoids_own_ascent Z₂ sₐ hZ₂U hZ₂P f₂)
  have hAv₁P : ∀ᵐ p ∂ν,(D.graph.path (dysonConjugateIf f₁ (Z₁₀ p.1)).im).re ≠
      (dysonConjugateIf f₁ (Z₁₀ p.1)).re := Measure.quasiMeasurePreserving_fst.ae hAv₁
  have hAv₂P : ∀ᵐ p ∂ν,(D.graph.path (dysonConjugateIf f₂ (Z₂₀ p.2)).im).re ≠
      (dysonConjugateIf f₂ (Z₂₀ p.2)).re := Measure.quasiMeasurePreserving_snd.ae hAv₂
  have hMono : ν ≤ μ.prod μ := by
    dsimp only [ν,σ,μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self) le_rfl
  have hNe : ∀ᵐ p ∂ν,dysonConjugateIf f₁ (Z₁₀ p.1) ≠ dysonConjugateIf f₂ (Z₂₀ p.2) :=
    (ae_reflected_positive_phase_pair_ne x t a Z₁ Z₂ sᵦ sₐ
      (finiteDysonPhase t a x sₐ) hZ₁U hZ₂U hZ₂P f₁ f₂).filter_mono (ae_mono hMono)
  have hEq : F =ᵐ[ν] (fun p => ∑ i : Bool×Bool,dysonDescentPhaseSheetCoefficient i*(∫ q,K i (q,p) ∂μ)) := by
    filter_upwards [hAv₁P,hAv₂P,hNe] with p hAv₁p hAv₂p hNep
    have hExp : gaussianTwoPoleGraphIntegral D.graph (dysonStartingPolynomial x) t a
        (dysonConjugateIf f₁ (Z₁₀ p.1)) (dysonConjugateIf f₂ (Z₂₀ p.2))=
        dysonExpandedDescentTwoPolePhaseIntegral x t u v D.high D.low (Z₁₀ p.1) (Z₂₀ p.2) f₁ f₂ :=
      D.twoPole_phase_expansion (Z₁₀ p.1) (Z₂₀ p.2) f₁ f₂ hAv₁p hAv₂p hNep
    have hIntegral (i : Bool×Bool) : (∫ q,K i (q,p) ∂μ)=C p*
        (∫ q,dysonSignedDescentTwoPolePhaseIntegrand x t u v (dysonDescentPhaseSheet D.high D.low i.1)
          (Z₁₀ p.1) (Z₂₀ p.2) i.2 f₁ f₂ q ∂μ) := by
      simp_rw [hFactor]
      exact integral_const_mul _ _
    have hOuter : F p=C p*gaussianTwoPoleGraphIntegral D.graph (dysonStartingPolynomial x) t a
        (dysonConjugateIf f₁ (Z₁₀ p.1)) (dysonConjugateIf f₂ (Z₂₀ p.2)) := by
      dsimp only [F,C,Z₁₀,Z₂₀,a,sₐ,dysonSignedGraphResidueOuterPhaseKernel]
      ring
    rw [hOuter,hExp]
    dsimp only [dysonExpandedDescentTwoPolePhaseIntegral]
    simp only [integral_const_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hIntegral]
    ring
  obtain ⟨hSumI,hSumB⟩ := finite_inner_phase_integrable_integral_norm_le μ ν K dysonDescentPhaseSheetCoefficient
    dysonDescentPhaseSheetCoefficient_norm hKi
  have hFI : Integrable F ν := hSumI.congr hEq.symm
  have hFB : (∫ p,‖F p‖ ∂ν) ≤ 4*B := by
    calc
      _ = ∫ p,‖∑ i : Bool×Bool,dysonDescentPhaseSheetCoefficient i*(∫ q,K i (q,p) ∂μ)‖ ∂ν :=
        integral_congr_ae (hEq.mono fun _ h => congrArg norm h)
      _ ≤ ∑ i : Bool×Bool,∫ p,‖K i p‖ ∂μ.prod ν := hSumB
      _ ≤ ∑ _i : Bool×Bool,B := Finset.sum_le_sum (fun i _ => hKiB i)
      _ = 4*B := by simp
  exact ⟨by simpa only [ν,σ,Measure.prod_restrict,IntegrableOn] using hFI,
    by simpa only [ν,σ,Measure.prod_restrict] using hFB⟩

end
end AggarwalHuang
