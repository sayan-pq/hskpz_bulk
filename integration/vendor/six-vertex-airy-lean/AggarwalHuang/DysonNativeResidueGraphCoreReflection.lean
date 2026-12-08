import AggarwalHuang.DysonLocalCoreSourceReflection
import AggarwalHuang.DysonSourceNativeGraphResidueCoreBound
import AggarwalHuang.DysonCombinedCapSourceReflection

/-! # Swapping and reflecting the true normalized native residue–graph core -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem deriv_neg_conj_curve (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (r : ℝ) :
    deriv (fun q => -conj (S q)) r= -conj (deriv S r) := by
  have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r (hDiff r).hasDerivAt
  simpa only [Function.comp_def,Pi.neg_def,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply] using h.neg.deriv

def dysonNativeResidueGraphCoreKernel {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b cR : ℝ) (Sb Sa : ℝ → ℂ) (f₁ f₂ : Bool) : ℝ×ℝ → ℂ :=
  dysonPositiveRadialProductKernel Sb Sa f₁ f₂ (dysonNormalizedResidueGraphKernel x GA GB t a b cR)

theorem dysonNativeGraphResidueCoreKernel_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR : ℝ)
    (Sb Sa : ℝ → ℂ) (hDiffb : Differentiable ℝ Sb) (hDiffa : Differentiable ℝ Sa)
    (f₁ f₂ : Bool) (p : ℝ×ℝ)
    (hA₁ : (GA.path (dysonConjugateIf f₁ (Sb p.1)).im).re ≠ (dysonConjugateIf f₁ (Sb p.1)).re)
    (hA₂ : (GA.path (dysonConjugateIf f₂ (Sa p.2)).im).re ≠ (dysonConjugateIf f₂ (Sa p.2)).re)
    (hR₁ : cR ≠ (Sb p.1).re) (hR₂ : cR ≠ (Sa p.2).re) :
    dysonNativeGraphResidueCoreKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR)
      (fun r => -conj (Sa r)) (fun r => -conj (Sb r)) f₂ f₁ p.swap=
        conj (dysonNativeResidueGraphCoreKernel x GA GB t a b cR Sb Sa f₁ f₂ p) := by
  have hP := dysonNormalizedGraphResidueKernel_neg_conj_source x GA GB ht a b cR
    (dysonConjugateIf f₁ (Sb p.1)) (dysonConjugateIf f₂ (Sa p.2)) hA₁ hA₂
    (by simpa only [re_dysonConjugateIf] using hR₁) (by simpa only [re_dysonConjugateIf] using hR₂)
  change dysonConjugateIf f₂ (deriv (fun r => -conj (Sa r)) p.2)*
      dysonConjugateIf f₁ (deriv (fun r => -conj (Sb r)) p.1)*
      dysonNormalizedGraphResidueKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR)
        (dysonConjugateIf f₂ (-conj (Sa p.2))) (dysonConjugateIf f₁ (-conj (Sb p.1)))=
    conj (dysonConjugateIf f₁ (deriv Sb p.1)*dysonConjugateIf f₂ (deriv Sa p.2)*
      dysonNormalizedResidueGraphKernel x GA GB t a b cR
        (dysonConjugateIf f₁ (Sb p.1)) (dysonConjugateIf f₂ (Sa p.2)))
  rw [deriv_neg_conj_curve Sa hDiffa,deriv_neg_conj_curve Sb hDiffb]
  simp only [dysonConjugateIf_neg_conj]
  rw [hP]
  simp only [map_mul]
  ring

theorem dyson_native_residue_graph_core_reflection_transport {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t rb ra : ℝ} (ht : 0 < t) (a b cR : ℝ)
    (Sb Sa : ℝ → ℂ) (hDiffb : Differentiable ℝ Sb) (hDiffa : Differentiable ℝ Sa) (f₁ f₂ : Bool)
    (hAb : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Icc (-rb) rb),
      (GA.path (dysonConjugateIf f₁ (Sb r)).im).re ≠ (dysonConjugateIf f₁ (Sb r)).re)
    (hAa : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Icc (-ra) ra),
      (GA.path (dysonConjugateIf f₂ (Sa r)).im).re ≠ (dysonConjugateIf f₂ (Sa r)).re)
    (hRb : ∀ r ∈ Icc (-rb) rb,cR ≠ (Sb r).re) (hRa : ∀ r ∈ Icc (-ra) ra,cR ≠ (Sa r).re)
    (hMirror : IntegrableOn
      (dysonNativeGraphResidueCoreKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR)
        (fun r => -conj (Sa r)) (fun r => -conj (Sb r)) f₂ f₁)
      (Icc (-ra) ra ×ˢ Icc (-rb) rb) (volume.prod volume)) :
    let K := dysonNativeResidueGraphCoreKernel x GA GB t a b cR Sb Sa f₁ f₂
    let L := dysonNativeGraphResidueCoreKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR)
      (fun r => -conj (Sa r)) (fun r => -conj (Sb r)) f₂ f₁
    IntegrableOn K (Icc (-rb) rb ×ˢ Icc (-ra) ra) (volume.prod volume) ∧
      (∫ p in Icc (-rb) rb ×ˢ Icc (-ra) ra,‖K p‖ ∂volume.prod volume)=
        (∫ p in Icc (-ra) ra ×ˢ Icc (-rb) rb,‖L p‖ ∂volume.prod volume) ∧
      (∫ p in Icc (-rb) rb ×ˢ Icc (-ra) ra,K p ∂volume.prod volume)=
        conj (∫ p in Icc (-ra) ra ×ˢ Icc (-rb) rb,L p ∂volume.prod volume) := by
  intro K L
  let μ := (volume : Measure ℝ).restrict (Icc (-rb) rb)
  let ν := (volume : Measure ℝ).restrict (Icc (-ra) ra)
  have hMI : Integrable L (ν.prod μ) := by
    simpa only [L,ν,μ,Measure.prod_restrict,IntegrableOn] using hMirror
  have hAv₁ : ∀ᵐ p ∂μ.prod ν,(GA.path (dysonConjugateIf f₁ (Sb p.1)).im).re ≠
      (dysonConjugateIf f₁ (Sb p.1)).re := Measure.quasiMeasurePreserving_fst.ae hAb
  have hAv₂ : ∀ᵐ p ∂μ.prod ν,(GA.path (dysonConjugateIf f₂ (Sa p.2)).im).re ≠
      (dysonConjugateIf f₂ (Sa p.2)).re := Measure.quasiMeasurePreserving_snd.ae hAa
  have hMem : ∀ᵐ p ∂μ.prod ν,p ∈ Icc (-rb) rb ×ˢ Icc (-ra) ra := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hEq : K =ᵐ[μ.prod ν] (fun p => conj (L p.swap)) := by
    filter_upwards [hAv₁,hAv₂,hMem] with p h₁ h₂ hp
    have h := dysonNativeGraphResidueCoreKernel_neg_conj_source x GA GB ht a b cR Sb Sa hDiffb hDiffa f₁ f₂ p
      h₁ h₂ (hRb _ hp.1) (hRa _ hp.2)
    simpa only [Complex.conj_conj,K,L] using (congrArg conj h).symm
  have hKI : Integrable K (μ.prod ν) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hMI.swap).congr hEq.symm
  have hNorm : (∫ p,‖K p‖ ∂μ.prod ν)=(∫ p,‖L p‖ ∂ν.prod μ) := by
    calc
      _ = ∫ p,‖conj (L p.swap)‖ ∂μ.prod ν := integral_congr_ae (hEq.mono fun _ h => congrArg norm h)
      _ = ∫ p,‖L p.swap‖ ∂μ.prod ν := by simp only [Complex.norm_conj]
      _ = _ := integral_prod_swap (fun p => ‖L p‖)
  have hIntegral : (∫ p,K p ∂μ.prod ν)=conj (∫ p,L p ∂ν.prod μ) := by
    calc
      _ = ∫ p,conj (L p.swap) ∂μ.prod ν := integral_congr_ae hEq
      _ = _ := by rw [integral_conj,integral_prod_swap]
  exact ⟨by simpa only [μ,ν,Measure.prod_restrict,IntegrableOn] using hKI,
    by simpa only [μ,ν,Measure.prod_restrict] using hNorm,
    by simpa only [μ,ν,Measure.prod_restrict] using hIntegral⟩

theorem dyson_native_residue_graph_core_integrable_integral_norm_le_of_reflected {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t rb ra B : ℝ} (ht : 0 < t) (a b cR : ℝ)
    (Sb Sa : ℝ → ℂ) (hDiffb : Differentiable ℝ Sb) (hDiffa : Differentiable ℝ Sa) (f₁ f₂ : Bool)
    (hAb : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Icc (-rb) rb),
      (GA.path (dysonConjugateIf f₁ (Sb r)).im).re ≠ (dysonConjugateIf f₁ (Sb r)).re)
    (hAa : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Icc (-ra) ra),
      (GA.path (dysonConjugateIf f₂ (Sa r)).im).re ≠ (dysonConjugateIf f₂ (Sa r)).re)
    (hRb : ∀ r ∈ Icc (-rb) rb,cR ≠ (Sb r).re) (hRa : ∀ r ∈ Icc (-ra) ra,cR ≠ (Sa r).re)
    (hMirror : IntegrableOn
      (dysonNativeGraphResidueCoreKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR)
        (fun r => -conj (Sa r)) (fun r => -conj (Sb r)) f₂ f₁)
      (Icc (-ra) ra ×ˢ Icc (-rb) rb) (volume.prod volume))
    (hBound : (∫ p in Icc (-ra) ra ×ˢ Icc (-rb) rb,
      ‖dysonNativeGraphResidueCoreKernel (fun i => -x i) GB.negConj GA.negConj t (-b) (-a) (-cR)
        (fun r => -conj (Sa r)) (fun r => -conj (Sb r)) f₂ f₁ p‖ ∂volume.prod volume) ≤ B) :
    let K := dysonNativeResidueGraphCoreKernel x GA GB t a b cR Sb Sa f₁ f₂
    IntegrableOn K (Icc (-rb) rb ×ˢ Icc (-ra) ra) (volume.prod volume) ∧
      (∫ p in Icc (-rb) rb ×ˢ Icc (-ra) ra,‖K p‖ ∂volume.prod volume) ≤ B := by
  intro K
  obtain ⟨hI,hN,_⟩ := dyson_native_residue_graph_core_reflection_transport x GA GB ht a b cR Sb Sa hDiffb hDiffa
    f₁ f₂ hAb hAa hRb hRa hMirror
  exact ⟨hI,hN.trans_le hBound⟩

end
end AggarwalHuang
