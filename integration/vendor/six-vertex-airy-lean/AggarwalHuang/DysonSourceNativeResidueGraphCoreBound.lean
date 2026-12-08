import AggarwalHuang.DysonSourceMirroredGraphResidueCoreBound
import AggarwalHuang.DysonNativeResidueGraphCoreReflection
import AggarwalHuang.DysonRadialCoreGraphAvoidance
import AggarwalHuang.DysonResidueSingleJumpCore
import AggarwalHuang.DysonSmallPhasePolynomialPosition

/-! # The actual right-residue RG intrinsic core bound, with all reflection data internal -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2800000

theorem dyson_halfPhase_window_native_residue_graph_core_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P cR : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (DA : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (DB : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (Sb Sa : ℝ → ℂ) (hDiffb : Differentiable ℝ Sb) (hDiffa : Differentiable ℝ Sa)
    (hUpperb : ∀ r,0 < (Sb r).im) (hUppera : ∀ r,0 < (Sa r).im)
    (hPhaseb : ∀ r,finiteDysonPhase t b x (Sb r)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+
      ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (hPhasea : ∀ r,finiteDysonPhase t a x (Sa r)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+
      ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (haCap : |a| ≤ P) (hbCap : |b| ≤ P) (hLine : 3*P < cR) (f₁ f₂ : Bool) :
    let rb := dysonResidueRadialCutoff x u₂ v₂ P
    let ra := dysonResidueRadialCutoff x u₁ v₁ P
    let K := dysonNativeResidueGraphCoreKernel x DA.graph DB.graph t a b cR Sb Sa f₁ f₂
    IntegrableOn K (Icc (-rb) rb ×ˢ Icc (-ra) ra) (volume.prod volume) ∧
      (∫ p in Icc (-rb) rb ×ˢ Icc (-ra) ra,‖K p‖ ∂volume.prod volume) ≤
        200000000000000000000000*(Real.log P)^3 := by
  intro rb ra K
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹ := by positivity
  have hBands :
      |(finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 ∧
      |(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im-Real.pi*((k:ℝ)+1/2)| ≤ 1/4 := by
    rcases le_total a b with hab|hba
    · obtain ⟨hA,hB,-⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
        hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ (by linarith only [hP]) hN hInv hab ha hb
      exact ⟨hA,hB⟩
    · obtain ⟨hB,hA,-⟩ := dyson_halfPhase_window_saddle_bands_and_distance x ht hv hMass k hHalf
        hv₂ hv₁ hMass₂ hMass₁ hGraph₂ hGraph₁ (by linarith only [hP]) hN hInv hba hb ha
      exact ⟨hA,hB⟩
  have hPhaseA : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Sa r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ) := by simpa only [hGraph₁] using hPhasea
  have hPhaseB : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Sb r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ) := by simpa only [hGraph₂] using hPhaseb
  have hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂ := by
    rw [hGraph₁,hGraph₂]
    intro h
    have hZero : |b-a|=0 := by rw [h];simp only [sub_self,abs_zero]
    have hPos : 0 < (10000*P^10)⁻¹ := by positivity
    linarith only [hShift,hZero,hPos]
  have hZa : Sa 0=stieltjesSpectralPoint u₁ v₁ := by
    apply eq_dysonSaddle_of_upper_band_criticalPhase x ht hv₁ hMass₁ k
      (by simpa only [hGraph₁] using hBands.1.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) (hUppera 0)
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,Complex.ofReal_zero,add_zero] using hPhaseA 0
  have hAb : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Icc (-rb) rb),
      (DA.graph.path (dysonConjugateIf f₁ (Sb r)).im).re ≠ (dysonConjugateIf f₁ (Sb r)).re :=
    ae_restrict_of_ae (DA.ae_radial_mixed_graph_avoidance hv₂ hObs Sb hUpperb hPhaseB f₁)
  have hAa : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Icc (-ra) ra),
      (DA.graph.path (dysonConjugateIf f₂ (Sa r)).im).re ≠ (dysonConjugateIf f₂ (Sa r)).re :=
    ae_restrict_of_ae (DA.ae_radial_self_graph_avoidance Sa hZa hUppera hPhaseA f₂)
  have hNormb (r : ℝ) (hr : r ∈ Icc (-rb) rb) : ‖Sb r‖ ≤ 3*P := by
    have hSmall := dyson_radial_phase_le_of_mem_cutoff x u₂ hv₂ hP0 hr
    exact (dyson_band_small_phase_point_commonCap_bounds x ht hv₂ hMass₂ hGraph₂ k
      (hBands.2.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) hP hN hT hInv hbCap
      (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) (by positivity)
      (hSmall.trans (by linarith only [hε] : (P^2)⁻¹ ≤ 100*(P^2)⁻¹)) (hUpperb r)
      (by simpa only [Complex.ofReal_one,mul_one] using hPhaseb r)).1
  have hNorma (r : ℝ) (hr : r ∈ Icc (-ra) ra) : ‖Sa r‖ ≤ 3*P := by
    have hSmall := dyson_radial_phase_le_of_mem_cutoff x u₁ hv₁ hP0 hr
    exact (dyson_band_small_phase_point_commonCap_bounds x ht hv₁ hMass₁ hGraph₁ k
      (hBands.1.trans_lt (by norm_num : (1/4:ℝ) < 1/2)) hP hN hT hInv haCap
      (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) (by positivity)
      (hSmall.trans (by linarith only [hε] : (P^2)⁻¹ ≤ 100*(P^2)⁻¹)) (hUppera r)
      (by simpa only [Complex.ofReal_one,mul_one] using hPhasea r)).1
  have hRb (r : ℝ) (hr : r ∈ Icc (-rb) rb) : cR ≠ (Sb r).re :=
    ((Complex.re_le_norm _).trans (hNormb r hr) |>.trans_lt hLine).ne'
  have hRa (r : ℝ) (hr : r ∈ Icc (-ra) ra) : cR ≠ (Sa r).re :=
    ((Complex.re_le_norm _).trans (hNorma r hr) |>.trans_lt hLine).ne'
  have hMir := dyson_halfPhase_window_mirrored_native_graph_residue_core_integrable_bound x
    ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift DA DB
    Sb Sa hDiffb hDiffa hUpperb hUppera hPhaseb hPhasea haCap hbCap hLine f₁ f₂
  exact dyson_native_residue_graph_core_integrable_integral_norm_le_of_reflected x DA.graph DB.graph
    (rb:=rb) (ra:=ra) ht a b cR Sb Sa hDiffb hDiffa f₁ f₂ hAb hAa hRb hRa hMir.1 hMir.2

end
end AggarwalHuang
