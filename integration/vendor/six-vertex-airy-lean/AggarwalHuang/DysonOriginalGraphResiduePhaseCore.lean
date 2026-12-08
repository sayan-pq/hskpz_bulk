import AggarwalHuang.DysonSignedGraphResiduePointExpansion
import AggarwalHuang.DysonSignedPhaseGraphResidueAnalyticCore
import AggarwalHuang.DysonSignedPhaseGraphResidueJumpCore
import AggarwalHuang.DysonDescentGraphPhaseDataAvoidance

/-! # The original normalized graph–residue factor on the genuine local phase cube -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000

def dysonSignedOriginalGraphResiduePhaseKernel {n : ℕ} (x : Fin n → ℝ) (GB : VerticalGraph)
    (t a b cL : ℝ) (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ : ℂ)
    (eW f₁ f₂ : Bool) (p : ThreeParameterPoint) : ℂ :=
  let w := positiveCurveExtension W sₐ p.1
  let z₁ := positiveCurveExtension Z₁ sᵦ p.2.1
  let z₂ := positiveCurveExtension Z₂ sₐ p.2.2
  dysonConjugateIf eW (-(deriv (finiteDysonPhase t a x) w)⁻¹)*
    dysonConjugateIf f₁ ((deriv (finiteDysonPhase t b x) z₁)⁻¹)*
    dysonConjugateIf f₂ ((deriv (finiteDysonPhase t a x) z₂)⁻¹)*
      dysonSignedOriginalGraphResiduePointKernel x GB t a b cL w z₁ z₂ eW f₁ f₂

theorem ae_original_graph_residue_phase_eq_analytic_add_jump {n : ℕ}
    (x : Fin n → ℝ) (GB : VerticalGraph) (t a b cL Q : ℝ)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ c₂ : ℂ)
    (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hZ₂P : ∀ q,finiteDysonPhase t a x (Z₂ q)=c₂+(q.val:ℂ))
    (hLeft₁ : ∀ q ∈ Ioo 0 Q,cL < (positiveCurveExtension Z₁ sᵦ q).re)
    (hLeft₂ : ∀ q ∈ Ioo 0 Q,cL < (positiveCurveExtension Z₂ sₐ q).re)
    (eW f₁ f₂ : Bool) :
    dysonSignedOriginalGraphResiduePhaseKernel x GB t a b cL W Z₁ Z₂ sₐ sᵦ eW f₁ f₂ =ᵐ[
      threeParameterVolume.restrict (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q))]
      fun p => (2*Real.pi*I:ℂ)*
        (dysonSignedGraphResidueAnalyticPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂ p+
          dysonSignedGraphResidueJumpPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂ p) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 Q)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let B := Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)
  have hEq : threeParameterVolume.restrict B=μ.prod (μ.prod μ) := by
    dsimp only [B,threeParameterVolume,μ]
    rw [Measure.prod_restrict,Measure.prod_restrict]
  have hMono : μ.prod μ ≤ ν.prod ν := by
    dsimp only [μ,ν]
    rw [Measure.prod_restrict,Measure.prod_restrict]
    exact Measure.restrict_mono (Set.prod_mono Ioo_subset_Ioi_self Ioo_subset_Ioi_self) le_rfl
  have hNe := (ae_reflected_positive_phase_pair_ne x t a Z₁ Z₂ sᵦ sₐ c₂ hZ₁U hZ₂U hZ₂P f₁ f₂).filter_mono (ae_mono hMono)
  have hNe₃ : ∀ᵐ p : ThreeParameterPoint ∂threeParameterVolume.restrict B,
      dysonConjugateIf f₁ (positiveCurveExtension Z₁ sᵦ p.2.1) ≠
        dysonConjugateIf f₂ (positiveCurveExtension Z₂ sₐ p.2.2) := by
    rw [hEq]
    exact Measure.quasiMeasurePreserving_snd.ae hNe
  filter_upwards [hNe₃,ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))] with p hNeP hp
  have hU₁ : 0 < (positiveCurveExtension Z₁ sᵦ p.2.1).im := by
    rw [positiveCurveExtension_of_pos Z₁ sᵦ hp.2.1.1]
    exact hZ₁U _
  have hU₂ : 0 < (positiveCurveExtension Z₂ sₐ p.2.2).im := by
    rw [positiveCurveExtension_of_pos Z₂ sₐ hp.2.2.1]
    exact hZ₂U _
  have hPoint := signed_original_graph_residue_point_eq_analytic_add_jump x GB t a b cL
    (positiveCurveExtension W sₐ p.1) (positiveCurveExtension Z₁ sᵦ p.2.1) (positiveCurveExtension Z₂ sₐ p.2.2)
    hU₁ hU₂ (hLeft₁ _ hp.2.1) (hLeft₂ _ hp.2.2) eW f₁ f₂ hNeP
  dsimp only [dysonSignedOriginalGraphResiduePhaseKernel,dysonSignedGraphResidueAnalyticPhaseKernel,
    dysonSignedGraphResidueJumpPhaseKernel]
  rw [hPoint]
  ring

theorem original_graph_residue_phase_core_integrable_bound_of_parts {n : ℕ}
    (x : Fin n → ℝ) (GB : VerticalGraph) (t a b cL Q A J : ℝ)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (sₐ sᵦ c₂ : ℂ)
    (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hZ₂P : ∀ q,finiteDysonPhase t a x (Z₂ q)=c₂+(q.val:ℂ))
    (hLeft₁ : ∀ q ∈ Ioo 0 Q,cL < (positiveCurveExtension Z₁ sᵦ q).re)
    (hLeft₂ : ∀ q ∈ Ioo 0 Q,cL < (positiveCurveExtension Z₂ sₐ q).re)
    (eW f₁ f₂ : Bool)
    (hA : IntegrableOn (dysonSignedGraphResidueAnalyticPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂)
      (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume)
    (hJ : IntegrableOn (dysonSignedGraphResidueJumpPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂)
      (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume)
    (hAB : (∫ p in Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),
      ‖dysonSignedGraphResidueAnalyticPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂ p‖ ∂threeParameterVolume) ≤ A)
    (hJB : (∫ p in Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),
      ‖dysonSignedGraphResidueJumpPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂ p‖ ∂threeParameterVolume) ≤ J) :
    let K := dysonSignedOriginalGraphResiduePhaseKernel x GB t a b cL W Z₁ Z₂ sₐ sᵦ eW f₁ f₂
    IntegrableOn K (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume ∧
      (∫ p in Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖K p‖ ∂threeParameterVolume) ≤ 2*Real.pi*(A+J) := by
  intro K
  let F := dysonSignedGraphResidueAnalyticPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂
  let G := dysonSignedGraphResidueJumpPhaseKernel x GB t a b W Z₁ Z₂ sₐ sᵦ eW f₁ f₂
  let μ := threeParameterVolume.restrict (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q))
  have hEq := ae_original_graph_residue_phase_eq_analytic_add_jump x GB t a b cL Q W Z₁ Z₂ sₐ sᵦ c₂
    hZ₁U hZ₂U hZ₂P hLeft₁ hLeft₂ eW f₁ f₂
  have hSum : Integrable (fun p => (2*Real.pi*I:ℂ)*(F p+G p)) μ := (hA.add hJ).const_mul _
  have hI : Integrable K μ := hSum.congr hEq.symm
  refine ⟨hI,?_⟩
  have hTri : (∫ p,‖F p+G p‖ ∂μ) ≤ (∫ p,‖F p‖ ∂μ)+(∫ p,‖G p‖ ∂μ) := by
    have h := integral_mono (hA.add hJ).norm (hA.norm.add hJ.norm) (fun p => norm_add_le (F p) (G p))
    simp only [Pi.add_apply] at h
    rwa [integral_add hA.norm hJ.norm] at h
  have hConst : ‖(2*Real.pi*I:ℂ)‖=2*Real.pi := by
    simp only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,norm_ofNat]
  change (∫ p,‖K p‖ ∂μ) ≤ _
  calc
    _ = ∫ p,‖(2*Real.pi*I:ℂ)*(F p+G p)‖ ∂μ := integral_congr_ae (Filter.Eventually.mono hEq (fun p h => congrArg norm h))
    _ = 2*Real.pi*(∫ p,‖F p+G p‖ ∂μ) := by simp only [norm_mul,hConst];rw [integral_const_mul]
    _ ≤ 2*Real.pi*((∫ p,‖F p‖ ∂μ)+(∫ p,‖G p‖ ∂μ)) := mul_le_mul_of_nonneg_left hTri (by positivity)
    _ ≤ 2*Real.pi*(A+J) := mul_le_mul_of_nonneg_left (add_le_add hAB hJB) (by positivity)

theorem dyson_halfPhase_window_original_graph_residue_phase_core_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b P cL : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹) (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t b x (GB.path y)).im=(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t b x (GB.path y)).re ≤ (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re)
    (hEven : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (W Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU : ∀ q,0 < (W q).im) (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hWP : ∀ q,finiteDysonPhase t a x (W q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZ₁P : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂P : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hLeft₁ : ∀ q ∈ Ioo 0 (100*(P^2)⁻¹),cL < (positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) q).re)
    (hLeft₂ : ∀ q ∈ Ioo 0 (100*(P^2)⁻¹),cL < (positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) q).re)
    (eW f₁ f₂ : Bool) :
    let K := dysonSignedOriginalGraphResiduePhaseKernel x GB t a b cL W Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) eW f₁ f₂
    let Q := 100*(P^2)⁻¹
    IntegrableOn K (Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q)) threeParameterVolume ∧
      (∫ p in Ioo 0 Q ×ˢ (Ioo 0 Q ×ˢ Ioo 0 Q),‖K p‖ ∂threeParameterVolume) ≤ 2*Real.pi*(3000000+300000000000*Real.log P) := by
  intro K Q
  obtain ⟨hA,hAB⟩ := dyson_halfPhase_window_signed_graph_residue_analytic_phase_core_integrable_bound
    x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv ha hb hShift GB
    W Z₁ Z₂ hWU hZ₁U hZ₂U hWP hZ₁P hZ₂P eW f₁ f₂
  obtain ⟨hJ,hJB⟩ := dyson_halfPhase_window_signed_graph_residue_jump_phase_core_integrable_bound
    x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv ha hb hShift GB hGraph hEven
    W Z₁ Z₂ hWU hZ₁U hZ₂U hWP hZ₁P hZ₂P eW f₁ f₂
  exact original_graph_residue_phase_core_integrable_bound_of_parts x GB t a b cL Q 3000000
    (300000000000*Real.log P) W Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    (finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)) hZ₁U hZ₂U hZ₂P hLeft₁ hLeft₂
    eW f₁ f₂ hA hJ hAB hJB

end
end AggarwalHuang
