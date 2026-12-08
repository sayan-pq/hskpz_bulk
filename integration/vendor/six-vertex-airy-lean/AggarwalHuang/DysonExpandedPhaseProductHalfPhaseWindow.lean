import AggarwalHuang.DysonExpandedPhaseProductBound
import AggarwalHuang.DysonPhaseCycleHalfPhaseWindow

/-! # The actual whole descent-phase product in the narrow half-quantile window -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem dyson_expanded_phase_product_halfPhase_window_integrable_integral_le_log_eight
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (haAbs : |a| ≤ P) (hbAbs : |b| ≤ P)
    (hab : a ≤ b)
    (ha : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hb : |b-dysonGraphEdge t x u v| ≤ 1/(24*P^4))
    (hShift : |b-a|=(10000*P^10)⁻¹)
    (WA WB : Bool → C(Ioi (0:ℝ),ℂ)) (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU₁ : ∀ l q,0 < (WA l q).im) (hWU₂ : ∀ l q,0 < (WB l q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (hW₁ : ∀ l q,finiteDysonPhase t a x (WA l q)=
      finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hW₂ : ∀ l q,finiteDysonPhase t b x (WB l q)=
      finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZ₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hWE₁ : ∀ l,Tendsto (WA l) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hWE₂ : ∀ l,Tendsto (WB l) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZE₁ : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZE₂ : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (f₁ f₂ : Bool) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let K := dysonExpandedPhaseOuterProduct x t u₁ v₁ u₂ v₂ WA WB Z₁ Z₂ f₁ f₂
    Integrable K (μ.prod μ) ∧
      (∫ p,‖K p‖ ∂μ.prod μ) ≤ 256000000000000000000000000000000000000*(Real.log P)^8 ∧
      ‖∫ p,K p ∂μ.prod μ‖ ≤ 256000000000000000000000000000000000000*(Real.log P)^8 := by
  intro μ K
  let L := (16000000000000000000000000000000000000:ℝ)*(Real.log P)^8
  have hCycles (i j : Bool×Bool) :
      Integrable (dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
        (WA i.1) (WB j.1) Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) i.2 j.2 f₁ f₂)
        ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,‖dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
        (WA i.1) (WB j.1) Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) i.2 j.2 f₁ f₂ p‖
        ∂(μ.prod μ).prod (μ.prod μ)) ≤ L := by
    have h := dyson_signed_phase_cycle_halfPhase_window_full_integrable_integral_le_log_eight
      (x := x)      (ht := ht)      (hv := hv)      (hMass := hMass)
      (k := k)      (hHalf := hHalf)      (hv₁ := hv₁)      (hv₂ := hv₂)
      (hMass₁ := hMass₁)      (hMass₂ := hMass₂)      (hGraph₁ := hGraph₁)      (hGraph₂ := hGraph₂)
      (hP := hP)      (hN := hN)      (hT := hT)      (hInv := hInv)
      (hA := hA)      (hAP := hAP)      (hX := hX)      (haAbs := haAbs)
      (hbAbs := hbAbs)      (hab := hab)      (ha := ha)      (hb := hb)
      (hShift := hShift)      (W₁ := WA i.1)      (W₂ := WB j.1)      (Z₁ := Z₁)
      (Z₂ := Z₂)      (hWU₁ := hWU₁ i.1)      (hWU₂ := hWU₂ j.1)      (hZU₁ := hZU₁)
      (hZU₂ := hZU₂)      (hW₁ := hW₁ i.1)      (hW₂ := hW₂ j.1)      (hZ₁ := hZ₁)
      (hZ₂ := hZ₂)      (hWE₁ := hWE₁ i.1)      (hWE₂ := hWE₂ j.1)      (hZE₁ := hZE₁)
      (hZE₂ := hZE₂)      (e₁ := i.2)      (e₂ := j.2)      (f₁ := f₁)
      (f₂ := f₂)
    simpa only [hGraph₁,hGraph₂,L,μ,IntegrableOn,fourPoleRealVolume,Measure.prod_restrict] using ⟨h.1,h.2.1⟩
  have h := dyson_expanded_phase_outer_product_integrable_integral_norm_le x t u₁ v₁ u₂ v₂
    WA WB Z₁ Z₂ hWU₁ hWU₂ hZU₁ hZU₂ f₁ f₂ hCycles
  have hB : 16*L=256000000000000000000000000000000000000*(Real.log P)^8 := by dsimp only [L];ring
  change Integrable K (μ.prod μ) ∧ (∫ p,‖K p‖ ∂μ.prod μ) ≤ 16*L at h
  rw [hB] at h
  exact ⟨h.1,h.2,(norm_integral_le_integral_norm _).trans h.2⟩

end
end AggarwalHuang
