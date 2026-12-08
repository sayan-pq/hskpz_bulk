import AggarwalHuang.DysonGraphPhaseOuterProduct

/-! # The genuine whole descent-graph product has an eighth-logarithmic bound -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem dyson_graph_phase_product_halfPhase_window_integrable_integral_le_log_eight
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
    (D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂)
    (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (hZ₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (hZE₁ : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZE₂ : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (f₁ f₂ : Bool) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let K := dysonGraphPhaseOuterProduct x t u₁ v₁ u₂ v₂ D₁.graph D₂.graph Z₁ Z₂ f₁ f₂
    Integrable K (μ.prod μ) ∧
      (∫ p,‖K p‖ ∂μ.prod μ) ≤ 256000000000000000000000000000000000000*(Real.log P)^8 ∧
      ‖∫ p,K p ∂μ.prod μ‖ ≤ 256000000000000000000000000000000000000*(Real.log P)^8 := by
  intro μ K
  have hExpanded := dyson_expanded_phase_product_halfPhase_window_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv := hv)    (hMass := hMass)
    (k := k)    (hHalf := hHalf)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (hGraph₁ := hGraph₁)    (hGraph₂ := hGraph₂)
    (hP := hP)    (hN := hN)    (hT := hT)    (hInv := hInv)
    (hA := hA)    (hAP := hAP)    (hX := hX)    (haAbs := haAbs)
    (hbAbs := hbAbs)    (hab := hab)    (ha := ha)    (hb := hb)
    (hShift := hShift)    (WA := D₁.sheet)    (WB := D₂.sheet)    (Z₁ := Z₁)
    (Z₂ := Z₂)    (hWU₁ := D₁.sheet_upper)    (hWU₂ := D₂.sheet_upper)    (hZU₁ := hZU₁)
    (hZU₂ := hZU₂)    (hW₁ := by intro l q;simpa only [hGraph₁] using D₁.sheet_phase l q)    (hW₂ := by intro l q;simpa only [hGraph₂] using D₂.sheet_phase l q)    (hZ₁ := hZ₁)
    (hZ₂ := hZ₂)    (hWE₁ := D₁.sheet_endpoint)    (hWE₂ := D₂.sheet_endpoint)    (hZE₁ := hZE₁)
    (hZE₂ := hZE₂)    (f₁ := f₁)    (f₂ := f₂)
  have hP0 : 0 < P := by linarith only [hP]
  have hShiftPos : 0 < (10000*P^10)⁻¹ := by positivity
  have hObs : dysonGraphEdge t x u₁ v₁ ≠ dysonGraphEdge t x u₂ v₂ := by
    rw [hGraph₁,hGraph₂]
    intro he
    rw [he,sub_self,abs_zero] at hShift
    exact hShiftPos.ne' hShift.symm
  have hAE := dyson_graph_phase_outer_product_eq_expanded_ae x ht hv₁ hv₂ hMass₁ hMass₂ hObs
    D₁ D₂ Z₁ Z₂ hZU₁ hZU₂
    (by intro q;simpa only [hGraph₂] using hZ₁ q)
    (by intro q;simpa only [hGraph₁] using hZ₂ q) f₁ f₂
  have hI : Integrable K (μ.prod μ) := hExpanded.1.congr hAE.symm
  have hNorm : (∫ p,‖K p‖ ∂μ.prod μ)=
      ∫ p,‖dysonExpandedPhaseOuterProduct x t u₁ v₁ u₂ v₂ D₁.sheet D₂.sheet Z₁ Z₂ f₁ f₂ p‖ ∂μ.prod μ :=
    integral_congr_ae (hAE.fun_comp norm)
  have hB := hNorm.trans_le hExpanded.2.1
  exact ⟨hI,hB,(norm_integral_le_integral_norm _).trans hB⟩

theorem exists_dyson_graphs_with_phase_product_log_eight_bound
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
    : ∃ D₁ : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁,
      ∃ D₂ : DysonDescentGraphPhaseData x t u₂ v₂ ht hv₂ hMass₂,
    ∀ (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (_hZU₁ : ∀ q,0 < (Z₁ q).im) (_hZU₂ : ∀ q,0 < (Z₂ q).im)
    (_hZ₁ : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (_hZ₂ : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (_hZE₁ : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (_hZE₂ : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (f₁ f₂ : Bool),
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let K := dysonGraphPhaseOuterProduct x t u₁ v₁ u₂ v₂ D₁.graph D₂.graph Z₁ Z₂ f₁ f₂
    Integrable K (μ.prod μ) ∧
      (∫ p,‖K p‖ ∂μ.prod μ) ≤ 256000000000000000000000000000000000000*(Real.log P)^8 ∧
      ‖∫ p,K p ∂μ.prod μ‖ ≤ 256000000000000000000000000000000000000*(Real.log P)^8 := by
  obtain ⟨_,_,hBand₁,hBand₂⟩ := exists_dysonLocalFarMorseFrames_of_halfPhase_window x ht hv hMass k hHalf
    hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hab ha hb hShift
  have hB₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2 := by
    rw [hGraph₁]
    exact hBand₁.trans_lt (by norm_num)
  have hB₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2 := by
    rw [hGraph₂]
    exact hBand₂.trans_lt (by norm_num)
  obtain ⟨D₁⟩ := nonempty_dysonDescentGraphPhaseData_of_band x ht hv₁ hMass₁ k hB₁
  obtain ⟨D₂⟩ := nonempty_dysonDescentGraphPhaseData_of_band x ht hv₂ hMass₂ k hB₂
  refine ⟨D₁,D₂,?_⟩
  intro Z₁ Z₂ hZU₁ hZU₂ hZ₁ hZ₂ hZE₁ hZE₂ f₁ f₂
  exact dyson_graph_phase_product_halfPhase_window_integrable_integral_le_log_eight
    (x := x)    (ht := ht)    (hv := hv)    (hMass := hMass)
    (k := k)    (hHalf := hHalf)    (hv₁ := hv₁)    (hv₂ := hv₂)
    (hMass₁ := hMass₁)    (hMass₂ := hMass₂)    (hGraph₁ := hGraph₁)    (hGraph₂ := hGraph₂)
    (hP := hP)    (hN := hN)    (hT := hT)    (hInv := hInv)
    (hA := hA)    (hAP := hAP)    (hX := hX)    (haAbs := haAbs)
    (hbAbs := hbAbs)    (hab := hab)    (ha := ha)    (hb := hb)
    (hShift := hShift)    (D₁ := D₁)    (D₂ := D₂)    (Z₁ := Z₁)
    (Z₂ := Z₂)    (hZU₁ := hZU₁)    (hZU₂ := hZU₂)    (hZ₁ := hZ₁)
    (hZ₂ := hZ₂)    (hZE₁ := hZE₁)    (hZE₂ := hZE₂)    (f₁ := f₁)
    (f₂ := f₂)

end
end AggarwalHuang
