import AggarwalHuang.DysonWholeInnerLocalOuterSource
import AggarwalHuang.DysonGraphResidueOuterPhaseFubini

/-! # The original whole-Ga graph-residue factor has the actual local outer rate -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_halfPhase_window_graph_residue_outer_phase_integrable_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v u₁ v₁ u₂ v₂ a b A P cL : ℝ}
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
    (hShift : |b-a|=(10000*P^10)⁻¹) (GB : VerticalGraph)
    (hGraph : ∀ y,0 < y →
      (finiteDysonPhase t b x (GB.path y)).im=(finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).im ∧
      (finiteDysonPhase t b x (GB.path y)).re ≤ (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)).re)
    (hEven : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (D : DysonDescentGraphPhaseData x t u₁ v₁ ht hv₁ hMass₁)
    (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hZ₁U : ∀ q,0 < (Z₁ q).im) (hZ₂U : ∀ q,0 < (Z₂ q).im)
    (hZ₁P : ∀ q,finiteDysonPhase t b x (Z₁ q)=finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(q.val:ℂ))
    (hZ₂P : ∀ q,finiteDysonPhase t a x (Z₂ q)=finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ))
    (haCap : |a| ≤ P) (hbCap : |b| ≤ P) (hLine : cL < -(3*P))
    (f₁ f₂ : Bool) :
    let K := dysonSignedGraphResidueOuterPhaseKernel x D.graph GB t a b cL Z₁ Z₂
      (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) f₁ f₂
    let Q := 100*(P^2)⁻¹
    IntegrableOn K (Ioo 0 Q ×ˢ Ioo 0 Q) (volume.prod volume) ∧
      (∫ p in Ioo 0 Q ×ˢ Ioo 0 Q,‖K p‖ ∂volume.prod volume) ≤
        40000000000000000000000*(Real.log P)^3 := by
  intro K Q
  have hP0 : 0 < P := by linarith only [hP]
  have hab : dysonGraphEdge t x u₁ v₁ ≠ b := by
    rw [hGraph₁]
    intro h
    have hShift0 : |b-a|=0 := by rw [h];simp only [sub_self,abs_zero]
    have hPos : 0 < (10000*P^10)⁻¹ := by positivity
    linarith only [hShift,hShift0,hPos]
  have hSheets (low eW : Bool) :=
    dyson_halfPhase_window_original_graph_residue_whole_inner_local_outer_integrable_bound
      x ht hv hMass k hHalf hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂ hP hN hT hInv hA hAP hX ha hb hShift GB
      hGraph hEven (D.sheet low) Z₁ Z₂ (D.sheet_upper low) hZ₁U hZ₂U
      (by simpa only [hGraph₁] using D.sheet_phase low) hZ₁P hZ₂P haCap hbCap hLine eW f₁ f₂
  have h := dyson_graph_residue_outer_phase_integrable_integral_norm_le_of_sheet_products
    (Q:=Q) (B:=10000000000000000000000*(Real.log P)^3) D GB hab Z₁ Z₂ (stieltjesSpectralPoint u₂ v₂)
      (finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)) hZ₁U hZ₂U hZ₁P
      (by simpa only [hGraph₁] using hZ₂P) f₁ f₂
      (by intro low eW;simpa only [K,Q,hGraph₁] using! (hSheets low eW).1)
      (by intro low eW;simpa only [K,Q,hGraph₁] using! (hSheets low eW).2)
  refine ⟨?_,?_⟩
  · simpa only [K,hGraph₁,Q] using h.1
  · have hB := h.2
    change (∫ p in Ioo 0 Q ×ˢ Ioo 0 Q,‖dysonSignedGraphResidueOuterPhaseKernel x D.graph GB t
      (dysonGraphEdge t x u₁ v₁) b cL Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) f₁ f₂ p‖
        ∂volume.prod volume) ≤ _ at hB
    rw [hGraph₁] at hB
    exact hB.trans_eq (by ring)

end
end AggarwalHuang
