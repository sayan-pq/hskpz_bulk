import AggarwalHuang.DysonSignedSteepPhaseCycle
import AggarwalHuang.DysonSignedSteepPolePair

/-!
# Eighth-power logarithmic bounds for every reflected cutoff steep cycle

The four actual pole-pair estimates discharge every integrability and
rate hypothesis of the cycle domination theorem.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dyson_signed_steep_phase_cycle_cutoff_integral_le_log_eight {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 2 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (W₁ W₂ Z₁ Z₂ : C(Ioi (0:ℝ),ℂ)) (eW₁ eW₂ eZ₁ eZ₂ : Bool)
    (hW₁Upper : ∀ q,0 < (W₁ q).im) (hW₂Upper : ∀ q,0 < (W₂ q).im)
    (hZ₁Upper : ∀ r,0 < (Z₁ r).im) (hZ₂Upper : ∀ r,0 < (Z₂ r).im)
    (hW₁Phase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W₁ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hW₂Phase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W₂ q)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)-(q.val:ℂ))
    (hZ₁Phase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hZ₂Phase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+(r.val:ℂ))
    (hW₁Endpoint : Tendsto W₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hW₂Endpoint : Tendsto W₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZ₁Endpoint : Tendsto Z₁ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂)))
    (hZ₂Endpoint : Tendsto Z₂ (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁))) :
    let K := dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W₁ W₂ Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) eW₁ eW₂ eZ₁ eZ₂
    let μ := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    Integrable K ((μ.prod μ).prod (μ.prod μ)) ∧
      (∫ p,‖K p‖ ∂((μ.prod μ).prod (μ.prod μ))) ≤ 100000000000000000000*(Real.log P)^8 ∧
      ‖∫ p,K p ∂((μ.prod μ).prod (μ.prod μ))‖ ≤ 100000000000000000000*(Real.log P)^8 := by
  intro K μ
  have h₁₁ := dyson_signed_steep_pole_pair_cutoff_integral_le_log_four x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift W₁ Z₁ hW₁Upper hZ₁Upper
    hW₁Phase hZ₁Phase hW₁Endpoint hZ₁Endpoint eW₁ eZ₁
  have h₂₂ := dyson_signed_steep_pole_pair_cutoff_integral_le_log_four x ht hv₂ hv₁ hMass₂ hMass₁ k₂ k₁
    hBand₂ hBand₁ hP hN hT hInv hA hAP hX hb ha (by simpa only [abs_sub_comm] using hShift)
    W₂ Z₂ hW₂Upper hZ₂Upper hW₂Phase hZ₂Phase hW₂Endpoint hZ₂Endpoint eW₂ eZ₂
  have hShift₁ : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₁ v₁| ≤ (10000*P^10)⁻¹ := by simp;positivity
  have hShift₂ : |dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹ := by simp;positivity
  have h₁₂ := dyson_signed_steep_pole_pair_cutoff_integral_le_log_four x ht hv₁ hv₁ hMass₁ hMass₁ k₁ k₁
    hBand₁ hBand₁ hP hN hT hInv hA hAP hX ha ha hShift₁ W₁ Z₂ hW₁Upper hZ₂Upper
    hW₁Phase hZ₂Phase hW₁Endpoint hZ₂Endpoint eW₁ eZ₂
  have h₂₁ := dyson_signed_steep_pole_pair_cutoff_integral_le_log_four x ht hv₂ hv₂ hMass₂ hMass₂ k₂ k₂
    hBand₂ hBand₂ hP hN hT hInv hA hAP hX hb hb hShift₂ W₂ Z₁ hW₂Upper hZ₁Upper
    hW₂Phase hZ₁Phase hW₂Endpoint hZ₁Endpoint eW₂ eZ₁
  have hε : 0 < (P^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos ((by norm_num : (0:ℝ)<2).trans_le hP))
  have hL : 0 ≤ (10000000000:ℝ)*(Real.log P)^4 := by positivity
  have h := integrable_and_integral_norm_dysonSignedSteepPhaseCycle_le_sq x t
    (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂) W₁ W₂ Z₁ Z₂
    (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) eW₁ eW₂ eZ₁ eZ₂
    hW₁Upper hW₂Upper hZ₁Upper hZ₂Upper hW₁Phase hW₂Phase hZ₁Phase hZ₂Phase hε hL h₁₁.1 h₂₂.1 h₁₂.1 h₂₁.1 h₁₁.2 h₂₂.2 h₁₂.2 h₂₁.2
  have hPower : ((10000000000:ℝ)*(Real.log P)^4)^2=100000000000000000000*(Real.log P)^8 := by ring
  rw [hPower] at h
  exact h

end
end AggarwalHuang
