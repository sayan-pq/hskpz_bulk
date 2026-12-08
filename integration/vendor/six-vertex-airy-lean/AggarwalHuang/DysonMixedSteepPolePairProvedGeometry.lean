import AggarwalHuang.DysonMixedSteepPolePairCutoff
import AggarwalHuang.DysonMixedSteepCommonCapGeometry
import AggarwalHuang.DysonBandGlobalSteepHeight

/-!
# Source-controlled mixed steep-pair integrals

Actual polynomial source and observation caps discharge the cross-phase
separation and logarithmic geometry. The resulting cutoff integral has
an explicit fourth-degree logarithmic bound.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dyson_mixed_steep_pole_pair_cutoff_integral_le_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) :
    let K := dysonMixedSteepPolePairKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*K p) (μ.prod μ) ∧
      (∫ p : ℝ × ℝ,Real.exp (-p.1-p.2)*K p ∂μ.prod μ) ≤
        200000*(2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P+1)^2*
          (2+2*Real.log P)^2 := by
  intro K μ
  let a := dysonGraphEdge t x u₁ v₁
  let b := dysonGraphEdge t x u₂ v₂
  let ε := (P^2)⁻¹
  let C := 2*(Real.log 768+6*Real.log P)+Real.log 2+2*Real.log P
  have hε := inverse_square_phase_cutoff_mem hP
  have hC : 0 ≤ C := by
    have h0 := Real.log_nonneg (by norm_num : (1:ℝ)≤768)
    have h1 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    have h2 := Real.log_nonneg hP
    dsimp only [C]
    linarith only [h0,h1,h2]
  have hWPhase' : ∀ q,finiteDysonPhase t a x (W q)=
      finiteDysonPhase t a x (stieltjesSpectralPoint u₁ v₁)+(q.val:ℂ)*((-1:ℝ):ℂ) := by
    intro q
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,sub_eq_add_neg] using hWPhase q
  have hZPhase' : ∀ r,finiteDysonPhase t b x (Z r)=
      finiteDysonPhase t b x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ)*((1:ℝ):ℂ) := by
    intro r
    simpa only [Complex.ofReal_one,mul_one] using hZPhase r
  have hWHeight (q : Ioi (0:ℝ)) : Real.sqrt t/4*Real.exp (-4*q.val) ≤ (W q).im :=
    dyson_band_global_steep_branch_height_lower_bound x ht hv₁ hMass₁ k₁
      (hBand₁.trans (by norm_num)) (Or.inr rfl) W hWUpper hWPhase' hWEndpoint q
  have hZHeight (r : Ioi (0:ℝ)) : Real.sqrt t/4*Real.exp (-4*r.val) ≤ (Z r).im :=
    dyson_band_global_steep_branch_height_lower_bound x ht hv₂ hMass₂ k₂
      (hBand₂.trans (by norm_num)) (Or.inl rfl) Z hZUpper hZPhase' hZEndpoint r
  have hGeometry (q r : Ioi (0:ℝ)) (hq : ε < q.val) (hr : ε < r.val) := by
    have hW : finiteDysonPhase t a x (W q)=dysonCriticalPhase x ht a+(((-1:ℝ)*q.val:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₁ hMass₁ rfl]
      simpa only [neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hWPhase q
    have hZ : finiteDysonPhase t b x (Z r)=dysonCriticalPhase x ht b-(((-1:ℝ)*r.val:ℝ):ℂ) := by
      rw [dysonCriticalPhase_eq_mass_saddle x ht hv₂ hMass₂ rfl]
      simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZPhase r
    exact dyson_mixed_steep_commonCap_geometry x ht hv₁ hv₂ hMass₁ hMass₂ rfl rfl
      hP hN hT hInv hA hAP hX ha hb hShift q.prop.le r.prop.le
      (show (P^2)⁻¹ ≤ q.val+r.val from hq.le.trans (le_add_of_nonneg_right r.prop.le))
      (by norm_num : |(-1:ℝ)|=1) hW hZ (hWHeight q) (hZHeight r)
  have hCross₁ (q r : Ioi (0:ℝ)) (hq : ε < q.val) (hr : ε < r.val) := (hGeometry q r hq hr).1
  have hCross₂ (q r : Ioi (0:ℝ)) (hq : ε < q.val) (hr : ε < r.val) : r.val/2 ≤
      ‖finiteDysonPhase t b x (Z r)-finiteDysonPhase t b x (W q)‖ := by
    rw [norm_sub_rev]
    exact (hGeometry q r hq hr).2.1
  have hLog (q r : Ioi (0:ℝ)) (hq : ε < q.val) (hr : ε < r.val) :
      Real.log (‖W q-star (Z r)‖/‖W q-Z r‖) ≤ C+11*(q.val+r.val) :=
    (le_abs_self _).trans (hGeometry q r hq hr).2.2.2.2
  have h := dyson_mixed_steep_pole_pair_cutoff_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hε.1 hε.2 hC hBand₁ hBand₂ W Z hWUpper hZUpper hWPhase hZPhase hCross₁ hCross₂ hLog
  have hLogCut : 2-Real.log ε=2+2*Real.log P := by
    dsimp only [ε]
    rw [Real.log_inv,Real.log_pow]
    ring
  change Integrable _ _ ∧ (∫ p,Real.exp (-p.1-p.2)*K p ∂μ.prod μ) ≤ _ at h
  rw [hLogCut] at h
  exact h

end
end AggarwalHuang
