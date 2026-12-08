import AggarwalHuang.DysonMixedSteepPolePairLogFour
import AggarwalHuang.DysonMixedSteepCrossPolePairCutoff

/-!
# Actual weighted pole pairs with independent conjugation choices
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

def dysonConjugateIf (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

@[simp] theorem norm_dysonConjugateIf (b : Bool) (z : ℂ) : ‖dysonConjugateIf b z‖=‖z‖ := by
  cases b <;> simp [dysonConjugateIf]

theorem continuous_dysonConjugateIf (b : Bool) : Continuous (dysonConjugateIf b) := by
  cases b
  · exact continuous_id
  · exact Complex.continuous_conj

/-- The reflected weighted pair keeps the actual upper inverse-gradient
norms and independently conjugates the two pole locations. -/
def dysonSignedSteepPhaseWeightedPair {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (eW eZ : Bool) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-p.1-p.2)*
    (‖(deriv (finiteDysonPhase t a x) (positiveCurveExtension W sW p.1))⁻¹‖*
      ‖(deriv (finiteDysonPhase t b x) (positiveCurveExtension Z sZ p.2))⁻¹‖/
      ‖dysonConjugateIf eW (positiveCurveExtension W sW p.1)-
        dysonConjugateIf eZ (positiveCurveExtension Z sZ p.2)‖^2)

theorem dysonSignedSteepPhaseWeightedPair_same {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (e : Bool) :
    dysonSignedSteepPhaseWeightedPair x t a b W Z sW sZ e e=
      dysonSteepPhaseWeightedPair x t a b W Z sW sZ := by
  funext p
  cases e <;> simp only [dysonSignedSteepPhaseWeightedPair,dysonSteepPhaseWeightedPair,
    dysonMixedSteepPolePairKernel,dysonConjugateIf,Bool.false_eq_true,if_false,if_true,←map_sub,Complex.norm_conj]

theorem dysonSignedSteepPhaseWeightedPair_opposite {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (e : Bool) :
    dysonSignedSteepPhaseWeightedPair x t a b W Z sW sZ e (!e)=
      (fun p => Real.exp (-p.1-p.2)*dysonMixedSteepCrossPolePairKernel x t a b W Z sW sZ p) := by
  funext p
  cases e
  · rfl
  · dsimp [dysonSignedSteepPhaseWeightedPair,dysonMixedSteepCrossPolePairKernel,dysonConjugateIf]
    have h : ‖conj (positiveCurveExtension W sW p.1)-positiveCurveExtension Z sZ p.2‖=
        ‖positiveCurveExtension W sW p.1-conj (positiveCurveExtension Z sZ p.2)‖ := by
      rw [←Complex.norm_conj (conj (positiveCurveExtension W sW p.1)-positiveCurveExtension Z sZ p.2)]
      simp only [map_sub,Complex.conj_conj]
    rw [h]

theorem dysonSignedSteepPhaseWeightedPair_nonneg {n : ℕ} (x : Fin n → ℝ) (t a b : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (sW sZ : ℂ) (eW eZ : Bool) (p : ℝ × ℝ) :
    0 ≤ dysonSignedSteepPhaseWeightedPair x t a b W Z sW sZ eW eZ p := by
  unfold dysonSignedSteepPhaseWeightedPair
  positivity

theorem dyson_cross_pole_pair_log_four_budget {P : ℝ} (hP : 2 ≤ P) :
    16*(2+2*Real.log P)^2 ≤ 10000000000*(Real.log P)^4 := by
  have hL := dyson_log_two_le_log_count hP
  have hL0 : 0 ≤ Real.log P := by linarith only [hL]
  have hB : 2+2*Real.log P ≤ 6*Real.log P := by linarith only [hL]
  have hSq := (sq_le_sq₀ (by positivity : 0≤2+2*Real.log P) (by positivity : 0≤6*Real.log P)).mpr hB
  have hL2 : (1/4:ℝ) ≤ (Real.log P)^2 := by nlinarith only [hL]
  have hL4 := mul_le_mul_of_nonneg_left hL2 (sq_nonneg (Real.log P))
  nlinarith only [hSq,hL4,sq_nonneg (Real.log P)]


theorem dyson_signed_steep_pole_pair_cutoff_integral_le_log_four {m : ℕ}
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
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q,0 < (W q).im) (hZUpper : ∀ r,0 < (Z r).im)
    (hWPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₁ v₁)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 (stieltjesSpectralPoint u₂ v₂))) (eW eZ : Bool) :
    let K := dysonSignedSteepPhaseWeightedPair x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) eW eZ
    let μ := (volume : Measure ℝ).restrict (Ioi ((P^2)⁻¹))
    Integrable K (μ.prod μ) ∧
      (∫ p : ℝ × ℝ,K p ∂μ.prod μ) ≤
        10000000000*(Real.log P)^4 := by
  intro K μ
  have hOrd := dyson_mixed_steep_pole_pair_cutoff_integral_le_log_four x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift W Z hWUpper hZUpper
    hWPhase hZPhase hWEndpoint hZEndpoint
  have hP1 : 1 ≤ P := (by norm_num : (1:ℝ)≤2).trans hP
  have hε := inverse_square_phase_cutoff_mem hP1
  have hCross := dyson_mixed_steep_cross_pole_pair_cutoff_integrable_integral_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
    hε.1 hε.2 hBand₁ hBand₂ W Z hWUpper hZUpper hWPhase hZPhase
  have hLogCut : 2-Real.log ((P^2)⁻¹)=2+2*Real.log P := by rw [Real.log_inv,Real.log_pow];ring
  rw [hLogCut] at hCross
  have hCrossBound := hCross.2.trans (dyson_cross_pole_pair_log_four_budget hP)
  by_cases hSame : eW=eZ
  · subst eZ
    dsimp only [K]
    rw [dysonSignedSteepPhaseWeightedPair_same]
    exact hOrd
  · have hOpp : eZ=(!eW) := by cases eW <;> cases eZ <;> simp_all
    dsimp only [K]
    rw [hOpp,dysonSignedSteepPhaseWeightedPair_opposite]
    exact ⟨hCross.1,hCrossBound⟩

end
end AggarwalHuang
