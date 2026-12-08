import AggarwalHuang.DysonSteepPolePairContinuity
import AggarwalHuang.ExponentialCutoffPairMajorant

/-!
# Explicit cutoff bounds for the actual steep pole-pair integral
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

theorem dyson_global_steep_pole_pair_cutoff_majorant {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (p : ℝ × ℝ) (hp : p ∈ Ioi ε ×ˢ Ioi ε) :
    dysonSteepPolePairKernel x t (dysonGraphEdge t x u v) W Z (stieltjesSpectralPoint u v) p ≤
      16*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+
        (2*(Real.log 768+6*Real.log P)-Real.log ε+11*(p.1+p.2))^2) := by
  let q : Ioi (0:ℝ) := ⟨p.1,hε.trans hp.1⟩
  let r : Ioi (0:ℝ) := ⟨p.2,hε.trans hp.2⟩
  let K := dysonSteepPolePairKernel x t (dysonGraphEdge t x u v) W Z (stieltjesSpectralPoint u v) p
  let M := Real.log 768+6*Real.log P
  have hq : 0 < p.1 := q.prop
  have hr : 0 < p.2 := r.prop
  have hPoint := dyson_global_steep_pole_pair_bound_of_commonCap x ht hv hMass k hHalf hA hX
    hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint q r
  have hKernel : K=‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W q))⁻¹‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (Z r))⁻¹‖/‖W q-Z r‖^2 := by
    dsimp only [K,dysonSteepPolePairKernel]
    rw [positiveCurveExtension_of_pos W _ hq,positiveCurveExtension_of_pos Z _ hr]
  have hScaled : dysonPhaseInverseRadius p.1*dysonPhaseInverseRadius p.2*K ≤
      4*(1+(2*M+10*(p.1+p.2)+|Real.log (p.1+p.2)|)^2) := by
    rw [hKernel]
    convert hPoint using 1
    ring
  have hM : 0 ≤ M := by
    have h0 := Real.log_nonneg (by norm_num : (1:ℝ)≤768)
    have h1 := Real.log_nonneg hP
    dsimp only [M]
    linarith only [h0,h1]
  have hLog := abs_log_le_phase_cutoff hε hε1
    (show ε ≤ p.1+p.2 from hp.1.le.trans (le_add_of_nonneg_right hr.le))
  have hLeft : 0 ≤ 2*M+10*(p.1+p.2)+|Real.log (p.1+p.2)| := by positivity
  have hRight : 0 ≤ 2*M-Real.log ε+11*(p.1+p.2) := by
    have hεLog := Real.log_nonpos hε.le hε1
    linarith only [hM,hεLog,hq,hr]
  have hSq := (sq_le_sq₀ hLeft hRight).mpr
    (show 2*M+10*(p.1+p.2)+|Real.log (p.1+p.2)| ≤
      2*M-Real.log ε+11*(p.1+p.2) by linarith only [hLog])
  have hScaled' : dysonPhaseInverseRadius p.1*dysonPhaseInverseRadius p.2*K ≤
      4*(1+(2*M-Real.log ε+11*(p.1+p.2))^2) :=
    hScaled.trans (by nlinarith only [hSq])
  exact polePair_le_of_phaseInverseRadii hq hr (by positivity) hScaled'

theorem dyson_global_steep_pole_pair_cutoff_integrable_integral_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let K := dysonSteepPolePairKernel x t (dysonGraphEdge t x u v) W Z (stieltjesSpectralPoint u v)
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*K p) (μ.prod μ) ∧
      (∫ p : ℝ × ℝ,Real.exp (-p.1-p.2)*K p ∂μ.prod μ) ≤
        50000*(2*(Real.log 768+6*Real.log P)-Real.log ε+1)^2*(2-Real.log ε)^2 := by
  intro K μ
  let C := 2*(Real.log 768+6*Real.log P)-Real.log ε
  have hC : 0 ≤ C := by
    have h0 := Real.log_nonneg (by norm_num : (1:ℝ)≤768)
    have h1 := Real.log_nonneg hP
    have h2 := Real.log_nonpos hε.le hε1
    dsimp only [C]
    linarith only [h0,h1,h2]
  have hSubset : Ioi ε ×ˢ Ioi ε ⊆ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) :=
    fun p hp => ⟨hε.trans hp.1,hε.trans hp.2⟩
  have hContinuous : ContinuousOn K (Ioi ε ×ˢ Ioi ε) :=
    (continuousOn_dysonSteepPolePairKernel x ht hv hMass W Z hWUpper hZUpper hWPhase hZPhase).mono hSubset
  have hNonneg (p : ℝ × ℝ) (_hp : p ∈ Ioi ε ×ˢ Ioi ε) : 0 ≤ K p := by
    dsimp only [K,dysonSteepPolePairKernel]
    positivity
  have hBound (p : ℝ × ℝ) (hp : p ∈ Ioi ε ×ˢ Ioi ε) :
      K p ≤ 16*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+(C+11*(p.1+p.2))^2) :=
    dyson_global_steep_pole_pair_cutoff_majorant x ht hv hMass k hHalf hA hX hP hN hT hInvT hAP hE
      W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint hε hε1 p hp
  exact exponentialCutoffPair_integrable_integral_le hε hε1 hC K hContinuous hNonneg hBound

end
end AggarwalHuang
