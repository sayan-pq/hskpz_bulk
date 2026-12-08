import AggarwalHuang.DysonMixedSteepPolePairContinuity
import AggarwalHuang.ExponentialCutoffMixedPairMajorant

/-!
# Integrating actual mixed-observation pole pairs after phase separation

The precise cross-phase gaps and logarithmic ratio bound are retained as
geometric hypotheses. All inverse charts, gradients, measurability and
improper product integration are discharged by the proved lemmas.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem dyson_mixed_steep_pole_pair_cutoff_integrable_integral_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ε C : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hC : 0 ≤ C)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hCross₁ : ∀ q r : Ioi (0:ℝ),ε < q.val → ε < r.val → q.val/2 ≤
      ‖finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)-finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (Z r)‖)
    (hCross₂ : ∀ q r : Ioi (0:ℝ),ε < q.val → ε < r.val → r.val/2 ≤
      ‖finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)-finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (W q)‖)
    (hLog : ∀ q r : Ioi (0:ℝ),ε < q.val → ε < r.val →
      Real.log (‖W q-conj (Z r)‖/‖W q-Z r‖) ≤ C+11*(q.val+r.val)) :
    let K := dysonMixedSteepPolePairKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*K p) (μ.prod μ) ∧
      (∫ p : ℝ × ℝ,Real.exp (-p.1-p.2)*K p ∂μ.prod μ) ≤
        200000*(C+1)^2*(2-Real.log ε)^2 := by
  intro K μ
  have hNe (q r : Ioi (0:ℝ)) (hq : ε < q.val) (hr : ε < r.val) : W q ≠ Z r := by
    intro he
    have h := hCross₁ q r hq hr
    rw [he,sub_self,norm_zero] at h
    have hq0 : 0 < q.val := q.prop
    linarith only [h,hq0]
  have hContinuous : ContinuousOn K (Ioi ε ×ˢ Ioi ε) :=
    continuousOn_dysonMixedSteepPolePairKernel x ht hv₁ hv₂ hMass₁ hMass₂ hε
      W Z hWUpper hZUpper hWPhase hZPhase hNe
  have hNonneg (p : ℝ × ℝ) (_hp : p ∈ Ioi ε ×ˢ Ioi ε) : 0 ≤ K p := by
    dsimp only [K,dysonMixedSteepPolePairKernel]
    positivity
  have hBound (p : ℝ × ℝ) (hp : p ∈ Ioi ε ×ˢ Ioi ε) :
      K p ≤ 64*(1+p.1⁻¹)*(1+p.2⁻¹)*(1+(C+11*(p.1+p.2))^2) := by
    let q : Ioi (0:ℝ) := ⟨p.1,hε.trans hp.1⟩
    let r : Ioi (0:ℝ) := ⟨p.2,hε.trans hp.2⟩
    have hPoint := dyson_mixed_steep_pole_pair_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      q.prop r.prop (hWUpper q) (hZUpper r) hBand₁ hBand₂ (hWPhase q) (hZPhase r)
      (hCross₁ q r hp.1 hp.2) (hCross₂ q r hp.1 hp.2)
    have hD : 0 < ‖W q-Z r‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hNe q r hp.1 hp.2))
    have hLNonneg : 0 ≤ Real.log (‖W q-conj (Z r)‖/‖W q-Z r‖) := by
      apply Real.log_nonneg
      apply (le_div_iff₀ hD).mpr
      simpa only [one_mul] using (norm_sub_lt_norm_sub_conj_of_im_pos (hWUpper q) (hZUpper r)).le
    have hL := hLog q r hp.1 hp.2
    have hSq := (sq_le_sq₀ hLNonneg (hLNonneg.trans hL)).mpr hL
    have hFactor : 0 ≤ 64*(1+p.1⁻¹)*(1+p.2⁻¹) := by
      have hq : 0 < p.1 := q.prop
      have hr : 0 < p.2 := r.prop
      positivity
    have hCompare := mul_le_mul_of_nonneg_left (add_le_add_right hSq 1) hFactor
    have hK : K p=‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x) (W q))⁻¹‖*
        ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x) (Z r))⁻¹‖/‖W q-Z r‖^2 := by
      dsimp only [K,dysonMixedSteepPolePairKernel]
      rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop]
    rw [hK]
    exact hPoint.trans hCompare
  exact exponentialCutoffMixedPair_integrable_integral_le hε hε1 hC K hContinuous hNonneg hBound

end
end AggarwalHuang
