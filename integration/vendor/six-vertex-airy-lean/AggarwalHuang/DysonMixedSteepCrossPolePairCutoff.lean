import AggarwalHuang.DysonMixedSteepCrossPolePair
import AggarwalHuang.DysonSteepPhaseCycle
import AggarwalHuang.ExponentialCutoffInverseMoment

/-!
# A logarithmic-square integral bound for actual conjugate pole pairs
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

def dysonMixedSteepCrossPolePairKernel {n : ℕ} (x : Fin n → ℝ) (t E₁ E₂ : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ : ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖(deriv (finiteDysonPhase t E₁ x) (positiveCurveExtension W s₁ p.1))⁻¹‖*
    ‖(deriv (finiteDysonPhase t E₂ x) (positiveCurveExtension Z s₂ p.2))⁻¹‖/
      ‖positiveCurveExtension W s₁ p.1-conj (positiveCurveExtension Z s₂ p.2)‖^2

theorem measurable_dysonMixedSteepCrossPolePairKernel {n : ℕ}
    (x : Fin n → ℝ) (t E₁ E₂ : ℝ) (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ : ℂ) :
    Measurable (dysonMixedSteepCrossPolePairKernel x t E₁ E₂ W Z s₁ s₂) := by
  have hW : Measurable (fun p : ℝ × ℝ => positiveCurveExtension W s₁ p.1) :=
    (measurable_positiveComplexCurveExtension W s₁).comp measurable_fst
  have hZ : Measurable (fun p : ℝ × ℝ => positiveCurveExtension Z s₂ p.2) :=
    (measurable_positiveComplexCurveExtension Z s₂).comp measurable_snd
  have hA := ((measurable_deriv (finiteDysonPhase t E₁ x)).comp hW).inv.norm
  have hB := ((measurable_deriv (finiteDysonPhase t E₂ x)).comp hZ).inv.norm
  exact (hA.mul hB).div ((hW.sub ((continuous_star.measurable).comp hZ)).norm.pow_const 2)

theorem dyson_mixed_steep_cross_pole_pair_cutoff_integrable_integral_le {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ε : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ)) :
    let K := dysonMixedSteepCrossPolePairKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)
    let μ := (volume : Measure ℝ).restrict (Ioi ε)
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.1-p.2)*K p) (μ.prod μ) ∧
      (∫ p : ℝ × ℝ,Real.exp (-p.1-p.2)*K p ∂μ.prod μ) ≤ 16*(2-Real.log ε)^2 := by
  intro K μ
  let F (p : ℝ × ℝ) := Real.exp (-p.1-p.2)*K p
  let D (p : ℝ × ℝ) := 16*(exponentialCutoffPoleWeight p.1*exponentialCutoffPoleWeight p.2)
  have hw : Integrable exponentialCutoffPoleWeight μ := integrableOn_exponentialCutoffPoleWeight hε
  have hD : Integrable D (μ.prod μ) := (hw.mul_prod hw).const_mul 16
  have hKM : Measurable K := measurable_dysonMixedSteepCrossPolePairKernel x t _ _ W Z _ _
  have hFM : AEStronglyMeasurable F (μ.prod μ) := by
    exact ((Real.measurable_exp.comp (measurable_fst.neg.sub measurable_snd)).mul hKM).aestronglyMeasurable
  have hAe : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ,p ∈ Ioi ε ×ˢ Ioi ε := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  have hN (p : ℝ × ℝ) : 0 ≤ F p := by
    dsimp only [F,K,dysonMixedSteepCrossPolePairKernel]
    positivity
  have hBound (p : ℝ × ℝ) (hp : p ∈ Ioi ε ×ˢ Ioi ε) : F p ≤ D p := by
    let q : Ioi (0:ℝ) := ⟨p.1,hε.trans hp.1⟩
    let r : Ioi (0:ℝ) := ⟨p.2,hε.trans hp.2⟩
    have hPoint := dyson_mixed_steep_cross_pole_pair_le x ht hv₁ hv₂ hMass₁ hMass₂ k₁ k₂
      q.prop r.prop (hWUpper q) (hZUpper r) hBand₁ hBand₂ (hWPhase q) (hZPhase r)
    have hK : K p ≤ 16*(1+p.1⁻¹)*(1+p.2⁻¹) := by
      dsimp only [K,dysonMixedSteepCrossPolePairKernel]
      rw [positiveCurveExtension_of_pos W _ q.prop,positiveCurveExtension_of_pos Z _ r.prop]
      exact hPoint
    calc
      F p ≤ Real.exp (-p.1-p.2)*(16*(1+p.1⁻¹)*(1+p.2⁻¹)) :=
        mul_le_mul_of_nonneg_left hK (Real.exp_nonneg _)
      _ = D p := by
        dsimp only [D,exponentialCutoffPoleWeight]
        rw [show -p.1-p.2= -p.1+(-p.2) by ring,Real.exp_add]
        ring
  have hInt : Integrable F (μ.prod μ) := hD.mono' hFM (hAe.mono fun p hp => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hN p)]
    exact hBound p hp)
  refine ⟨hInt,?_⟩
  have hCompare := integral_mono_ae hInt hD (hAe.mono hBound)
  have hID : (∫ p,D p ∂μ.prod μ)=16*(∫ q,exponentialCutoffPoleWeight q ∂μ)^2 := by
    rw [show D=(fun p : ℝ × ℝ => 16*(exponentialCutoffPoleWeight p.1*exponentialCutoffPoleWeight p.2)) from rfl,
      integral_const_mul,integral_prod_mul exponentialCutoffPoleWeight exponentialCutoffPoleWeight,pow_two]
  have hMoment := integral_exponentialCutoffPoleWeight_le hε hε1
  have hMoment0 : 0 ≤ ∫ q,exponentialCutoffPoleWeight q ∂μ := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => by
      have hq0 : 0 < q := hε.trans hq
      dsimp only [exponentialCutoffPoleWeight]
      positivity)
  have hSquare := (sq_le_sq₀ hMoment0 (hMoment0.trans hMoment)).mpr hMoment
  rw [hID] at hCompare
  nlinarith only [hCompare,hSquare]

end
end AggarwalHuang
