import AggarwalHuang.DysonMixedSteepPolePair
import AggarwalHuang.DysonSteepPolePairContinuity

/-!
# Continuity of mixed-observation pole pairs on separated phase regions
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

def dysonMixedSteepPolePairKernel {n : ℕ} (x : Fin n → ℝ) (t E₁ E₂ : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s₁ s₂ : ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖(deriv (finiteDysonPhase t E₁ x) (positiveCurveExtension W s₁ p.1))⁻¹‖*
    ‖(deriv (finiteDysonPhase t E₂ x) (positiveCurveExtension Z s₂ p.2))⁻¹‖/
      ‖positiveCurveExtension W s₁ p.1-positiveCurveExtension Z s₂ p.2‖^2

theorem continuousOn_dysonMixedSteepPolePairKernel {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ ε : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hε : 0 < ε) (W Z : C(Ioi (0:ℝ),ℂ))
    (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+(r.val:ℂ))
    (hNe : ∀ q r : Ioi (0:ℝ),ε < q.val → ε < r.val → W q ≠ Z r) :
    ContinuousOn (dysonMixedSteepPolePairKernel x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
      W Z (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂)) (Ioi ε ×ˢ Ioi ε) := by
  let F₁ := finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x
  let F₂ := finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x
  let s₁ := stieltjesSpectralPoint u₁ v₁
  let s₂ := stieltjesSpectralPoint u₂ v₂
  let S := Ioi ε ×ˢ Ioi ε
  let w (p : ℝ × ℝ) := positiveCurveExtension W s₁ p.1
  let z (p : ℝ × ℝ) := positiveCurveExtension Z s₂ p.2
  have hWC : ContinuousOn w S := (continuousOn_positiveCurveExtension_Ioi W s₁).comp
    continuous_fst.continuousOn (fun _ hp => hε.trans hp.1)
  have hZC : ContinuousOn z S := (continuousOn_positiveCurveExtension_Ioi Z s₂).comp
    continuous_snd.continuousOn (fun _ hp => hε.trans hp.2)
  have hWU (p : ℝ × ℝ) (hp : p ∈ S) : 0 < (w p).im := by
    dsimp only [w]
    rw [positiveCurveExtension_of_pos W s₁ (hε.trans hp.1)]
    exact hWUpper _
  have hZU (p : ℝ × ℝ) (hp : p ∈ S) : 0 < (z p).im := by
    dsimp only [z]
    rw [positiveCurveExtension_of_pos Z s₂ (hε.trans hp.2)]
    exact hZUpper _
  have hWS (p : ℝ × ℝ) (hp : p ∈ S) : w p ≠ s₁ := by
    dsimp only [w]
    rw [positiveCurveExtension_of_pos W s₁ (hε.trans hp.1)]
    intro he
    have h := hWPhase ⟨p.1,hε.trans hp.1⟩
    rw [he] at h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.ofReal_re] at hr
    have hp0 : 0 < p.1 := hε.trans hp.1
    linarith only [hr,hp0]
  have hZS (p : ℝ × ℝ) (hp : p ∈ S) : z p ≠ s₂ := by
    dsimp only [z]
    rw [positiveCurveExtension_of_pos Z s₂ (hε.trans hp.2)]
    intro he
    have h := hZPhase ⟨p.2,hε.trans hp.2⟩
    rw [he] at h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re] at hr
    have hp0 : 0 < p.2 := hε.trans hp.2
    linarith only [hr,hp0]
  have hWDeriv : ContinuousOn (fun p => (deriv F₁ (w p))⁻¹) S :=
    ((continuousOn_deriv_finiteDysonPhase_upper x ht _).comp hWC hWU).inv₀
      (fun p hp => deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv₁ hMass₁ (hWU p hp) (hWS p hp))
  have hZDeriv : ContinuousOn (fun p => (deriv F₂ (z p))⁻¹) S :=
    ((continuousOn_deriv_finiteDysonPhase_upper x ht _).comp hZC hZU).inv₀
      (fun p hp => deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv₂ hMass₂ (hZU p hp) (hZS p hp))
  have hDistinct (p : ℝ × ℝ) (hp : p ∈ S) : w p-z p ≠ 0 := by
    dsimp only [w,z]
    rw [positiveCurveExtension_of_pos W s₁ (hε.trans hp.1),positiveCurveExtension_of_pos Z s₂ (hε.trans hp.2)]
    exact sub_ne_zero.mpr (hNe _ _ hp.1 hp.2)
  exact (hWDeriv.norm.mul hZDeriv.norm).div ((hWC.sub hZC).norm.pow 2)
    (fun p hp => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hDistinct p hp)))

end
end AggarwalHuang
