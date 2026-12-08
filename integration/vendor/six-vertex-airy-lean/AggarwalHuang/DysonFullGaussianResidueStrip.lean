import AggarwalHuang.DysonNativeGaussianResidueStrip
import AggarwalHuang.FourQuadrantsSetIntegral
import AggarwalHuang.GaussianPoleStripSignedArms

/-! # All four native radial arm products of the Gaussian residue correction -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

def tinyCoreFarRadialSetAll (H₁ H₂ P : ℝ) : Set (ℝ × ℝ) :=
  {p | H₁*p.1^2/2 ≤ (P^2)⁻¹/1000 ∧ (P^2)⁻¹ < H₂*p.2^2/2}

theorem dyson_full_radial_gaussian_residue_strip_integrable_log_four {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u₁ v₁ u₂ v₂ A P : ℝ}
    (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (k₁ k₂ : ℕ)
    (hBand₁ : |(finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)).im-
      Real.pi*((k₁:ℝ)+1/2)| ≤ 1/4)
    (hBand₂ : |(finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)).im-
      Real.pi*((k₂:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A)
    (ha : |dysonGraphEdge t x u₁ v₁| ≤ P) (hb : |dysonGraphEdge t x u₂ v₂| ≤ P)
    (hShift : |dysonGraphEdge t x u₁ v₁-dysonGraphEdge t x u₂ v₂| ≤ (10000*P^10)⁻¹)
    (S₁ S₂ : ℝ → ℂ) (hDiff₁ : Differentiable ℝ S₁) (hDiff₂ : Differentiable ℝ S₂)
    (hUpper₁ : ∀ r,0 < (S₁ r).im) (hUpper₂ : ∀ r,0 < (S₂ r).im)
    (hZero₂ : S₂ 0=stieltjesSpectralPoint u₂ v₂)
    (hPhase₁ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (S₁ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+
        ((‖dysonSaddleHessian x u₁ v₁‖*r^2/2:ℝ):ℂ))
    (hPhase₂ : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (S₂ r)=
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+
        ((‖dysonSaddleHessian x u₂ v₂‖*r^2/2:ℝ):ℂ))
    (τ : ℂ → ℂ) (hτ : Measurable τ) (hτBound : ∀ z,‖τ z‖ ≤ 1) (e : Bool) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u₂ v₂)
    let K := gaussianPoleStripKernel F S₁ (deriv S₁) S₂ (deriv S₂) (fun p => τ (S₁ p.1)) e
    let D := tinyCoreFarRadialSetAll ‖dysonSaddleHessian x u₁ v₁‖ ‖dysonSaddleHessian x u₂ v₂‖ P
    IntegrableOn K D ((volume : Measure ℝ).prod volume) ∧
      (∫ p in D,‖K p‖ ∂((volume : Measure ℝ).prod volume)) ≤ 4000000000000000*(Real.log P)^4 := by
  intro F K D
  let H₁ := ‖dysonSaddleHessian x u₁ v₁‖
  let H₂ := ‖dysonSaddleHessian x u₂ v₂‖
  let Dpos := tinyCoreFarRadialSet H₁ H₂ P
  have hD : MeasurableSet D := by
    have hA : Measurable (fun p : ℝ × ℝ => H₁*p.1^2/2) := by fun_prop
    have hB : Measurable (fun p : ℝ × ℝ => H₂*p.2^2/2) := by fun_prop
    exact (measurableSet_le hA measurable_const).inter (measurableSet_lt measurable_const hB)
  have hDpos : MeasurableSet Dpos := by
    change MeasurableSet
      ({p : ℝ × ℝ | 0 < p.1} ∩ ({p | 0 < p.2} ∩
        ({p | H₁*p.1^2/2 ≤ (P^2)⁻¹/1000} ∩ {p | (P^2)⁻¹ < H₂*p.2^2/2})))
    have hA : Measurable (fun p : ℝ × ℝ => H₁*p.1^2/2) := by fun_prop
    have hB : Measurable (fun p : ℝ × ℝ => H₂*p.2^2/2) := by fun_prop
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_le hA measurable_const).inter (measurableSet_lt measurable_const hB)))
  have hDomain : D ∩ (Ioi 0 ×ˢ Ioi 0)=Dpos := by
    ext p
    simp only [D,Dpos,tinyCoreFarRadialSet,tinyCoreFarRadialSetAll,mem_inter_iff,mem_setOf_eq,mem_prod,mem_Ioi]
    tauto
  have hSign (e₁ e₂ : Bool) (p : ℝ × ℝ) :
      (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2) ∈ D ↔ p ∈ D := by
    simp only [D,tinyCoreFarRadialSetAll,mem_setOf_eq,signedPositiveParameter_sq]
  have hS₁ : Measurable S₁ := hDiff₁.continuous.measurable
  have hS₂ : Measurable S₂ := hDiff₂.continuous.measurable
  have hFK : Measurable F := (differentiable_gaussianInverseHeatIntegrand _ _ _).continuous.measurable
  have hV₁ : Measurable (deriv S₁) := measurable_deriv S₁
  have hV₂ : Measurable (deriv S₂) := measurable_deriv S₂
  have hKM : Measurable K := by
    change Measurable (fun p : ℝ × ℝ => τ (S₁ p.1)*deriv S₁ p.1*poleStripReflection e (deriv S₂ p.2)*
      (F (S₁ p.1)/F (poleStripReflection e (S₂ p.2)))/(S₁ p.1-poleStripReflection e (S₂ p.2))^2)
    cases e <;> simp only [poleStripReflection,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  have hPositive (e₁ e₂ : Bool) :
      IntegrableOn (fun p : ℝ × ℝ => K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
        (D ∩ (Ioi 0 ×ˢ Ioi 0)) (volume.prod volume) ∧
      (∫ p in D ∩ (Ioi 0 ×ˢ Ioi 0),
        ‖K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖ ∂volume.prod volume) ≤
          1000000000000000*(Real.log P)^4 := by
    let T₁ := fun r => S₁ (signedPositiveParameter e₁ r)
    let T₂ := fun r => S₂ (signedPositiveParameter e₂ r)
    have hDiffT₁ : Differentiable ℝ T₁ := by
      dsimp only [T₁,signedPositiveParameter]
      exact hDiff₁.comp (differentiable_id.const_mul (if e₁ then (1:ℝ) else -1))
    have hDiffT₂ : Differentiable ℝ T₂ := by
      dsimp only [T₂,signedPositiveParameter]
      exact hDiff₂.comp (differentiable_id.const_mul (if e₂ then (1:ℝ) else -1))
    have hPhaseT₁ (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (T₁ r)=
        finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x (stieltjesSpectralPoint u₁ v₁)+((H₁*r^2/2:ℝ):ℂ) := by
      simpa only [T₁,signedPositiveParameter_sq] using hPhase₁ (signedPositiveParameter e₁ r)
    have hPhaseT₂ (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (T₂ r)=
        finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x (stieltjesSpectralPoint u₂ v₂)+((H₂*r^2/2:ℝ):ℂ) := by
      simpa only [T₂,signedPositiveParameter_sq] using hPhase₂ (signedPositiveParameter e₂ r)
    have hZeroT₂ : T₂ 0=stieltjesSpectralPoint u₂ v₂ := by simp only [T₂,signedPositiveParameter,mul_zero,hZero₂]
    let N := gaussianPoleStripKernel F T₁ (deriv T₁) T₂ (deriv T₂) (fun p => τ (T₁ p.1)) e
    have hN := dyson_positive_radial_gaussian_residue_strip_integrable_log_four x ht hv₁ hv₂ hMass₁ hMass₂
      k₁ k₂ hBand₁ hBand₂ hP hN hT hInv hA hAP hX ha hb hShift T₁ T₂ hDiffT₁ hDiffT₂
      (fun _ => hUpper₁ _) (fun _ => hUpper₂ _) hZeroT₂ hPhaseT₁ hPhaseT₂ τ hτ hτBound e
    let c : ℂ := (((if e₁ then (1:ℝ) else -1)*(if e₂ then (1:ℝ) else -1):ℝ):ℂ)
    have hCN : ‖c‖=1 := by cases e₁ <;> cases e₂ <;> norm_num [c]
    have hNorm (p : ℝ × ℝ) :
        ‖K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)‖=‖N p‖ := by
      have hEq : N p=c*K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2) :=
        gaussianPoleStripKernel_signed_arms F S₁ S₂ hDiff₁ hDiff₂ τ e e₁ e₂ p
      exact (congrArg norm hEq).trans (by rw [norm_mul,hCN,one_mul]) |>.symm
    have hMap : Measurable (fun p : ℝ × ℝ => (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2)) := by
      dsimp only [signedPositiveParameter]
      fun_prop
    have hM : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
        (((volume : Measure ℝ).prod volume).restrict Dpos) := (hKM.comp hMap).aestronglyMeasurable
    have hI : IntegrableOn (fun p : ℝ × ℝ => K (signedPositiveParameter e₁ p.1,signedPositiveParameter e₂ p.2))
        Dpos (volume.prod volume) := hN.1.norm.mono' hM (ae_of_all _ fun p => (hNorm p).le)
    rw [hDomain]
    exact ⟨hI,(integral_congr_ae (ae_of_all _ hNorm)).trans_le hN.2⟩
  have h := four_quadrants_set_integrable_integral_norm_le hD K hSign hPositive
  refine ⟨h.1,?_⟩
  convert h.2 using 1; ring

end
end AggarwalHuang
