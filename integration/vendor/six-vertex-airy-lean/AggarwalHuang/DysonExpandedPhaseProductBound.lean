import AggarwalHuang.DysonExpandedDescentPhaseIntegral
import AggarwalHuang.DysonDescentPhaseOuterProduct

/-! # The normalized product of the two whole descent phase expansions -/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section

def dysonExpandedPhaseOuterProduct {n : ℕ} (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (WA WB : Bool → C(Ioi (0:ℝ),ℂ)) (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (f₁ f₂ : Bool) (p : ℝ×ℝ) : ℂ :=
  let z₁ := positiveCurveExtension Z₁ (stieltjesSpectralPoint u₂ v₂) p.1
  let z₂ := positiveCurveExtension Z₂ (stieltjesSpectralPoint u₁ v₁) p.2
  dysonAscentPhasePairFactor x t u₁ v₁ u₂ v₂ Z₁ Z₂ f₁ f₂ p*
    dysonExpandedDescentTwoPolePhaseIntegral x t u₁ v₁ (WA false) (WA true) z₁ z₂ f₁ f₂*
    dysonExpandedDescentTwoPolePhaseIntegral x t u₂ v₂ (WB false) (WB true) z₁ z₂ f₁ f₂

set_option maxHeartbeats 1000000 in
theorem dyson_expanded_phase_outer_product_integrable_integral_norm_le {n : ℕ}
    (x : Fin n → ℝ) (t u₁ v₁ u₂ v₂ : ℝ)
    (WA WB : Bool → C(Ioi (0:ℝ),ℂ)) (Z₁ Z₂ : C(Ioi (0:ℝ),ℂ))
    (hWU₁ : ∀ l q,0 < (WA l q).im) (hWU₂ : ∀ l q,0 < (WB l q).im)
    (hZU₁ : ∀ q,0 < (Z₁ q).im) (hZU₂ : ∀ q,0 < (Z₂ q).im)
    (f₁ f₂ : Bool) {L : ℝ}
    (hCycles : ∀ i j : Bool×Bool,
      let μ := (volume : Measure ℝ).restrict (Ioi 0)
      let F := dysonSignedSteepPhaseCycle x t (dysonGraphEdge t x u₁ v₁) (dysonGraphEdge t x u₂ v₂)
        (WA i.1) (WB j.1) Z₁ Z₂ (stieltjesSpectralPoint u₁ v₁) (stieltjesSpectralPoint u₂ v₂) i.2 j.2 f₁ f₂
      Integrable F ((μ.prod μ).prod (μ.prod μ)) ∧
        (∫ p,‖F p‖ ∂(μ.prod μ).prod (μ.prod μ)) ≤ L) :
    Integrable (dysonExpandedPhaseOuterProduct x t u₁ v₁ u₂ v₂ WA WB Z₁ Z₂ f₁ f₂)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ∧
    (∫ p,‖dysonExpandedPhaseOuterProduct x t u₁ v₁ u₂ v₂ WA WB Z₁ Z₂ f₁ f₂ p‖
      ∂((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ≤ 16*L := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F := fun (ij : (Bool×Bool)×(Bool×Bool)) p =>
    (dysonDescentPhaseSheetCoefficient ij.1*dysonDescentPhaseSheetCoefficient ij.2)*
      dysonDescentPhaseOuterProduct x t u₁ v₁ u₂ v₂ (WA ij.1.1) (WB ij.2.1) Z₁ Z₂
        ij.1.2 ij.2.2 f₁ f₂ p
  have hNorm (ij : (Bool×Bool)×(Bool×Bool)) (p : ℝ×ℝ) : ‖F ij p‖=
      ‖dysonDescentPhaseOuterProduct x t u₁ v₁ u₂ v₂ (WA ij.1.1) (WB ij.2.1) Z₁ Z₂
        ij.1.2 ij.2.2 f₁ f₂ p‖ := by
    simp only [F,norm_mul,dysonDescentPhaseSheetCoefficient_norm,one_mul]
  have hI (ij : (Bool×Bool)×(Bool×Bool)) : Integrable (F ij) (μ.prod μ) := by
    have h := dyson_descent_phase_outer_product_integrable_integral_norm_le x t u₁ v₁ u₂ v₂
      (WA ij.1.1) (WB ij.2.1) Z₁ Z₂ (hWU₁ _) (hWU₂ _) hZU₁ hZU₂ ij.1.2 ij.2.2 f₁ f₂ (hCycles ij.1 ij.2).1
    exact h.1.const_mul _
  have hB (ij : (Bool×Bool)×(Bool×Bool)) : (∫ p,‖F ij p‖ ∂μ.prod μ) ≤ L := by
    simp_rw [hNorm]
    exact (dyson_descent_phase_outer_product_integrable_integral_norm_le x t u₁ v₁ u₂ v₂
      (WA ij.1.1) (WB ij.2.1) Z₁ Z₂ (hWU₁ _) (hWU₂ _) hZU₁ hZU₂ ij.1.2 ij.2.2 f₁ f₂
      (hCycles ij.1 ij.2).1).2.1.trans (hCycles ij.1 ij.2).2
  have hSelect (W : Bool → C(Ioi (0:ℝ),ℂ)) (l : Bool) :
      dysonDescentPhaseSheet (W false) (W true) l=W l := by cases l <;> rfl
  have hEq (p : ℝ×ℝ) : dysonExpandedPhaseOuterProduct x t u₁ v₁ u₂ v₂ WA WB Z₁ Z₂ f₁ f₂ p=
      ∑ ij : (Bool×Bool)×(Bool×Bool),F ij p := by
    unfold dysonExpandedPhaseOuterProduct dysonExpandedDescentTwoPolePhaseIntegral
    simp_rw [integral_const_mul,hSelect]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [F,dysonDescentPhaseOuterProduct]
    ring
  have hSumI : Integrable (fun p => ∑ ij : (Bool×Bool)×(Bool×Bool),F ij p) (μ.prod μ) :=
    integrable_finsetSum _ (fun ij _ => hI ij)
  have hNormI : Integrable (fun p => ∑ ij : (Bool×Bool)×(Bool×Bool),‖F ij p‖) (μ.prod μ) :=
    integrable_finsetSum _ (fun ij _ => (hI ij).norm)
  refine ⟨?_,?_⟩
  · have hFunEq : dysonExpandedPhaseOuterProduct x t u₁ v₁ u₂ v₂ WA WB Z₁ Z₂ f₁ f₂=
        (fun p => ∑ ij : (Bool×Bool)×(Bool×Bool),F ij p) := funext hEq
    rw [hFunEq]
    exact hSumI
  calc
    _=(∫ p,‖∑ ij : (Bool×Bool)×(Bool×Bool),F ij p‖ ∂μ.prod μ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p => congrArg norm (hEq p))
    _≤∫ p,(∑ ij : (Bool×Bool)×(Bool×Bool),‖F ij p‖) ∂μ.prod μ :=
      integral_mono hSumI.norm hNormI (fun p => norm_sum_le _ _)
    _=(∑ ij : (Bool×Bool)×(Bool×Bool),∫ p,‖F ij p‖ ∂μ.prod μ) :=
      integral_finsetSum _ (fun ij _ => (hI ij).norm)
    _≤∑ _ij : (Bool×Bool)×(Bool×Bool),L := Finset.sum_le_sum fun ij _ => hB ij
    _=16*L := by norm_num

end
end AggarwalHuang
