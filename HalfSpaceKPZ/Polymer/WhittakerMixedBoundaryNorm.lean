module

public import HalfSpaceKPZ.Polymer.WhittakerBoundaryDomination
import Mathlib.MeasureTheory.Integral.Pi

/-! # Bounds for the integrands in the right boundary rank reduction -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The inner same-width step on the unnormalized right profile. -/
@[expose] def whittakerRightBoundaryInner (n : ℕ) (a : ℂ) (r : ℝ) (v : Fin (n+1) → ℝ) : ℂ :=
  ∫ w : Fin (n+1) → ℝ, whittakerBaxterKernel 0 (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
    whittakerRightTrapezoidProfile n a r w

theorem whittakerBaxterKernel_move_character {n : ℕ} (a : ℂ) (v w : Fin n → ℝ) :
    whittakerBaxterKernel 0 (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
      whittakerLogCharacter a w =
        whittakerLogCharacter a v *
          whittakerBaxterKernel a (whittakerLogCoordinates v) (whittakerLogCoordinates w) := by
  simp only [whittakerLogCharacter,whittakerBaxterKernel,whittakerLogCoordinates,Real.log_exp,
    Complex.ofReal_sub,zero_mul,zero_sub,← Complex.exp_add]
  congr 1
  ring

theorem whittakerGiventalLink_move_character {n : ℕ} (a : ℂ)
    (x : Fin (n+1) → ℝ) (v : Fin n → ℝ) :
    whittakerGiventalLink a (whittakerLogCoordinates x) (whittakerLogCoordinates v) *
      whittakerLogCharacter a v =
        whittakerLogCharacter a x *
          whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates v) := by
  simp only [whittakerLogCharacter,whittakerGiventalLink,whittakerLogCoordinates,Real.log_exp,
    Complex.ofReal_sub,zero_mul,zero_sub,← Complex.exp_add]
  congr 1
  ring

theorem measurable_whittakerRightBoundaryInner (n : ℕ) (a : ℂ) (r : ℝ) :
    Measurable (whittakerRightBoundaryInner n a r) := by
  let Y := Fin (n+1) → ℝ
  have mC : Continuous (whittakerLogCharacter (n := n+1) a) := by
    unfold whittakerLogCharacter
    fun_prop
  have mR : Measurable (whittakerRightTrapezoidProfile n a r) := by
    have hr := mC.measurable.mul (measurable_whittakerNormalizedRightBoundary n a r)
    change Measurable (fun x : Y ↦ whittakerLogCharacter a x * whittakerNormalizedRightBoundary n a r x) at hr
    have hEq := funext (whittakerRightTrapezoidProfile_eq_character n a r)
    rwa [hEq]
  have hF : Measurable (fun p : Y × Y ↦ whittakerBaxterKernel 0
      (whittakerLogCoordinates p.1) (whittakerLogCoordinates p.2)*whittakerRightTrapezoidProfile n a r p.2) :=
    (continuous_whittakerBaxterKernel_logs 0).measurable.mul (mR.comp measurable_snd)
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem exists_norm_whittakerRightBoundaryInner_le (n : ℕ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin (n+1) → ℝ,
      ‖whittakerRightBoundaryInner n (a:ℂ) r v‖ ≤
        C*‖whittakerLogCharacter (a:ℂ) v‖*
          ‖grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -v i)‖ := by
  obtain ⟨C,hC,hB⟩ := exists_norm_whittakerNormalizedRightBoundary_le n ha hr
  let D := C*(Real.Gamma a)^(n+1)
  have hD : 0 ≤ D := by unfold D; positivity [Real.Gamma_pos_of_pos ha]
  refine ⟨D,hD,?_⟩
  intro v
  let W (w : Fin (n+1) → ℝ) := grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -w i)
  let Q (w : Fin (n+1) → ℝ) :=
    whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates v) (whittakerLogCoordinates w)
  let S := whittakerNormalizedRightBoundary n (a:ℂ) r
  have hEq : whittakerRightBoundaryInner n (a:ℂ) r v =
      whittakerLogCharacter (a:ℂ) v * ∫ w : Fin (n+1) → ℝ, Q w*S w := by
    unfold whittakerRightBoundaryInner
    simp_rw [whittakerRightTrapezoidProfile_eq_character]
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun w ↦ ?_
    change whittakerBaxterKernel 0 (whittakerLogCoordinates v) (whittakerLogCoordinates w) *
        (whittakerLogCharacter (a:ℂ) w*S w) = whittakerLogCharacter (a:ℂ) v*(Q w*S w)
    rw [← mul_assoc,whittakerBaxterKernel_move_character]
    unfold Q
    ring
  rw [hEq,norm_mul,mul_comm D,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  obtain ⟨hI,hF⟩ := norm_grskWhittaker_regularLink_eq a v ha
  refine (norm_integral_le_of_norm_le (hI.norm.const_mul C)
    (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
  · change ‖Q w*S w‖ ≤ C*‖Q w*W w‖
    have hTerminal : C*‖whittakerTerminalLaplace r (whittakerLogCoordinates w)‖ ≤ C := by
      have ht := mul_le_mul_of_nonneg_left (norm_whittakerTerminalLaplace_le_one w hr) hC
      simpa only [mul_one] using ht
    have hB' : ‖S w‖ ≤ C*‖W w‖ :=
      (hB w).trans (mul_le_mul_of_nonneg_right hTerminal (norm_nonneg _))
    simp only [norm_mul]
    simpa only [mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left hB' (norm_nonneg (Q w))
  · rw [integral_const_mul,hF]
    unfold D
    ring

theorem integrable_norm_GiventalLink_mul_rightBoundaryInner (n : ℕ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin (n+2) → ℝ,
      Integrable (fun w : Fin (n+1) → ℝ ↦ ‖whittakerGiventalLink (a:ℂ)
        (whittakerLogCoordinates x) (whittakerLogCoordinates w)*whittakerRightBoundaryInner n (a:ℂ) r w‖) ∧
      (∫ w : Fin (n+1) → ℝ, ‖whittakerGiventalLink (a:ℂ)
        (whittakerLogCoordinates x) (whittakerLogCoordinates w)*whittakerRightBoundaryInner n (a:ℂ) r w‖) ≤
          C*‖whittakerLogCharacter (a:ℂ) x‖*
            ‖grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -x i)‖ := by
  obtain ⟨C,hC,hC'⟩ := exists_norm_whittakerRightBoundaryInner_le n ha hr
  refine ⟨C,hC,?_⟩
  intro x
  let W (w : Fin (n+1) → ℝ) := grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -w i)
  let L (w : Fin (n+1) → ℝ) :=
    whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates w)
  let La (w : Fin (n+1) → ℝ) :=
    whittakerGiventalLink (a:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates w)
  let H := whittakerRightBoundaryInner n (a:ℂ) r
  have hM : Measurable (fun w ↦ ‖La w*H w‖) := by
    have hLa : Continuous La :=
      (continuous_whittakerGiventalLink_logs (n := n+1) (a:ℂ)).comp (continuous_const.prodMk continuous_id)
    exact (hLa.measurable.mul (measurable_whittakerRightBoundaryInner n _ _)).norm
  have hEnv (w : Fin (n+1) → ℝ) :
      ‖La w*H w‖ ≤ (C*‖whittakerLogCharacter (a:ℂ) x‖)*‖L w*W w‖ := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hC' w) (norm_nonneg _)).trans_eq ?_
    change ‖La w‖*(C*‖whittakerLogCharacter (a:ℂ) w‖*‖W w‖) = _
    have hLnorm : ‖La w‖*‖whittakerLogCharacter (a:ℂ) w‖ =
        ‖whittakerLogCharacter (a:ℂ) x‖*‖L w‖ := by
      rw [← norm_mul,← norm_mul]
      exact congrArg norm (whittakerGiventalLink_move_character _ x w)
    rw [norm_mul,show ‖La w‖*(C*‖whittakerLogCharacter (a:ℂ) w‖*‖W w‖) =
      C*(‖La w‖*‖whittakerLogCharacter (a:ℂ) w‖)*‖W w‖ by ring,hLnorm]
    ring
  obtain ⟨hI,hEq⟩ := norm_grskWhittaker_rankLink_eq x
  have hI' : Integrable (fun w : Fin (n+1) → ℝ ↦ (C*‖whittakerLogCharacter (a:ℂ) x‖)*‖L w*W w‖) :=
    hI.norm.const_mul (C*‖whittakerLogCharacter (a:ℂ) x‖)
  have hN : Integrable (fun w : Fin (n+1) → ℝ ↦ ‖La w*H w‖) := by
    refine hI'.mono' hM.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hEnv w
  refine ⟨hN,(integral_mono hN hI' hEnv).trans_eq ?_⟩
  rw [integral_const_mul]
  exact congrArg (fun z : ℝ ↦ C*‖whittakerLogCharacter (a:ℂ) x‖*z) hEq

theorem integrable_whittakerBaxterKernel_shared_input {n : ℕ} (p q : ℂ)
    (hpq : 0 < (p+q).re) (z y : Fin n → ℝ) :
    Integrable (fun w : Fin n → ℝ ↦ whittakerBaxterKernel p
      (whittakerLogCoordinates w) (whittakerLogCoordinates z) *
      whittakerBaxterKernel q (whittakerLogCoordinates w) (whittakerLogCoordinates y)) := by
  let C := exp (p.re*(∑ i, z i)+q.re*(∑ i, y i))
  let B (i : Fin n) (t : ℝ) := ‖complexScaledLogInverseGammaWeight (p+q) (exp (z i)) t‖
  let Q (a : ℂ) (w v : Fin n → ℝ) :=
    whittakerBaxterKernel a (whittakerLogCoordinates w) (whittakerLogCoordinates v)
  have hI (i : Fin n) : Integrable (B i) :=
    (integrable_complexScaledLogInverseGammaWeight hpq (exp_pos _)).norm
  have hQ (a : ℂ) (v : Fin n → ℝ) : Continuous (fun w : Fin n → ℝ ↦ Q a w v) :=
    (continuous_whittakerBaxterKernel_logs a).comp (continuous_id.prodMk continuous_const)
  refine ((Integrable.fintype_prod hI).const_mul C).mono'
    ((hQ p z).mul (hQ q y)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  simp only [norm_mul,whittakerBaxterKernel,whittakerLogCoordinates,Real.log_exp,
    Complex.norm_exp,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    B,complexScaledLogInverseGammaWeight,← exp_sum,← exp_add,C]
  apply exp_le_exp.mpr
  have h₁ : (0:ℝ) ≤ ∑ i : Fin n, (if i.val = 0 then 0 else exp (w i)/exp (z (previousIndex i))) :=
    sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  have h₂ : (0:ℝ) ≤ ∑ i : Fin n, (exp (y i)/exp (w i)+
      if i.val = 0 then 0 else exp (w i)/exp (y (previousIndex i))) :=
    sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  simp only [div_eq_mul_inv,← Real.exp_neg] at h₁ h₂
  rw [Finset.sum_add_distrib] at h₂
  simp only [Complex.neg_re,Complex.add_re,Complex.ofReal_re,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,div_eq_mul_inv,← Real.exp_neg,Real.exp_add]
  nlinarith only [h₁,h₂]

theorem integrable_whittakerBaxterKernel_shared_output_terminal {n : ℕ} (p q : ℂ)
    (hpq : 0 < (p+q).re) (z y : Fin (n+1) → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun w : Fin (n+1) → ℝ ↦ whittakerTerminalLaplace r (whittakerLogCoordinates w) *
      whittakerBaxterKernel p (whittakerLogCoordinates z) (whittakerLogCoordinates w) *
      whittakerBaxterKernel q (whittakerLogCoordinates y) (whittakerLogCoordinates w)) := by
  let X := Fin (n+1) → ℝ
  let E := whittakerLogReflectEquiv (n+1)
  let F (w : X) := whittakerBaxterKernel p (whittakerLogCoordinates z) (whittakerLogCoordinates w) *
    whittakerBaxterKernel q (whittakerLogCoordinates y) (whittakerLogCoordinates w)
  have hRef : (F ∘ E) = (fun w : X ↦
      whittakerBaxterKernel p (whittakerLogCoordinates w) (whittakerLogCoordinates (whittakerLogReflect z)) *
        whittakerBaxterKernel q (whittakerLogCoordinates w) (whittakerLogCoordinates (whittakerLogReflect y))) := by
    funext w
    have hR (v : X) : whittakerLogReflect (whittakerLogReflect v) = v := by
      funext i
      simp only [whittakerLogReflect,Fin.rev_rev,neg_neg]
    change F (E w) = _
    unfold F
    rw [whittakerLogReflectEquiv_apply,← whittakerBaxterKernel_log_reflect p w (whittakerLogReflect z),
      ← whittakerBaxterKernel_log_reflect q w (whittakerLogReflect y),hR,hR]
  have hF : Integrable F :=
    ((measurePreserving_whittakerLogReflectEquiv (n+1)).integrable_comp_emb E.measurableEmbedding).mp
      (by rw [hRef]; exact integrable_whittakerBaxterKernel_shared_input p q hpq _ _)
  simp only [mul_assoc]
  exact hF.bdd_mul (continuous_whittakerTerminalLaplace_logs r).aestronglyMeasurable
    (ae_of_all _ (fun w ↦ norm_whittakerTerminalLaplace_le_one w hr))

end HalfSpaceKPZ.Polymer
