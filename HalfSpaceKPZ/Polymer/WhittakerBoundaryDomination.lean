module

public import HalfSpaceKPZ.Polymer.WhittakerBaxterEigenfunction
import HalfSpaceKPZ.Polymer.WhittakerDiagramReflection
import HalfSpaceKPZ.Polymer.WhittakerPlancherelRankOne

/-! # Domination of the right trapezoid profile by a GL Whittaker weight -/

noncomputable section

public section

open Filter MeasureTheory Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The forward Baxter eigenvalue follows from the adjoint identity by
reversing and reciprocating the positive rows. -/
theorem integral_whittakerForwardBaxter_grskComplexWhittakerIntegral
    (n : ℕ) (p : ℂ) (ν : Fin (n+1) → ℂ) (h : ∀ i, 0 < (p+ν i).re)
    (z : Fin (n+1) → ℝ) :
    Integrable (fun x : Fin (n+1) → ℝ ↦ whittakerBaxterKernel p (whittakerLogCoordinates z)
      (whittakerLogCoordinates x)*grskComplexWhittakerIntegral ν (fun i ↦ -x i)) ∧
    (∫ x : Fin (n+1) → ℝ, whittakerBaxterKernel p (whittakerLogCoordinates z)
      (whittakerLogCoordinates x)*grskComplexWhittakerIntegral ν (fun i ↦ -x i)) =
      (∏ i, Complex.Gamma (p+ν i))*grskComplexWhittakerIntegral ν (fun i ↦ -z i) := by
  let X := Fin (n+1) → ℝ
  let E := whittakerLogReflectEquiv (n+1)
  let F (x : X) := whittakerBaxterKernel p (whittakerLogCoordinates z) (whittakerLogCoordinates x) *
    grskComplexWhittakerIntegral ν (fun i ↦ -x i)
  let G (x : X) := whittakerBaxterKernel p (whittakerLogCoordinates x)
      (whittakerLogCoordinates (whittakerLogReflect z)) *
    grskComplexWhittakerIntegral (fun i ↦ -ν i) (fun i ↦ -x i)
  have hW (x : X) : grskComplexWhittakerIntegral ν (fun i ↦ -whittakerLogReflect x i) =
      grskComplexWhittakerIntegral (fun i ↦ -ν i) (fun i ↦ -x i) :=
    grskComplexWhittakerIntegral_reflect ν (fun i ↦ -x i)
  have hE : MeasurePreserving E volume volume := measurePreserving_whittakerLogReflectEquiv _
  have hR (x : X) : whittakerLogReflect (whittakerLogReflect x) = x := by
    funext i
    simp [whittakerLogReflect]
  have hFG : F ∘ E = G := by
    funext x
    change F (E x) = G x
    unfold F G
    rw [whittakerLogReflectEquiv_apply, hW]
    rw [← whittakerBaxterKernel_log_reflect p x (whittakerLogReflect z),hR]
  obtain ⟨hI,hIG⟩ :=
    integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n p (fun i ↦ -ν i)
      (by simpa only [sub_neg_eq_add] using h) (whittakerLogReflect z)
  change Integrable F ∧ (∫ x : X, F x) = _
  constructor
  · exact (hE.integrable_comp_emb E.measurableEmbedding).mp (by rw [hFG]; exact hI)
  · rw [← hE.integral_comp' F]
    change (∫ x : X, (F ∘ E) x) = _
    rw [hFG]
    have hZ := hW (whittakerLogReflect z)
    rw [hR] at hZ
    simpa only [G,sub_neg_eq_add,hZ] using hIG

theorem integral_norm_eq_norm_integral_of_real_nonneg {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℂ) (h : ∀ x, (‖f x‖:ℂ) = f x) :
    (∫ x, ‖f x‖ ∂μ) = ‖∫ x, f x ∂μ‖ := by
  have hEq : (↑(∫ x, ‖f x‖ ∂μ):ℂ) = ∫ x, f x ∂μ := by
    rw [← integral_complex_ofReal]
    simp_rw [h]
  rw [← hEq,Complex.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]

theorem rank_step_log_integral {n : ℕ} (ν : Fin (n+2) → ℂ)
    (z : Fin (n+2) → ℝ) :
    (∫ y : Fin (n+1) → ℝ, whittakerGiventalLink (ν (Fin.last (n+1)))
      (whittakerLogCoordinates z) (whittakerLogCoordinates y) *
        grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) (fun i ↦ -y i)) =
      grskComplexWhittakerIntegral ν (fun i ↦ -z i) := by
  let Y := Fin (n+1) → ℝ
  let f (e : Y) := whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates z)
    (whittakerLogCoordinates (fun i ↦ -e i))*grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) e
  rw [grskComplexWhittakerIntegral_rank_step_of_finite]
  simp only [neg_neg]
  change _ = ∫ y : Y, f y
  rw [← (Measure.measurePreserving_neg (volume : Measure Y)).integral_comp
    (MeasurableEquiv.neg Y).measurableEmbedding f]
  apply integral_congr_ae
  refine ae_of_all _ fun y ↦ ?_
  change _ = f (-y)
  simp only [f,show -y = fun i ↦ -y i from rfl,neg_neg]

theorem norm_grskWhittaker_regularLink_eq {n : ℕ} (a : ℝ) (z : Fin (n+1) → ℝ) :
    0 < a →
    let f := fun y : Fin (n+1) → ℝ ↦ whittakerBaxterKernel (a:ℂ)
      (whittakerLogCoordinates z) (whittakerLogCoordinates y) *
        grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -y i)
    Integrable f ∧
      (∫ y : Fin (n+1) → ℝ, ‖f y‖) =
        (Real.Gamma a)^(n+1)*‖grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -z i)‖ := by
  intro ha f
  obtain ⟨hI,hEq⟩ := integral_whittakerForwardBaxter_grskComplexWhittakerIntegral n (a:ℂ)
    (fun _ ↦ 0) (fun _ ↦ by simpa only [add_zero,Complex.ofReal_re] using ha) z
  refine ⟨hI,?_⟩
  rw [integral_norm_eq_norm_integral_of_real_nonneg f]
  · change ‖∫ y : Fin (n+1) → ℝ, f y‖ = _
    rw [hEq]
    simp only [add_zero,prod_const,card_univ,Fintype.card_fin,norm_mul,norm_pow,
      Complex.Gamma_ofReal,Complex.norm_of_nonneg (Real.Gamma_pos_of_pos ha).le]
  · intro y
    unfold f
    rw [norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerBaxterKernel,Complex.ofReal_re]
    congr 1
    exact ofReal_norm_grskComplexWhittakerIntegral_real (fun _ ↦ 0) _

theorem continuous_whittakerTerminalLaplace_logs {n : ℕ} (r : ℝ) :
    Continuous (fun x : Fin (n+1) → ℝ ↦ whittakerTerminalLaplace r (whittakerLogCoordinates x)) := by
  unfold whittakerTerminalLaplace whittakerLogCoordinates
  apply Complex.continuous_exp.comp
  apply Complex.continuous_ofReal.comp
  exact continuous_const.div (by fun_prop) (fun _ ↦ exp_ne_zero _)

theorem measurable_whittakerNormalizedRightBoundary (n : ℕ) (a : ℂ) (r : ℝ) :
    Measurable (whittakerNormalizedRightBoundary n a r) := by
  induction n with
  | zero =>
    simpa only [whittakerNormalizedRightBoundary] using
      (continuous_whittakerTerminalLaplace_logs (n := 0) r).measurable
  | succ n ih =>
    let X := Fin (n+2) → ℝ
    let Y := Fin (n+1) → ℝ
    have h₁ : Measurable (fun p : Y × Y ↦ whittakerBaxterKernel a
        (whittakerLogCoordinates p.1) (whittakerLogCoordinates p.2) *
          whittakerNormalizedRightBoundary n a r p.2) :=
      (continuous_whittakerBaxterKernel_logs a).measurable.mul (ih.comp measurable_snd)
    have h₂ : Measurable (fun p : X × Y ↦ whittakerGiventalLink 0
        (whittakerLogCoordinates p.1) (whittakerLogCoordinates p.2) *
          ∫ w : Y, whittakerBaxterKernel a (whittakerLogCoordinates p.2) (whittakerLogCoordinates w) *
            whittakerNormalizedRightBoundary n a r w) :=
      (continuous_whittakerGiventalLink_logs 0).measurable.mul
        (h₁.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_snd)
    let g (x : X) := ∫ y : Y, whittakerGiventalLink 0
      (whittakerLogCoordinates x) (whittakerLogCoordinates y) *
        ∫ w : Y, whittakerBaxterKernel a (whittakerLogCoordinates y) (whittakerLogCoordinates w) *
          whittakerNormalizedRightBoundary n a r w
    have hg : Measurable g := h₂.stronglyMeasurable.integral_prod_right'.measurable
    change Measurable ((fun x : X ↦ whittakerTerminalLaplace r (whittakerLogCoordinates x)) * g)
    exact (continuous_whittakerTerminalLaplace_logs r).measurable.mul hg

theorem norm_grskWhittaker_rankLink_eq {n : ℕ} (z : Fin (n+2) → ℝ) :
    let f := fun y : Fin (n+1) → ℝ ↦ whittakerGiventalLink 0
      (whittakerLogCoordinates z) (whittakerLogCoordinates y) *
        grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -y i)
    Integrable f ∧
      (∫ y : Fin (n+1) → ℝ, ‖f y‖) =
        ‖grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -z i)‖ := by
  intro f
  refine ⟨integrable_whittakerGiventalLink_grskComplexWhittakerIntegral (fun _ ↦ 0) z,?_⟩
  rw [integral_norm_eq_norm_integral_of_real_nonneg f]
  · rw [rank_step_log_integral (fun _ ↦ 0) z]
  · intro y
    unfold f
    rw [norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerGiventalLink,Complex.zero_re,Complex.ofReal_zero]
    congr 1
    exact ofReal_norm_grskComplexWhittakerIntegral_real (fun _ ↦ 0) _

theorem norm_whittakerTerminalLaplace_le_one {n : ℕ}
    (x : Fin (n+1) → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖whittakerTerminalLaplace r (whittakerLogCoordinates x)‖ ≤ 1 := by
  rw [whittakerTerminalLaplace,Complex.norm_exp,Complex.ofReal_re,exp_le_one_iff]
  unfold whittakerLogCoordinates
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (exp_nonneg _)

/-- In the positive Baxter strip the normalized right boundary is
bounded by the terminal Laplace factor times the zero-parameter GL
Whittaker function. -/
theorem exists_norm_whittakerNormalizedRightBoundary_le (n : ℕ) {a r : ℝ}
    (ha : 0 < a) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin (n+1) → ℝ,
      ‖whittakerNormalizedRightBoundary n (a:ℂ) r x‖ ≤
        C*‖whittakerTerminalLaplace r (whittakerLogCoordinates x)‖*
          ‖grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -x i)‖ := by
  induction n with
  | zero =>
    refine ⟨1,by norm_num,fun x ↦ ?_⟩
    simp [whittakerNormalizedRightBoundary,grskComplexWhittakerIntegral_rankOne]
  | succ n ih =>
    obtain ⟨C,hC,hInd⟩ := ih
    let X := Fin (n+2) → ℝ
    let Y := Fin (n+1) → ℝ
    let S := whittakerNormalizedRightBoundary n (a:ℂ) r
    let W (y : Y) := grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -y i)
    let Q (y w : Y) := whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates y) (whittakerLogCoordinates w)
    let L (x : X) (y : Y) := whittakerGiventalLink 0 (whittakerLogCoordinates x) (whittakerLogCoordinates y)
    let H (y : Y) := ∫ w : Y, Q y w*S w
    let D := C*(Real.Gamma a)^(n+1)
    have hD : 0 ≤ D := by unfold D; positivity [Real.Gamma_pos_of_pos ha]
    have hSbound (w : Y) : ‖S w‖ ≤ C*‖W w‖ := by
      refine (hInd w).trans ?_
      have hB := norm_whittakerTerminalLaplace_le_one w hr
      exact mul_le_mul_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hC) (norm_nonneg _)
    have hHbound (y : Y) : ‖H y‖ ≤ D*‖W y‖ := by
      obtain ⟨hIy,hy⟩ := norm_grskWhittaker_regularLink_eq a y ha
      refine (norm_integral_le_of_norm_le (hIy.norm.const_mul C)
        (ae_of_all _ fun w ↦ ?_)).trans_eq ?_
      · change ‖Q y w*S w‖ ≤ C*‖Q y w*W w‖
        simp only [norm_mul]
        simpa only [mul_assoc,mul_left_comm] using
          mul_le_mul_of_nonneg_left (hSbound w) (norm_nonneg (Q y w))
      · rw [integral_const_mul,hy]
        change C*((Real.Gamma a)^(n+1)*‖W y‖) = D*‖W y‖
        unfold D
        ring
    refine ⟨D,hD,fun x ↦ ?_⟩
    change ‖whittakerTerminalLaplace r (whittakerLogCoordinates x)*(∫ y : Y, L x y*H y)‖ ≤ _
    rw [norm_mul,mul_comm D,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    obtain ⟨hIx,hx⟩ := norm_grskWhittaker_rankLink_eq x
    refine (norm_integral_le_of_norm_le (hIx.norm.const_mul D)
      (ae_of_all _ fun y ↦ ?_)).trans_eq ?_
    · change ‖L x y*H y‖ ≤ D*‖L x y*W y‖
      simp only [norm_mul]
      simpa only [mul_assoc,mul_left_comm] using
        mul_le_mul_of_nonneg_left (hHbound y) (norm_nonneg (L x y))
    · rw [integral_const_mul,hx]

end HalfSpaceKPZ.Polymer
