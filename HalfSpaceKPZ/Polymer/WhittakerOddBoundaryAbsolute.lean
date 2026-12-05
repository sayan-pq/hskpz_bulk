module

public import HalfSpaceKPZ.Polymer.WhittakerBoundaryDomination
public import HalfSpaceKPZ.Polymer.WhittakerBumpStadeIntegrability
import HalfSpaceKPZ.Polymer.WhittakerPlancherelRankOne
import Mathlib.MeasureTheory.Integral.Pi

/-! # Absolute Fubini for the right boundary pairing -/

noncomputable section

public section

open Filter MeasureTheory Real Finset

namespace HalfSpaceKPZ.Polymer

theorem integral_whittakerAdjointBaxter_norm_le {n : ℕ} (a : ℝ)
    (ν : Fin (n+1) → ℂ) (hν : ∀ i, 0 < a-(ν i).re) (z : Fin (n+1) → ℝ) :
    (∫ x : Fin (n+1) → ℝ, ‖whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
      grskComplexWhittakerIntegral ν (fun i ↦ -x i)‖) ≤
      (∏ i, Real.Gamma (a-(ν i).re)) *
        ‖grskComplexWhittakerIntegral (fun i ↦ ((ν i).re:ℂ)) (fun i ↦ -z i)‖ := by
  let X := Fin (n+1) → ℝ
  let F (x : X) := whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
    grskComplexWhittakerIntegral ν (fun i ↦ -x i)
  let G (x : X) := whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
    grskComplexWhittakerIntegral (fun i ↦ ((ν i).re:ℂ)) (fun i ↦ -x i)
  obtain ⟨hF,_⟩ := integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n (a:ℂ) ν
    (by simpa only [Complex.sub_re,Complex.ofReal_re] using hν) z
  obtain ⟨hG,hIG⟩ := integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n (a:ℂ)
    (fun i ↦ ((ν i).re:ℂ)) (by simpa only [Complex.sub_re,Complex.ofReal_re] using hν) z
  change Integrable F at hF
  change Integrable G at hG
  have hNG (x : X) : (‖G x‖:ℂ) = G x := by
    unfold G
    rw [norm_mul,Complex.ofReal_mul,ofReal_norm_whittakerBaxterKernel,Complex.ofReal_re,
      ofReal_norm_grskComplexWhittakerIntegral_real]
  have hBound (x : X) : ‖F x‖ ≤ ‖G x‖ := by
    unfold F G
    rw [norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hh := norm_grskComplexWhittakerIntegral_le_real ν (fun i ↦ -x i)
    rw [← ofReal_norm_grskComplexWhittakerIntegral_real (fun i ↦ (ν i).re),Complex.ofReal_re] at hh
    exact hh
  have hEq : (↑(∫ x, ‖G x‖):ℂ) = ∫ x, G x := by
    rw [← integral_complex_ofReal]
    simp_rw [hNG]
  change (∫ x, ‖F x‖) ≤ _
  calc
    _ ≤ ∫ x, ‖G x‖ := integral_mono hF.norm hG.norm hBound
    _ = ‖∫ x, G x‖ := by rw [← hEq,Complex.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
    _ = _ := by
      rw [hIG,norm_mul,norm_prod]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [← Complex.ofReal_sub,Complex.Gamma_ofReal,Complex.norm_of_nonneg
        (Real.Gamma_pos_of_pos (hν i)).le]

/-- Absolute integrability of the expanded odd-orthogonal pairing,
proved by the zero-parameter GL majorant and southeast Bump–Stade. -/
theorem integrable_whittakerOddBoundaryPairing_integrand {n : ℕ} (ell : Fin (n+1) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    Integrable (fun p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ) ↦
      grskComplexWhittakerIntegral (fun i ↦ -ell i) (fun i ↦ -p.1 i) *
        (whittakerBaxterKernel (2*(b:ℂ)) (whittakerLogCoordinates p.1) (whittakerLogCoordinates p.2) *
          whittakerNormalizedRightBoundary n (2*(b:ℂ)) r p.2))
      ((volume : Measure (Fin (n+1) → ℝ)).prod volume) := by
  let X := Fin (n+1) → ℝ
  let a := 2*b
  let Q (x z : X) := whittakerBaxterKernel (a:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates z)
  let S := whittakerNormalizedRightBoundary n (a:ℂ) r
  let W (x : X) := grskComplexWhittakerIntegral (fun i ↦ -ell i) (fun i ↦ -x i)
  let W' (x : X) := grskComplexWhittakerIntegral (fun i ↦ -((ell i).re:ℂ)) (fun i ↦ -x i)
  let W₀ (x : X) := grskComplexWhittakerIntegral (fun _ ↦ (0:ℂ)) (fun i ↦ -x i)
  let B (x : X) := whittakerTerminalLaplace r (whittakerLogCoordinates x)
  let F (p : X × X) := W p.1*(Q p.1 p.2*S p.2)
  let C₀ := ∏ i, Real.Gamma (a+(ell i).re)
  have ha : 0 < a := by unfold a; positivity
  have hC₀ : 0 ≤ C₀ := prod_nonneg fun i _ ↦ (Real.Gamma_pos_of_pos (add_pos ha (hell i))).le
  obtain ⟨C,hC,hS⟩ := exists_norm_whittakerNormalizedRightBoundary_le n ha hr.le
  have hMaj : Integrable (fun x : X ↦ ‖B x‖*‖W' x‖*‖W₀ x‖) := by
    have hI := integrable_grskComplexBumpStade_southeast_laplace
      (fun _ : Fin (n+1) ↦ 0) (fun i ↦ ((ell i).re:ℂ))
      (fun _ j ↦ by simpa only [zero_add,Complex.ofReal_re] using hell j) hr
    have heq (x : X) : ‖B x‖ = exp (-r*exp (-x (Fin.last n))) := by
      simp only [B,whittakerTerminalLaplace,whittakerLogCoordinates,Complex.norm_exp,Complex.ofReal_re,
        div_eq_mul_inv,Real.exp_neg]
    have hN (x : X) : ‖(exp (-r*exp (-x (Fin.last n))):ℂ)‖ = ‖B x‖ := by
      rw [Complex.norm_of_nonneg (exp_nonneg _),heq]
    have hN' (x : X) : -(x : X) = fun i ↦ -x i := rfl
    simpa only [Function.comp_def,norm_mul,neg_zero,W',W₀,hN',hN] using
      (Measure.measurePreserving_neg (volume : Measure X)).integrable_comp_of_integrable hI.norm
  have mW : Measurable W := (measurable_grskComplexWhittakerIntegral _).comp (by fun_prop)
  have mQ : Measurable (fun p : X × X ↦ Q p.1 p.2) :=
    (continuous_whittakerBaxterKernel_logs _).measurable
  have mS : Measurable S := measurable_whittakerNormalizedRightBoundary n (a:ℂ) r
  have mF : Measurable F := (mW.comp measurable_fst).mul (mQ.mul (mS.comp measurable_snd))
  have hI : Integrable F ((volume : Measure X).prod volume) := by
    apply integrable_swap_iff.mp
    refine (integrable_prod_iff (mF.comp measurable_swap).aestronglyMeasurable).mpr ⟨?_,?_⟩
    · refine ae_of_all _ fun z ↦ ?_
      have hp (i : Fin (n+1)) : 0 < ((a:ℂ)-(-ell i)).re := by
        simp only [sub_neg_eq_add,Complex.add_re,Complex.ofReal_re]
        exact add_pos ha (hell i)
      have hIz := (integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n (a:ℂ)
        (fun i ↦ -ell i) hp z).1
      have hTerm (x : X) : F (Prod.swap (z,x)) = (Q x z*W x)*S z := by unfold F; dsimp; ring
      change Integrable (fun x : X ↦ F (Prod.swap (z,x)))
      simp_rw [hTerm]
      exact hIz.mul_const (S z)
    · have hMaj' := hMaj.const_mul (C*C₀)
      refine hMaj'.mono' (mF.norm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      change (∫ x : X, ‖F (Prod.swap (z,x))‖) ≤ _
      have hR (x : X) : ‖F (Prod.swap (z,x))‖ = ‖Q x z*W x‖*‖S z‖ := by
        unfold F
        simp only [Prod.swap_prod_mk,norm_mul]
        ring
      rw [show (∫ x : X, ‖F (Prod.swap (z,x))‖) = (∫ x : X, ‖Q x z*W x‖)*‖S z‖ by
        simp_rw [hR,integral_mul_const]]
      have hp (i : Fin (n+1)) : 0 < a-(-ell i).re := by
        rw [Complex.neg_re,sub_neg_eq_add]
        exact add_pos ha (hell i)
      have hQW := integral_whittakerAdjointBaxter_norm_le a (fun i ↦ -ell i) hp z
      simp only [Complex.neg_re,sub_neg_eq_add,Complex.ofReal_neg] at hQW
      calc
        _ ≤ (C₀*‖W' z‖)*(C*‖B z‖*‖W₀ z‖) :=
          mul_le_mul hQW (hS z) (norm_nonneg _) (mul_nonneg hC₀ (norm_nonneg _))
        _ = _ := by ring
  have haCast : (a:ℂ) = 2*(b:ℂ) := by unfold a; push_cast; ring
  simpa only [F,W,Q,S,haCast] using hI

/-- For positive real boundary character, both the eigenvalue and
absolute Fubini hypotheses of the pairing reduction are discharged. -/
theorem whittakerOddBoundaryPairing_eq_rightTransform_of_pos {n : ℕ} (ell : Fin (n+1) → ℂ)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (hell : ∀ i, 0 < (ell i).re) :
    whittakerOddBoundaryPairing ell (b:ℂ) r =
      (∏ i, Complex.Gamma (ell i+2*(b:ℂ)))*whittakerRightTrapezoidTransform ell (b:ℂ) r := by
  apply whittakerOddBoundaryPairing_eq_rightTransform
  · intro z
    have hStrip (i : Fin (n+1)) : 0 < (2*(b:ℂ)-(-ell i)).re := by
      rw [sub_neg_eq_add,Complex.add_re,show 2*(b:ℂ) = ((2*b:ℝ):ℂ) by push_cast; ring,
        Complex.ofReal_re]
      linarith [hell i]
    have h := (integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral n
      (2*(b:ℂ)) (fun i ↦ -ell i) hStrip z).2
    have hC : (∏ i, Complex.Gamma (2*(b:ℂ)-(-ell i))) =
        ∏ i, Complex.Gamma (ell i+2*(b:ℂ)) := by
      apply prod_congr rfl
      intro i _
      congr 1
      ring
    rw [hC] at h
    simpa only [mul_comm] using h
  · exact integrable_whittakerOddBoundaryPairing_integrand ell hb hr hell

/-- The equal-parameter Ishii–Stade identity at unit rate is the
remaining product evaluation for the right transform. -/
@[expose] def WhittakerOddBoundaryIshiiStade : Prop :=
  ∀ n : ℕ, ∀ ell : Fin (n+1) → ℂ, (∀ i, 0 < (ell i).re) →
    ∀ b : ℝ, 0 < b →
      whittakerOddBoundaryPairing ell (b:ℂ) 1 =
        (∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*(b:ℂ))^(n+1)) /
          (∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2),
            Complex.Gamma (ell p.1+ell p.2+2*(b:ℂ)))

theorem whittakerRightTrapezoidTransform_eq_gamma_of_ishiiStade
    (hIS : WhittakerOddBoundaryIshiiStade) {n : ℕ}
    (ell : Fin (n+1) → ℂ) (hell : ∀ i, 0 < (ell i).re) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    whittakerRightTrapezoidTransform ell (b:ℂ) r =
      Complex.exp (-(∑ i, ell i)*(Real.log r:ℂ))*
        (∏ i, Complex.Gamma (ell i)^(n+1)*Complex.Gamma (ell i+2*(b:ℂ))^n) /
          (∏ p ∈ univ.filter (fun p : Fin (n+1) × Fin (n+1) ↦ p.1 < p.2),
            Complex.Gamma (ell p.1+ell p.2+2*(b:ℂ))) := by
  apply whittakerRightTrapezoidTransform_eq_gamma_of_odd_pairing ell
    (by simpa only [Complex.ofReal_re] using hb.le) r hell
    (whittakerOddBoundaryPairing_eq_rightTransform_of_pos ell hb hr hell)
  rw [whittakerOddBoundaryPairing_eq_unitRate ell _ hr,hIS n ell hell b hb,mul_div_assoc]

/-- The width-one right profile transform is Euler's Gamma integral. -/
theorem whittakerRightTrapezoidTransform_rankOne (ell : Fin 1 → ℂ) (b : ℂ)
    {r : ℝ} (hr : 0 < r) (hell : 0 < (ell 0).re) :
    whittakerRightTrapezoidTransform ell b r =
      Complex.exp (-(ell 0)*(log r:ℂ))*Complex.Gamma (ell 0) := by
  have hI (x : Fin 1 → ℝ) :
      grskComplexWhittakerIntegral (fun i ↦ -ell i-2*b) (fun i ↦ -x i) *
        whittakerRightTrapezoidProfile 0 (2*b) r x =
          complexScaledLogInverseGammaWeight (ell 0) r (x 0) := by
    simp only [grskComplexWhittakerIntegral_rankOne,whittakerRightTrapezoidProfile,
      whittakerTerminalLaplace,whittakerLogCoordinates,whittakerLogCharacter,
      complexScaledLogInverseGammaWeight,← Complex.exp_add]
    congr 1
    rw [div_eq_mul_inv,← Real.exp_neg]
    push_cast
    have hSum : (∑ i : Fin (0+1), (x i:ℂ)) = (x 0:ℂ) :=
      Fin.sum_univ_one (fun i ↦ (x i:ℂ))
    rw [hSum]
    ring
  unfold whittakerRightTrapezoidTransform
  simp_rw [hI]
  have h := integral_fintype_prod_volume_eq_prod
    (fun _ : Fin 1 ↦ complexScaledLogInverseGammaWeight (ell 0) r)
  simpa only [Fin.prod_univ_one,integral_complexScaledLogInverseGammaWeight hell hr] using h

/-- The equal-parameter odd-orthogonal pairing evaluates in width one,
including both Gamma factors. -/
theorem whittakerOddBoundaryPairing_rankOne_unitRate (ell : Fin 1 → ℂ) (b : ℝ)
    (hb : 0 < b) (hell : 0 < (ell 0).re) :
    whittakerOddBoundaryPairing ell (b:ℂ) 1 =
      Complex.Gamma (ell 0)*Complex.Gamma (ell 0+2*(b:ℂ)) := by
  rw [whittakerOddBoundaryPairing_eq_rightTransform_of_pos ell hb one_pos
    (fun i ↦ by rw [show i = 0 from Fin.ext (by have := i.isLt; omega)]; exact hell),
    whittakerRightTrapezoidTransform_rankOne ell _ one_pos hell]
  simp only [log_one,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]
  have hProd : (∏ i : Fin (0+1), Complex.Gamma (ell i+2*(b:ℂ))) =
      Complex.Gamma (ell 0+2*(b:ℂ)) :=
    Fin.prod_univ_one (fun i ↦ Complex.Gamma (ell i+2*(b:ℂ)))
  rw [hProd]
  exact mul_comm _ _

end HalfSpaceKPZ.Polymer
