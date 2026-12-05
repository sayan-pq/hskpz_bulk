module

public import HalfSpaceKPZ.Polymer.WhittakerGiventalBounds
import HalfSpaceKPZ.Polymer.WhittakerPlancherelRankOne
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Pi

/-! # The GL Whittaker eigenfunction of the adjoint Baxter operator -/

noncomputable section

public section

open Filter MeasureTheory Finset Real Set

namespace HalfSpaceKPZ.Polymer

theorem ofReal_norm_whittakerBaxterKernel {n : ℕ} (p : ℂ) (x z : Fin n → ℝ) :
    (‖whittakerBaxterKernel p (whittakerLogCoordinates x) (whittakerLogCoordinates z)‖:ℂ) =
      whittakerBaxterKernel (p.re:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates z) := by
  simp only [whittakerBaxterKernel,Complex.norm_exp,Complex.ofReal_exp,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_sub,Complex.ofReal_mul]

theorem ofReal_norm_whittakerGiventalLink {n : ℕ} (p : ℂ) (x : Fin (n+1) → ℝ)
    (y : Fin n → ℝ) :
    (‖whittakerGiventalLink p (whittakerLogCoordinates x) (whittakerLogCoordinates y)‖:ℂ) =
      whittakerGiventalLink (p.re:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates y) := by
  simp only [whittakerGiventalLink,Complex.norm_exp,Complex.ofReal_exp,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.ofReal_sub,Complex.ofReal_mul]

private def GiventalMass {n : ℕ} (ν : Fin (n+1) → ℂ) (d : GRSKAnchorDiag (n+1)) : ℝ :=
  ∫ q : GRSKAnchorOff (n+1), ‖grskComplexSpectralAnchorWeight ν (d,q)‖

private theorem GiventalMass_nonneg {n : ℕ} (ν : Fin (n+1) → ℂ) (d : GRSKAnchorDiag (n+1)) :
    0 ≤ GiventalMass ν d := integral_nonneg fun _ ↦ norm_nonneg _

private theorem norm_grskComplexWhittakerIntegral_le_mass {n : ℕ} (ν : Fin (n+1) → ℂ)
    (d : GRSKAnchorDiag (n+1)) : ‖grskComplexWhittakerIntegral ν d‖ ≤ GiventalMass ν d :=
  norm_integral_le_integral_norm _

private theorem GiventalMass_ofReal {n : ℕ} (ν : Fin (n+1) → ℂ) (d : GRSKAnchorDiag (n+1)) :
    (GiventalMass ν d:ℂ) = grskComplexWhittakerIntegral (fun i ↦ ((ν i).re:ℂ)) d := by
  unfold GiventalMass grskComplexWhittakerIntegral
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  refine ae_of_all _ fun q ↦ ?_
  simp only [grskComplexSpectralAnchorWeight,grskComplexSpectralPatternExponent,
    Complex.norm_exp,Complex.ofReal_exp,Complex.sub_re,Complex.neg_re,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_sum,Complex.ofReal_mul]

theorem norm_grskComplexWhittakerIntegral_le_real {n : ℕ} (ν : Fin (n+1) → ℂ)
    (d : GRSKAnchorDiag (n+1)) :
    ‖grskComplexWhittakerIntegral ν d‖ ≤
      (grskComplexWhittakerIntegral (fun i ↦ ((ν i).re:ℂ)) d).re := by
  rw [← GiventalMass_ofReal,Complex.ofReal_re]
  exact norm_grskComplexWhittakerIntegral_le_mass ν d

theorem ofReal_norm_grskComplexWhittakerIntegral_real {n : ℕ} (ν : Fin (n+1) → ℝ)
    (d : GRSKAnchorDiag (n+1)) :
    (‖grskComplexWhittakerIntegral (fun i ↦ (ν i:ℂ)) d‖:ℂ) =
      grskComplexWhittakerIntegral (fun i ↦ (ν i:ℂ)) d := by
  have hEq := GiventalMass_ofReal (fun i ↦ (ν i:ℂ)) d
  simp only [Complex.ofReal_re] at hEq
  rw [← hEq,Complex.norm_of_nonneg (GiventalMass_nonneg _ _)]

private theorem integrable_whittakerAdjointBaxter_rank_integrand {n : ℕ} (p q : ℂ)
    (hpq : 0 < (p-q).re) (z : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    Integrable (fun x : Fin (n+2) → ℝ ↦
      whittakerBaxterKernel p (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
        whittakerGiventalLink q (whittakerLogCoordinates x) (whittakerLogCoordinates y)) := by
  let C := exp (p.re*(∑ i, z i)-q.re*(∑ i, y i))
  let B (i : Fin (n+2)) (t : ℝ) :=
    ‖complexScaledLogInverseGammaWeight (p-q) (exp (z i)) t‖
  have hC : 0 ≤ C := exp_nonneg _
  have hI (i : Fin (n+2)) : Integrable (B i) :=
    (integrable_complexScaledLogInverseGammaWeight hpq (exp_pos _)).norm
  have hM : Continuous (fun x : Fin (n+2) → ℝ ↦
      whittakerBaxterKernel p (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
        whittakerGiventalLink q (whittakerLogCoordinates x) (whittakerLogCoordinates y)) := by
    simp only [whittakerBaxterKernel,whittakerGiventalLink,whittakerLogCoordinates,Real.log_exp]
    have hDen (i : Fin (n+2)) : ∀ x : Fin (n+2) → ℝ, exp (x i) ≠ 0 := fun x ↦ exp_ne_zero _
    apply Continuous.mul <;> apply Complex.continuous_exp.comp
    · apply Continuous.sub (by fun_prop)
      apply Complex.continuous_ofReal.comp
      apply continuous_finsetSum
      intro i _
      have h₁ : Continuous (fun x : Fin (n+2) → ℝ ↦ exp (z i)/exp (x i)) :=
        continuous_const.div (by fun_prop) (hDen i)
      have h₂ : Continuous (fun x : Fin (n+2) → ℝ ↦
          if i.val = 0 then 0 else exp (x i)/exp (z (previousIndex i))) := by
        split_ifs <;> fun_prop
      exact h₁.add h₂
    · apply Continuous.sub (by fun_prop)
      apply Complex.continuous_ofReal.comp
      apply continuous_finsetSum
      intro i _
      exact (continuous_const.div (by fun_prop) (hDen i.castSucc)).add (by fun_prop)
  refine ((Integrable.fintype_prod hI).const_mul C).mono' hM.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simp only [norm_mul,whittakerBaxterKernel,whittakerGiventalLink,whittakerLogCoordinates,Real.log_exp,
    Complex.norm_exp,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    B,complexScaledLogInverseGammaWeight,← exp_sum,← exp_add,C]
  apply exp_le_exp.mpr
  have h₀ : (0:ℝ) ≤ ∑ i : Fin (n+1), (exp (y i)/exp (x i.castSucc)+exp (x i.succ)/exp (y i)) :=
    sum_nonneg fun _ _ ↦ by positivity
  have h₁ : (0:ℝ) ≤ ∑ i : Fin (n+2), (if i.val = 0 then 0 else exp (x i)/exp (z (previousIndex i))) :=
    sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  simp only [Finset.sum_add_distrib,div_eq_mul_inv,← Real.exp_neg] at h₀ h₁
  simp only [Complex.neg_re,Complex.ofReal_re,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,← Finset.mul_sum,div_eq_mul_inv,← Real.exp_neg,Real.exp_add]
  nlinarith only [h₀,h₁]

private theorem integrable_GiventalLink_mul_mass {n : ℕ} (ν : Fin (n+2) → ℂ)
    (z : Fin (n+2) → ℝ) :
    Integrable (fun y : Fin (n+1) → ℝ ↦
      ‖whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates z) (whittakerLogCoordinates y)‖ *
        GiventalMass (fun i ↦ ν i.castSucc) (fun i ↦ -y i)) := by
  let d : GRSKAnchorDiag (n+2) := fun i ↦ -z i
  let E := grskPeelAnchorCoordinates (n+1)
  let F (q : GRSKAnchorOff (n+2)) := grskComplexSpectralAnchorWeight ν (d,q)
  let L (e : GRSKAnchorDiag (n+1)) := whittakerGiventalLink (ν (Fin.last (n+1)))
    (whittakerLogCoordinates z) (whittakerLogCoordinates (fun i ↦ -e i))
  have hE := measurePreserving_grskPeelAnchorCoordinates (n+1)
  have hI := ((hE.symm E).integrable_comp_of_integrable
    (integrable_grskComplexSpectralAnchorWeight_fiber ν d)).norm.integral_prod_left
  have hPoint (e : GRSKAnchorDiag (n+1)) :
      (∫ q : GRSKAnchorOff (n+1), ‖F (E.symm (e,q))‖) =
        ‖L e‖*GiventalMass (fun i ↦ ν i.castSucc) e := by
    unfold GiventalMass
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun q ↦ ?_
    change ‖F (E.symm (e,q))‖ = _
    unfold F
    rw [grskComplexSpectralAnchorWeight_peel]
    change ‖whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates (fun i ↦ -(-z i)))
      (whittakerLogCoordinates (fun i ↦ -(E (E.symm (e,q))).1 i)) *
      grskComplexSpectralAnchorWeight (fun i ↦ ν i.castSucc) (E (E.symm (e,q)))‖ = _
    simp only [MeasurableEquiv.apply_symm_apply,neg_neg,norm_mul,L]
  change Integrable (fun e : GRSKAnchorDiag (n+1) ↦ ∫ q : GRSKAnchorOff (n+1), ‖F (E.symm (e,q))‖) at hI
  simp_rw [hPoint] at hI
  have negPi (v : GRSKAnchorDiag (n+1)) : -v = fun i ↦ -v i := rfl
  simpa only [L,Pi.neg_apply,neg_neg,Function.comp_def,negPi] using
    (Measure.measurePreserving_neg (volume : Measure (GRSKAnchorDiag (n+1)))).integrable_comp_of_integrable hI

private theorem integral_norm_whittakerAdjointBaxter_rank_integrand {n : ℕ} (p q : ℂ)
    (hpq : 0 < (p-q).re) (z : Fin (n+2) → ℝ) (y : Fin (n+1) → ℝ) :
    (∫ x : Fin (n+2) → ℝ, ‖whittakerBaxterKernel p (whittakerLogCoordinates x) (whittakerLogCoordinates z)‖ *
      ‖whittakerGiventalLink q (whittakerLogCoordinates x) (whittakerLogCoordinates y)‖) =
      Real.Gamma ((p-q).re) *
        ∫ u : Fin (n+1) → ℝ,
          ‖whittakerGiventalLink q (whittakerLogCoordinates z) (whittakerLogCoordinates u)‖ *
          ‖whittakerBaxterKernel p (whittakerLogCoordinates y) (whittakerLogCoordinates u)‖ := by
  have h := integral_whittakerBaxter_adjoint_mul_GiventalLink (p.re:ℂ) (q.re:ℂ)
    (by simpa only [Complex.sub_re,Complex.ofReal_re] using hpq) z y
  simp_rw [← ofReal_norm_whittakerBaxterKernel,← ofReal_norm_whittakerGiventalLink,
    ← Complex.ofReal_mul,integral_complex_ofReal,← Complex.ofReal_sub,Complex.Gamma_ofReal,
    ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

theorem continuous_whittakerBaxterKernel_logs {n : ℕ} (p : ℂ) :
    Continuous (fun v : (Fin n → ℝ) × (Fin n → ℝ) ↦
      whittakerBaxterKernel p (whittakerLogCoordinates v.1) (whittakerLogCoordinates v.2)) := by
  simp only [whittakerBaxterKernel,whittakerLogCoordinates,Real.log_exp]
  apply Complex.continuous_exp.comp
  apply Continuous.sub (by fun_prop)
  apply Complex.continuous_ofReal.comp
  apply continuous_finsetSum
  intro i _
  have h₁ : Continuous (fun v : (Fin n → ℝ) × (Fin n → ℝ) ↦ exp (v.2 i)/exp (v.1 i)) :=
    (by fun_prop : Continuous (fun v : (Fin n → ℝ) × (Fin n → ℝ) ↦ exp (v.2 i))).div
      (by fun_prop) (fun _ ↦ exp_ne_zero _)
  have h₂ : Continuous (fun v : (Fin n → ℝ) × (Fin n → ℝ) ↦
    if i.val = 0 then 0 else exp (v.1 i)/exp (v.2 (previousIndex i))) := by
    split_ifs
    · exact continuous_const
    · exact (by fun_prop : Continuous (fun v : (Fin n → ℝ) × (Fin n → ℝ) ↦ exp (v.1 i))).div
        (by fun_prop) (fun _ ↦ exp_ne_zero _)
  exact h₁.add h₂

theorem continuous_whittakerGiventalLink_logs {n : ℕ} (p : ℂ) :
    Continuous (fun v : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦
      whittakerGiventalLink p (whittakerLogCoordinates v.1) (whittakerLogCoordinates v.2)) := by
  simp only [whittakerGiventalLink,whittakerLogCoordinates,Real.log_exp]
  apply Complex.continuous_exp.comp
  apply Continuous.sub (by fun_prop)
  apply Complex.continuous_ofReal.comp
  apply continuous_finsetSum
  intro i _
  exact ((by fun_prop : Continuous (fun v : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ exp (v.2 i))).div
    (by fun_prop) (fun _ ↦ exp_ne_zero _)).add
    ((by fun_prop : Continuous (fun v : (Fin (n+1) → ℝ) × (Fin n → ℝ) ↦ exp (v.1 i.succ))).div
      (by fun_prop) (fun _ ↦ exp_ne_zero _))

/-- The rank-recursion integrand is absolutely integrable at every
fixed outer row. -/
theorem integrable_whittakerGiventalLink_grskComplexWhittakerIntegral {n : ℕ}
    (ν : Fin (n+2) → ℂ) (z : Fin (n+2) → ℝ) :
    Integrable (fun y : Fin (n+1) → ℝ ↦ whittakerGiventalLink (ν (Fin.last (n+1)))
      (whittakerLogCoordinates z) (whittakerLogCoordinates y) *
        grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) (fun i ↦ -y i)) := by
  let L (p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ)) :=
    whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates p.1) (whittakerLogCoordinates p.2)
  have hL : Continuous L := continuous_whittakerGiventalLink_logs (ν (Fin.last (n+1)))
  have hZ : Measurable (fun y : Fin (n+1) → ℝ ↦ (z,y)) := measurable_const.prodMk measurable_id
  have hf := hL.measurable.comp hZ
  have hg : Measurable (fun y : Fin (n+1) → ℝ ↦
      grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) (fun i ↦ -y i)) :=
    (measurable_grskComplexWhittakerIntegral _).comp (by fun_prop)
  exact (integrable_GiventalLink_mul_mass ν z).mono' (hf.mul hg).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_grskComplexWhittakerIntegral_le_mass _ _) (norm_nonneg _))

private theorem integral_finOne_eval_complex (f : ℝ → ℂ) :
    (∫ x : Fin 1 → ℝ, f (x 0)) = ∫ t : ℝ, f t := by
  have h := integral_fintype_prod_volume_eq_prod (fun _ : Fin 1 ↦ f)
  simpa only [Fin.prod_univ_one] using h

private theorem whittakerAdjointBaxter_rankOne (p : ℂ) (ν : Fin 1 → ℂ)
    (h : 0 < (p-ν 0).re) (z : Fin 1 → ℝ) :
    Integrable (fun x : Fin 1 → ℝ ↦ whittakerBaxterKernel p (whittakerLogCoordinates x)
      (whittakerLogCoordinates z)*grskComplexWhittakerIntegral ν (fun i ↦ -x i)) ∧
    (∫ x : Fin 1 → ℝ, whittakerBaxterKernel p (whittakerLogCoordinates x)
      (whittakerLogCoordinates z)*grskComplexWhittakerIntegral ν (fun i ↦ -x i)) =
      (∏ i, Complex.Gamma (p-ν i))*grskComplexWhittakerIntegral ν (fun i ↦ -z i) := by
  let c := Complex.exp (p*(z 0:ℂ))
  let g (s : ℝ) := complexScaledLogInverseGammaWeight (p-ν 0) (exp (z 0)) s
  have hI : Integrable g := integrable_complexScaledLogInverseGammaWeight h (exp_pos _)
  have hE (x : Fin 1 → ℝ) : whittakerBaxterKernel p (whittakerLogCoordinates x)
      (whittakerLogCoordinates z)*grskComplexWhittakerIntegral ν (fun i ↦ -x i) = c*g (x 0) := by
    simp only [grskComplexWhittakerIntegral_rankOne,whittakerBaxterKernel,whittakerLogCoordinates,
      Real.log_exp,Fin.sum_univ_one,Fin.val_zero,ite_true,add_zero,← Complex.exp_add]
    unfold c g complexScaledLogInverseGammaWeight
    rw [← Complex.exp_add]
    congr 1
    push_cast
    rw [div_eq_mul_inv,← Complex.exp_neg]
    ring
  simp_rw [hE]
  have hIx : Integrable (fun x : Fin 1 → ℝ ↦ g (x 0)) := by
    simpa only [Fin.prod_univ_one,volume_pi] using
      Integrable.fintype_prod (fun _ : Fin 1 ↦ hI)
  refine ⟨hIx.const_mul c,?_⟩
  rw [integral_const_mul,integral_finOne_eval_complex]
  unfold g c
  rw [integral_complexScaledLogInverseGammaWeight h (exp_pos _),Real.log_exp,
    grskComplexWhittakerIntegral_rankOne,Fin.prod_univ_one]
  have hExp : Complex.exp (p*(z 0:ℂ))*Complex.exp (-(p-ν 0)*(z 0:ℂ)) =
      Complex.exp (-(ν 0*((-z 0:ℝ):ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← mul_assoc,hExp,mul_comm]

/-- The GL gRSK Whittaker function is an adjoint Baxter eigenfunction,
with absolute integrability when every spectral difference has positive
real part. The proof iterates the rank intertwiner and its norm bound. -/
theorem integral_whittakerAdjointBaxter_grskComplexWhittakerIntegral
    (n : ℕ) (p : ℂ) (ν : Fin (n+1) → ℂ) (h : ∀ i, 0 < (p-ν i).re)
    (z : Fin (n+1) → ℝ) :
    Integrable (fun x : Fin (n+1) → ℝ ↦ whittakerBaxterKernel p (whittakerLogCoordinates x)
      (whittakerLogCoordinates z)*grskComplexWhittakerIntegral ν (fun i ↦ -x i)) ∧
    (∫ x : Fin (n+1) → ℝ, whittakerBaxterKernel p (whittakerLogCoordinates x)
      (whittakerLogCoordinates z)*grskComplexWhittakerIntegral ν (fun i ↦ -x i)) =
      (∏ i, Complex.Gamma (p-ν i))*grskComplexWhittakerIntegral ν (fun i ↦ -z i) := by
  induction n generalizing p with
  | zero => exact whittakerAdjointBaxter_rankOne p ν (h 0) z
  | succ n ih =>
    let X := Fin (n+2) → ℝ
    let Y := Fin (n+1) → ℝ
    let q := ν (Fin.last (n+1))
    let ρ (i : Fin (n+1)) := ν i.castSucc
    let W (y : Y) := grskComplexWhittakerIntegral ρ (fun i ↦ -y i)
    let W₀ (y : Y) := GiventalMass ρ (fun i ↦ -y i)
    let Q {m : ℕ} (x z : Fin m → ℝ) := whittakerBaxterKernel p (whittakerLogCoordinates x)
      (whittakerLogCoordinates z)
    let L (x : X) (y : Y) := whittakerGiventalLink q (whittakerLogCoordinates x)
      (whittakerLogCoordinates y)
    let F (x : X) (y : Y) := Q x z * L x y * W y
    let G (u y : Y) := L z u * (Q y u * W y)
    let c := ∏ i, Complex.Gamma (p-ρ i)
    let c₀ := ∏ i, Real.Gamma (p.re-(ρ i).re)
    have hpq : 0 < (p-q).re := h _
    have hρ (i : Fin (n+1)) : 0 < (p-ρ i).re := h i.castSucc
    have hρ₀ (i : Fin (n+1)) : 0 < p.re-(ρ i).re := by simpa only [Complex.sub_re] using hρ i
    have hΓ : 0 ≤ Real.Gamma (p.re-q.re) :=
      (Real.Gamma_pos_of_pos (by simpa only [Complex.sub_re] using hpq)).le
    have hPsi (x : X) :
        grskComplexWhittakerIntegral ν (fun i ↦ -x i) = ∫ y : Y, L x y * W y := by
      rw [grskComplexWhittakerIntegral_rank_step_of_finite]
      simp only [neg_neg]
      let f (e : Y) := whittakerGiventalLink q (whittakerLogCoordinates x)
        (whittakerLogCoordinates (fun i ↦ -e i))*grskComplexWhittakerIntegral ρ e
      change (∫ e : Y, f e) = _
      rw [← (Measure.measurePreserving_neg (volume : Measure Y)).integral_comp
        (MeasurableEquiv.neg Y).measurableEmbedding f]
      apply integral_congr_ae
      refine ae_of_all _ fun y ↦ ?_
      change f (-y) = L x y*W y
      simp only [f,L,W,show -y = fun i ↦ -y i from rfl,neg_neg]
    have mQ {m : ℕ} : Measurable (fun v : (Fin m → ℝ) × (Fin m → ℝ) ↦ Q v.1 v.2) :=
      (continuous_whittakerBaxterKernel_logs p).measurable
    have mL : Measurable (fun v : X × Y ↦ L v.1 v.2) := (continuous_whittakerGiventalLink_logs q).measurable
    have mW : Measurable W := (measurable_grskComplexWhittakerIntegral ρ).comp (by fun_prop)
    have mG : Measurable (Function.uncurry G) := by
      change Measurable (fun v : Y × Y ↦ L z v.1*(Q v.2 v.1*W v.2))
      exact (mL.comp (measurable_const.prodMk measurable_fst)).mul
        ((mQ.comp (measurable_snd.prodMk measurable_fst)).mul (mW.comp measurable_snd))
    have mF : Measurable (Function.uncurry F) := by
      change Measurable (fun v : X × Y ↦ Q v.1 z*L v.1 v.2*W v.2)
      exact ((mQ.comp (measurable_fst.prodMk measurable_const)).mul mL).mul (mW.comp measurable_snd)
    have hNormIntegral (u : Y) :
        (∫ y : Y, ‖Q y u*W y‖) ≤ c₀*W₀ u := by
      let g (y : Y) := ‖Q y u‖*W₀ y
      have hg₀ (y : Y) : 0 ≤ g y := mul_nonneg (norm_nonneg _) (GiventalMass_nonneg _ _)
      let g' (y : Y) := whittakerBaxterKernel (p.re:ℂ) (whittakerLogCoordinates y) (whittakerLogCoordinates u) *
        grskComplexWhittakerIntegral (fun i ↦ ((ρ i).re:ℂ)) (fun i ↦ -y i)
      have hgg (y : Y) : g' y = (g y:ℂ) := by
        unfold g' g W₀
        rw [Complex.ofReal_mul,ofReal_norm_whittakerBaxterKernel,GiventalMass_ofReal]
      obtain ⟨hI,hV⟩ := ih (p.re:ℂ) (fun i ↦ ((ρ i).re:ℂ))
        (by simpa only [Complex.sub_re,Complex.ofReal_re] using hρ₀) u
      change Integrable g' at hI
      change (∫ y : Y, g' y) = _ at hV
      simp_rw [hgg,integral_complex_ofReal,← Complex.ofReal_sub,Complex.Gamma_ofReal,
        ← Complex.ofReal_prod,← GiventalMass_ofReal,← Complex.ofReal_mul] at hV
      have hEq : (∫ y : Y, g y) = c₀*W₀ u := Complex.ofReal_injective hV
      have hg : Integrable g := hI.norm.congr (ae_of_all _ fun y ↦ by
        change ‖g' y‖ = g y
        rw [hgg,Complex.norm_of_nonneg (hg₀ y)])
      rw [← hEq]
      exact integral_mono ((ih p ρ hρ u).1.norm) hg (fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_grskComplexWhittakerIntegral_le_mass _ _) (norm_nonneg _))
    have hG : Integrable (Function.uncurry G) ((volume : Measure Y).prod volume) := by
      refine (integrable_prod_iff mG.aestronglyMeasurable).mpr ⟨?_,?_⟩
      · exact ae_of_all _ fun u ↦ ((ih p ρ hρ u).1.const_mul (L z u))
      · have hL : Integrable (fun u : Y ↦ ‖L z u‖ * W₀ u) := integrable_GiventalLink_mul_mass ν z
        refine (hL.const_mul c₀).mono' mG.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        change (∫ v : Y, ‖L z u*(Q v u*W v)‖) ≤ c₀*(‖L z u‖*W₀ u)
        calc
          _ = ‖L z u‖*(∫ v : Y, ‖Q v u*W v‖) := by simp only [norm_mul,integral_const_mul]
          _ ≤ ‖L z u‖*(c₀*W₀ u) := mul_le_mul_of_nonneg_left (hNormIntegral u) (norm_nonneg _)
          _ = _ := by ring
    have hFibNorm (y : Y) :
        (∫ x : X, ‖F x y‖) = Real.Gamma (p.re-q.re)*(∫ u : Y, ‖G u y‖) := by
      simp only [F,G,norm_mul,← mul_assoc,integral_mul_const]
      have hK : (∫ x : X, ‖Q x z‖*‖L x y‖) =
          Real.Gamma (p.re-q.re)*(∫ u : Y, ‖L z u‖*‖Q y u‖) :=
        integral_norm_whittakerAdjointBaxter_rank_integrand p q hpq z y
      rw [hK]
    have hF : Integrable (Function.uncurry F) ((volume : Measure X).prod volume) := by
      apply integrable_swap_iff.mp
      refine (integrable_prod_iff
        (mF.comp measurable_swap).aestronglyMeasurable).mpr ⟨?_,?_⟩
      · exact ae_of_all _ fun y ↦
          (integrable_whittakerAdjointBaxter_rank_integrand p q hpq z y).mul_const (W y)
      · simpa only [Function.comp_def,Function.uncurry,Prod.swap,hFibNorm] using
          hG.swap.norm.integral_prod_left.const_mul (Real.Gamma (p.re-q.re))
    have hFib (x : X) : (∫ y : Y, F x y) = Q x z*grskComplexWhittakerIntegral ν (fun i ↦ -x i) := by
      simp only [F,mul_assoc,integral_const_mul,hPsi]
    constructor
    · simpa only [Function.uncurry,hFib] using hF.integral_prod_left
    · change (∫ x : X, Q x z*grskComplexWhittakerIntegral ν (fun i ↦ -x i)) =
        _*grskComplexWhittakerIntegral ν (fun i ↦ -z i)
      simp_rw [← hFib]
      rw [integral_integral_swap hF]
      have hStep (y : Y) : (∫ x : X, F x y) = Complex.Gamma (p-q)*(∫ u : Y, G u y) := by
        simp only [F,G,integral_mul_const,← mul_assoc]
        have hK : (∫ x : X, Q x z * L x y) =
            Complex.Gamma (p-q)*(∫ u : Y, L z u * Q y u) :=
          integral_whittakerBaxter_adjoint_mul_GiventalLink p q hpq z y
        rw [hK]
      simp_rw [hStep,integral_const_mul]
      have hSwap : (∫ y : Y, ∫ u : Y, G u y) = ∫ u : Y, ∫ y : Y, G u y :=
        integral_integral_swap (f := fun y u ↦ G u y) hG.swap
      rw [hSwap]
      have hGout (u : Y) : (∫ y : Y, G u y) = c*(L z u*W u) := by
        unfold G
        rw [integral_const_mul,(ih p ρ hρ u).2]
        unfold c
        ring
      simp_rw [hGout,integral_const_mul]
      rw [← hPsi,Fin.prod_univ_castSucc]
      change Complex.Gamma (p-q)*(c*_) = (c*Complex.Gamma (p-q))*_
      ring

end HalfSpaceKPZ.Polymer
