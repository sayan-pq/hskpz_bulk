module

public import HalfSpaceKPZ.Polymer.WhittakerGiventalCoordinates
import Mathlib.MeasureTheory.Integral.Pi

/-! # Absolute integrability of the triangular Givental fibers -/

noncomputable section

public section

open Filter MeasureTheory Real Set Finset

namespace HalfSpaceKPZ.Polymer

private theorem integral_exp_logGamma_tail {k : ℝ} (hk : 0 < k) (a : ℝ) :
    Integrable (fun y : ℝ ↦ exp (k*y-exp (y-a))) ∧
      (∫ y : ℝ, exp (k*y-exp (y-a))) = exp (k*a)*Real.Gamma k := by
  let f (y : ℝ) := exp (k*y-exp y)
  have h₁ : Integrable f := by
    have h := (integrable_complexLogInverseGammaWeight (z := (k:ℂ))
      (by simpa using hk)).norm
    have hEq (y : ℝ) : ‖complexLogInverseGammaWeight (k:ℂ) y‖ = f (-y) := by
      simp only [f,complexLogInverseGammaWeight,Complex.norm_exp,Complex.sub_re,Complex.neg_re,
        Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
      congr 1
      ring
    simp_rw [hEq] at h
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mp h
  have h₂ : (∫ y : ℝ, f y) = Real.Gamma k := by
    have h := congrArg Complex.re
      (integral_complexLogInverseGammaWeight (z := (k:ℂ)) (by simpa using hk))
    rw [Complex.Gamma_ofReal,Complex.ofReal_re] at h
    change RCLike.re (∫ x : ℝ, complexLogInverseGammaWeight (k:ℂ) x) = _ at h
    rw [← integral_re (integrable_complexLogInverseGammaWeight (z := (k:ℂ)) (by simpa using hk))] at h
    change (∫ x : ℝ, (complexLogInverseGammaWeight (k:ℂ) x).re) = _ at h
    have hEq (y : ℝ) : (complexLogInverseGammaWeight (k:ℂ) y).re = f (-y) := by
      unfold complexLogInverseGammaWeight f
      have he : -((exp (-y):ℝ):ℂ)-(k:ℂ)*(y:ℂ) = ((k*(-y)-exp (-y):ℝ):ℂ) := by push_cast; ring
      rw [he,← Complex.ofReal_exp,Complex.ofReal_re]
    simp_rw [hEq] at h
    rwa [(Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding f] at h
  have hF (y : ℝ) : exp (k*y-exp (y-a)) = exp (k*a)*f (y-a) := by
    unfold f
    rw [← exp_add]
    congr 1
    ring
  let T (y : ℝ) := y-a
  have hT : MeasurePreserving T volume volume :=
    measurePreserving_add_right volume (-a)
  have hE : MeasurableEmbedding T := (Homeomorph.addRight (-a)).toMeasurableEquiv.measurableEmbedding
  simp_rw [hF]
  refine ⟨(hT.integrable_comp_of_integrable h₁).const_mul _,?_⟩
  rw [integral_const_mul,hT.integral_comp hE f,h₂]

private def giventalTailEnvelope (k a b y : ℝ) : ℝ :=
  exp (k*|y|-exp (y-a)-exp (b-y))

private theorem giventalTailEnvelope_positive (k a b y : ℝ) :
    0 < giventalTailEnvelope k a b y := exp_pos _

private theorem integral_giventalTailEnvelope_le {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    Integrable (giventalTailEnvelope k a b) ∧
      (∫ y : ℝ, giventalTailEnvelope k a b y) ≤
        (2*Real.Gamma k)*exp (k*(|a|+|b|)) := by
  let P (y : ℝ) := exp (k*y-exp (y-a))
  let M (y : ℝ) := exp (k*(-y)-exp ((-y)-(-b)))
  obtain ⟨hP,hPI⟩ := integral_exp_logGamma_tail hk a
  obtain ⟨hM₀,hMI₀⟩ := integral_exp_logGamma_tail hk (-b)
  have hNeg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hM : Integrable M := hNeg.integrable_comp_of_integrable hM₀
  have hMI : (∫ y : ℝ, M y) = exp (k*(-b))*Real.Gamma k := by
    rw [← hMI₀]
    exact hNeg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y : ℝ ↦ exp (k*y-exp (y-(-b))))
  have hB (y : ℝ) : giventalTailEnvelope k a b y ≤ P y+M y := by
    by_cases hy : 0 ≤ y
    · unfold giventalTailEnvelope P
      rw [abs_of_nonneg hy]
      exact (exp_le_exp.mpr (sub_le_self _ (exp_nonneg _))).trans (le_add_of_nonneg_right (exp_nonneg _))
    · have hN := abs_of_neg (lt_of_not_ge hy)
      unfold giventalTailEnvelope M
      rw [hN,neg_sub_neg]
      exact (exp_le_exp.mpr (by linarith [exp_nonneg (y-a)])).trans (le_add_of_nonneg_left (exp_nonneg _))
  have hI : Integrable (giventalTailEnvelope k a b) := by
    have hC : Continuous (giventalTailEnvelope k a b) := by unfold giventalTailEnvelope; fun_prop
    exact (hP.add hM).mono' hC.aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_of_nonneg (giventalTailEnvelope_positive k a b y).le]
      exact hB y)
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ y : ℝ, P y+M y := integral_mono hI (hP.add hM) hB
    _ = exp (k*a)*Real.Gamma k+exp (k*(-b))*Real.Gamma k := by rw [integral_add hP hM,hPI,hMI]
    _ ≤ exp (k*(|a|+|b|))*Real.Gamma k+exp (k*(|a|+|b|))*Real.Gamma k := by
      have ha : a ≤ |a|+|b| := by linarith [le_abs_self a,abs_nonneg b]
      have hb : -b ≤ |a|+|b| := by linarith [neg_le_abs b,abs_nonneg a]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hk.le))
          (Real.Gamma_pos_of_pos hk).le)
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hk.le))
          (Real.Gamma_pos_of_pos hk).le)
    _ = _ := by ring

private theorem norm_whittakerGiventalLink_logs {n : ℕ} (γ : ℂ)
    (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    ‖whittakerGiventalLink γ (whittakerLogCoordinates x) (whittakerLogCoordinates y)‖ =
      exp (γ.re*((∑ i, x i)-∑ i, y i)) *
        ∏ i : Fin n, exp (-exp (y i-x i.castSucc)-exp (x i.succ-y i)) := by
  simp only [whittakerGiventalLink,whittakerLogCoordinates,Real.log_exp,Complex.norm_exp,
    Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← Real.exp_sub]
  rw [← Real.exp_sum,← Real.exp_add]
  congr 1
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  ring

private theorem giventalLink_norm_growth_envelope {n : ℕ} (γ : ℂ) (k : ℝ)
    (x : Fin (n+1) → ℝ) (y : Fin n → ℝ) :
    ‖whittakerGiventalLink γ (whittakerLogCoordinates x) (whittakerLogCoordinates y)‖ *
      exp (k*∑ i, |y i|) ≤ exp (|γ.re| * ∑ i, |x i|) *
      ∏ i, giventalTailEnvelope (k+|γ.re|+1) (x i.castSucc) (x i.succ) (y i) := by
  rw [norm_whittakerGiventalLink_logs]
  unfold giventalTailEnvelope
  simp only [← exp_sum,← exp_add]
  apply exp_le_exp.mpr
  have h₁ : γ.re*(∑ i, x i) ≤ |γ.re| * (∑ i, |x i|) := by
    simp only [Finset.mul_sum]
    exact sum_le_sum (fun i _ ↦ by simpa only [abs_mul] using le_abs_self (γ.re*x i))
  have h₂ : -γ.re*(∑ i, y i) ≤ |γ.re| * (∑ i, |y i|) := by
    simp only [Finset.mul_sum]
    exact sum_le_sum (fun i _ ↦ by simpa only [abs_mul,abs_neg] using le_abs_self (-γ.re*y i))
  have hSum : 0 ≤ ∑ i, |y i| := sum_nonneg fun i _ ↦ abs_nonneg _
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
  linarith only [h₁,h₂,hSum]

private theorem integral_tailEnvelope_product_le {n : ℕ} {k : ℝ} (hk : 0 < k) (x : Fin (n+1) → ℝ) :
    (∫ y : Fin n → ℝ, ∏ i, giventalTailEnvelope k (x i.castSucc) (x i.succ) (y i)) ≤
      (2*Real.Gamma k)^n*exp (2*k*∑ i, |x i|) := by
  rw [integral_fintype_prod_volume_eq_prod]
  have hE : ∀ i : Fin n, 0 ≤ ∫ y : ℝ, giventalTailEnvelope k (x i.castSucc) (x i.succ) y :=
    fun i ↦ integral_nonneg fun y ↦ (giventalTailEnvelope_positive _ _ _ _).le
  have hB (i : Fin n) : (∫ y : ℝ, giventalTailEnvelope k (x i.castSucc) (x i.succ) y) ≤
      (2*Real.Gamma k)*exp (k*(|x i.castSucc|+|x i.succ|)) :=
    (integral_giventalTailEnvelope_le hk _ _).2
  refine (prod_le_prod₀ (fun i _ ↦ hE i) (fun i _ ↦ hB i)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity [Real.Gamma_pos_of_pos hk])
  apply exp_le_exp.mpr
  have hA := Fin.sum_univ_castSucc (fun i : Fin (n+1) ↦ |x i|)
  have hB := Fin.sum_univ_succ (fun i : Fin (n+1) ↦ |x i|)
  have hSum : ∑ i : Fin n, (|x i.castSucc|+|x i.succ|) ≤ 2*(∑ i : Fin (n+1), |x i|) := by
    rw [Finset.sum_add_distrib]
    linarith only [hA,hB,abs_nonneg (x 0),abs_nonneg (x (Fin.last n))]
  have := mul_le_mul_of_nonneg_left hSum hk.le
  linarith only [this]

private theorem measurable_grskComplexSpectralAnchorWeight_joint {n : ℕ} (ν : Fin (n+1) → ℂ) :
    Measurable (grskComplexSpectralAnchorWeight ν) := by
  let f (z : GRSKAnchorPattern (n+1)) (p : Fin (n+1) × Fin (n+1)) :=
    (grskSymmetricAnchorCoordinates (n+1)).symm z (grskLowerRepresentative p)
  have mf : Measurable f := Measurable.of_eval fun p ↦
    (measurable_pi_apply _).comp (grskSymmetricAnchorCoordinates (n+1)).symm.measurable
  exact Complex.continuous_exp.measurable.comp ((measurable_grskComplexSpectralPatternExponent_expArray ν).comp mf)

/-- The norm of the triangular weight is integrable on every fixed
diagonal fiber, with at most exponential growth in the outer logs. -/
theorem grskComplexSpectralAnchorWeight_integrable_and_growth (n : ℕ) (ν : Fin (n+1) → ℂ) :
    ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧ ∀ d : GRSKAnchorDiag (n+1),
      Integrable (fun q : GRSKAnchorOff (n+1) ↦ grskComplexSpectralAnchorWeight ν (d,q)) ∧
        (∫ q : GRSKAnchorOff (n+1), ‖grskComplexSpectralAnchorWeight ν (d,q)‖) ≤
          C*exp (k*∑ i, |d i|) := by
  induction n with
  | zero =>
    let k := |(ν 0).re|
    refine ⟨1,k,zero_le_one,abs_nonneg _,?_⟩
    intro d
    have hEmpty : IsEmpty (GRSKStrictLowerIndex 1) := ⟨fun p ↦ by
      have h := p.property
      have h₁ : p.val.1 = 0 := Subsingleton.elim _ _
      have h₂ : p.val.2 = 0 := Subsingleton.elim _ _
      exact (lt_irrefl (0 : Fin 1)) (by simpa only [h₁,h₂] using h)⟩
    have hE (q : GRSKAnchorOff 1) : grskComplexSpectralAnchorWeight ν (d,q) =
        Complex.exp (-(ν 0)*(d 0:ℂ)) := by
      unfold grskComplexSpectralAnchorWeight grskComplexSpectralPatternExponent
      congr 1
      rw [Fin.sum_univ_one,grskColumnType]
      simp only [Fin.val_zero,min_self,zero_add,ite_true,div_one]
      have hC : grskDiagonalProduct (grskExpandAnchorPattern (d,q)) (Fin.last 0) 0 1 = exp (d 0) := by
        rw [show Fin.last 0 = 0 from rfl,grskDiagonalProduct]
        simp only [range_one,Finset.prod_singleton,grskDiagonalCell]
        exact grskExpandAnchorPattern_diag (d,q) 0
      rw [hC,Real.log_exp]
      have hL : grskLowerEnergy (grskExpandAnchorPattern (d,q)) = 0 := by
        unfold grskLowerEnergy grskLowerIncoming
        apply sum_eq_zero
        rintro ⟨i,j⟩ _
        rw [show i = 0 from Fin.ext (by have := i.isLt; omega),
          show j = 0 from Fin.ext (by have := j.isLt; omega)]
        simp
      rw [hL]
      push_cast
      ring
    constructor
    · simp_rw [hE]
      exact integrable_const _
    · simp only [hE,integral_const,measureReal_def,volume_pi,Measure.pi_univ,prod_of_isEmpty,
        ENNReal.toReal_one,one_smul,one_mul,Complex.norm_exp,Complex.mul_re,
        Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      rw [show (∑ i : Fin (0+1), |d i|) = |d 0| from Fin.sum_univ_one _]
      apply exp_le_exp.mpr
      simpa only [abs_mul,abs_neg,k] using le_abs_self (-(ν 0).re*d 0)
  | succ n ih =>
    obtain ⟨C,k,hC,hk,hInd⟩ := ih (fun i ↦ ν i.castSucc)
    let s := |(ν (Fin.last (n+1))).re|
    let m := k+s+1
    have hm : 0 < m := by unfold m s; positivity
    let D := C*(2*Real.Gamma m)^(n+1)
    have hD : 0 ≤ D := by unfold D; positivity [Real.Gamma_pos_of_pos hm]
    refine ⟨D,s+2*m,hD,by unfold s; positivity,?_⟩
    intro d
    let F (q : GRSKAnchorOff (n+2)) := grskComplexSpectralAnchorWeight ν (d,q)
    let E := grskPeelAnchorCoordinates (n+1)
    let X := GRSKAnchorDiag (n+1)
    let Y := GRSKAnchorOff (n+1)
    let x : Fin (n+2) → ℝ := fun i ↦ -d i
    let L (e : X) := whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates x)
      (whittakerLogCoordinates (fun i ↦ -e i))
    let G (p : X × Y) := L p.1*grskComplexSpectralAnchorWeight (fun i ↦ ν i.castSucc) p
    have hF : F ∘ E.symm = G := by
      funext p
      change F (E.symm p) = _
      unfold F
      rw [grskComplexSpectralAnchorWeight_peel]
      change L (E (E.symm p)).1*grskComplexSpectralAnchorWeight (fun i ↦ ν i.castSucc) (E (E.symm p)) = _
      rw [MeasurableEquiv.apply_symm_apply]
    have hE := measurePreserving_grskPeelAnchorCoordinates (n+1)
    let R (e : X) := C*exp (s*∑ i, |x i|)*
      ∏ i, giventalTailEnvelope m (x i.castSucc) (x i.succ) (-e i)
    have hR₀ : Integrable R := by
      unfold R
      apply Integrable.const_mul
      exact Integrable.fintype_prod (fun i ↦
        (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
          (integral_giventalTailEnvelope_le hm _ _).1)
    have hM : Measurable G := by
      rw [← hF]
      exact ((measurable_grskComplexSpectralAnchorWeight_joint ν).comp
        (measurable_const.prodMk measurable_id)).comp E.symm.measurable
    have hBound (e : X) : (∫ q : Y, ‖G (e,q)‖) ≤ R e := by
      change (∫ q : Y, ‖L e*grskComplexSpectralAnchorWeight (fun i ↦ ν i.castSucc) (e,q)‖) ≤ R e
      simp only [norm_mul,integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (hInd e).2 (norm_nonneg _)).trans ?_
      have hEnv := giventalLink_norm_growth_envelope (ν (Fin.last (n+1))) k x (fun i ↦ -e i)
      simp only [abs_neg] at hEnv
      unfold R L
      calc
        _ = C*(‖whittakerGiventalLink (ν (Fin.last (n+1))) (whittakerLogCoordinates x)
          (whittakerLogCoordinates (fun i ↦ -e i))‖*exp (k*∑ i, |e i|)) := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hEnv hC
    have hG : Integrable G ((volume : Measure X).prod (volume : Measure Y)) := by
      refine (integrable_prod_iff hM.aestronglyMeasurable).mpr ⟨?_,?_⟩
      · exact ae_of_all _ fun e ↦ ((hInd e).1.const_mul (L e))
      · refine hR₀.mono' ?_ (ae_of_all _ fun e ↦ ?_)
        · exact hM.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hBound e
    have hI : Integrable F := ((hE.symm E).integrable_comp_emb E.symm.measurableEmbedding).mp
      (by rw [hF]; exact hG)
    refine ⟨hI,?_⟩
    change (∫ q, ‖F q‖) ≤ _
    rw [← (hE.symm E).integral_comp' (fun q ↦ ‖F q‖)]
    have hFn : (fun p : X × Y ↦ ‖F (E.symm p)‖) = fun p ↦ ‖G p‖ := by
      funext p
      exact congrArg norm (congrFun hF p)
    rw [hFn,integral_prod _ hG.norm]
    refine (integral_mono hG.norm.integral_prod_left hR₀ hBound).trans ?_
    have hRe : (∫ e : X, R e) = C*exp (s*∑ i, |x i|)*
        ∫ e : X, ∏ i, giventalTailEnvelope m (x i.castSucc) (x i.succ) (e i) := by
      unfold R
      rw [integral_const_mul]
      congr 1
      let f (e : X) := ∏ i, giventalTailEnvelope m (x i.castSucc) (x i.succ) (e i)
      exact (Measure.measurePreserving_neg (volume : Measure X)).integral_comp
        (MeasurableEquiv.neg X).measurableEmbedding f
    rw [hRe]
    refine (mul_le_mul_of_nonneg_left (integral_tailEnvelope_product_le hm x) (by positivity)).trans_eq ?_
    unfold D x
    simp only [abs_neg,add_mul,exp_add]
    ring

theorem integrable_grskComplexSpectralAnchorWeight_fiber {n : ℕ} (ν : Fin (n+1) → ℂ)
    (d : GRSKAnchorDiag (n+1)) :
    Integrable (fun q : GRSKAnchorOff (n+1) ↦ grskComplexSpectralAnchorWeight ν (d,q)) := by
  obtain ⟨_,_,_,_,h⟩ := grskComplexSpectralAnchorWeight_integrable_and_growth n ν
  exact (h d).1

/-- Unconditional rank recursion for the gRSK Whittaker integral on
every real diagonal. -/
theorem grskComplexWhittakerIntegral_rank_step_of_finite {n : ℕ} (ν : Fin (n+2) → ℂ)
    (d : GRSKAnchorDiag (n+2)) :
    grskComplexWhittakerIntegral ν d =
      ∫ e : GRSKAnchorDiag (n+1), whittakerGiventalLink (ν (Fin.last (n+1)))
        (whittakerLogCoordinates (fun i ↦ -d i)) (whittakerLogCoordinates (fun i ↦ -e i)) *
          grskComplexWhittakerIntegral (fun i ↦ ν i.castSucc) e :=
  grskComplexWhittakerIntegral_rank_step ν d (integrable_grskComplexSpectralAnchorWeight_fiber ν d)

end HalfSpaceKPZ.Polymer
