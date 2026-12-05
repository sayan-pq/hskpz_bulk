module

public import HalfSpaceKPZ.Polymer.WhittakerBoundaryDomination
public import HalfSpaceKPZ.Polymer.WhittakerHalfSquareComplex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # A normalized and translated Baxter step for spectral regularization -/

noncomputable section

public section

open Finset Filter MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

/-- A forward Baxter step whose positive output coordinates have been
divided by the shape parameter. -/
@[expose] def whittakerNormalizedBaxterKernel {n : ℕ} (p : ℝ) (x z : Fin (n+1) → ℝ) : ℂ :=
  ((Complex.Gamma (p:ℂ))^(n+1))⁻¹ *
    whittakerBaxterKernel (p:ℂ) (whittakerLogCoordinates x)
      (whittakerLogCoordinates (fun i ↦ z i+log p))

/-- The common output translation gives the normalized eigenvalue of the
virtual Baxter step, with absolute convergence. -/
theorem integral_whittakerNormalizedBaxterKernel_grskComplexWhittakerIntegral
    {n : ℕ} (p : ℝ) (ν : Fin (n+1) → ℂ)
    (h : ∀ i, 0 < ((p:ℂ)+ν i).re) (x : Fin (n+1) → ℝ) :
    let F (z : Fin (n+1) → ℝ) := whittakerNormalizedBaxterKernel p x z *
      grskComplexWhittakerIntegral ν (fun i ↦ -z i)
    Integrable F ∧
    (∫ z, F z) = (∏ i, Complex.exp (-(log p:ℂ)*ν i)*Complex.Gamma ((p:ℂ)+ν i) /
        Complex.Gamma (p:ℂ)) * grskComplexWhittakerIntegral ν (fun i ↦ -x i) := by
  intro F
  let X := Fin (n+1) → ℝ
  let c : X := fun _ ↦ log p
  let E := (Homeomorph.addRight c).toMeasurableEquiv
  have hE : MeasurePreserving E volume volume := measurePreserving_add_right volume c
  let G (z : X) := whittakerBaxterKernel (p:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates z) *
    grskComplexWhittakerIntegral ν (fun i ↦ -z i)
  let A := ((Complex.Gamma (p:ℂ))^(n+1))⁻¹ * Complex.exp (-(log p:ℂ)*∑ i, ν i)
  have he : F = fun z : X ↦ A * G (E z) := by
    funext z
    have hT := grskComplexWhittakerIntegral_translate ν (log p) (fun i ↦ -(E z i))
    have hD (i : Fin (n+1)) : -(E z i)+log p = -z i := by
      change -(z i+log p)+log p = -z i
      ring
    simp_rw [hD] at hT
    change ((Complex.Gamma (p:ℂ))^(n+1))⁻¹ *
      whittakerBaxterKernel (p:ℂ) (whittakerLogCoordinates x) (whittakerLogCoordinates (E z)) *
      grskComplexWhittakerIntegral ν (fun i ↦ -z i) = A * G (E z)
    rw [hT]
    unfold A G
    ring
  obtain ⟨hG,hInt⟩ := integral_whittakerForwardBaxter_grskComplexWhittakerIntegral n (p:ℂ) ν h x
  have hGC : Integrable (G ∘ E) := hE.integrable_comp_of_integrable (show Integrable G from hG)
  constructor
  · rw [he]
    exact hGC.const_mul A
  rw [he,integral_const_mul,hE.integral_comp' G]
  change A * (∫ z : X, G z) = _
  rw [show (∫ z : X, G z) = _ from hInt]
  have hA : A * (∏ i, Complex.Gamma ((p:ℂ)+ν i)) =
      ∏ i, Complex.exp (-(log p:ℂ)*ν i)*Complex.Gamma ((p:ℂ)+ν i) / Complex.Gamma (p:ℂ) := by
    unfold A
    simp_rw [div_eq_mul_inv,prod_mul_distrib,← Complex.exp_sum,← mul_sum,
      prod_const,card_univ,Fintype.card_fin,inv_pow]
    ring
  rw [← mul_assoc,hA]


/-- The log density of a Gamma variable divided by its shape, in the
complex notation of the Baxter integral. -/
@[expose] def whittakerNormalizedGammaLogWeight (p y : ℝ) : ℂ :=
  (Complex.Gamma (p:ℂ))⁻¹ * Complex.exp ((p:ℂ)*(log p:ℂ)) *
    complexScaledLogInverseGammaWeight (p:ℂ) p (-y)

theorem integrable_whittakerNormalizedGammaLogWeight {p : ℝ} (hp : 0 < p) :
    Integrable (whittakerNormalizedGammaLogWeight p) := by
  have hP := integrable_complexScaledLogInverseGammaWeight (by exact hp : 0 < (p:ℂ).re) hp
  have hN := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hP
  exact hN.const_mul _

theorem integral_whittakerNormalizedGammaLogWeight {p : ℝ} (hp : 0 < p) :
    (∫ y, whittakerNormalizedGammaLogWeight p y) = 1 := by
  unfold whittakerNormalizedGammaLogWeight
  let e := MeasurableEquiv.neg ℝ
  have hE : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hi : (∫ y : ℝ, complexScaledLogInverseGammaWeight (p:ℂ) p (-y)) =
      ∫ y : ℝ, complexScaledLogInverseGammaWeight (p:ℂ) p y :=
    hE.integral_comp' (complexScaledLogInverseGammaWeight (p:ℂ) p)
  rw [integral_const_mul,hi,integral_complexScaledLogInverseGammaWeight (by exact hp : 0 < (p:ℂ).re) hp]
  have hG : Complex.Gamma (p:ℂ) ≠ 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Gamma_pos_of_pos hp).ne'
  have hE : Complex.exp ((p:ℂ)*(log p:ℂ))*Complex.exp (-(p:ℂ)*(log p:ℂ)) = 1 := by
    rw [← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero]
  calc
    _ = ((Complex.Gamma (p:ℂ))⁻¹*Complex.Gamma (p:ℂ)) *
      (Complex.exp ((p:ℂ)*(log p:ℂ))*Complex.exp (-(p:ℂ)*(log p:ℂ))) := by ring
    _ = _ := by rw [hE,inv_mul_cancel₀ hG,mul_one]


/-- The normalized Gamma log weight has its Euler Mellin transform. -/
theorem integral_whittakerNormalizedGammaLogWeight_mul_character {p : ℝ} (hp : 0 < p)
    (ν : ℂ) (hν : 0 < ((p:ℂ)+ν).re) :
    Integrable (fun y ↦ whittakerNormalizedGammaLogWeight p y*Complex.exp (ν*(y:ℂ))) ∧
      (∫ y, whittakerNormalizedGammaLogWeight p y*Complex.exp (ν*(y:ℂ))) =
        Complex.exp (-(log p:ℂ)*ν)*Complex.Gamma ((p:ℂ)+ν)/Complex.Gamma (p:ℂ) := by
  let e := MeasurableEquiv.neg ℝ
  have hE : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  let A := (Complex.Gamma (p:ℂ))⁻¹*Complex.exp ((p:ℂ)*(log p:ℂ))
  let F := complexScaledLogInverseGammaWeight ((p:ℂ)+ν) p
  have he (y : ℝ) :
      whittakerNormalizedGammaLogWeight p y*Complex.exp (ν*(y:ℂ)) = A * F (e y) := by
    unfold A F whittakerNormalizedGammaLogWeight complexScaledLogInverseGammaWeight
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    change -((p*exp (-(-y)):ℝ):ℂ)-(p:ℂ)*((-y:ℝ):ℂ)+ν*(y:ℂ) =
      -((p*exp (-(-y)):ℝ):ℂ)-((p:ℂ)+ν)*((-y:ℝ):ℂ)
    push_cast
    ring
  have hF : Integrable F := integrable_complexScaledLogInverseGammaWeight hν hp
  have hI : Integrable (F ∘ e) := hE.integrable_comp_of_integrable hF
  refine ⟨(hI.const_mul A).congr (ae_of_all _ fun y ↦ (he y).symm),?_⟩
  simp_rw [he,integral_const_mul,hE.integral_comp' F]
  have hV : (∫ y, F y) = Complex.exp (-((p:ℂ)+ν)*(log p:ℂ))*Complex.Gamma ((p:ℂ)+ν) :=
    integral_complexScaledLogInverseGammaWeight hν hp
  rw [hV]
  unfold A
  have hx : Complex.exp ((p:ℂ)*(log p:ℂ))*Complex.exp (-((p:ℂ)+ν)*(log p:ℂ)) =
      Complex.exp (-(log p:ℂ)*ν) := by rw [← Complex.exp_add]; congr 1; ring
  calc
    _ = (Complex.exp ((p:ℂ)*(log p:ℂ))*Complex.exp (-((p:ℂ)+ν)*(log p:ℂ))) *
        Complex.Gamma ((p:ℂ)+ν)/Complex.Gamma (p:ℂ) := by rw [div_eq_mul_inv]; ring
    _ = _ := by rw [hx]


private theorem ascPochhammer_eval_eq_prod_range (s : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval s = ∏ j ∈ Finset.range n, (s+(j:ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right,Polynomial.eval_mul,ih,Finset.prod_range_succ]
    simp

private theorem tendsto_whittakerGammaRatio_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ Complex.exp (-(log (N:ℝ):ℂ)*s) *
      Complex.Gamma ((N:ℂ)+1+s)/Complex.Gamma ((N:ℂ)+1)) atTop (nhds 1) := by
  have hG := Complex.Gamma_ne_zero_of_re_pos hs
  have hPos (k : ℕ) : s ≠ -(k:ℂ) := by
    intro hk
    rw [hk,Complex.neg_re,← Complex.ofReal_natCast,Complex.ofReal_re] at hs
    exact (neg_nonpos.mpr (Nat.cast_nonneg _)).not_gt hs
  have ht := (tendsto_const_nhds (x := Complex.Gamma s)).div (Complex.GammaSeq_tendsto_Gamma s) hG
  rw [div_self hG] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hfac : (N.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hProd : (∏ j ∈ Finset.range (N+1), (s+(j:ℂ))) ≠ 0 := prod_ne_zero_iff.mpr
    fun j _ ↦ fun hj ↦ hPos j (eq_neg_of_add_eq_zero_left hj)
  have hRec := Complex.Gamma_add_nat_div_Gamma_eq (n := N+1) s hPos
  rw [ascPochhammer_eval_eq_prod_range,div_eq_iff hG] at hRec
  change Complex.Gamma s / Complex.GammaSeq s N = _
  unfold Complex.GammaSeq
  rw [Complex.cpow_def_of_ne_zero hN0,← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg _)]
  simp only [Complex.ofReal_natCast,Complex.Gamma_nat_eq_factorial]
  have hG' : Complex.Gamma ((N:ℂ)+1+s) =
      (∏ j ∈ Finset.range (N+1), (s+(j:ℂ)))*Complex.Gamma s := by
    convert hRec using 2
    push_cast
    ring
  rw [hG']
  have hE : Complex.exp ((log (N:ℝ):ℂ)*s) ≠ 0 := Complex.exp_ne_zero _
  have hInv : Complex.exp (-(log (N:ℝ):ℂ)*s) = (Complex.exp ((log (N:ℝ):ℂ)*s))⁻¹ := by
    rw [neg_mul,Complex.exp_neg]
  rw [hInv]
  field_simp [hE,hfac,hProd]

/-- The Euler sequence gives the Baxter factor's limit when the positive
shape tends to infinity through the integers. The scale is the shape
minus one, which has the same limiting ratio to the shape. -/
theorem tendsto_whittakerGammaRatio (s : ℂ) :
    Tendsto (fun N : ℕ ↦ Complex.exp (-(log (N:ℝ):ℂ)*s) *
      Complex.Gamma ((N:ℂ)+1+s)/Complex.Gamma ((N:ℂ)+1)) atTop (nhds 1) := by
  let P (z : ℂ) := Tendsto (fun N : ℕ ↦ Complex.exp (-(log (N:ℝ):ℂ)*z) *
    Complex.Gamma ((N:ℂ)+1+z)/Complex.Gamma ((N:ℂ)+1)) atTop (nhds 1)
  have hStep (z : ℂ) (hZ : P (z+1)) : P z := by
    have hR : Tendsto (fun N : ℕ ↦ (N:ℂ)/((N:ℂ)+1+z)) atTop (nhds 1) := by
      have hInv : Tendsto (fun N : ℕ ↦ Complex.ofReal ((N:ℝ)⁻¹)) atTop (nhds 0) := by
        have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
        change Tendsto (fun N : ℕ ↦ Complex.ofReal ((N:ℝ)⁻¹)) atTop (nhds (Complex.ofReal 0)) at ht
        simpa only [Complex.ofReal_zero] using ht
      have hv := (tendsto_const_nhds (x := (1:ℂ))).div
        ((hInv.const_mul (1+z)).const_add 1) (by simp)
      simp only [mul_zero,add_zero,div_one] at hv
      refine hv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      change (1:ℂ)/(1+(1+z)*Complex.ofReal ((N:ℝ)⁻¹)) = _
      rw [Complex.ofReal_inv,Complex.ofReal_natCast,← div_eq_mul_inv]
      have he : 1+(1+z)/(N:ℂ) = ((N:ℂ)+1+z)/(N:ℂ) := by
        field_simp [hN0]
        ring
      rw [he,one_div,inv_div]
    have ht := hZ.mul hR
    rw [one_mul] at ht
    change Tendsto _ atTop (nhds 1)
    refine ht.congr' ?_
    obtain ⟨M,hM⟩ := exists_nat_ge (|z.re|+1)
    filter_upwards [eventually_ge_atTop (max M 1)] with N hN
    have hNpos : 0 < (N:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
    have hNr : 0 < (((N:ℂ)+1+z)).re := by
      have hGe : (M:ℝ) ≤ N := Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)
      rw [Complex.add_re,Complex.add_re,← Complex.ofReal_natCast,Complex.ofReal_re,Complex.one_re]
      linarith [neg_abs_le z.re]
    have hNZ : (N:ℂ)+1+z ≠ 0 := fun he ↦ by rw [he,Complex.zero_re] at hNr; linarith
    have hArg : (N:ℂ)+1+(z+1) = ((N:ℂ)+1+z)+1 := by ring
    rw [hArg,Complex.Gamma_add_one _ hNZ]
    have hExp : Complex.exp (-(log (N:ℝ):ℂ)*(z+1))*(N:ℂ) =
        Complex.exp (-(log (N:ℝ):ℂ)*z) := by
      have he : (N:ℂ) = Complex.exp (log (N:ℝ):ℂ) := by
        rw [← Complex.ofReal_exp,exp_log hNpos,Complex.ofReal_natCast]
      rw [he,← Complex.exp_add]
      congr 1
      ring
    calc
      _ = (Complex.exp (-(log (N:ℝ):ℂ)*(z+1))*(N:ℂ)) *
          Complex.Gamma ((N:ℂ)+1+z)/Complex.Gamma ((N:ℂ)+1) := by field_simp [hNZ]
      _ = _ := by rw [hExp]
  obtain ⟨M,hM⟩ := exists_nat_gt (-s.re)
  have hEnd : P (s+(M:ℂ)) := tendsto_whittakerGammaRatio_of_re_pos (by
    rw [Complex.add_re,← Complex.ofReal_natCast,Complex.ofReal_re]
    linarith)
  have hAll : ∀ k : ℕ, k ≤ M → P (s+(k:ℂ)) := by
    intro k hk
    exact Nat.decreasingInduction' (motive := fun j ↦ P (s+(j:ℂ)))
      (fun j _ _ hj ↦ hStep _ (by simpa only [Nat.cast_succ,add_assoc] using hj)) hk hEnd
  simpa only [Nat.cast_zero,add_zero] using hAll 0 (Nat.zero_le M)


/-- The normalized spectral factors with the shape itself as scale tend
to one. This includes imaginary and shifted real characters. -/
theorem tendsto_whittakerNormalizedGammaRatio (s : ℂ) :
    Tendsto (fun N : ℕ ↦ Complex.exp (-(log ((N:ℝ)+1):ℂ)*s) *
      Complex.Gamma ((N:ℂ)+1+s)/Complex.Gamma ((N:ℂ)+1)) atTop (nhds 1) := by
  have hR : Tendsto (fun N : ℕ ↦ (N:ℝ)/(N+1:ℝ)) atTop (nhds 1) := by
    have h := tendsto_add_mul_div_add_mul_atTop_nhds (0:ℝ) 1 1 (d := 1) one_ne_zero
    simpa only [one_mul,zero_add,div_one,add_comm _ (1:ℝ)] using h
  have hLog : Tendsto (fun N : ℕ ↦ log ((N:ℝ)/(N+1:ℝ))) atTop (nhds 0) := by
    have h := (continuousAt_log one_ne_zero).tendsto.comp hR
    simpa only [log_one,Function.comp_def] using h
  have hc : Tendsto (fun N : ℕ ↦ (log ((N:ℝ)/(N+1:ℝ)):ℂ)) atTop (nhds 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hLog
    simpa only [Complex.ofReal_zero,Function.comp_def] using h
  have hExp : Tendsto (fun N : ℕ ↦ Complex.exp ((log ((N:ℝ)/(N+1:ℝ)):ℂ)*s)) atTop (nhds 1) := by
    have h := Complex.continuous_exp.continuousAt.tendsto.comp (hc.mul_const s)
    simpa only [zero_mul,Complex.exp_zero,Function.comp_def] using h
  have ht := hExp.mul (tendsto_whittakerGammaRatio s)
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have h₁ : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have h₂ : (N:ℝ)+1 ≠ 0 := by positivity
  change Complex.exp ((log ((N:ℝ)/(N+1:ℝ)):ℂ)*s) *
    (Complex.exp (-(log (N:ℝ):ℂ)*s) * Complex.Gamma _ / Complex.Gamma _) = _
  rw [log_div h₁ h₂,Complex.ofReal_sub,← mul_div_assoc,← mul_assoc,← Complex.exp_add]
  congr 3
  ring

/-- The normalized Baxter multiplier in every finite rank converges
pointwise to one. -/
theorem tendsto_whittakerNormalizedBaxterMultiplier {n : ℕ} (ν : Fin (n+1) → ℂ) :
    Tendsto (fun N : ℕ ↦ ∏ i, Complex.exp (-(log ((N:ℝ)+1):ℂ)*ν i) *
      Complex.Gamma ((N:ℂ)+1+ν i)/Complex.Gamma ((N:ℂ)+1)) atTop (nhds 1) := by
  have h := tendsto_finsetProd (univ : Finset (Fin (n+1))) fun i _ ↦
    tendsto_whittakerNormalizedGammaRatio (ν i)
  simpa only [Finset.prod_const_one] using h


theorem whittakerNormalizedGammaLogWeight_eq_ofReal (p y : ℝ) :
    whittakerNormalizedGammaLogWeight p y =
      (((Gamma p)⁻¹ * exp (p*log p) * exp (-(p*exp y)+p*y):ℝ):ℂ) := by
  unfold whittakerNormalizedGammaLogWeight complexScaledLogInverseGammaWeight
  rw [Complex.Gamma_ofReal]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_exp,neg_neg]
  congr 2
  push_cast
  ring

/-- Imaginary characters give normalized Baxter factors of modulus at
most one. -/
theorem norm_whittakerNormalizedGammaRatio_le_one {p : ℝ} (hp : 0 < p) {s : ℂ} (hs : s.re = 0) :
    ‖Complex.exp (-(log p:ℂ)*s)*Complex.Gamma ((p:ℂ)+s)/Complex.Gamma (p:ℂ)‖ ≤ 1 := by
  have hS : 0 < ((p:ℂ)+s).re := by simpa only [Complex.add_re,Complex.ofReal_re,hs,add_zero] using hp
  rw [← (integral_whittakerNormalizedGammaLogWeight_mul_character hp s hS).2]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  have hE (y : ℝ) : ‖Complex.exp (s*(y:ℂ))‖ = 1 := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hs,
      zero_mul,exp_zero]
  simp_rw [norm_mul,hE,mul_one]
  have hW (y : ℝ) : (‖whittakerNormalizedGammaLogWeight p y‖:ℂ) = whittakerNormalizedGammaLogWeight p y := by
    rw [whittakerNormalizedGammaLogWeight_eq_ofReal,Complex.norm_of_nonneg (by positivity [Gamma_pos_of_pos hp])]
  rw [integral_norm_eq_norm_integral_of_real_nonneg _ hW,integral_whittakerNormalizedGammaLogWeight hp,norm_one]

/-- For an absolutely integrable spectral product, inserting the
normalized Baxter multiplier and then sending the shape to infinity
preserves its integral. -/
theorem tendsto_integral_whittakerNormalizedBaxterMultiplier {n : ℕ}
    {μ : Measure (Fin (n+1) → ℝ)} {f : (Fin (n+1) → ℝ) → ℂ} (hf : Integrable f μ) :
    Tendsto (fun N : ℕ ↦ ∫ ξ, f ξ *
      (∏ i, Complex.exp (-(log ((N:ℝ)+1):ℂ)*((ξ i:ℂ)*Complex.I)) *
        Complex.Gamma ((N:ℂ)+1+(ξ i:ℂ)*Complex.I)/Complex.Gamma ((N:ℂ)+1)) ∂μ)
      atTop (nhds (∫ ξ, f ξ ∂μ)) := by
  let γ (ξ : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℂ := (ξ i:ℂ)*Complex.I
  let A (N : ℕ) (ξ : Fin (n+1) → ℝ) (i : Fin (n+1)) :=
    Complex.exp (-(log ((N:ℝ)+1):ℂ)*γ ξ i) * Complex.Gamma ((N:ℂ)+1+γ ξ i) /
      Complex.Gamma ((N:ℂ)+1)
  let G (N : ℕ) (ξ : Fin (n+1) → ℝ) := f ξ * ∏ i, A N ξ i
  have mA (N : ℕ) (i : Fin (n+1)) : Continuous (fun ξ ↦ A N ξ i) := by
    have hDom (ξ : Fin (n+1) → ℝ) (k : ℕ) : ((N:ℂ)+1+γ ξ i) ≠ -(k:ℂ) := by
      intro h
      have he := congrArg Complex.re h
      simp only [γ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,zero_mul,sub_zero,Complex.add_re,Complex.neg_re,Complex.natCast_re,
        Complex.one_re,add_zero] at he
      linarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) k]
    have hPar : Continuous (fun ξ ↦ (N:ℂ)+1+γ ξ i) := by unfold γ; fun_prop
    have hGamma : Continuous (fun ξ ↦ Complex.Gamma ((N:ℂ)+1+γ ξ i)) :=
      continuous_iff_continuousAt.mpr fun x ↦ by
        change ContinuousAt (Complex.Gamma ∘ (fun ξ : Fin (n+1) → ℝ ↦ (N:ℂ)+1+γ ξ i)) x
        exact ContinuousAt.comp (f := fun ξ : Fin (n+1) → ℝ ↦ (N:ℂ)+1+γ ξ i) (x := x)
          (Complex.continuousAt_Gamma _ (hDom x)) hPar.continuousAt
    have hExp : Continuous (fun ξ ↦ Complex.exp (-(log ((N:ℝ)+1):ℂ)*γ ξ i)) := by
      unfold γ
      fun_prop
    exact (hExp.mul hGamma).div_const _
  have hm (N : ℕ) : AEStronglyMeasurable (G N) μ :=
    hf.aestronglyMeasurable.mul ((continuous_finsetProd _ (fun i _ ↦ mA N i)).aestronglyMeasurable)
  have hB (N : ℕ) (ξ : Fin (n+1) → ℝ) : ‖G N ξ‖ ≤ ‖f ξ‖ := by
    unfold G
    rw [norm_mul,norm_prod]
    apply mul_le_of_le_one_right (norm_nonneg _)
    have hi (i : Fin (n+1)) : ‖A N ξ i‖ ≤ 1 := by
      have h : (γ ξ i).re = 0 := by simp [γ,Complex.mul_re,Complex.I_re]
      simpa only [A,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one] using
        norm_whittakerNormalizedGammaRatio_le_one (by positivity : 0 < (N:ℝ)+1) h
    have hb : (∏ i : Fin (n+1), ‖A N ξ i‖) ≤ ∏ _ : Fin (n+1), (1:ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hi i)
    simpa only [Finset.prod_const_one] using hb
  have ht (ξ : Fin (n+1) → ℝ) : Tendsto (fun N ↦ G N ξ) atTop (nhds (f ξ)) := by
    simpa only [G,A,mul_one] using (tendsto_whittakerNormalizedBaxterMultiplier (γ ξ)).const_mul (f ξ)
  exact tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖f ξ‖)
    (Eventually.of_forall hm) (Eventually.of_forall fun N ↦ ae_of_all _ (hB N)) hf.norm
    (ae_of_all _ ht)

end HalfSpaceKPZ.Polymer
