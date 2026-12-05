module

public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeEnvelope
public import HalfSpaceKPZ.Polymer.HermiteSoftEdgeLaplaceUniqueness
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Completeness of the Gaussian Hermite modes and the Mehler spectral expansion -/

noncomputable section

public section

open Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

private theorem ae_zero_of_exp_moments_zero {g : ℝ → ℝ}
    (mg : AEMeasurable g volume) (hg : ∀ t : ℝ, Integrable (fun x => g x*exp (t*x)) volume)
    (hm : ∀ n : ℕ, (∫ x, g x*x^n) = 0) : g =ᵐ[volume] 0 := by
  let s (b : Bool) := if b then (1:ℝ) else -1
  let f (b : Bool) (x : ℝ) := ENNReal.ofReal (s b*g x)
  let μ (b : Bool) := volume.withDensity (f b)
  have hf (b : Bool) : AEMeasurable (f b) volume := (mg.const_mul _).ennreal_ofReal
  have htop (b : Bool) : ∀ᵐ x ∂(volume : Measure ℝ), f b x < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hPos (b : Bool) (x : ℝ) : (f b x).toReal ≤ |g x| := by
    cases b
    · simpa only [f,s,Bool.false_eq_true,ite_false,neg_one_mul,ENNReal.toReal_ofReal'] using
        (max_le (neg_le_abs (g x)) (abs_nonneg (g x)))
    · simpa only [f,s,ite_true,one_mul,ENNReal.toReal_ofReal'] using
        (max_le (le_abs_self (g x)) (abs_nonneg (g x)))
  have hE (b : Bool) (t : ℝ) : Integrable (fun x : ℝ => exp (t*x)) (μ b) := by
    apply (integrable_withDensity_iff_integrable_smul₀' (hf b) (htop b)).2
    have hex : Measurable fun x : ℝ => exp (t*x) := by fun_prop
    apply (hg t).norm.mono' ((hf b).ennreal_toReal.smul hex.aemeasurable).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖(f b x).toReal*exp (t*x)‖ ≤ ‖g x*exp (t*x)‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (hPos b x) (abs_nonneg _)
  have (b : Bool) : IsFiniteMeasure (μ b) := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).1
    (by simpa only [zero_mul,exp_zero] using hE b 0)
  have hPow (b : Bool) (n : ℕ) : Integrable (fun x : ℝ => x^n) (μ b) :=
    integrable_pow_of_integrable_exp_mul (X := id) one_ne_zero (hE b 1) (hE b (-1)) n
  have hFp (b : Bool) (n : ℕ) : Integrable (fun x : ℝ => (f b x).toReal*x^n) volume :=
    (integrable_withDensity_iff_integrable_smul₀' (hf b) (htop b)).1 (hPow b n)
  have hM : μ true = μ false := by
    apply measure_eq_of_power_moments one_pos (fun t _ => hE true t) (fun t _ => hE false t)
    intro n
    have hEq (b : Bool) : (∫ x : ℝ, x^n ∂μ b) = ∫ x : ℝ, (f b x).toReal*x^n :=
      integral_withDensity_eq_integral_toReal_smul₀ (hf b) (htop b) _
    rw [hEq,hEq,←sub_eq_zero,←integral_sub (hFp true n) (hFp false n),←hm n]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [f,s,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,ENNReal.toReal_ofReal']
      rcases le_total 0 (g x) with h | h
      · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
        ring
  have hAE := (withDensity_eq_iff_of_sigmaFinite (hf true) (hf false)).1 hM
  apply hAE.mono
  intro x hx
  have he := congrArg ENNReal.toReal hx
  simp only [f,s,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_one_mul,ENNReal.toReal_ofReal'] at he
  rcases le_total 0 (g x) with h | h
  · simpa [max_eq_left h,max_eq_right (neg_nonpos.mpr h)] using he
  · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)] at he
    exact he

private theorem memLp_exp_mul_sqrt_heatKernel (t : ℝ) :
    MemLp (fun x : ℝ => exp (t*x)*√(heatKernel 1 x)) 2 (volume : Measure ℝ) := by
  have hc : Continuous (fun x : ℝ => exp (t*x)*√(heatKernel 1 x)) := by fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  have hI : Integrable (heatKernel 1) volume := integrable_heatKernel 1
  refine ((hI.comp_sub_right (2*t)).const_mul (exp (2*t^2))).congr (Eventually.of_forall fun x => ?_)
  change exp (2*t^2)*heatKernel 1 (x-2*t) = ‖exp (t*x)*√(heatKernel 1 x)‖^2
  rw [Real.norm_of_nonneg (mul_nonneg (exp_nonneg _) (sqrt_nonneg _)),mul_pow,
    sq_sqrt (heatKernel_nonneg _ _),←exp_natCast_mul]
  rw [heatKernel_apply,heatKernel_apply]
  simp only [NNReal.coe_one,mul_one,Nat.cast_ofNat]
  conv_lhs => rw [mul_left_comm,←exp_add]
  conv_rhs => rw [mul_left_comm,←exp_add]
  congr 2
  ring

private def gaussianHermitePolynomialSequence : Polynomial.Sequence ℝ where
  elems' := hermitePolynomial
  degree_eq' n := by
    rw [degree_eq_natDegree (hermitePolynomial_monic n).ne_zero,hermitePolynomial_natDegree]

/-- The Gaussian Hermite modes have zero orthogonal complement in Lebesgue
`L²`. The proof applies moment uniqueness to the positive and negative
parts of a Gaussian-weighted function. -/
theorem orthogonal_span_gaussianHermiteLp_eq_bot :
    (Submodule.span ℝ (range gaussianHermiteLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro F hF
  let g (x : ℝ) := F x*√(heatKernel 1 x)
  have mg : AEMeasurable g volume := (Lp.aestronglyMeasurable F).aemeasurable.mul
    (continuous_sqrt.comp (continuous_heatKernel 1)).measurable.aemeasurable
  have hExp (t : ℝ) : Integrable (fun x => g x*exp (t*x)) volume := by
    have h := (Lp.memLp F).integrable_mul (memLp_exp_mul_sqrt_heatKernel t)
    exact h.congr (Eventually.of_forall fun x => by change F x*(exp (t*x)*√(heatKernel 1 x)) = g x*exp (t*x); unfold g; ring)
  let B : Submodule ℝ ℝ[X] :=
    { carrier := {p | Integrable (fun x : ℝ => g x*p.eval x) volume ∧ (∫ x : ℝ, g x*p.eval x)=0}
      zero_mem' := by simp
      add_mem' := by
        intro p q hp hq
        change Integrable (fun x : ℝ => g x*(p+q).eval x) volume ∧ (∫ x : ℝ, g x*(p+q).eval x)=0
        simp_rw [eval_add,mul_add]
        exact ⟨hp.1.add hq.1,by rw [integral_add hp.1 hq.1,hp.2,hq.2,add_zero]⟩
      smul_mem' := by
        intro c p hp
        change Integrable (fun x : ℝ => g x*(c • p).eval x) volume ∧ (∫ x : ℝ, g x*(c • p).eval x)=0
        simp_rw [eval_smul,smul_eq_mul,mul_left_comm (g _)]
        exact ⟨hp.1.const_mul c,by rw [integral_const_mul,hp.2,mul_zero]⟩ }
  have hB (i : ℕ) : hermitePolynomial i ∈ B := by
    have hI := (Submodule.mem_orthogonal _ _).1 hF (gaussianHermiteLp i) (Submodule.subset_span (mem_range_self i))
    rw [L2.inner_def] at hI
    have hEq : (∫ x : ℝ, F x*gaussianHermiteFunction i x)=0 := by
      refine Eq.trans ?_ hI
      apply integral_congr_ae
      filter_upwards [coeFn_gaussianHermiteLp i] with x hx
      simp [hx,RCLike.inner_apply,mul_comm]
    have hi := (Lp.memLp F).integrable_mul (memLp_gaussianHermiteFunction i)
    have he (x : ℝ) : g x*(hermitePolynomial i).eval x = √(i.factorial:ℝ)*(F x*gaussianHermiteFunction i x) := by
      unfold g gaussianHermiteFunction
      field_simp
    change Integrable _ volume ∧ (∫ x : ℝ, g x*(hermitePolynomial i).eval x)=0
    simp_rw [he]
    exact ⟨hi.const_mul _,by rw [integral_const_mul,hEq,mul_zero]⟩
  have hSpan : Submodule.span ℝ (range hermitePolynomial) = ⊤ :=
    gaussianHermitePolynomialSequence.span (fun i => by
      change IsUnit (hermitePolynomial i).leadingCoeff
      rw [(hermitePolynomial_monic i).leadingCoeff]
      exact isUnit_one)
  have hTop : (⊤ : Submodule ℝ ℝ[X]) ≤ B := hSpan ▸ Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hB i)
  have hPower (n : ℕ) : (∫ x, g x*x^n) = 0 := by
    have he : (X^n : ℝ[X]) ∈ B := hTop Submodule.mem_top
    simpa only [eval_pow,eval_X] using he.2
  apply Lp.ext
  filter_upwards [ae_zero_of_exp_moments_zero mg hExp hPower,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hzero
  rw [hzero]
  exact (mul_eq_zero.mp hx).resolve_right (sqrt_pos.mpr (heatKernel_pos one_ne_zero _)).ne'

/-- The complete orthonormal basis of Gaussian Hermite functions. -/
@[expose] def gaussianHermiteHilbertBasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_gaussianHermiteLp orthogonal_span_gaussianHermiteLp_eq_bot

theorem coe_gaussianHermiteHilbertBasis : ⇑gaussianHermiteHilbertBasis = gaussianHermiteLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- The complete Mehler spectral sum, with exact coefficients and unit
Lebesgue normalization. -/
theorem hasSum_exp_mul_gaussianHermiteFunction_pair {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    HasSum (fun i : ℕ => exp (-(i:ℝ)*h)*gaussianHermiteFunction i x*gaussianHermiteFunction i y)
      (symmetricMehlerKernel h x y) := by
  let F (z : ℝ) := symmetricMehlerKernel (h/2) z
  let hF (z : ℝ) := memLp_symmetricMehlerKernel_row (half_pos hh) z
  let V (z : ℝ) : Lp ℝ 2 (volume : Measure ℝ) := (hF z).toLp (F z)
  have hV (z : ℝ) : (V z : ℝ → ℝ) =ᵐ[volume] F z := (hF z).coeFn_toLp
  have hInner (i : ℕ) (z : ℝ) : ⟪gaussianHermiteLp i,V z⟫ =
      exp (-((i:ℝ)*(h/2)))*gaussianHermiteFunction i z := by
    rw [L2.inner_def,←integral_symmetricMehlerKernel_mul_gaussianHermiteFunction i (half_pos hh) z]
    apply integral_congr_ae
    filter_upwards [coeFn_gaussianHermiteLp i,hV z] with r hr hs
    simp [hr,hs,RCLike.inner_apply,mul_comm,F]
  have hZ : ⟪V x,V y⟫ = symmetricMehlerKernel h x y := by
    rw [L2.inner_def,←show h/2+h/2=h by ring,←integral_symmetricMehlerKernel_mul (half_pos hh) (half_pos hh)]
    apply integral_congr_ae
    filter_upwards [hV x,hV y] with r hr hs
    simp [hr,hs,RCLike.inner_apply,symmetricMehlerKernel_symmetric (half_pos hh) y r,mul_comm,F]
  have hs := gaussianHermiteHilbertBasis.hasSum_inner_mul_inner (V x) (V y)
  rw [hZ] at hs
  convert hs using 1
  funext i
  rw [show gaussianHermiteHilbertBasis i = gaussianHermiteLp i from congrFun coe_gaussianHermiteHilbertBasis i,
    real_inner_comm (gaussianHermiteLp i) (V x),hInner,hInner]
  symm
  rw [show exp (-((i:ℝ)*(h/2)))*gaussianHermiteFunction i x*(exp (-((i:ℝ)*(h/2)))*gaussianHermiteFunction i y) =
    (exp (-((i:ℝ)*(h/2)))*exp (-((i:ℝ)*(h/2))))*gaussianHermiteFunction i x*gaussianHermiteFunction i y by ring,
    ←exp_add]
  congr 3
  ring

end HalfSpaceKPZ.Polymer
