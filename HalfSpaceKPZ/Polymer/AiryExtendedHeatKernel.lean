module

public import HalfSpaceKPZ.Polymer.AiryContour
public import HalfSpaceKPZ.Polymer.FourierPlancherelIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The Airy heat kernel from the regularized Airy contour -/

noncomputable section

public section

open Complex Filter MeasureTheory Real Set
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace HalfSpaceKPZ.Polymer

private def shiftedAiryMultiplier (a x ξ : ℝ) : ℂ :=
  Complex.exp ((↑(-2*π*ξ*x):ℂ)*I) * airyFourierMultiplier a ξ

private theorem norm_shiftedAiryMultiplier (a x ξ : ℝ) :
    ‖shiftedAiryMultiplier a x ξ‖ = Real.exp (a^3/3)*Real.exp (-a*(2*π*ξ)^2) := by
  rw [shiftedAiryMultiplier,norm_mul,Complex.norm_exp,norm_airyFourierMultiplier]
  simp

private theorem fourier_shiftedAiryMultiplier (a x r : ℝ) :
    𝓕 (shiftedAiryMultiplier a x) r = 𝓕 (airyFourierMultiplier a) (r+x) := by
  rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  rw [shiftedAiryMultiplier,smul_eq_mul,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem continuous_shiftedAiryMultiplier (a x : ℝ) : Continuous (shiftedAiryMultiplier a x) :=
  (by fun_prop : Continuous (fun ξ : ℝ => Complex.exp ((↑(-2*π*ξ*x):ℂ)*I))).mul
    (continuous_airyFourierMultiplier a)

private theorem integrable_shiftedAiryMultiplier {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (shiftedAiryMultiplier a x) := by
  have hG := (integrable_exp_neg_mul_sq (show 0 < a*(2*π)^2 by positivity)).const_mul (Real.exp (a^3/3))
  apply hG.mono' (continuous_shiftedAiryMultiplier a x).aestronglyMeasurable
  exact Eventually.of_forall fun ξ => by rw [norm_shiftedAiryMultiplier]; ring_nf; exact le_rfl

private theorem memLp_shiftedAiryMultiplier {a : ℝ} (ha : 0 < a) (x : ℝ) :
    MemLp (shiftedAiryMultiplier a x) 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_shiftedAiryMultiplier a x).aestronglyMeasurable).mpr
  have hG := (integrable_exp_neg_mul_sq (show 0 < 2*a*(2*π)^2 by positivity)).const_mul (Real.exp (2*a^3/3))
  convert hG using 1
  funext ξ
  rw [norm_shiftedAiryMultiplier,mul_pow,← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  push_cast
  congr 1 <;> congr 1 <;> ring

private theorem integral_inner_fourier_eq {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2 (volume : Measure ℝ)) (hg₂ : MemLp g 2 (volume : Measure ℝ)) :
    (∫ r, ⟪𝓕 f r,𝓕 g r⟫_ℂ) = ∫ r, ⟪f r,g r⟫_ℂ := by
  let F : Lp ℂ 2 (volume : Measure ℝ) := hf₂.toLp f
  let G : Lp ℂ 2 (volume : Measure ℝ) := hg₂.toLp g
  have h₁ : (∫ r, ⟪𝓕 f r,𝓕 g r⟫_ℂ) = ⟪𝓕 F,𝓕 G⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae_fourier_integral_eq_Lp hf hf₂,ae_fourier_integral_eq_Lp hg hg₂] with r hr hs
    rw [hr,hs]
  have h₂ : (∫ r, ⟪f r,g r⟫_ℂ) = ⟪F,G⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp,hg₂.coeFn_toLp] with r hr hs
    exact congrArg₂ (inner ℂ) hr.symm hs.symm
  rw [h₁,h₂]
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map _ _

private theorem fourier_shiftedAiryMultiplier_eq {a : ℝ} (ha : 0 < a) (x r : ℝ) :
    𝓕 (shiftedAiryMultiplier a x) r = (Real.exp (a*(r+x)):ℂ)*(airyAi (r+x):ℂ) := by
  rw [fourier_shiftedAiryMultiplier,ofReal_airyAi_eq_fourier ha]
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  rw [show a*(r+x)+(-a)*(r+x) = 0 by ring,Real.exp_zero,Complex.ofReal_one,one_mul]

private theorem inner_shiftedAiryMultiplier (a x y ξ : ℝ) :
    ⟪shiftedAiryMultiplier a x ξ,shiftedAiryMultiplier a y ξ⟫_ℂ =
      Complex.exp ((↑(-2*π*ξ*(y-x)):ℂ)*I) *
      ((Real.exp (2*a^3/3)*Real.exp (-(2*a)*(2*π*ξ)^2):ℝ):ℂ) := by
  rw [RCLike.inner_apply']
  change conj (shiftedAiryMultiplier a x ξ) * shiftedAiryMultiplier a y ξ = _
  simp only [shiftedAiryMultiplier,map_mul,← Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I]
  rw [show Complex.exp (↑(-2*π*ξ*x:ℝ)*(-I)) * conj (airyFourierMultiplier a ξ) *
      (Complex.exp ((↑(-2*π*ξ*y):ℂ)*I) * airyFourierMultiplier a ξ) =
      (Complex.exp (↑(-2*π*ξ*x:ℝ)*(-I))*Complex.exp ((↑(-2*π*ξ*y):ℂ)*I)) *
      (conj (airyFourierMultiplier a ξ)*airyFourierMultiplier a ξ) by ring,
    ← Complex.exp_add,Complex.conj_mul',norm_airyFourierMultiplier,← Complex.ofReal_pow,mul_pow,
    ← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  have hphase : (↑(-2*π*ξ*x:ℝ):ℂ)*(-I)+(↑(-2*π*ξ*y:ℝ):ℂ)*I =
      (↑(-2*π*ξ*(y-x):ℝ):ℂ)*I := by push_cast; ring
  rw [hphase]
  push_cast
  ring_nf

private theorem fourier_airyHeatGaussian {t : ℝ} (ht : 0 < t) (z : ℝ) :
    𝓕 (fun ξ : ℝ => (Real.exp (-t*(2*π*ξ)^2):ℂ)) z =
      ((1/√(4*π*t)*Real.exp (-z^2/(4*t)) : ℝ):ℂ) := by
  let b := 4*π*t
  have hb : 0 < b := by dsimp [b]; positivity
  have h := congrFun (fourier_gaussian_pi (b := b) (show 0 < (b:ℂ).re from hb)) z
  have hfun : (fun ξ : ℝ => (Real.exp (-t*(2*π*ξ)^2):ℂ)) =
      fun ξ : ℝ => Complex.exp (-(π:ℂ)*(b:ℂ)*(ξ:ℂ)^2) := by
    funext ξ
    rw [Complex.ofReal_exp]
    congr 1
    dsimp [b]
    push_cast
    ring
  rw [hfun,h]
  change 1 / (b:ℂ) ^ (1/2:ℂ) * Complex.exp (-(π:ℂ)/(b:ℂ)*(z:ℂ)^2) =
    ((1/√b*Real.exp (-z^2/(4*t)):ℝ):ℂ)
  have hb' : (√b:ℂ) = (b:ℂ) ^ (1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hb.le]
    push_cast
    rfl
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_exp]
  rw [hb']
  congr 2
  dsimp [b]
  push_cast
  field_simp [pi_ne_zero,ht.ne']

/-- The full spectral Airy integral is the explicit heat kernel of the
Airy Hamiltonian. Its Gaussian term gives the complement term in the
extended Airy kernel between distinct times. -/
theorem integral_exp_mul_airyAi_pair_eq_airyHeatKernel {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    (∫ r : ℝ, Real.exp (t*r)*airyAi (x+r)*airyAi (y+r)) =
      1/√(4*π*t)*Real.exp (t^3/12-t*(x+y)/2-(y-x)^2/(4*t)) := by
  let a := t/2
  have ha : 0 < a := half_pos ht
  let f := shiftedAiryMultiplier a x
  let g := shiftedAiryMultiplier a y
  let S := ∫ r : ℝ, Real.exp (t*r)*airyAi (x+r)*airyAi (y+r)
  let G (ξ : ℝ) := (Real.exp (-t*(2*π*ξ)^2):ℂ)
  have hP := integral_inner_fourier_eq (integrable_shiftedAiryMultiplier ha x)
    (integrable_shiftedAiryMultiplier ha y) (memLp_shiftedAiryMultiplier ha x)
    (memLp_shiftedAiryMultiplier ha y)
  have hleft : (∫ r, ⟪𝓕 f r,𝓕 g r⟫_ℂ) = (Real.exp (a*(x+y)):ℂ)*(S:ℂ) := by
    rw [show (S:ℂ) = ∫ r : ℝ, ↑(Real.exp (t*r)*airyAi (x+r)*airyAi (y+r)) from
      integral_complex_ofReal.symm,← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun r => ?_)
    rw [show f = shiftedAiryMultiplier a x from rfl,show g = shiftedAiryMultiplier a y from rfl,
      fourier_shiftedAiryMultiplier_eq ha,fourier_shiftedAiryMultiplier_eq ha,RCLike.inner_apply']
    change conj ((Real.exp (a*(r+x)):ℂ)*(airyAi (r+x):ℂ)) *
        ((Real.exp (a*(r+y)):ℂ)*(airyAi (r+y):ℂ)) = _
    rw [← Complex.ofReal_mul,Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    rw [show r+x = x+r by ring,show r+y = y+r by ring]
    calc
      _ = Real.exp (a*(x+r)+a*(y+r))*airyAi (x+r)*airyAi (y+r) := by rw [Real.exp_add]; ring
      _ = _ := by
        rw [show a*(x+r)+a*(y+r) = a*(x+y)+t*r by dsimp [a]; ring,Real.exp_add]
        ring
  have hright : (∫ ξ, ⟪f ξ,g ξ⟫_ℂ) = (Real.exp (t^3/12):ℂ)*𝓕 G (y-x) := by
    rw [Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    rw [show f = shiftedAiryMultiplier a x from rfl,show g = shiftedAiryMultiplier a y from rfl,
      inner_shiftedAiryMultiplier,smul_eq_mul,Complex.ofReal_mul]
    have h₁ : 2*a^3/3 = t^3/12 := by dsimp [a]; ring
    have h₂ : 2*a = t := by dsimp [a]; ring
    rw [h₁,h₂,Complex.ofReal_mul]
    dsimp [G]
    simp only [Complex.ofReal_mul]
    ring
  change (∫ r, ⟪𝓕 f r,𝓕 g r⟫_ℂ) = ∫ ξ, ⟪f ξ,g ξ⟫_ℂ at hP
  rw [hleft,hright,show 𝓕 G (y-x) = _ from fourier_airyHeatGaussian ht (y-x),
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_inj] at hP
  change S = _
  apply (mul_left_cancel₀ (Real.exp_pos (a*(x+y))).ne')
  rw [hP]
  rw [show t^3/12-t*(x+y)/2-(y-x)^2/(4*t) =
    t^3/12+(-(y-x)^2/(4*t)-a*(x+y)) by dsimp [a]; ring,Real.exp_add,
    Real.exp_sub]
  field_simp [Real.exp_ne_zero]

/-- Every positive contour height gives an exponential bound on the real
Airy function over the entire real line. -/
theorem exists_abs_airyAi_le_exp_contour {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |airyAi x| ≤ C*Real.exp (-a*x) := by
  let C := ∫ ξ, ‖airyFourierMultiplier a ξ‖
  have h₀ : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  refine ⟨C,h₀,fun x => ?_⟩
  have h := congrArg norm (ofReal_airyAi_eq_fourier ha x)
  rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)] at h
  rw [h,mul_comm C]
  exact mul_le_mul_of_nonneg_left (norm_fourier_le_integral_norm _ _) (Real.exp_nonneg _)

private theorem norm_airySpectralTerm_le {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d x y r : ℝ, ‖Real.exp (d*r)*airyAi (x+r)*airyAi (y+r)‖ ≤
      C*Real.exp (-a*(x+y))*Real.exp ((d-2*a)*r) := by
  obtain ⟨C,hC,h⟩ := exists_abs_airyAi_le_exp_contour ha
  refine ⟨C^2,by positivity,fun d x y r => ?_⟩
  have hprod := mul_le_mul (h (x+r)) (h (y+r)) (abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg _),mul_assoc]
  apply (mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)).trans_eq
  rw [show C*Real.exp (-a*(x+r))*(C*Real.exp (-a*(y+r))) =
    C^2*(Real.exp (-a*(x+r))*Real.exp (-a*(y+r))) by ring,← Real.exp_add]
  rw [show Real.exp (d*r)*(C^2*Real.exp (-a*(x+r)+-a*(y+r))) =
    C^2*Real.exp (d*r+(-a*(x+r)+-a*(y+r))) by simp only [Real.exp_add]; ring]
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

private theorem integrableOn_airySpectralTerm_Ioi (d x y : ℝ) :
    IntegrableOn (fun r : ℝ => Real.exp (d*r)*airyAi (x+r)*airyAi (y+r)) (Ioi 0) := by
  let a := |d|+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : d-2*a < 0 := by dsimp [a]; linarith [le_abs_self d]
  obtain ⟨C,_,hC⟩ := norm_airySpectralTerm_le ha
  apply ((integrableOn_exp_mul_Ioi hd 0).const_mul (C*Real.exp (-a*(x+y)))).mono' ?_
    (Eventually.of_forall (hC d x y))
  exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_airyAi.comp (continuous_const.add continuous_id))).mul
    (continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable

private theorem integrableOn_airySpectralTerm_Iic {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    IntegrableOn (fun r : ℝ => Real.exp (d*r)*airyAi (x+r)*airyAi (y+r)) (Iic 0) := by
  let a := d/4
  have ha : 0 < a := by dsimp [a]; positivity
  have hd' : 0 < d-2*a := by dsimp [a]; linarith
  obtain ⟨C,_,hC⟩ := norm_airySpectralTerm_le ha
  apply ((integrableOn_exp_mul_Iic hd' 0).const_mul (C*Real.exp (-a*(x+y)))).mono' ?_
    (Eventually.of_forall (hC d x y))
  exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (continuous_airyAi.comp (continuous_const.add continuous_id))).mul
    (continuous_airyAi.comp (continuous_const.add continuous_id))).aestronglyMeasurable

/-- The extended Airy kernel. The first time is attached to the first
spatial coordinate. The strictly increasing-time branch integrates the
negative spectral half-line with a minus sign. -/
@[expose] def extendedAiryKernel (s x t y : ℝ) : ℝ :=
  if t ≤ s then ∫ r in Ioi (0:ℝ), Real.exp ((t-s)*r)*airyAi (x+r)*airyAi (y+r)
  else -(∫ r in Iic (0:ℝ), Real.exp ((t-s)*r)*airyAi (x+r)*airyAi (y+r))

theorem measurable_extendedAiryKernel :
    Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => extendedAiryKernel q.1.1 q.1.2 q.2.1 q.2.2) := by
  let F (q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    Real.exp ((q.2.2.1-q.2.1.1)*q.1)*airyAi (q.2.1.2+q.1)*airyAi (q.2.2.2+q.1)
  have hF : Continuous F := by
    have h₁ : Continuous (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        Real.exp ((q.2.2.1-q.2.1.1)*q.1)) := by fun_prop
    exact (h₁.mul (continuous_airyAi.comp (continuous_snd.fst.snd.add continuous_fst))).mul
      (continuous_airyAi.comp (continuous_snd.snd.snd.add continuous_fst))
  exact Measurable.ite (measurableSet_le measurable_snd.fst measurable_fst.fst)
    (hF.measurable.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi (0:ℝ)))).measurable
    (hF.measurable.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Iic (0:ℝ)))).measurable.neg

theorem extendedAiryKernel_eq_airyKernel (s x y : ℝ) :
    extendedAiryKernel s x s y = airyKernel x y := by
  simp [extendedAiryKernel,airyKernel]

/-- On the increasing-time branch the negative spectral integral is the
positive spectral integral with the explicit Airy heat kernel subtracted. -/
theorem extendedAiryKernel_eq_positive_integral_sub_heatKernel {s t : ℝ} (hst : s < t)
    (x y : ℝ) :
    extendedAiryKernel s x t y =
      (∫ r in Ioi (0:ℝ), Real.exp ((t-s)*r)*airyAi (x+r)*airyAi (y+r)) -
        1/√(4*π*(t-s))*Real.exp ((t-s)^3/12-(t-s)*(x+y)/2-(y-x)^2/(4*(t-s))) := by
  have hp := integrableOn_airySpectralTerm_Ioi (t-s) x y
  have hn := integrableOn_airySpectralTerm_Iic (sub_pos.mpr hst) x y
  have hi : Integrable (fun r : ℝ => Real.exp ((t-s)*r)*airyAi (x+r)*airyAi (y+r)) := by
    have hu := hp.union hn
    rwa [Ioi_union_Iic,integrableOn_univ] at hu
  have hadd := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hi
  rw [compl_Ioi,integral_exp_mul_airyAi_pair_eq_airyHeatKernel (sub_pos.mpr hst)] at hadd
  simp only [extendedAiryKernel,not_le.mpr hst,ite_false]
  linarith

/-- At any finite collection of distinct time labels one may choose a
single positive contour height below half the smallest gap. The same
exponential spatial envelope then applies to every block of the kernel. -/
theorem exists_abs_extendedAiryKernel_le_exp {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s t : ℝ), (s < t → 2*a < t-s) → ∀ x y : ℝ,
      |extendedAiryKernel s x t y| ≤ C*Real.exp (-a*(x+y))/|t-s-2*a| := by
  obtain ⟨C,hC,h⟩ := norm_airySpectralTerm_le ha
  refine ⟨C,hC,fun s t hgap x y => ?_⟩
  by_cases hst : t ≤ s
  · have hd : t-s-2*a < 0 := by linarith
    rw [extendedAiryKernel,ite_eq_left hst,← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi hd 0).const_mul _)
      (Eventually.of_forall (h (t-s) x y))).trans_eq
    rw [integral_const_mul,integral_exp_mul_Ioi hd,abs_of_neg hd]
    simp only [mul_zero,Real.exp_zero,div_eq_mul_inv]
    rw [inv_neg]
    ring
  · have hd : 0 < t-s-2*a := sub_pos.mpr (hgap (lt_of_not_ge hst))
    rw [extendedAiryKernel,ite_eq_right hst,abs_neg,← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hd 0).const_mul _)
      (Eventually.of_forall (h (t-s) x y))).trans_eq
    rw [integral_const_mul,integral_exp_mul_Iic hd,abs_of_pos hd]
    simp [div_eq_mul_inv]

end HalfSpaceKPZ.Polymer
