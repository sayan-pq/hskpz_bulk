module

public import HalfSpaceKPZ.Polymer.ACQVerticalFredholmLimit
public import HalfSpaceKPZ.Polymer.FredholmProductSeries
public import HalfSpaceKPZ.Polymer.ACQSquareSaddleNormalization
import HalfSpaceKPZ.Polymer.ComplexSineStripBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # The two vertical contour formula for the finite square kernel -/

public section

open Filter MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

@[expose] noncomputable def squareContourFactor (κ : ℝ) (N : ℕ) (x u : ℝ) : ℂ :=
  Complex.exp ((κ:ℂ)*(x:ℂ)*acqSquareLeftLine u)*acqSquareLeftWeight (2*κ^3) N u

private theorem continuous_squareContourFactor (κ : ℝ) (N : ℕ) :
    Continuous (Function.uncurry (squareContourFactor κ N)) := by
  have hc : Continuous acqSquareLeftLine := by unfold acqSquareLeftLine; fun_prop
  unfold squareContourFactor Function.uncurry
  exact (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
    (hc.comp continuous_snd))).mul ((continuous_acqSquareLeftWeight _ _).comp continuous_snd)

/-- The sine factor couples the two vertical contour variables. Its
argument has real part one half. -/
@[expose] noncomputable def squareContourSineFactor (u v : ℝ) : ℂ :=
  (π:ℂ)/Complex.sin ((π:ℂ)*(-(acqSquareLeftLine u+acqSquareLeftLine v)))

private theorem re_neg_add_squareLeftLine (u v : ℝ) :
    (-(acqSquareLeftLine u+acqSquareLeftLine v)).re = 1/2 := by
  unfold acqSquareLeftLine
  norm_num [Complex.neg_re,Complex.add_re,Complex.mul_re,Complex.div_ofNat_re]

private theorem squareContourSineFactor_measurable :
    Measurable (Function.uncurry squareContourSineFactor) := by
  unfold squareContourSineFactor acqSquareLeftLine Function.uncurry
  fun_prop

theorem norm_squareContourSineFactor_le (u v : ℝ) : ‖squareContourSineFactor u v‖ ≤ π := by
  have harg : ((π:ℂ)*(-(acqSquareLeftLine u+acqSquareLeftLine v))).re = π/2 := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,re_neg_add_squareLeftLine,zero_mul,sub_zero]
    ring
  have hSin := abs_sin_re_le_norm_complexSin ((π:ℂ)*(-(acqSquareLeftLine u+acqSquareLeftLine v)))
  rw [harg,Real.sin_pi_div_two,abs_one] at hSin
  rw [squareContourSineFactor,norm_div,Complex.norm_of_nonneg pi_pos.le]
  exact div_le_self pi_pos.le hSin

/-- The finite straight-line Gram kernel equals the corresponding double
Mellin contour with the sine factor and its exact Jacobian. -/
theorem ofReal_acqSquareVerticalKernel_eq_doubleContour {κ : ℝ} (hκ : 0 < κ) (N : ℕ)
    (hL : Integrable (acqSquareLeftWeight (2*κ^3) N)) (x y : ℝ) :
    (acqSquareVerticalKernel κ N x y : ℂ) = (κ:ℂ)/(2*(π:ℂ))^2 *
      ∫ p : ℝ × ℝ, squareContourFactor κ N x p.1*squareContourFactor κ N y p.2*
        squareContourSineFactor p.1 p.2 ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
  let H (r : ℝ) (p : ℝ × ℝ) := (airyCrossoverWeight κ r:ℂ)*
    squareContourFactor κ N (x+r) p.1*squareContourFactor κ N (y+r) p.2
  let m := (κ:ℂ)/(2*(π:ℂ))
  let L := acqSquareLeftWeight (2*κ^3) N
  have hH : Integrable (Function.uncurry H)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    have hm : Measurable (Function.uncurry H) := by
      unfold H Function.uncurry
      exact ((Complex.continuous_ofReal.comp (continuous_airyCrossoverWeight κ)).measurable.comp measurable_fst).mul
        ((continuous_squareContourFactor κ N).measurable.comp
          ((measurable_const.add measurable_fst).prodMk measurable_snd.fst)) |>.mul
        ((continuous_squareContourFactor κ N).measurable.comp
          ((measurable_const.add measurable_fst).prodMk measurable_snd.snd))
    have hDom := (integrable_airyCrossoverWeight_mul_exp (half_pos hκ) (by linarith : κ/2 < κ)).mul_prod
      (hL.norm.mul_prod hL.norm)
    refine (hDom.const_mul (exp (-κ*(x+y)/4))).mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    unfold H Function.uncurry squareContourFactor
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (airyCrossoverWeight_nonneg _ _),
      norm_mul,norm_mul,norm_acqSquareLeftExponential,norm_acqSquareLeftExponential]
    change _ ≤ exp _ * ((airyCrossoverWeight κ p.1*exp (-(κ/2)*p.1))*(‖L p.2.1‖*‖L p.2.2‖))
    apply le_of_eq
    have he : -κ*(x+p.1)/4 + -κ*(y+p.1)/4 = -κ*(x+y)/4 + -(κ/2)*p.1 := by ring
    have hE : exp (-κ*(x+p.1)/4)*exp (-κ*(y+p.1)/4) =
        exp (-κ*(x+y)/4)*exp (-(κ/2)*p.1) := by rw [← exp_add,he,exp_add]
    change airyCrossoverWeight κ p.1*(exp _*‖L p.2.1‖)*(exp _*‖L p.2.2‖) = _
    rw [mul_assoc, mul_mul_mul_comm (exp _),hE]
    ring
  have hr (r : ℝ) :
      ((airyCrossoverWeight κ r*acqSquareContourAi κ N (x+r)*acqSquareContourAi κ N (y+r):ℝ):ℂ) =
        m^2*∫ p, H r p ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
    simp only [Complex.ofReal_mul,ofReal_acqSquareContourAi]
    have hsplit (p : ℝ × ℝ) : H r p = (airyCrossoverWeight κ r:ℂ)*
      (squareContourFactor κ N (x+r) p.1*squareContourFactor κ N (y+r) p.2) := by
      simp only [H,mul_assoc]
    simp_rw [hsplit,integral_const_mul,integral_prod_mul]
    unfold m squareContourFactor
    ring
  have hp (p : ℝ × ℝ) : (∫ r, H r p) =
      squareContourFactor κ N x p.1*squareContourFactor κ N y p.2*
        ((κ:ℂ)⁻¹*squareContourSineFactor p.1 p.2) := by
    let z := -(acqSquareLeftLine p.1+acqSquareLeftLine p.2)
    have hz : z.re = 1/2 := re_neg_add_squareLeftLine _ _
    have hI := integral_airyCrossoverWeight_mul_cexp_eq hκ (z := z)
      (by rw [hz]; norm_num) (by rw [hz]; norm_num)
    have hsplit (r : ℝ) : H r p =
        (squareContourFactor κ N x p.1*squareContourFactor κ N y p.2) *
          ((airyCrossoverWeight κ r:ℂ)*Complex.exp (-(κ:ℂ)*z*(r:ℂ))) := by
      unfold H squareContourFactor z
      push_cast
      rw [show (κ:ℂ)*((x:ℂ)+(r:ℂ))*acqSquareLeftLine p.1 =
        (κ:ℂ)*(x:ℂ)*acqSquareLeftLine p.1+(κ:ℂ)*(r:ℂ)*acqSquareLeftLine p.1 by ring,
        show (κ:ℂ)*((y:ℂ)+(r:ℂ))*acqSquareLeftLine p.2 =
        (κ:ℂ)*(y:ℂ)*acqSquareLeftLine p.2+(κ:ℂ)*(r:ℂ)*acqSquareLeftLine p.2 by ring,
        show -(κ:ℂ)*(-(acqSquareLeftLine p.1+acqSquareLeftLine p.2))*(r:ℂ) =
        (κ:ℂ)*(r:ℂ)*acqSquareLeftLine p.1+(κ:ℂ)*(r:ℂ)*acqSquareLeftLine p.2 by ring]
      simp only [Complex.exp_add]
      ring
    simp_rw [hsplit,integral_const_mul,hI]
    rfl
  rw [acqSquareVerticalKernel,← integral_complex_ofReal]
  simp_rw [hr,integral_const_mul]
  rw [integral_integral_swap hH]
  have hq (p : ℝ × ℝ) : (∫ r, H r p) =
      (squareContourFactor κ N x p.1*squareContourFactor κ N y p.2*
        squareContourSineFactor p.1 p.2)*(κ:ℂ)⁻¹ := by rw [hp]; ring
  simp_rw [hq,integral_mul_const]
  unfold m
  have hκC : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  field_simp

/-- The Mellin kernel on the centered left saddle line. The orientation
of the positive-sign Fredholm series gives the negative sine factor. -/
@[expose] noncomputable def squareVerticalMellinKernel (κ : ℝ) (N : ℕ) (s u u' : ℝ) : ℂ :=
  -(2*(π:ℂ))⁻¹^2 *
    ∫ v : ℝ, squareContourFactor κ N s u*squareContourFactor κ N s v*
      squareContourSineFactor u v / (-(acqSquareLeftLine v+acqSquareLeftLine u'))

private theorem re_squareLeftLine (u : ℝ) : (acqSquareLeftLine u).re = -1/4 := by
  unfold acqSquareLeftLine
  norm_num [Complex.add_re,Complex.mul_re,Complex.div_ofNat_re]

private theorem norm_squareContourFactor (κ : ℝ) (N : ℕ) (x u : ℝ) :
    ‖squareContourFactor κ N x u‖ = exp (-κ*x/4)*‖acqSquareLeftWeight (2*κ^3) N u‖ := by
  rw [squareContourFactor,norm_mul,norm_acqSquareLeftExponential]

set_option maxHeartbeats 1600000 in
/-- Each straight-line Fredholm coefficient agrees with the corresponding
real Gram coefficient. -/
theorem squareVerticalMellinFredholmTerm_eq_gram {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (s : ℝ)
    (hL : Integrable (acqSquareLeftWeight (2*κ^3) N)) (k : ℕ) :
    fredholmPlusTerm volume (squareVerticalMellinKernel κ N s) k =
      Complex.ofReal (fredholmTerm (volume.restrict (Ioi s)) (acqSquareVerticalKernel κ N) k) := by
  let μ : Measure ℝ := volume.restrict (Ioi s)
  let L := acqSquareLeftWeight (2*κ^3) N
  let q := acqSquareLeftLine
  let G := squareContourFactor κ N
  let S := squareContourSineFactor
  let c : ℂ := -(κ:ℂ)/(2*(π:ℂ))^2
  let A (u x : ℝ) := c*G s u*∫ v : ℝ, G (max x s) v*S u v
  let B (x u : ℝ) := Complex.exp ((κ:ℂ)*((max x s-s:ℝ):ℂ)*q u)
  let D (x : ℝ) := ‖c‖*exp (-κ*s/4)*(π*∫ v, ‖L v‖)*exp (-κ*max x s/4)
  have hq : Continuous q := by unfold q acqSquareLeftLine; fun_prop
  have mG : Measurable (Function.uncurry G) := (continuous_squareContourFactor κ N).measurable
  have mS : Measurable (Function.uncurry S) := squareContourSineFactor_measurable
  have hGnorm (x v : ℝ) : ‖G x v‖ = exp (-κ*x/4)*‖L v‖ := norm_squareContourFactor _ _ _ _
  have hSnorm (u v : ℝ) : ‖S u v‖ ≤ π := norm_squareContourSineFactor_le _ _
  have mA : Measurable (Function.uncurry A) := by
    have mGX : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ (max p.1.2 s,p.2)) :=
      (measurable_fst.snd.max measurable_const).prodMk measurable_snd
    have mSX : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1,p.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have m1 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ G (max p.1.2 s) p.2) := by
      change Measurable (Function.uncurry G ∘ fun p : (ℝ × ℝ) × ℝ ↦ (max p.1.2 s,p.2))
      exact mG.comp mGX
    have m2 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ S p.1.1 p.2) := by
      change Measurable (Function.uncurry S ∘ fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1,p.2))
      exact mS.comp mSX
    have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ G (max p.1.2 s) p.2*S p.1.1 p.2) := m1.mul m2
    have hI : Measurable (fun p : ℝ × ℝ ↦ ∫ v : ℝ, G (max p.2 s) v*S p.1 v) :=
      hm.stronglyMeasurable.integral_prod_right'.measurable
    have hG : Measurable (fun p : ℝ × ℝ ↦ G s p.1) :=
      mG.comp (measurable_const.prodMk measurable_fst)
    change Measurable (fun p : ℝ × ℝ ↦ c*G s p.1*∫ v : ℝ, G (max p.2 s) v*S p.1 v)
    exact (hG.const_mul c).mul hI
  have mB : Measurable (Function.uncurry B) := by
    unfold B Function.uncurry
    fun_prop
  have hB (x u : ℝ) : ‖B x u‖ ≤ 1 := by
    unfold B q
    rw [norm_acqSquareLeftExponential,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le)
      (sub_nonneg.mpr (le_max_right x s))) (by norm_num)
  have hD₀ (x : ℝ) : 0 ≤ D x := by unfold D; positivity
  have hD : Integrable D μ := by
    have h := (integrableOn_exp_mul_Ioi (a := -κ/4) (by linarith) s).const_mul
      (‖c‖*exp (-κ*s/4)*(π*∫ v, ‖L v‖))
    apply h.congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    simp only [D,max_eq_left (le_of_lt (mem_Ioi.mp hx))]
    ring_nf
  have hA (u x : ℝ) : ‖A u x‖ ≤ ‖L u‖*D x := by
    let M := exp (-κ*max x s/4)*π
    have hI : ‖∫ v, G (max x s) v*S u v‖ ≤ ∫ v, M*‖L v‖ := by
      refine norm_integral_le_of_norm_le (hL.norm.const_mul M) (ae_of_all _ fun v ↦ ?_)
      rw [norm_mul,hGnorm]
      calc
        _ ≤ (exp (-κ*max x s/4)*‖L v‖)*π :=
          mul_le_mul_of_nonneg_left (hSnorm u v) (by positivity)
        _ = _ := by unfold M; ring
    unfold A
    rw [norm_mul,norm_mul,hGnorm]
    rw [integral_const_mul] at hI
    exact (mul_le_mul_of_nonneg_left hI (mul_nonneg (norm_nonneg _) (by positivity))).trans_eq
      (by unfold D M; ring)
  have hBA (x y : ℝ) (hx : s ≤ x) (hy : s ≤ y) :
      (∫ u, B x u*A u y) = -(acqSquareVerticalKernel κ N x y:ℂ) := by
    have hP := (hL.norm.mul_prod hL.norm).const_mul (exp (-κ*x/4)*exp (-κ*y/4)*π)
    have hF : Integrable (fun p : ℝ × ℝ ↦ G x p.1*G y p.2*S p.1 p.2)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      refine hP.mono' ((mG.comp (measurable_const.prodMk measurable_fst)).mul
        (mG.comp (measurable_const.prodMk measurable_snd)) |>.mul mS).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      simp only [norm_mul,hGnorm]
      calc
        _ ≤ exp (-κ*x/4)*‖L p.1‖*(exp (-κ*y/4)*‖L p.2‖)*π := by
          gcongr
          exact hSnorm p.1 p.2
        _ = _ := by ring
    have hG (u : ℝ) : B x u*G s u = G x u := by
      unfold B G squareContourFactor q
      rw [max_eq_left hx,← mul_assoc,← Complex.exp_add]
      congr 2
      push_cast
      ring
    have he (u : ℝ) : B x u*A u y = c*∫ v, G x u*G y v*S u v := by
      have hh : (∫ v, G x u*G y v*S u v) = G x u*∫ v, G y v*S u v := by
        simp_rw [mul_assoc,integral_const_mul]
      change B x u*(c*G s u*∫ v, G (max y s) v*S u v) = _
      rw [max_eq_left hy,hh,← hG u]
      ring
    simp_rw [he,integral_const_mul]
    rw [← integral_prod _ hF,ofReal_acqSquareVerticalKernel_eq_doubleContour hκ N hL]
    simp only [c,neg_div,neg_mul,G,S]
  have hAB (u u' : ℝ) : (∫ x, A u x*B x u' ∂μ) = squareVerticalMellinKernel κ N s u u' := by
    let P (v : ℝ) := G s v*S u v
    let d (v : ℝ) := (κ:ℂ)*(q v+q u')
    let J (x v : ℝ) := P v*Complex.exp (d v*((x-s:ℝ):ℂ))
    have hd (v : ℝ) : (d v).re = -κ/2 := by
      simp only [d,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
        re_squareLeftLine,zero_mul,sub_zero,q]
      ring
    have hJ : Integrable (Function.uncurry J) (μ.prod volume) := by
      have hE := (integrableOn_exp_mul_Ioi (a := -κ/2) (by linarith) s).const_mul (exp (κ*s/2))
      have hM : Measurable (Function.uncurry J) := by
        have hP₁ : Measurable (fun v : ℝ ↦ G s v) := by
          change Measurable (Function.uncurry G ∘ fun v : ℝ ↦ (s,v))
          exact mG.comp (measurable_const.prodMk measurable_id)
        have hP₂ : Measurable (fun v : ℝ ↦ S u v) := by
          change Measurable (Function.uncurry S ∘ fun v : ℝ ↦ (u,v))
          exact mS.comp (measurable_const.prodMk measurable_id)
        have hP : Measurable P := hP₁.mul hP₂
        have hc : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (d p.2*((p.1-s:ℝ):ℂ))) := by
          unfold d
          fun_prop
        exact (hP.comp measurable_snd).mul hc.measurable
      refine ((hE.mul_prod hL.norm).const_mul (exp (-κ*s/4)*π)).mono' hM.aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      have hexp : ‖Complex.exp (d p.2*((p.1-s:ℝ):ℂ))‖ = exp (-(κ/2)*(p.1-s)) := by
        rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hd]
        congr 1
        ring
      simp only [Function.uncurry,J,P,norm_mul,hexp,hGnorm]
      calc
        _ ≤ exp (-κ*s/4)*‖L p.2‖*π*exp (-(κ/2)*(p.1-s)) := by
          gcongr
          exact hSnorm u p.2
        _ = _ := by
          rw [show -(κ/2)*(p.1-s) = κ*s/2+(-κ/2)*p.1 by ring,exp_add]
          ring
    have he (x : ℝ) (hx : x ∈ Ioi s) : A u x*B x u' = c*G s u*∫ v, J x v := by
      unfold A
      rw [mul_assoc,← integral_mul_const]
      congr 1
      apply integral_congr_ae
      apply ae_of_all
      intro v
      have hxs : s ≤ x := (mem_Ioi.mp hx).le
      unfold J P d B G squareContourFactor q
      dsimp only
      rw [max_eq_left hxs,show (κ:ℂ)*(x:ℂ)*acqSquareLeftLine v =
        (κ:ℂ)*(s:ℂ)*acqSquareLeftLine v+(κ:ℂ)*((x-s:ℝ):ℂ)*acqSquareLeftLine v by push_cast; ring,
        Complex.exp_add,show (κ:ℂ)*(acqSquareLeftLine v+acqSquareLeftLine u')*((x-s:ℝ):ℂ) =
          (κ:ℂ)*((x-s:ℝ):ℂ)*acqSquareLeftLine v+(κ:ℂ)*((x-s:ℝ):ℂ)*acqSquareLeftLine u' by ring,
        Complex.exp_add]
      ring
    have hI (v : ℝ) : (∫ x, J x v ∂μ) = P v / (-(d v)) := by
      have hd₀ : (d v).re < 0 := by rw [hd]; linarith
      have hsplit (x : ℝ) : J x v = (P v*Complex.exp (-(d v)*(s:ℂ)))*Complex.exp (d v*(x:ℂ)) := by
        unfold J P
        rw [show d v*((x-s:ℝ):ℂ) = -(d v)*(s:ℂ)+d v*(x:ℂ) by push_cast; ring,
          Complex.exp_add]
        ring
      simp_rw [hsplit,integral_const_mul]
      rw [integral_exp_mul_complex_Ioi hd₀]
      have hprod : Complex.exp (-(d v)*(s:ℂ))*Complex.exp (d v*(s:ℂ)) = 1 := by
        rw [← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
      calc
        _ = P v*(Complex.exp (-(d v)*(s:ℂ))*Complex.exp (d v*(s:ℂ)))*(-(d v)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
        _ = _ := by rw [hprod,mul_one,div_eq_mul_inv,inv_neg]
    have hEq : (∫ x, A u x*B x u' ∂μ) = c*G s u*∫ v, ∫ x, J x v ∂μ := by
      rw [← integral_integral_swap hJ,← integral_const_mul]
      exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ he x hx)
    rw [hEq]
    simp_rw [hI]
    have hκC : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
    have hsplit (v : ℝ) : P v / (-(d v)) =
        (κ:ℂ)⁻¹*(G s v*S u v/(-(q v+q u'))) := by
      dsimp only [P,d]
      rw [← mul_neg,div_mul_eq_div_div,div_eq_mul_inv _ (κ:ℂ),mul_comm]
      ring
    simp_rw [hsplit,integral_const_mul]
    have hp (v : ℝ) : G s u*G s v*S u v/(-(q v+q u')) =
        G s u*(G s v*S u v/(-(q v+q u'))) := by ring
    change c*G s u*((κ:ℂ)⁻¹*∫ v : ℝ, G s v*S u v/(-(q v+q u'))) =
      -(2*(π:ℂ))⁻¹^2 * ∫ v : ℝ, G s u*G s v*S u v/(-(q v+q u'))
    simp_rw [hp,integral_const_mul]
    unfold c
    field_simp
  have hterm (n : ℕ) : fredholmPlusTerm volume (squareVerticalMellinKernel κ N s) n =
      (fredholmTerm μ (acqSquareVerticalKernel κ N) n : ℂ) := by
    rw [← show (fun u u' ↦ ∫ x, A u x*B x u' ∂μ) = squareVerticalMellinKernel κ N s from
      funext fun u ↦ funext (hAB u),
      fredholmPlusTerm_comp_eq_flip_of_integrable_envelopes volume μ A B mA mB _ D
        hL.norm hD (fun _ ↦ norm_nonneg _) hD₀ zero_le_one hA hB n]
    unfold fredholmPlusTerm fredholmTerm
    push_cast
    rw [← integral_complex_ofReal,div_eq_mul_inv,mul_comm ((-1:ℂ)^n),mul_assoc]
    apply congrArg (((n.factorial:ℂ)⁻¹) * ·)
    rw [← integral_const_mul]
    apply integral_congr_ae
    have hμ : ∀ᵐ x ∂μ, s ≤ x := (ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ (mem_Ioi.mp hx).le
    have hAll : ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ ↦ μ), ∀ i, s ≤ x i :=
      eventually_all.mpr fun i ↦ (Measure.tendsto_eval_ae_ae (i := i)).eventually hμ
    filter_upwards [hAll] with x hx
    have hMat : (Matrix.of fun i j ↦ ∫ u, B (x i) u*A u (x j) ∂volume) =
        -(Matrix.of fun i j ↦ (acqSquareVerticalKernel κ N (x i) (x j):ℂ)) := by
      ext i j
      exact hBA _ _ (hx i) (hx j)
    rw [hMat,Matrix.det_neg,Fintype.card_fin]
    congr 1
    exact (Complex.ofRealHom.map_det (Matrix.of fun i j ↦ acqSquareVerticalKernel κ N (x i) (x j))).symm
  exact hterm k

/-- The entire straight-line Fredholm series agrees with the real Gram series. -/
theorem squareVerticalMellinFredholm_eq_gram {κ : ℝ} (hκ : 0 < κ) (N : ℕ) (s : ℝ)
    (hL : Integrable (acqSquareLeftWeight (2*κ^3) N)) :
    fredholmPlusDet volume (squareVerticalMellinKernel κ N s) =
      Complex.ofReal (gramFredholmDet (volume.restrict (Ioi s)) (acqSquareVerticalKernel κ N)) := by
  unfold fredholmPlusDet gramFredholmDet
  simp_rw [squareVerticalMellinFredholmTerm_eq_gram hκ N s hL]
  rw [Complex.ofReal_tsum]

/-- The straight-line kernel uses the same finite Mellin factor as the
initial circle. The right line is parametrized by reflection through the
saddle, with Lebesgue integration in its imaginary coordinate. -/
theorem squareVerticalMellinKernel_eq_raw {N : ℕ} (hN : 0 < N) (κ s u u' : ℝ) :
    let t := 2*κ^3
    let c := (latticeTheta N:ℂ)
    let n := ⌊t*(N:ℝ)/2⌋.toNat
    let r := exp (t/24-κ*s)*(N:ℝ)^(n+1)
    let F := logGammaMellinFactor (fun _ : Fin (n+1) ↦ 0) (fun _ ↦ 2*latticeTheta N) r
    let V := fun p : ℝ ↦ c+acqSquareLeftLine p
    let W := fun p : ℝ ↦ c-acqSquareLeftLine p
    squareVerticalMellinKernel κ N s u u' = (2*(π:ℂ))⁻¹^2 *
      ∫ v : ℝ, ((π:ℂ)/Complex.sin ((π:ℂ)*(V u-W v)))*(F (W v)/F (V u))/(W v-V u') := by
  intro t c n r F V W
  have h (v : ℝ) : ((π:ℂ)/Complex.sin ((π:ℂ)*(V u-W v)))*(F (W v)/F (V u))/(W v-V u') =
      -(squareContourFactor κ N s u*squareContourFactor κ N s v*squareContourSineFactor u v/
        (-(acqSquareLeftLine v+acqSquareLeftLine u'))) := by
    have hF : F (W v)/F (V u) = squareContourFactor κ N s u*squareContourFactor κ N s v :=
      logGammaMellinFactor_square_saddle_ratio hN κ s u v
    have hVW : V u-W v = -(-(acqSquareLeftLine u+acqSquareLeftLine v)) := by unfold V W; ring
    have hWV : W v-V u' = -(acqSquareLeftLine v+acqSquareLeftLine u') := by unfold V W; ring
    simp only [hF,hVW,hWV,mul_neg,Complex.sin_neg,div_neg,squareContourSineFactor]
    ring
  unfold squareVerticalMellinKernel
  simp_rw [h,integral_neg]
  ring

end HalfSpaceKPZ.Polymer
