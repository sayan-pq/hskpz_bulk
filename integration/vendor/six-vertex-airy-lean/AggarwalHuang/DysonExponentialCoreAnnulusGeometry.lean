import AggarwalHuang.DysonMixedMorseCurveDerivative
import AggarwalHuang.DysonMorseCoreScaleRange
import AggarwalHuang.DysonGraphResidueJumpKernel

/-! # True local descent and tiny ascent poles stay away from the foreign annulus -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 3000000

theorem near_vertical_curve_annulus_im_lower_bound {r q : ℝ} (hr : 0 < r)
    (F : ℝ → ℂ)
    (hD : ∀ p : ℝ,|p| ≤ 10*r → ∃ V : ℂ,HasDerivAt F V p ∧ ‖V-I‖ ≤ (3/4:ℝ))
    (hZero : ‖F 0‖ ≤ r/8) (hqLower : r ≤ |q|) (hqUpper : |q| ≤ 10*r) :
    r/8 ≤ |(F q).im| := by
  let V := fun p : ℝ => if hp : |p| ≤ 10*r then (hD p hp).choose else I
  have hData (p : ℝ) (hp : p ∈ Icc (-(10*r)) (10*r)) :
      HasDerivAt F (V p) p ∧ ‖V p-I‖ ≤ (3/4:ℝ) := by
    dsimp only [V]
    rw [dif_pos (abs_le.mpr hp)]
    exact (hD p (abs_le.mpr hp)).choose_spec
  let E := fun p : ℝ => F p-(p:ℂ)*I
  have hE (p : ℝ) (hp : p ∈ Icc (-(10*r)) (10*r)) : HasDerivAt E (V p-I) p := by
    have hI : HasDerivAt (fun p : ℝ => (p:ℂ)*I) I p := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using (Complex.ofRealCLM.hasDerivAt (x := p)).mul_const I
    exact (hData p hp).1.sub hI
  have hMetric := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p hp => (hE p hp).hasDerivWithinAt) (fun p hp => (hData p hp).2)
    (convex_Icc (-(10*r)) (10*r))
      (show (0:ℝ) ∈ Icc (-(10*r)) (10*r) by constructor <;> linarith only [hr]) (abs_le.mp hqUpper)
  have hIm : |(F q).im-(F 0).im-q| ≤ (3/4:ℝ)*|q| := by
    have h := (Complex.abs_im_le_norm (E q-E 0)).trans hMetric
    simp only [E,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,zero_mul,sub_zero,Complex.ofReal_zero,Real.norm_eq_abs] at h
    convert h using 1
    congr 1
    ring
  have hImZero : |(F 0).im| ≤ r/8 := (Complex.abs_im_le_norm _).trans hZero
  have hTri : |q| ≤ |(F q).im|+|(F 0).im|+|(F q).im-(F 0).im-q| := by
    calc
      _ = |((F q).im-(F 0).im)-((F q).im-(F 0).im-q)| := by congr 1;ring
      _ ≤ |(F q).im-(F 0).im|+|(F q).im-(F 0).im-q| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le ((F q).im-(F 0).im) ((F q).im-(F 0).im-q)
      _ ≤ _ := add_le_add_left (by simpa only [Real.norm_eq_abs] using norm_sub_le (F q).im (F 0).im) _
  linarith only [hTri,hIm,hImZero,hqLower]

private theorem im_pos_of_mem_saddle_small_ball {w : ℂ} {u v : ℝ} (hv : 0 < v)
    (hw : w ∈ ball (stieltjesSpectralPoint u v) (v/400)) : 0 < w.im := by
  have hDist : ‖w-stieltjesSpectralPoint u v‖ < v/400 := by
    simpa only [dist_eq_norm] using mem_ball.mp hw
  have hIm := Complex.abs_im_le_norm (w-stieltjesSpectralPoint u v)
  have hS : (stieltjesSpectralPoint u v).im=v := by simp [stieltjesSpectralPoint]
  rw [Complex.sub_im,hS] at hIm
  linarith only [(abs_le.mp (hIm.trans hDist.le)).1,hDist,hv]

theorem dysonMorse_local_tiny_annulus_pole_bounds {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ r : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (G₁ G₂ : OpenPartialHomeomorph ℂ ℂ)
    (hG₁ : (G₁ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₁ v₁)
    (hG₂ : (G₂ : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u₂ v₂)
    (hSrc₁ : G₁.source=ball (stieltjesSpectralPoint u₁ v₁) (v₁/400))
    (hSrc₂ : G₂.source=ball (stieltjesSpectralPoint u₂ v₂) (v₂/400))
    (hTarget₁ : closedBall 0 (v₁/1600) ⊆ G₁.target)
    (hTarget₂ : closedBall 0 (v₂/1600) ⊆ G₂.target)
    {d e : ℂ} (hd : ‖d‖=1) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ))
    (hr : 0 < r) (hSmall₁ : 10*r ≤ v₁/6400) (hSmall₂ : 10*r ≤ v₂/6400)
    (hCenters : ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ r/100)
    {q : ℝ} (hqLower : r ≤ |q|) (hqUpper : |q| ≤ 10*r) :
    (∀ p : ℝ,|p| ≤ 10*r → ∀ f g : Bool,
      r/10 ≤ ‖dysonConjugateIf f (dysonMorseRay G₁ d p)-dysonConjugateIf g (dysonMorseRay G₂ (I*e) q)‖) ∧
    (∀ s : ℝ,|s| ≤ r/30 → ∀ f g : Bool,
      r/10 ≤ ‖dysonConjugateIf f (dysonMorseRay G₁ (I*d) s)-dysonConjugateIf g (dysonMorseRay G₂ (I*e) q)‖) := by
  let a := stieltjesSpectralPoint u₁ v₁
  let b := stieltjesSpectralPoint u₂ v₂
  let C := dysonSaddleMorseCoordinate x t u₁ v₁
  let F := dysonMixedMorseCurve x t u₁ v₁ G₂ d e
  let z := dysonMorseRay G₂ (I*e) q
  change ‖b-a‖ ≤ r/100 at hCenters
  have hdU : ‖d‖ ≤ (8/7:ℝ) := by rw [hd];norm_num
  have hIdU : ‖I*d‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using hdU
  have hIeU : ‖I*e‖ ≤ (8/7:ℝ) := by simpa only [norm_mul,norm_I,one_mul] using he
  have hCenterBig : ‖b-a‖ ≤ 10*r := by change ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ ≤ 10*r;linarith only [hCenters,hr]
  have hD (p : ℝ) (hp : |p| ≤ 10*r) : ∃ V : ℂ,HasDerivAt F V p ∧ ‖V-I‖ ≤ (3/4:ℝ) :=
    dyson_mixed_morse_curve_derivative x ht hv₁ hv₂ hMass₁ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
      hd hNear he (by positivity) hSmall₁ hSmall₂ hCenterBig hp
  have ha : a ∈ ball a (v₁/400) := mem_ball_self (by positivity)
  have hb : b ∈ ball b (v₂/400) := mem_ball_self (by positivity)
  have hbA : b ∈ ball a (v₁/400) := by
    rw [mem_ball,dist_eq_norm]
    change ‖stieltjesSpectralPoint u₂ v₂-stieltjesSpectralPoint u₁ v₁‖ < v₁/400
    linarith only [hCenters,hSmall₁,hv₁,hr]
  have hCZero : C a=0 := (dysonSaddleMorseCoordinate_properties x ht hv₁ hMass₁).2.1
  have hG₂Zero : G₂ b=0 := by rw [hG₂];exact (dysonSaddleMorseCoordinate_properties x ht hv₂ hMass₂).2.1
  have hInvZero : G₂.symm 0=b := by
    have hbSrc : b ∈ G₂.source := by rw [hSrc₂];exact hb
    simpa only [hG₂Zero] using G₂.left_inv hbSrc
  have hFZero : ‖F 0‖ ≤ r/8 := by
    have hMetric := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv₁ hMass₁ ha hbA).1
    change ‖C b-C a‖ ≤ (9/8:ℝ)*‖b-a‖ at hMetric
    rw [hCZero,sub_zero] at hMetric
    have hEq : F 0=C b/d := by simp only [F,dysonMixedMorseCurve,Complex.ofReal_zero,zero_mul,hInvZero,C,b]
    rw [hEq,norm_div,hd,div_one]
    linarith only [hMetric,hCenters,hr]
  have hImF := near_vertical_curve_annulus_im_lower_bound hr F hD hFZero hqLower hqUpper
  obtain ⟨hArg,hzB,hzA⟩ := dyson_mixed_morse_curve_point_data x ht hv₁ hv₂ hMass₂ G₂ hG₂ hSrc₂ hTarget₂
    he (by positivity : 0 < 10*r) hSmall₁ hSmall₂ hCenterBig hqUpper
  have hzU : 0 < z.im := im_pos_of_mem_saddle_small_ball hv₂ hzB
  have hdNe : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd];norm_num)
  have hCZ : C z=d*F q := by dsimp only [C,z,F,dysonMorseRay,dysonMixedMorseCurve];field_simp
  constructor
  · intro p hp f g
    obtain ⟨-,hw,hCW⟩ := dysonMorseRay_point_data x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hdU hSmall₁ hp
    let w := dysonMorseRay G₁ d p
    change C w=(p:ℂ)*d at hCW
    have hCoord : ‖(p:ℂ)-F q‖=‖C w-C z‖ := by
      rw [hCW,hCZ,show (p:ℂ)*d-d*F q=d*((p:ℂ)-F q) by ring,norm_mul,hd,one_mul]
    have hIm : |(F q).im| ≤ ‖(p:ℂ)-F q‖ := by
      simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using Complex.abs_im_le_norm ((p:ℂ)-F q)
    have hMetric := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv₁ hMass₁ hzA hw).1
    change ‖C w-C z‖ ≤ (9/8:ℝ)*‖w-z‖ at hMetric
    rw [hCoord] at hIm
    have hLower : r/10 ≤ ‖w-z‖ := by linarith only [hImF,hIm,hMetric,hr]
    exact hLower.trans (norm_sub_le_norm_conjugateIf_sub (im_pos_of_mem_saddle_small_ball hv₁ hw).le hzU.le f g)
  · intro s hs f g
    have hsBig : |s| ≤ 10*r := by linarith only [hs,hr]
    obtain ⟨-,hc,hCC⟩ := dysonMorseRay_point_data x hv₁ G₁ hG₁ hSrc₁ hTarget₁ hIdU hSmall₁ hsBig
    let c := dysonMorseRay G₁ (I*d) s
    change C c=(s:ℂ)*(I*d) at hCC
    have hCMetric := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv₁ hMass₁ ha hc).2
    change ‖c-a‖ ≤ 2*‖C c-C a‖ at hCMetric
    rw [hCZero,sub_zero,hCC,norm_mul,norm_mul,norm_I,one_mul,hd,mul_one,Complex.norm_real,Real.norm_eq_abs] at hCMetric
    have hZMetric := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv₂ hMass₂ hb hzB).1
    change ‖dysonSaddleMorseCoordinate x t u₂ v₂ z-dysonSaddleMorseCoordinate x t u₂ v₂ b‖ ≤
      (9/8:ℝ)*‖z-b‖ at hZMetric
    have hCBZero : dysonSaddleMorseCoordinate x t u₂ v₂ b=0 :=
      (dysonSaddleMorseCoordinate_properties x ht hv₂ hMass₂).2.1
    have hZCoord : dysonSaddleMorseCoordinate x t u₂ v₂ z=(q:ℂ)*(I*e) := by
      rw [←hG₂]
      exact G₂.right_inv hArg
    rw [hCBZero,sub_zero,hZCoord,
      norm_mul,norm_mul,norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at hZMetric
    have heLower : (6/7:ℝ) ≤ ‖e‖ := by
      have hTri := norm_sub_le e (e-d)
      rw [sub_sub_cancel,hd] at hTri
      linarith only [hTri,hNear]
    have hProd : r*(6/7:ℝ) ≤ |q| * ‖e‖ := mul_le_mul hqLower heLower (by norm_num) (abs_nonneg q)
    have hZLower : r/2 ≤ ‖z-b‖ := by nlinarith only [hZMetric,hProd,hr]
    have hTri := (norm_sub_le_norm_sub_add_norm_sub z c b).trans
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub c a b) ‖z-c‖)
    rw [norm_sub_rev z c,norm_sub_rev a b] at hTri
    have hLower : r/10 ≤ ‖c-z‖ := by nlinarith only [hZLower,hTri,hCMetric,hs,hCenters,hr]
    exact hLower.trans (norm_sub_le_norm_conjugateIf_sub (im_pos_of_mem_saddle_small_ball hv₁ hc).le hzU.le f g)

end
end AggarwalHuang
