module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoCarrierFeynmanKac
public import HalfSpaceKPZ.Probability.BrownianEndpointDisintegration
import Mathlib.MeasureTheory.Integral.Prod
import HalfSpaceKPZ.Probability.BrownianBridgeVariableSoftLaw

/-! # The exact rank-two carrier semigroup intertwining -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Interval

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

private theorem map_brownianPathLaw_neg :
    brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ -p) = brownianPathLaw := by
  have h := isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.neg
  have h' : IsPreBrownianReal (fun t (p : C(ℝ≥0,ℝ)) ↦ (-p) t) brownianPathLaw := by
    have hEq : (fun t (p : C(ℝ≥0,ℝ)) ↦ (-p) t) = -(fun t (p : C(ℝ≥0,ℝ)) ↦ p t) := by
      funext t p
      change (-p) t = -(p t)
      exact neg_apply _ _
    rw [hEq]
    exact h
  exact (hasLaw_brownianPath_of_isPreBrownianReal _ measurable_neg h').map_eq

private def oyRankTwoWindowAction (T : ℝ≥0) (p : C(Iic T,ℝ)) : ℝ :=
  ∫ t in (0:ℝ)..(T:ℝ), exp (-2*p ⟨min t.toNNReal T,min_le_right _ _⟩)

private theorem measurable_oyRankTwoWindowAction (T : ℝ≥0) :
    Measurable (oyRankTwoWindowAction T) := by
  have m : Measurable (fun z : C(Iic T,ℝ) × ℝ ↦
      exp (-2*z.1 ⟨min z.2.toNNReal T,min_le_right _ _⟩)) := by
    have h : Continuous (fun z : C(Iic T,ℝ) × ℝ ↦ z.1 ⟨min z.2.toNNReal T,min_le_right _ _⟩) :=
      continuous_eval.comp (continuous_fst.prodMk
        (((continuous_real_toNNReal.comp continuous_snd).min continuous_const).subtype_mk _))
    exact (continuous_exp.comp (h.const_mul _)).measurable
  unfold oyRankTwoWindowAction
  simp only [intervalIntegral.integral_of_le T.coe_nonneg]
  exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (T:ℝ)))).measurable

private theorem oyRankTwoWindowAction_restrict (T : ℝ≥0) (p : C(ℝ≥0,ℝ)) :
    oyRankTwoWindowAction T (brownianClosedWindow T p) = ∫ t in (0:ℝ)..(T:ℝ), exp (-2*p t.toNNReal) := by
  unfold oyRankTwoWindowAction
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ (T:ℝ) := ((uIcc_of_le T.coe_nonneg ▸ ht) : t ∈ Icc (0:ℝ) T).2
  have h : t.toNNReal ≤ T := by simpa only [toNNReal_coe] using toNNReal_le_toNNReal ht'
  change exp (-2*p (min t.toNNReal T)) = _
  rw [min_eq_left h]

private theorem oyRankTwoWindowAction_reflection (T : ℝ≥0) (x σ : ℝ) (p : C(ℝ≥0,ℝ)) :
    oyRankTwoWindowAction T (brownianClosedWindow T (brownianScaledTranslated x σ p)) =
      exp (-2*x)*(∫ t in (0:ℝ)..(T:ℝ), exp (2*(-σ*p t.toNNReal))) := by
  rw [oyRankTwoWindowAction_restrict,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change exp (-2*(x+σ*p t.toNNReal)) = exp (-2*x)*exp (2*(-σ*p t.toNNReal))
  rw [←exp_add]
  congr 1
  ring

private theorem variance_half_sqrt (T : ℝ≥0) : ((((√2)⁻¹)^2:ℝ).toNNReal)*T = T/2 := by
  apply NNReal.eq
  rw [NNReal.coe_mul,coe_toNNReal _ (sq_nonneg _),NNReal.coe_div,NNReal.coe_ofNat]
  rw [inv_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv,mul_comm]

theorem measurable_oyRankTwoRelativeTodaDensity {T : ℝ≥0} (hT : 0 < T) :
    Measurable (fun y : ℝ × ℝ ↦ oyRankTwoRelativeTodaDensity T y.1 y.2) := by
  let σ : ℝ := (√2)⁻¹
  let B (z : (ℝ × ℝ) × C(ℝ≥0,ℝ)) :=
    brownianBridgePath T (z.1.1/σ) (z.1.2/σ) z.2
  have cB : Continuous B := by
    have c : Continuous (fun z : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦
        ((⟨T,hT⟩ : {T : ℝ≥0 // 0 < T}),z.1.1/σ,z.1.2/σ,z.2)) := by fun_prop
    exact continuous_brownianBridgePath_positive.comp c
  have mB : Measurable (fun z : (ℝ × ℝ) × C(ℝ≥0,ℝ) ↦
      brownianClosedWindow T (scaledBrownianBridgePath σ T z.1.1 z.1.2 z.2)) :=
    (measurable_brownianClosedWindow T).comp (cB.measurable.const_smul σ)
  let g (z : (ℝ × ℝ) × C(ℝ≥0,ℝ)) :=
    exp (-oyRankTwoWindowAction T (brownianClosedWindow T (scaledBrownianBridgePath σ T z.1.1 z.1.2 z.2)))
  have mg : Measurable g := ((measurable_oyRankTwoWindowAction T).comp mB).neg.exp
  have h : Measurable (fun y : ℝ × ℝ ↦ ∫ p, g (y,p) ∂brownianPathLaw) :=
    mg.stronglyMeasurable.integral_prod_right'.measurable
  have mHeat : Measurable (fun y : ℝ × ℝ ↦ heatKernel (T/2) (y.2-y.1)) :=
    measurable_heatKernel.comp (measurable_const.prodMk (measurable_snd.sub measurable_fst))
  unfold oyRankTwoRelativeTodaDensity
  exact mHeat.mul (by simpa only [g,σ,oyRankTwoWindowAction_restrict] using h)

/-- The relative Feynman–Kac density is exactly the endpoint integral
of the Toda-weighted half-variance Brownian path. -/
theorem lintegral_oyRankTwoRelativeTodaDensity {T : ℝ≥0} (hT : 0 < T) (x : ℝ)
    (g : ℝ → ℝ≥0∞) (mg : Measurable g) :
    (∫⁻ p, ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T))) *
      g (x-p T) ∂matsumotoYorBrownianLaw) =
      ∫⁻ y, ENNReal.ofReal (oyRankTwoRelativeTodaDensity T x y)*g y := by
  let σ : ℝ := (√2)⁻¹
  have hσ : σ ≠ 0 := inv_ne_zero (sqrt_ne_zero'.mpr (by norm_num))
  let G (p : C(ℝ≥0,ℝ)) := ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T))) * g (x-p T)
  let F (z : ℝ × C(Iic T,ℝ)) := ENNReal.ofReal (exp (-oyRankTwoWindowAction T z.2))*g z.1
  have mA := measurable_oyRankTwoWindowAction T
  have mG : Measurable G := (((measurable_matsumotoYorPrimitive T).const_mul _).neg.exp.ennreal_ofReal).mul
    (mg.comp ((ContinuousMap.measurable_eval _).const_sub x))
  have mF : Measurable F := ((mA.comp measurable_snd).neg.exp.ennreal_ofReal).mul (mg.comp measurable_fst)
  change (∫⁻ p, G p ∂brownianPathLaw.map matsumotoYorHalfPath) = _
  rw [lintegral_map mG measurable_matsumotoYorHalfPath]
  have mH : Measurable (fun p ↦ G (matsumotoYorHalfPath p)) := mG.comp measurable_matsumotoYorHalfPath
  rw [←map_brownianPathLaw_neg,lintegral_map mH measurable_neg]
  have hH (p : C(ℝ≥0,ℝ)) :
      G (matsumotoYorHalfPath (-p)) = F (x+σ*p T,brownianClosedWindow T (brownianScaledTranslated x σ p)) := by
    unfold G F
    rw [oyRankTwoWindowAction_reflection]
    have hP (s : ℝ≥0) : matsumotoYorHalfPath (-p) s = -σ*p s := by
      simp only [σ,matsumotoYorHalfPath,smul_apply,smul_eq_mul,neg_apply,mul_neg,neg_mul]
    have hT' : x-matsumotoYorHalfPath (-p) T = x+σ*p T := by
      rw [hP,neg_mul,sub_neg_eq_add]
    change ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive (matsumotoYorHalfPath (-p)) T))) *
      g (x-matsumotoYorHalfPath (-p) T) = _
    rw [hT']
    unfold matsumotoYorPrimitive
    simp only [hP]
  simp_rw [hH]
  rw [lintegral_scaledBrownianWindow_endpoint hT x σ hσ F mF,variance_half_sqrt T]
  apply lintegral_congr
  intro y
  let J (p : C(ℝ≥0,ℝ)) := exp (-(∫ t in (0:ℝ)..(T:ℝ),
    exp (-2*scaledBrownianBridgePath σ T x y p t.toNNReal)))
  have hF (p : C(ℝ≥0,ℝ)) : F (y,brownianClosedWindow T (scaledBrownianBridgePath σ T x y p)) =
      ENNReal.ofReal (J p)*g y := by
    unfold F J
    rw [oyRankTwoWindowAction_restrict]
  have mP : Measurable (fun p ↦ brownianClosedWindow T (scaledBrownianBridgePath σ T x y p)) :=
    (measurable_brownianClosedWindow T).comp ((measurable_brownianBridgePath T (x/σ) (y/σ)).const_smul σ)
  have hJEq : (fun p ↦ exp (-oyRankTwoWindowAction T
      (brownianClosedWindow T (scaledBrownianBridgePath σ T x y p)))) = J := by
    funext p
    rw [oyRankTwoWindowAction_restrict]
  have mJ : Measurable J := hJEq ▸ (mA.comp mP).neg.exp
  have hJ (p : C(ℝ≥0,ℝ)) : 0 < J p := exp_pos _
  have iJ : Integrable J brownianPathLaw := Integrable.of_bound mJ.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
    rw [Real.norm_eq_abs,abs_of_pos (hJ p)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ ↦
      (exp_pos _).le)))
  simp_rw [hF]
  rw [lintegral_mul_const _ mJ.ennreal_ofReal,←mul_assoc]
  unfold oyRankTwoRelativeTodaDensity
  rw [ENNReal.ofReal_mul (heatKernel_nonneg _ _)]
  rw [ofReal_integral_eq_lintegral_ofReal iJ (ae_of_all _ fun p ↦ (hJ p).le)]

private theorem lintegral_oyRankTwo_jointDensity {T : ℝ≥0} (hT : 0 < T) (x : ℝ)
    (f : ℝ × ℝ → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal (oyRankTwoRelativeTodaDensity T x z.1 * oyRankTwoHiddenWeight z.1 z.2 /
        oyRankTwoHiddenGroundState x)*f z) =
      (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹ *
        ∫⁻ y, ENNReal.ofReal (oyRankTwoRelativeTodaDensity T x y) *
          ∫⁻ w : ℝ, ENNReal.ofReal (oyRankTwoHiddenWeight y w)*f (y,w) := by
  let C := (ENNReal.ofReal (oyRankTwoHiddenGroundState x))⁻¹
  let R (y : ℝ) := ENNReal.ofReal (oyRankTwoRelativeTodaDensity T x y)
  let W (z : ℝ × ℝ) := ENNReal.ofReal (oyRankTwoHiddenWeight z.1 z.2)*f z
  have mR : Measurable R := ((measurable_oyRankTwoRelativeTodaDensity hT).comp measurable_prodMk_left).ennreal_ofReal
  have mW : Measurable W := measurable_oyRankTwoHiddenWeight.ennreal_ofReal.mul mf
  have hEq (z : ℝ × ℝ) :
      ENNReal.ofReal (oyRankTwoRelativeTodaDensity T x z.1 * oyRankTwoHiddenWeight z.1 z.2 /
        oyRankTwoHiddenGroundState x)*f z = (C*R z.1)*W z := by
    have hK : 0 ≤ oyRankTwoRelativeTodaDensity T x z.1 :=
      mul_nonneg (heatKernel_nonneg _ _) (integral_nonneg fun _ ↦ (exp_pos _).le)
    rw [ENNReal.ofReal_div_of_pos (oyRankTwoHiddenGroundState_pos x),ENNReal.ofReal_mul hK,div_eq_mul_inv]
    unfold C R W
    ac_rfl
  simp_rw [hEq]
  have mF : Measurable (fun z : ℝ × ℝ ↦ (C*R z.1)*W z) := ((mR.comp measurable_fst).const_mul C).mul mW
  rw [Measure.volume_eq_prod,lintegral_prod _ mF.aemeasurable]
  have hInner (y : ℝ) : (∫⁻ w : ℝ, (C*R y)*W (y,w)) =
      (C*R y)*(∫⁻ w : ℝ, W (y,w)) :=
    lintegral_const_mul _ (mW.comp measurable_prodMk_left)
  simp_rw [hInner,mul_assoc]
  exact lintegral_const_mul _ (mR.mul mW.lintegral_prod_right')

/-- The finite-start joint visible and hidden Toda transition. -/
theorem oyRankTwoHiddenSemigroupIntertwining : OYRankTwoHiddenSemigroupIntertwining := by
  intro T hT x
  let S (z : ℝ × C(ℝ≥0,ℝ)) := oyRankTwoCarrierStep T x z.1 z.2
  let K (z : ℝ × ℝ) := ENNReal.ofReal (oyRankTwoRelativeTodaDensity T x z.1 *
    oyRankTwoHiddenWeight z.1 z.2/oyRankTwoHiddenGroundState x)
  have mS : Measurable S := measurable_oyRankTwoCarrierStep T x
  apply Measure.ext
  intro s hs
  let f := s.indicator (1 : ℝ × ℝ → ℝ≥0∞)
  have mf : Measurable f := measurable_const.indicator hs
  have hS : (S ⁻¹' s).indicator (1 : (ℝ × C(ℝ≥0,ℝ)) → ℝ≥0∞) = f ∘ S := by
    funext p
    by_cases hp : S p ∈ s <;> simp [f,hp]
  have hK : s.indicator K = fun z ↦ K z*f z := by
    funext z
    by_cases hz : z ∈ s <;> simp [f,hz]
  rw [Measure.map_apply mS hs,←lintegral_indicator_one (mS hs),hS,
    withDensity_apply _ hs,←lintegral_indicator hs]
  change (∫⁻ z, f (oyRankTwoCarrierStep T x z.1 z.2) ∂(oyRankTwoHiddenKernel x).prod brownianPathLaw) =
    ∫⁻ z, s.indicator K z
  rw [hK,lintegral_oyRankTwoCarrierStep_feynmanKac hT x f mf]
  have hDensity : (∫⁻ z, K z*f z) = _ := lintegral_oyRankTwo_jointDensity hT x f mf
  rw [hDensity]
  let H (y : ℝ) := ∫⁻ w : ℝ, ENNReal.ofReal (oyRankTwoHiddenWeight y w)*f (y,w)
  have mH : Measurable H := (measurable_oyRankTwoHiddenWeight.ennreal_ofReal.mul mf).lintegral_prod_right'
  have hInner (p : C(ℝ≥0,ℝ)) :
      (∫⁻ w : ℝ, ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T))) *
          ENNReal.ofReal (oyRankTwoHiddenWeight (x-p T) w)*f (x-p T,w)) =
      ENNReal.ofReal (exp (-(exp (-2*x)*matsumotoYorPrimitive p T))) * H (x-p T) := by
    have m : Measurable (fun w ↦ ENNReal.ofReal (oyRankTwoHiddenWeight (x-p T) w)*f (x-p T,w)) :=
      (measurable_oyRankTwoHiddenWeight.ennreal_ofReal.mul mf).comp measurable_prodMk_left
    simp_rw [mul_assoc]
    exact lintegral_const_mul _ m
  simp_rw [hInner]
  rw [lintegral_oyRankTwoRelativeTodaDensity hT x H mH]

end HalfSpaceKPZ.Polymer
