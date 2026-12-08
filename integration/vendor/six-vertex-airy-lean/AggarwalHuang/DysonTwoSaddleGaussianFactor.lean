import AggarwalHuang.DysonTwoSaddleGraphKernelMeasure
import AggarwalHuang.VerticalGraphIntegrability
import AggarwalHuang.DysonCenteredKernelPhase

/-!
# Gaussian factors and exact splitting of the two-saddle graph kernel
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

set_option maxHeartbeats 1000000
attribute [local irreducible] dysonTwoSaddleGraphKernelIntegrand

theorem exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand {n : ℕ}
    (x : Fin n → ℝ) (t y : ℝ) (w : ℂ) (hw : ∀ i, w≠(x i:ℂ)) :
    Complex.exp (finiteDysonPhase t y x w)=
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y w := by
  rw [exp_finiteDysonPhase_eq x t y w hw]
  unfold gaussianInverseHeatIntegrand
  ring

def dysonTwoSaddleKernelGauge {n : ℕ} (t u₁ v₁ u₂ v₂ : ℝ) (x : Fin n → ℝ) : ℂ :=
  Complex.exp (-finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x ((u₁:ℂ)+(v₁:ℂ)*I)+
    finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x ((u₂:ℂ)+(v₂:ℂ)*I))

theorem dysonTwoSaddleGraphKernelIntegrand_eq_gaussian_factor {n : ℕ}
    (t u₁ v₁ u₂ v₂ : ℝ) (x : Fin n → ℝ) (a : ℝ) (z : ℂ)
    (hW : ∀ i, (dysonPairDescentGraph u₁ v₁).path a≠(x i:ℂ)) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let s₁ := (u₁:ℂ)+(v₁:ℂ)*I
    let s₂ := (u₂:ℂ)+(v₂:ℂ)*I
    let γ := dysonPairDescentGraph u₁ v₁
    dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x a z=
      Complex.exp (-finiteDysonPhase t y₁ x s₁-finiteDysonPhase t y₂ x z+
        finiteDysonPhase t y₂ x s₂)*
        (γ.velocity a*(gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
          (γ.path a)/(γ.path a-z))) := by
  intro y₁ y₂ s₁ s₂ γ
  have hExp := exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₁ (γ.path a) hW
  unfold dysonTwoSaddleGraphKernelIntegrand
  dsimp only
  rw [show (finiteDysonPhase t y₁ x (γ.path a)-finiteDysonPhase t y₁ x s₁)-
      (finiteDysonPhase t y₂ x z-finiteDysonPhase t y₂ x s₂)=
      (-finiteDysonPhase t y₁ x s₁-finiteDysonPhase t y₂ x z+finiteDysonPhase t y₂ x s₂)+
        finiteDysonPhase t y₁ x (γ.path a) by ring,Complex.exp_add,hExp]
  ring

theorem dysonTwoSaddleGraphKernelIntegrand_eq_gauged_gaussian {n : ℕ}
    (t u₁ v₁ u₂ v₂ : ℝ) (x : Fin n → ℝ) (a : ℝ) (z : ℂ)
    (hW : ∀ i, (dysonPairDescentGraph u₁ v₁).path a≠(x i:ℂ))
    (hZ : ∀ i, z≠(x i:ℂ)) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let γ := dysonPairDescentGraph u₁ v₁
    let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
    let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
    dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x a z=
      dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x*(Fz z)⁻¹*
        (γ.velocity a*(Fy (γ.path a)/(γ.path a-z))) := by
  intro y₁ y₂ γ Fy Fz
  rw [dysonTwoSaddleGraphKernelIntegrand_eq_gaussian_factor t u₁ v₁ u₂ v₂ x a z hW]
  have hExp := exp_finiteDysonPhase_eq_gaussianInverseHeatIntegrand x t y₂ z hZ
  unfold dysonTwoSaddleKernelGauge
  rw [show -finiteDysonPhase t y₁ x ((u₁:ℂ)+(v₁:ℂ)*I)-finiteDysonPhase t y₂ x z+
      finiteDysonPhase t y₂ x ((u₂:ℂ)+(v₂:ℂ)*I)=
      (-finiteDysonPhase t y₁ x ((u₁:ℂ)+(v₁:ℂ)*I)+finiteDysonPhase t y₂ x ((u₂:ℂ)+(v₂:ℂ)*I))-
        finiteDysonPhase t y₂ x z by ring,Complex.exp_sub,hExp]
  ring

theorem smallSupport_dysonPairDescentGraph_ne_start {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hu : (3/4:ℝ)≤u) (hv : v≤(1/8:ℝ))
    (a : ℝ) (i : Fin n) : (dysonPairDescentGraph u v).path a≠(x i:ℂ) := by
  intro he
  have hRe := congrArg Complex.re he
  simp only [dysonPairDescentGraph,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero] at hRe
  have h := (dysonPairDescentReal_bounds u v a).1
  have hXi := (abs_le.mp (hx i)).2
  linarith only [h,hRe,hXi,hu,hv]

theorem smallSupport_twoSaddleGraphKernelRemainder_eq_gauged_gaussian
    {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    (t u₁ v₁ u₂ v₂ : ℝ) (hu₁ : (3/4:ℝ)≤u₁) (hv₁ : v₁≤(1/8:ℝ))
    (μ : Measure ℝ) (z : ℂ) (hZ : ∀ i, z≠(x i:ℂ)) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let γ := dysonPairDescentGraph u₁ v₁
    let Fy := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₁
    let Fz := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y₂
    dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x μ z=
      ((t:ℂ)⁻¹*dysonTwoSaddleKernelGauge t u₁ v₁ u₂ v₂ x)*
        ((Fz z)⁻¹*∫ a : ℝ, γ.velocity a*(Fy (γ.path a)/(γ.path a-z)) ∂μ) := by
  intro y₁ y₂ γ Fy Fz
  have hEq (a : ℝ) := dysonTwoSaddleGraphKernelIntegrand_eq_gauged_gaussian t u₁ v₁ u₂ v₂ x a z
    (smallSupport_dysonPairDescentGraph_ne_start hx hu₁ hv₁ a) hZ
  unfold dysonTwoSaddleGraphKernelRemainder
  simp_rw [hEq]
  rw [integral_const_mul]
  ring

theorem smallSupport_integrable_twoSaddleGraphKernel {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t)
    (hu₁ : (3/4:ℝ)≤u₁) (hv₁ : v₁≤(1/8:ℝ)) (z : ℂ)
    (hz : ((dysonPairDescentGraph u₁ v₁).path z.im).re≠z.re) :
    Integrable (fun a : ℝ => dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x a z) := by
  let γ := dysonPairDescentGraph u₁ v₁
  have hVel : AEStronglyMeasurable γ.velocity volume :=
    ((Complex.measurable_ofReal.comp measurable_dysonPairDescentRealVelocity).add_const I).aestronglyMeasurable
  have hI := γ.integrable_gaussian_div_pole
    (abs_re_dysonPairDescentGraph_path_le u₁ v₁) hVel
    (norm_dysonPairDescentGraph_velocity_le u₁ v₁) (dysonStartingPolynomial x) ht
    (dysonGraphEdge t x u₁ v₁) z hz 1
  simp only [pow_one] at hI
  apply (hI.const_mul (Complex.exp
    (-finiteDysonPhase t (dysonGraphEdge t x u₁ v₁) x ((u₁:ℂ)+(v₁:ℂ)*I)-
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x z+
      finiteDysonPhase t (dysonGraphEdge t x u₂ v₂) x ((u₂:ℂ)+(v₂:ℂ)*I)))).congr
  exact ae_of_all _ fun a =>
    (dysonTwoSaddleGraphKernelIntegrand_eq_gaussian_factor t u₁ v₁ u₂ v₂ x a z
      (smallSupport_dysonPairDescentGraph_ne_start hx hu₁ hv₁ a)).symm

theorem smallSupport_twoSaddleGraphKernelRemainder_split {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t)
    (hu₁ : (3/4:ℝ)≤u₁) (hv₁ : v₁≤(1/8:ℝ)) (z : ℂ)
    (hz : ((dysonPairDescentGraph u₁ v₁).path z.im).re≠z.re) :
    dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x volume z=
      (dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Iic (-1/8:ℝ))) z+
        dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Ioc (-1/8:ℝ) (1/8))) z)+
      dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Ioi (1/8:ℝ))) z := by
  let f (a : ℝ) := dysonTwoSaddleGraphKernelIntegrand t u₁ v₁ u₂ v₂ x a z
  have hI : Integrable f := smallSupport_integrable_twoSaddleGraphKernel hx ht hu₁ hv₁ z hz
  have hDisjoint : Disjoint (Iic (-1/8:ℝ)) (Ioc (-1/8:ℝ) (1/8)) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (show (-1/8:ℝ)<a from hb.1).not_ge (show a≤(-1/8:ℝ) from ha)
  have hMid := setIntegral_union hDisjoint measurableSet_Ioc
    (hI.integrableOn (s:=Iic (-1/8:ℝ))) (hI.integrableOn (s:=Ioc (-1/8:ℝ) (1/8)))
  rw [Iic_union_Ioc_eq_Iic (by norm_num : (-1/8:ℝ)≤1/8)] at hMid
  have hSplit := integral_add_compl (s:=Iic (1/8:ℝ)) measurableSet_Iic hI
  rw [compl_Iic,hMid] at hSplit
  unfold dysonTwoSaddleGraphKernelRemainder
  change (t:ℂ)⁻¹*(∫ a : ℝ, f a)=_
  rw [←hSplit]
  ring

theorem smallSupport_twoSaddleGraphKernelRemainder_compact_split {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t)
    (hu₁ : (3/4:ℝ)≤u₁) (hv₁ : v₁≤(1/8:ℝ)) (z : ℂ)
    (hz : ((dysonPairDescentGraph u₁ v₁).path z.im).re≠z.re) :
    dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Ioc (-1/8:ℝ) (1/8))) z=
      dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Ioc (-1/8:ℝ) 0)) z+
        dysonTwoSaddleGraphKernelRemainder t u₁ v₁ u₂ v₂ x (volume.restrict (Ioc 0 (1/8:ℝ))) z := by
  have hI := smallSupport_integrable_twoSaddleGraphKernel (u₂:=u₂) (v₂:=v₂) hx ht hu₁ hv₁ z hz
  have hD : Disjoint (Ioc (-1/8:ℝ) 0) (Ioc 0 (1/8:ℝ)) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (show (0:ℝ)<a from hb.1).not_ge (show a≤0 from ha.2)
  have hU := setIntegral_union hD
    measurableSet_Ioc (hI.integrableOn (s:=Ioc (-1/8:ℝ) 0)) (hI.integrableOn (s:=Ioc 0 (1/8:ℝ)))
  rw [Ioc_union_Ioc_eq_Ioc (by norm_num : (-1/8:ℝ)≤0) (by norm_num : (0:ℝ)≤1/8)] at hU
  unfold dysonTwoSaddleGraphKernelRemainder
  rw [hU,mul_add]

end
end AggarwalHuang
