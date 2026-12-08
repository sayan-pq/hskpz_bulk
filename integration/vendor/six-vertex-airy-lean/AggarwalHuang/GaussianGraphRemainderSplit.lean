import AggarwalHuang.GaussianGraphRemainderMeasurable

/-!
# Splitting the graph remainder into its two tails and compact part
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory

noncomputable section

def gaussianGraphSimplePoleRemainderOn (γ : VerticalGraph) (p : Polynomial ℂ) (t y : ℝ)
    (s : Set ℝ) (z : ℂ) : ℂ :=
  let F := gaussianInverseHeatIntegrand p t y
  (F z)⁻¹*∫ a : ℝ in s, γ.velocity a*(deriv F (γ.path a)/(γ.path a-z))

theorem measurable_gaussianGraphSimplePoleRemainderOn (γ : VerticalGraph)
    (hVel : Measurable γ.velocity) (p : Polynomial ℂ) (t y : ℝ) (s : Set ℝ) :
    Measurable (gaussianGraphSimplePoleRemainderOn γ p t y s) :=
  measurable_gaussianGraphSimplePoleRemainder_measure γ hVel p t y (volume.restrict s)

theorem VerticalGraph.integrable_gaussian_deriv_singlePole (γ : VerticalGraph) {B M : ℝ}
    (hB : ∀ a, |(γ.path a).re|≤B)
    (hVel : AEStronglyMeasurable γ.velocity volume) (hM : ∀ a, ‖γ.velocity a‖≤M)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0<t) (y : ℝ) (z : ℂ)
    (hz : (γ.path z.im).re≠z.re) :
    Integrable (fun a : ℝ => γ.velocity a*
      (deriv (gaussianInverseHeatIntegrand p t y) (γ.path a)/(γ.path a-z))) := by
  rw [deriv_gaussianInverseHeatIntegrand_eq p ht y]
  simpa only [pow_one] using γ.integrable_gaussian_div_pole hB hVel hM
    (gaussianInverseHeatDerivativePolynomial p t y) ht y z hz 1

theorem gaussianGraphSimplePoleRemainder_split (γ : VerticalGraph) {B M : ℝ}
    (hB : ∀ a, |(γ.path a).re|≤B)
    (hVel : AEStronglyMeasurable γ.velocity volume) (hM : ∀ a, ‖γ.velocity a‖≤M)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0<t) (y : ℝ) (z : ℂ)
    (hz : (γ.path z.im).re≠z.re) :
    gaussianGraphSimplePoleRemainder γ p t y z=
      (gaussianGraphSimplePoleRemainderOn γ p t y (Iic (-1/8:ℝ)) z+
        gaussianGraphSimplePoleRemainderOn γ p t y (Ioc (-1/8:ℝ) (1/8)) z)+
          gaussianGraphSimplePoleRemainderOn γ p t y (Ioi (1/8:ℝ)) z := by
  let F := gaussianInverseHeatIntegrand p t y
  let f (a : ℝ) := γ.velocity a*(deriv F (γ.path a)/(γ.path a-z))
  have hI : Integrable f := γ.integrable_gaussian_deriv_singlePole hB hVel hM p ht y z hz
  have hDisjoint : Disjoint (Iic (-1/8:ℝ)) (Ioc (-1/8:ℝ) (1/8)) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact (show (-1/8:ℝ)<a from hb.1).not_ge (show a≤(-1/8:ℝ) from ha)
  have hMid := setIntegral_union hDisjoint measurableSet_Ioc
    (hI.integrableOn (s:=Iic (-1/8:ℝ))) (hI.integrableOn (s:=Ioc (-1/8:ℝ) (1/8)))
  rw [Iic_union_Ioc_eq_Iic (by norm_num : (-1/8:ℝ)≤1/8)] at hMid
  have hSplit := integral_add_compl (s:=Iic (1/8:ℝ)) measurableSet_Iic hI
  rw [compl_Iic,hMid] at hSplit
  unfold gaussianGraphSimplePoleRemainder gaussianGraphSimplePoleRemainderOn
  change (F z)⁻¹*(∫ a : ℝ, f a)=_
  rw [← hSplit]
  ring

end
end AggarwalHuang
