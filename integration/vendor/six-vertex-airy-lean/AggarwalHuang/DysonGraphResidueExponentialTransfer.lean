import AggarwalHuang.DysonCovarianceCrossResidueAlgebra
import AggarwalHuang.VerticalGraphCompactArcFubini
import AggarwalHuang.CurveExponentialTwoPoleArm

/-!
# The exponential graph--residue factor transfers to a damped two-pole arm integral

Actual Gaussian graph integrability and disjointness of the finite
native arc supply the required product integrability. No Fubini or
absolute-integrability premise is added.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
noncomputable section
set_option maxHeartbeats 500000

theorem VerticalGraph.graph_twoPole_exp_div_arcPole_swap
    {a b B M : ℝ} (hab : a ≤ b) (G : VerticalGraph) (U : DysonContourArc a b)
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ)
    (δ : ℝ) (v : ℂ) (hVG : (G.path v.im).re ≠ v.re)
    (hAvoid : ∀ r ∈ Icc a b,∀ y : ℝ,G.path y ≠ U.path r)
    (hUV : ∀ r ∈ Icc a b,U.path r ≠ v) :
    let F := gaussianInverseHeatIntegrand p t E
    let N := fun y => G.velocity y*(F (G.path y)/(G.path y-v))
    IntervalIntegrable (fun r => U.velocity r*
      ((Complex.exp ((δ:ℂ)*U.path r)/(U.path r-v))*gaussianTwoPoleGraphIntegral G p t E (U.path r) v)) volume a b ∧
    Integrable (fun y => -N y*U.integral (fun z => Complex.exp ((δ:ℂ)*z)/((G.path y-z)*(v-z)))) ∧
    U.integral (fun z => (Complex.exp ((δ:ℂ)*z)/(z-v))*gaussianTwoPoleGraphIntegral G p t E z v) =
      ∫ y,-N y*U.integral (fun z => Complex.exp ((δ:ℂ)*z)/((G.path y-z)*(v-z))) := by
  intro F N
  have hNI : Integrable N := by
    simpa only [N,F,pow_one] using G.integrable_gaussian_div_pole hB hVel hM p ht E v hVG 1
  let Q : ℂ → ℂ := fun z => Complex.exp ((δ:ℂ)*z)/(z-v)
  have hQ : ContinuousOn Q (U.path '' Icc a b) := by
    apply (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.div
      (continuousOn_id.sub continuousOn_const)
    rintro _ ⟨r,hr,rfl⟩
    exact sub_ne_zero.mpr (hUV r hr)
  have hInner (z : ℂ) : (∫ y,N y/(G.path y-z)) = gaussianTwoPoleGraphIntegral G p t E z v := by
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only [N,F,gaussianTwoPoleGraphIntegral]
      simp only [div_eq_mul_inv,mul_inv]
      ring
  have hFubini := G.integral_arc_simplePole_swap_all hab U hAvoid N hNI Q hQ
  simp_rw [hInner] at hFubini
  have hKI := G.integrable_arc_simplePole_product hab U hAvoid N hNI Q hQ
  have hRight : Integrable (fun y => U.integral (fun z => Q z*N y/(G.path y-z))) := by
    simpa only [DysonContourArc.integral,intervalIntegral.integral_of_le hab] using hKI.integral_prod_right
  have hPull (y : ℝ) : U.integral (fun z => Q z*N y/(G.path y-z)) =
      -N y*U.integral (fun z => Complex.exp ((δ:ℂ)*z)/((G.path y-z)*(v-z))) := by
    unfold DysonContourArc.integral
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    change U.velocity r*(Q (U.path r)*N y/(G.path y-U.path r)) =
      -N y*(U.velocity r*(Complex.exp ((δ:ℂ)*U.path r)/((G.path y-U.path r)*(v-U.path r))))
    dsimp only [Q]
    rw [show U.path r-v = -(v-U.path r) by ring]
    simp only [div_eq_mul_inv,mul_inv,inv_neg]
    ring
  refine ⟨hFubini.1, hRight.congr (ae_of_all _ hPull),?_⟩
  rw [hFubini.2]
  exact integral_congr_ae (ae_of_all _ hPull)

end
end AggarwalHuang
