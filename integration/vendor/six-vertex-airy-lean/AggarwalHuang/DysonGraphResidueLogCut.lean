import AggarwalHuang.DysonGraphResidueRationalTransfer

/-!
# A finite undamped graph--residue term is one logarithmic graph integral

Actual graph cuts give the logarithm domains. Gaussian product
integrability justifies the signed full-graph interchange.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

def rationalArmLogCut (w v z : ℂ) : ℂ :=
  Complex.log (w-z)-Complex.log (v-z)-Complex.log (w-conj z)+Complex.log (v-conj z)

theorem DysonContourArc.reflected_rational_twoPole_integral_eq_log_cuts
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) (w v : ℂ) (hWV : w ≠ v)
    (hW : ∀ r ∈ Icc a b,w-U.path r ∈ Complex.slitPlane)
    (hV : ∀ r ∈ Icc a b,v-U.path r ∈ Complex.slitPlane)
    (hWStar : ∀ r ∈ Icc a b,w-conj (U.path r) ∈ Complex.slitPlane)
    (hVStar : ∀ r ∈ Icc a b,v-conj (U.path r) ∈ Complex.slitPlane) :
    U.integral (fun z => 1/((w-z)*(v-z)))-
      U.conjugate.integral (fun z => 1/((w-z)*(v-z))) =
      (rationalArmLogCut w v (U.path b)-rationalArmLogCut w v (U.path a))/(w-v) := by
  rw [U.rational_twoPole_integral_eq_log_endpoints hab w v hWV hW hV,
    U.conjugate.rational_twoPole_integral_eq_log_endpoints hab w v hWV hWStar hVStar]
  dsimp only [rationalArmLogCut,DysonContourArc.conjugate]
  ring

theorem VerticalGraph.reflected_graph_twoPole_div_arcPole_eq_log_cut
    {a b B M : ℝ} (hab : a ≤ b) (G : VerticalGraph) (U : DysonContourArc a b)
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ) (v : ℂ)
    (hVCut : (G.path v.im).re < v.re)
    (hCut : ∀ r ∈ Icc a b,(U.path r).re < (G.path (U.path r).im).re) :
    let F := gaussianInverseHeatIntegrand p t E
    let L := fun y => -G.velocity y*F (G.path y)/(G.path y-v)^2*
      (rationalArmLogCut (G.path y) v (U.path b)-rationalArmLogCut (G.path y) v (U.path a))
    Integrable L ∧
      U.integral (fun z => (1/(z-v))*gaussianTwoPoleGraphIntegral G p t E z v)-
        U.conjugate.integral (fun z => (1/(z-v))*gaussianTwoPoleGraphIntegral G p t E z v) = ∫ y,L y := by
  intro F L
  have hVG : (G.path v.im).re ≠ v.re := hVCut.ne
  have hCutStar (r : ℝ) (hr : r ∈ Icc a b) :
      (U.conjugate.path r).re < (G.path (U.conjugate.path r).im).re := by
    change (conj (U.path r)).re < (G.path (conj (U.path r)).im).re
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact hCut r hr
  have hAvoid (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) : G.path y ≠ U.path r :=
    G.path_ne (hCut r hr).ne' y
  have hAvoidStar (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) : G.path y ≠ U.conjugate.path r :=
    G.path_ne (hCutStar r hr).ne' y
  have hUV (r : ℝ) (hr : r ∈ Icc a b) : U.path r ≠ v := by
    intro h
    have hc := hCut r hr
    rw [h] at hc
    exact hc.not_gt hVCut
  have hUVStar (r : ℝ) (hr : r ∈ Icc a b) : U.conjugate.path r ≠ v := by
    intro h
    have hc := hCutStar r hr
    rw [h] at hc
    exact hc.not_gt hVCut
  have hU := G.graph_twoPole_div_arcPole_swap hab U hB hVel hM p ht E v hVG hAvoid hUV
  have hStar := G.graph_twoPole_div_arcPole_swap hab U.conjugate hB hVel hM p ht E v hVG hAvoidStar hUVStar
  let N := fun y => G.velocity y*(F (G.path y)/(G.path y-v))
  have hPoint (y : ℝ) :
      -N y*U.integral (fun z => 1/((G.path y-z)*(v-z)))-
        (-N y*U.conjugate.integral (fun z => 1/((G.path y-z)*(v-z)))) = L y := by
    have hSlit (r : ℝ) (hr : r ∈ Icc a b) : G.path y-U.path r ∈ Complex.slitPlane :=
      sub_mem_slitPlane_of_graph_weak_right_strict_left G (by rw [G.im_path]) (hCut r hr)
    have hSlitStar (r : ℝ) (hr : r ∈ Icc a b) : G.path y-U.conjugate.path r ∈ Complex.slitPlane :=
      sub_mem_slitPlane_of_graph_weak_right_strict_left G (by rw [G.im_path]) (hCutStar r hr)
    rw [←mul_sub,U.reflected_rational_twoPole_integral_eq_log_cuts hab (G.path y) v (G.path_ne hVG y)
      hSlit (fun r hr => sub_mem_slitPlane_of_graph_straddling G hVCut (hCut r hr).le)
      hSlitStar (fun r hr => sub_mem_slitPlane_of_graph_straddling G hVCut (hCutStar r hr).le)]
    dsimp only [N,L,F]
    simp only [div_eq_mul_inv,←inv_pow]
    ring
  refine ⟨(hU.2.1.sub hStar.2.1).congr (ae_of_all _ hPoint),?_⟩
  rw [hU.2.2,hStar.2.2,←integral_sub hU.2.1 hStar.2.1]
  exact integral_congr_ae (ae_of_all _ hPoint)

end
end AggarwalHuang
