import AggarwalHuang.DysonSimplePoleBranchDefect
import AggarwalHuang.DysonGraphResidueExponentialTransfer

/-! # Exact finite same-side graph--residue correction with its true one-pole defect

All graph integrability follows from Gaussian decay and the actual compact
arc's separation. The principal-cut integral is proved integrable by the
exact correction identity, rather than assumed to represent the native arc.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem VerticalGraph.reflected_graph_exp_twoPole_eq_log_cut_add_branch_correction
    {a b B M δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (G : VerticalGraph) (U : DysonContourArc a b)
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ) (v : ℂ)
    (hVG : (G.path v.im).re ≠ v.re)
    (hCut : ∀ r ∈ Icc a b,(U.path r).re < (G.path (U.path r).im).re)
    (hV : v ∉ U.path '' Icc a b) (hVStar : v ∉ U.conjugate.path '' Icc a b) :
    let F := gaussianInverseHeatIntegrand p t E
    let L := fun y => -G.velocity y*F (G.path y)/(G.path y-v)^2*
      (exponentialArmLogCut δ (G.path y) v (U.path b)-exponentialArmLogCut δ (G.path y) v (U.path a))
    Integrable L ∧
      U.integral (fun z => (Complex.exp ((δ:ℂ)*z)/(z-v))*gaussianTwoPoleGraphIntegral G p t E z v)-
        U.conjugate.integral (fun z => (Complex.exp ((δ:ℂ)*z)/(z-v))*gaussianTwoPoleGraphIntegral G p t E z v)=
      (∫ y,L y)+Complex.exp ((δ:ℂ)*v)*nativeReflectedSimplePoleLogDefect U v*
        (∫ y,G.velocity y*(F (G.path y)/(G.path y-v)^2)) := by
  intro F L
  have hCutStar (r : ℝ) (hr : r ∈ Icc a b) :
      (U.conjugate.path r).re < (G.path (U.conjugate.path r).im).re := by
    change (conj (U.path r)).re < (G.path (conj (U.path r)).im).re
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact hCut r hr
  have hAvoid (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) : G.path y ≠ U.path r :=
    G.path_ne (hCut r hr).ne' y
  have hAvoidStar (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) : G.path y ≠ U.conjugate.path r :=
    G.path_ne (hCutStar r hr).ne' y
  have hUV (r : ℝ) (hr : r ∈ Icc a b) : U.path r ≠ v := fun he => hV ⟨r,hr,he⟩
  have hUVStar (r : ℝ) (hr : r ∈ Icc a b) : U.conjugate.path r ≠ v := fun he => hVStar ⟨r,hr,he⟩
  have hU := G.graph_twoPole_exp_div_arcPole_swap hab U hB hVel hM p ht E δ v hVG hAvoid hUV
  have hStar := G.graph_twoPole_exp_div_arcPole_swap hab U.conjugate hB hVel hM p ht E δ v hVG hAvoidStar hUVStar
  let N := fun y => G.velocity y*(F (G.path y)/(G.path y-v))
  let A := fun y => -N y*U.integral (fun z => Complex.exp ((δ:ℂ)*z)/((G.path y-z)*(v-z)))-
    (-N y*U.conjugate.integral (fun z => Complex.exp ((δ:ℂ)*z)/((G.path y-z)*(v-z))))
  let D := fun y => G.velocity y*(F (G.path y)/(G.path y-v)^2)
  let C := Complex.exp ((δ:ℂ)*v)*nativeReflectedSimplePoleLogDefect U v
  have hAI : Integrable A := hU.2.1.sub hStar.2.1
  have hDI : Integrable D := G.integrable_gaussian_div_pole hB hVel hM p ht E v hVG 2
  have hPoint (y : ℝ) : A y=L y+C*D y := by
    have hW (r : ℝ) (hr : r ∈ Icc a b) : G.path y-U.path r ∈ Complex.slitPlane :=
      sub_mem_slitPlane_of_graph_weak_right_strict_left G (by rw [G.im_path]) (hCut r hr)
    have hWStar (r : ℝ) (hr : r ∈ Icc a b) : G.path y-conj (U.path r) ∈ Complex.slitPlane :=
      sub_mem_slitPlane_of_graph_weak_right_strict_left G (by rw [G.im_path]) (hCutStar r hr)
    have hDef := U.exponential_branch_defect_eq_simplePole_defect hab hδ (G.path_ne hVG y) hW hWStar hV hVStar
    have hDef' :
        U.integral (fun z => Complex.exp ((δ:ℂ)*z)/((G.path y-z)*(v-z)))-
        U.conjugate.integral (fun z => Complex.exp ((δ:ℂ)*z)/((G.path y-z)*(v-z)))=
        (exponentialArmLogCut δ (G.path y) v (U.path b)-exponentialArmLogCut δ (G.path y) v (U.path a))/(G.path y-v)-
          C/(G.path y-v) := by
      have hDen (z : ℂ) : (G.path y-z)*(v-z)=(z-G.path y)*(z-v) := by ring
      simp_rw [hDen]
      dsimp only [C]
      linear_combination hDef
    dsimp only [A]
    rw [←mul_sub,hDef']
    dsimp only [N,L,D]
    field_simp [sub_ne_zero.mpr (G.path_ne hVG y)]
    ring
  have hLI : Integrable L := (hAI.sub (hDI.const_mul C)).congr (ae_of_all _ fun y => by
    change A y-C*D y=L y
    exact sub_eq_iff_eq_add.mpr (hPoint y))
  refine ⟨hLI,?_⟩
  rw [hU.2.2,hStar.2.2,←integral_sub hU.2.1 hStar.2.1]
  change (∫ y,A y)=(∫ y,L y)+C*(∫ y,D y)
  simp_rw [hPoint]
  rw [integral_add hLI (hDI.const_mul C),integral_const_mul]

theorem VerticalGraph.reflected_graph_twoPole_eq_log_cut_add_branch_correction
    {a b B M : ℝ} (hab : a ≤ b) (G : VerticalGraph) (U : DysonContourArc a b)
    (hB : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (E : ℝ) (v : ℂ)
    (hVG : (G.path v.im).re ≠ v.re)
    (hCut : ∀ r ∈ Icc a b,(U.path r).re < (G.path (U.path r).im).re)
    (hV : v ∉ U.path '' Icc a b) (hVStar : v ∉ U.conjugate.path '' Icc a b) :
    let F := gaussianInverseHeatIntegrand p t E
    let L := fun y => -G.velocity y*F (G.path y)/(G.path y-v)^2*
      (rationalArmLogCut (G.path y) v (U.path b)-rationalArmLogCut (G.path y) v (U.path a))
    Integrable L ∧
      U.integral (fun z => (1/(z-v))*gaussianTwoPoleGraphIntegral G p t E z v)-
        U.conjugate.integral (fun z => (1/(z-v))*gaussianTwoPoleGraphIntegral G p t E z v)=
      (∫ y,L y)+nativeReflectedSimplePoleLogDefect U v*
        (∫ y,G.velocity y*(F (G.path y)/(G.path y-v)^2)) := by
  intro F L
  have hCutStar (r : ℝ) (hr : r ∈ Icc a b) :
      (U.conjugate.path r).re < (G.path (U.conjugate.path r).im).re := by
    change (conj (U.path r)).re < (G.path (conj (U.path r)).im).re
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact hCut r hr
  have hAvoid (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) : G.path y ≠ U.path r :=
    G.path_ne (hCut r hr).ne' y
  have hAvoidStar (r : ℝ) (hr : r ∈ Icc a b) (y : ℝ) : G.path y ≠ U.conjugate.path r :=
    G.path_ne (hCutStar r hr).ne' y
  have hUV (r : ℝ) (hr : r ∈ Icc a b) : U.path r ≠ v := fun he => hV ⟨r,hr,he⟩
  have hUVStar (r : ℝ) (hr : r ∈ Icc a b) : U.conjugate.path r ≠ v := fun he => hVStar ⟨r,hr,he⟩
  have hU := G.graph_twoPole_div_arcPole_swap hab U hB hVel hM p ht E v hVG hAvoid hUV
  have hStar := G.graph_twoPole_div_arcPole_swap hab U.conjugate hB hVel hM p ht E v hVG hAvoidStar hUVStar
  let N := fun y => G.velocity y*(F (G.path y)/(G.path y-v))
  let A := fun y => -N y*U.integral (fun z => 1/((G.path y-z)*(v-z)))-
    (-N y*U.conjugate.integral (fun z => 1/((G.path y-z)*(v-z))))
  let D := fun y => G.velocity y*(F (G.path y)/(G.path y-v)^2)
  let C := nativeReflectedSimplePoleLogDefect U v
  have hAI : Integrable A := hU.2.1.sub hStar.2.1
  have hDI : Integrable D := G.integrable_gaussian_div_pole hB hVel hM p ht E v hVG 2
  have hPoint (y : ℝ) : A y=L y+C*D y := by
    have hW (r : ℝ) (hr : r ∈ Icc a b) : G.path y-U.path r ∈ Complex.slitPlane :=
      sub_mem_slitPlane_of_graph_weak_right_strict_left G (by rw [G.im_path]) (hCut r hr)
    have hWStar (r : ℝ) (hr : r ∈ Icc a b) : G.path y-conj (U.path r) ∈ Complex.slitPlane :=
      sub_mem_slitPlane_of_graph_weak_right_strict_left G (by rw [G.im_path]) (hCutStar r hr)
    have hDef := U.rational_branch_defect_eq_simplePole_defect hab (G.path_ne hVG y) hW hWStar hV hVStar
    have hDef' :
        U.integral (fun z => 1/((G.path y-z)*(v-z)))-
        U.conjugate.integral (fun z => 1/((G.path y-z)*(v-z)))=
        (rationalArmLogCut (G.path y) v (U.path b)-rationalArmLogCut (G.path y) v (U.path a))/(G.path y-v)-
          C/(G.path y-v) := by
      have hDen (z : ℂ) : (G.path y-z)*(v-z)=(z-G.path y)*(z-v) := by ring
      simp_rw [hDen]
      dsimp only [C]
      linear_combination hDef
    dsimp only [A]
    rw [←mul_sub,hDef']
    dsimp only [N,L,D]
    field_simp [sub_ne_zero.mpr (G.path_ne hVG y)]
    ring
  have hLI : Integrable L := (hAI.sub (hDI.const_mul C)).congr (ae_of_all _ fun y => by
    change A y-C*D y=L y
    exact sub_eq_iff_eq_add.mpr (hPoint y))
  refine ⟨hLI,?_⟩
  rw [hU.2.2,hStar.2.2,←integral_sub hU.2.1 hStar.2.1]
  change (∫ y,A y)=(∫ y,L y)+C*(∫ y,D y)
  simp_rw [hPoint]
  rw [integral_add hLI (hDI.const_mul C),integral_const_mul]

end
end AggarwalHuang
