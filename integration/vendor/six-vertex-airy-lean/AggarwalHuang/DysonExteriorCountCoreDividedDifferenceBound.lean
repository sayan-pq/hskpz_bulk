import AggarwalHuang.DysonRadialCoreVerticalCountBound
import AggarwalHuang.DysonExteriorCountSelfConnectorReduction
import AggarwalHuang.DysonResidueCutoffBudgets
import Mathlib.Analysis.Complex.Liouville

/-! # The actual exterior count has a uniform divided difference on the small saddle core -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

private theorem norm_dslope_le_on_two_radius_ball
    {F : ℂ → ℂ} {s : ℂ} {r M : ℝ} (hr : 0 < r)
    (hDiff : DifferentiableOn ℂ F (closedBall s (3*r)))
    (hBound : ∀ z ∈ closedBall s (3*r),‖F z‖ ≤ M)
    {z w : ℂ} (hz : ‖z-s‖ ≤ 2*r) (hw : ‖w-s‖ ≤ 2*r) :
    ‖dslope F z w‖ ≤ M/r := by
  have hSubset (a : ℂ) (ha : ‖a-s‖ ≤ 2*r) : closedBall a r ⊆ closedBall s (3*r) := by
    intro b hb
    have hDist : ‖b-a‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using hb
    have hTri := norm_sub_le_norm_sub_add_norm_sub b a s
    rw [mem_closedBall,dist_eq_norm]
    linarith only [hDist,hTri,ha]
  have hDeriv (a : ℂ) (ha : ‖a-s‖ ≤ 2*r) : ‖deriv F a‖ ≤ M/r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hDiff.diffContOnCl_ball (hSubset a ha))
    intro b hb
    exact hBound b (hSubset a ha (sphere_subset_closedBall hb))
  have hHas (a : ℂ) (ha : a ∈ closedBall s (2*r)) :
      HasDerivWithinAt F (deriv F a) (closedBall s (2*r)) a := by
    have ha' : ‖a-s‖ ≤ 2*r := by simpa only [mem_closedBall,dist_eq_norm] using ha
    have hIn : a ∈ closedBall s (3*r) := by rw [mem_closedBall,dist_eq_norm];linarith only [ha',hr]
    have hN : closedBall s (3*r) ∈ nhds a := Filter.mem_of_superset
      (isOpen_ball.mem_nhds (show a ∈ ball s (3*r) by rw [mem_ball,dist_eq_norm];linarith only [ha',hr]))
      ball_subset_closedBall
    exact (hDiff a hIn).differentiableAt hN |>.hasDerivAt.hasDerivWithinAt
  by_cases hEq : w=z
  · subst w
    rw [dslope_same]
    exact hDeriv z hz
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hHas
    (fun a ha => hDeriv a (by simpa only [mem_closedBall,dist_eq_norm] using ha))
    (convex_closedBall s (2*r))
    (show z ∈ closedBall s (2*r) by simpa only [mem_closedBall,dist_eq_norm] using hz)
    (show w ∈ closedBall s (2*r) by simpa only [mem_closedBall,dist_eq_norm] using hw)
  rw [dslope_of_ne _ hEq,slope_def_field,norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hEq))).mpr hMV

theorem DysonDescentGraphPhaseData.norm_dslope_exterior_count_on_core_balls_le
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hc : u+4*dysonResidueRadialCutoff x u v P<c) :
    let r := dysonResidueRadialCutoff x u v P
    let s := stieltjesSpectralPoint u v
    let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
    ∀ (e f : Bool) (z w : ℂ),‖z-s‖ ≤ 2*r → ‖w-s‖ ≤ 2*r →
      ‖dslope Q (dysonConjugateIf e z) (dysonConjugateIf f w)‖ ≤ 80000/r^2 := by
  intro r s Q
  have hsRe : s.re=u := stieltjesSpectralPoint_re u v
  have hsIm : s.im=v := stieltjesSpectralPoint_im u v
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hBand' := hBand.trans_lt (by norm_num : (1/4:ℝ)<1/2)
  have hSmall := (phase_radius_budget_of_conditioning hP hH hv hr.le hScale
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand'.le)).2.1
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  have hSrc' : G.source=ball s (v/400) := hSrc
  obtain ⟨d,_,hd,_,hDes,_,_,_,_⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u v) (dysonSaddleHessian_re_pos x u hv)
  have hZero : dysonSaddleMorseCoordinate x t u v s=0 :=
    (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hs : s ∈ ball s (v/400) := mem_ball_self (by positivity)
  have hUpperBound (z : ℂ) (hz : ‖z-s‖ ≤ 3*r) : ‖Q z‖ ≤ 40000/r := by
    have hzBall : z ∈ ball s (v/400) := by
      rw [mem_ball,dist_eq_norm]
      linarith only [hz,hSmall,hr]
    have hCoord := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hzBall).1
    rw [hZero,sub_zero] at hCoord
    have hCoord' : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 4*r := by linarith only [hCoord,hz,hr]
    have hRe := Complex.re_le_norm (z-s)
    simp only [Complex.sub_re,hsRe] at hRe
    have hcz : z.re<c := by linarith only [hRe,hz,hc,hr]
    have h := D.radius_mul_norm_vertical_count_le k hBand' hG hSrc' hTarget hH hDes hd hr hP hScale
      (hSrc'.symm ▸ hzBall) hCoord' hcz
    dsimp only [Q]
    rw [norm_mul,norm_I,one_mul]
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using h)
  have hConj (z : ℂ) : Q (conj z)= -conj (Q z) := by
    dsimp only [Q]
    rw [dysonVerticalCountKernel_conj]
    simp only [map_mul,Complex.conj_I]
    ring
  let center := fun e : Bool => dysonConjugateIf e s
  have hReCenter (e : Bool) : (center e).re=u := by cases e <;> simp [center,dysonConjugateIf,s,stieltjesSpectralPoint_re]
  have hBound (e : Bool) (z : ℂ) (hz : z ∈ closedBall (center e) (3*r)) : ‖Q z‖ ≤ 40000/r := by
    have hz' : ‖z-center e‖ ≤ 3*r := by simpa only [mem_closedBall,dist_eq_norm] using hz
    cases e
    · exact hUpperBound z hz'
    · have hConjDist : ‖conj z-s‖ ≤ 3*r := by
        have hEq : conj z-s=conj (z-conj s) := by simp only [map_sub,Complex.conj_conj]
        rw [hEq,Complex.norm_conj]
        exact hz'
      have h := hUpperBound (conj z) hConjDist
      simpa only [hConj,norm_neg,Complex.norm_conj] using h
  have hDomain (e : Bool) (z : ℂ) (hz : z ∈ closedBall (center e) (3*r)) : z.im ≠ 0 ∧ z.re<c := by
    have hz' : ‖z-center e‖ ≤ 3*r := by simpa only [mem_closedBall,dist_eq_norm] using hz
    have hRe := (Complex.re_le_norm (z-center e)).trans hz'
    simp only [Complex.sub_re,hReCenter] at hRe
    refine ⟨?_,by linarith only [hRe,hc,hr]⟩
    have hIm := (Complex.abs_im_le_norm (z-center e)).trans hz'
    cases e
    · have hIm' : |z.im-v| ≤ 3*r := by simpa [center,dysonConjugateIf,s,Complex.sub_im,stieltjesSpectralPoint_im] using hIm
      exact ne_of_gt (by linarith only [(abs_le.mp hIm').1,hSmall,hr])
    · have hIm' : |z.im-(-v)| ≤ 3*r := by simpa [center,dysonConjugateIf,s,Complex.sub_im,stieltjesSpectralPoint_im] using hIm
      exact ne_of_lt (by linarith only [(abs_le.mp hIm').2,hSmall,hr])
  have hDiff (e : Bool) : DifferentiableOn ℂ Q (closedBall (center e) (3*r)) :=
    (differentiableOn_dysonExteriorCount_nonreal_left x ht (dysonGraphEdge t x u v) c).mono (hDomain e)
  have hPointDist (e : Bool) (z : ℂ) (hz : ‖z-s‖ ≤ 2*r) : ‖dysonConjugateIf e z-center e‖ ≤ 2*r := by
    cases e
    · exact hz
    · change ‖conj z-conj s‖ ≤ 2*r
      simpa only [←map_sub,Complex.norm_conj] using hz
  intro e f z w hz hw
  have hz' := hPointDist e z hz
  have hw' := hPointDist f w hw
  by_cases hSame : f=e
  · subst f
    have h := norm_dslope_le_on_two_radius_ball hr (hDiff e) (hBound e) hz' hw'
    have hDen : (40000/r)/r=40000/r^2 := by ring
    rw [hDen] at h
    exact h.trans (div_le_div_of_nonneg_right (by norm_num : (40000:ℝ) ≤ 80000) (sq_nonneg r))
  have hZIm := Complex.abs_im_le_norm (z-s)
  have hWIm := Complex.abs_im_le_norm (w-s)
  simp only [Complex.sub_im,hsIm] at hZIm hWIm
  have hSum : r ≤ z.im+w.im := by linarith only [(abs_le.mp (hZIm.trans hz)).1,(abs_le.mp (hWIm.trans hw)).1,hSmall,hr]
  have hGap : r ≤ ‖dysonConjugateIf f w-dysonConjugateIf e z‖ := by
    cases e <;> cases f
    · exact False.elim (hSame rfl)
    · have hIm := Complex.abs_im_le_norm (conj w-z)
      simp only [Complex.sub_im,Complex.conj_im] at hIm
      have hAbs : |-w.im-z.im|=z.im+w.im := by rw [show -w.im-z.im= -(z.im+w.im) by ring,abs_neg,abs_of_nonneg (hr.le.trans hSum)]
      exact hSum.trans (hAbs ▸ hIm)
    · have hIm := Complex.abs_im_le_norm (w-conj z)
      simp only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add] at hIm
      rw [abs_of_nonneg (by linarith only [hSum,hr] : 0 ≤ w.im+z.im)] at hIm
      exact hSum.trans (by simpa only [dysonConjugateIf, Bool.false_eq_true, Bool.true_eq, ite_true, ite_false, add_comm] using hIm)
    · exact False.elim (hSame rfl)
  have hNe : dysonConjugateIf f w ≠ dysonConjugateIf e z := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le hGap))
  have hZBound := hBound e (dysonConjugateIf e z) (show _ ∈ closedBall (center e) (3*r) by rw [mem_closedBall,dist_eq_norm];linarith only [hz',hr])
  have hWBound := hBound f (dysonConjugateIf f w) (show _ ∈ closedBall (center f) (3*r) by rw [mem_closedBall,dist_eq_norm];linarith only [hw',hr])
  rw [dslope_of_ne _ hNe,slope_def_field,norm_div]
  have hNumerator : ‖Q (dysonConjugateIf f w)‖+‖Q (dysonConjugateIf e z)‖ ≤ 80000/r := by
    calc
      _ ≤ 40000/r+40000/r := add_le_add hWBound hZBound
      _ = _ := by ring
  calc
    _ ≤ (80000/r)/r := (div_le_div_of_nonneg_right
      ((norm_sub_le _ _).trans hNumerator) (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity : 0 ≤ 80000/r) hr hGap)
    _ = _ := by ring

end
end AggarwalHuang
