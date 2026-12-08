import AggarwalHuang.DysonExteriorCountCoreDividedDifferenceBound
import AggarwalHuang.DysonArcPoleDefectMeasurable

/-! # True exterior-count mass on any actual native arc inside the source saddle core -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

theorem DysonDescentGraphPhaseData.norm_exterior_count_on_triple_core_ball_le
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hc : u+4*dysonResidueRadialCutoff x u v P<c)
    {z : ℂ} (hz : ‖z-stieltjesSpectralPoint u v‖ ≤ 3*dysonResidueRadialCutoff x u v P) :
    ‖I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z‖ ≤
      40000/dysonResidueRadialCutoff x u v P := by
  let r := dysonResidueRadialCutoff x u v P
  let s := stieltjesSpectralPoint u v
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  change ‖z-s‖ ≤ 3*r at hz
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
  have hzBall : z ∈ ball s (v/400) := by
    rw [mem_ball,dist_eq_norm]
    linarith only [hz,hSmall,hr]
  have hCoord := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hzBall).1
  rw [hZero,sub_zero] at hCoord
  have hCoord' : ‖dysonSaddleMorseCoordinate x t u v z‖ ≤ 4*r := by linarith only [hCoord,hz,hr]
  have hRe := Complex.re_le_norm (z-s)
  simp only [Complex.sub_re,stieltjesSpectralPoint_re,s] at hRe
  have hcz : z.re<c := by change u+4*r<c at hc;linarith only [hRe,hz,hc,hr]
  have h := D.radius_mul_norm_vertical_count_le k hBand' hG hSrc' hTarget hH hDes hd hr hP hScale
    (hSrc'.symm ▸ hzBall) hCoord' hcz
  rw [norm_mul,norm_I,one_mul]
  exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using h)

theorem DysonDescentGraphPhaseData.nearby_core_arc_count_mass_bound
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P c a b : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (hc : u+4*dysonResidueRadialCutoff x u v P<c)
    (K : DysonContourArc a b) (hab : a ≤ b)
    (hK : ∀ q ∈ Icc a b,‖K.path q-stieltjesSpectralPoint u v‖ ≤ 3*dysonResidueRadialCutoff x u v P)
    (hLength : (∫ q in a..b,‖K.velocity q‖) ≤ 5*dysonResidueRadialCutoff x u v P) :
    let Q := fun z => I*dysonVerticalCountKernel x t (dysonGraphEdge t x u v) c z
    ∀ e : Bool,let A := if e then K.conjugate else K
      IntervalIntegrable (fun q => A.velocity q*Q (A.path q)) volume a b ∧
      (∫ q in a..b,‖A.velocity q*Q (A.path q)‖) ≤ 200000 ∧
      ‖A.integral Q‖ ≤ 200000 := by
  intro Q e A
  let r := dysonResidueRadialCutoff x u v P
  have hr : 0 < r := (dysonResidueRadialCutoff_properties x u hv (by linarith only [hP] : 0 < P)).1
  have hQM : Measurable Q := measurable_const.mul (measurable_dysonVerticalCountKernel x t _ c)
  have hStar (z : ℂ) : Q (conj z)= -conj (Q z) := by
    dsimp only [Q]
    rw [dysonVerticalCountKernel_conj]
    simp only [map_mul,Complex.conj_I]
    ring
  have hBound (q : ℝ) (hq : q ∈ Ioo a b) : ‖Q (A.path q)‖ ≤ 40000/r := by
    have h := D.norm_exterior_count_on_triple_core_ball_le k hBand hP hc (hK q ⟨hq.1.le,hq.2.le⟩)
    cases e
    · exact h
    · change ‖Q (conj (K.path q))‖ ≤ _
      rw [hStar,norm_neg,Complex.norm_conj]
      exact h
  obtain ⟨hI,hMass⟩ := A.measurable_kernel_interior_bound_integrable_norm_le hab Q hQM hBound
  have hLen : (∫ q in a..b,‖A.velocity q‖) ≤ 5*r := by
    cases e
    · exact hLength
    · change (∫ q in a..b,‖conj (K.velocity q)‖) ≤ 5*r
      simpa only [Complex.norm_conj] using hLength
  have hFinal : (∫ q in a..b,‖A.velocity q*Q (A.path q)‖) ≤ 200000 := by
    calc
      _ ≤ (40000/r)*(5*r) := hMass.trans (mul_le_mul_of_nonneg_left hLen (by positivity))
      _ = _ := by field_simp [hr.ne'];norm_num
  exact ⟨hI,hFinal,(intervalIntegral.norm_integral_le_integral_norm hab).trans hFinal⟩

end
end AggarwalHuang
