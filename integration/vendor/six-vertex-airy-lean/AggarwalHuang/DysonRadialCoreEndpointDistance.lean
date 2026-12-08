import AggarwalHuang.DysonRadialCoreVerticalCountBound
import AggarwalHuang.DysonMorseGraphCutOrientation
import AggarwalHuang.DysonMorseSegmentGeometry
import AggarwalHuang.DysonResidueCutoffBudgets

/-! # Source-derived distance to either endpoint of the genuine small radial core -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem DysonDescentGraphPhaseData.radial_core_endpoint_distance_bounds
    {m : ℕ} {x : Fin (m+1) → ℝ} {t u v P : ℝ}
    {ht : 0 < t} {hv : 0 < v} {hMass : dysonHeightMass x u v=t⁻¹}
    (D : DysonDescentGraphPhaseData x t u v ht hv hMass) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4) (hP : 1000000 ≤ P)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ p,0 < (S p).im)
    (hPhase : ∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (S p)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*p^2/2:ℝ):ℂ))
    (hOwnCut : ∀ p,(D.graph.path (S p).im).re<(S p).re ↔ 0 < p) :
    let r := dysonResidueRadialCutoff x u v P
    ∀ p ∈ Icc (-r) r,∀ left : Bool,
      let p₀ := if left then -r else r
      |p-p₀|/4 ≤ ‖S p-S p₀‖ ∧ ‖S p-S p₀‖ ≤ 4*r ∧
        v ≤ ‖S p-conj (S p₀)‖ ∧ ‖S p-conj (S p₀)‖ ≤ 3*v := by
  intro r
  have hP0 : 0 < P := by linarith only [hP]
  obtain ⟨hr,hScale⟩ := dysonResidueRadialCutoff_properties x u hv hP0
  change 0 < r at hr
  change ‖dysonSaddleHessian x u v‖*r^2/2=(P^2)⁻¹ at hScale
  have hκ : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hBand' := hBand.trans_lt (by norm_num : (1/4:ℝ)<1/2)
  have hSmall := phase_radius_budget_of_conditioning hP hκ hv hr.le hScale
    (one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand'.le)
  have hPhaseSmall (p : ℝ) (hp : p ∈ Icc (-r) r) :
      ‖dysonSaddleHessian x u v‖*p^2/2 ≤ (P^2)⁻¹ := by
    have hSq := pow_le_pow_left₀ (abs_nonneg p) (abs_le.mpr hp) 2
    rw [sq_abs] at hSq
    rw [←hScale]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSq hκ.le) (by norm_num)
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  change G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400) at hSrc
  obtain ⟨_,d,-,hd,-,hAsc,-,-,hdRe⟩ := exists_unit_positive_steep_directions
    (dysonSaddleHessian x u v) (dysonSaddleHessian_re_pos x u hv)
  have hNear := dyson_band_radial_morse_coordinate_oriented x ht hv hMass k hBand' hG hSrc hTarget
    hd hdRe hAsc hr.le (by linarith only [hSmall.1,hv]) (by positivity : 0 < (P^2)⁻¹)
    hScale.ge D.graph D.at_saddle D.phase S hS hZero hUpper hPhase hOwnCut
  have hGrowth (p q : ℝ) (hp : p ∈ Icc (-r) r) (hq : q ∈ Icc (-r) r) (hpq : p ≤ q) :
      (q-p)/4 ≤ (S q).re-(S p).re := by
    have h := dysonMorse_inverse_ray_projected_growth x ht hv hMass hG hSrc hTarget d hd
      Complex.reCLM Complex.abs_re_le_norm hdRe
      (show |p| ≤ v/1600 from (abs_le.mpr hp).trans (by linarith only [hSmall.1,hv]))
      (show |q| ≤ v/1600 from (abs_le.mpr hq).trans (by linarith only [hSmall.1,hv])) hpq
    rw [hNear p (hPhaseSmall p hp),hNear q (hPhaseSmall q hq)]
    exact h
  have hPoint (p : ℝ) (hp : p ∈ Icc (-r) r) : ‖S p-stieltjesSpectralPoint u v‖ ≤ 2*r :=
    (D.radial_core_vertical_count_point_bound (c := (S p).re+1) k hBand hP S hUpper hPhase
      (abs_le.mpr hp) (lt_add_one _)).1
  intro p hp left
  let p₀ := if left then -r else r
  have hP₀ : p₀ ∈ Icc (-r) r := by
    cases left
    · change r ∈ Icc (-r) r
      exact ⟨by linarith only [hr],le_rfl⟩
    · change -r ∈ Icc (-r) r
      exact ⟨le_rfl,by linarith only [hr]⟩
  have hLower : |p-p₀|/4 ≤ ‖S p-S p₀‖ := by
    have hRe := Complex.abs_re_le_norm (S p-S p₀)
    simp only [Complex.sub_re] at hRe
    cases left
    · have h := hGrowth p r hp hP₀ hp.2
      change |p-r|/4 ≤ ‖S p-S r‖
      rw [abs_of_nonpos (sub_nonpos.mpr hp.2)]
      have h' := (abs_le.mp hRe).1
      simp only [p₀,Bool.false_eq_true,if_false] at h'
      linarith only [h,h']
    · have h := hGrowth (-r) p hP₀ hp hp.1
      change |p-(-r)|/4 ≤ ‖S p-S (-r)‖
      rw [abs_of_nonneg (sub_nonneg.mpr hp.1)]
      exact h.trans (by simpa only [p₀,if_true,Complex.sub_re] using Complex.re_le_norm (S p-S (-r)))
  have hSame := norm_sub_le_norm_sub_add_norm_sub (S p) (stieltjesSpectralPoint u v) (S p₀)
  rw [norm_sub_rev (stieltjesSpectralPoint u v) (S p₀)] at hSame
  have hSame' : ‖S p-S p₀‖ ≤ 4*r := by linarith only [hSame,hPoint p hp,hPoint p₀ hP₀]
  have hIm (q : ℝ) (hq : q ∈ Icc (-r) r) : |(S q).im-v| ≤ 2*r := by
    simpa only [Complex.sub_im,stieltjesSpectralPoint_im] using
      (Complex.abs_im_le_norm (S q-stieltjesSpectralPoint u v)).trans (hPoint q hq)
  have hCrossLo : v ≤ ‖S p-conj (S p₀)‖ := by
    have h := Complex.im_le_norm (S p-conj (S p₀))
    simp only [Complex.sub_im,Complex.conj_im,sub_neg_eq_add] at h
    linarith only [h,(abs_le.mp (hIm p hp)).1,(abs_le.mp (hIm p₀ hP₀)).1,hSmall.2.1,hr]
  have hCenter : ‖stieltjesSpectralPoint u v-conj (stieltjesSpectralPoint u v)‖=2*v := by
    rw [show stieltjesSpectralPoint u v-conj (stieltjesSpectralPoint u v)=((2*v:ℝ):ℂ)*I by simp [stieltjesSpectralPoint];ring]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one,abs_of_pos hv]
    norm_num
  have hTri := norm_sub_le_three_centers (S p) (conj (S p₀)) (stieltjesSpectralPoint u v) (conj (stieltjesSpectralPoint u v))
  rw [hCenter,←map_sub,Complex.norm_conj] at hTri
  have hCrossHi : ‖S p-conj (S p₀)‖ ≤ 3*v := by linarith only [hTri,hPoint p hp,hPoint p₀ hP₀,hSmall.2.1,hr]
  exact ⟨hLower,hSame',hCrossLo,hCrossHi⟩

end
end AggarwalHuang
