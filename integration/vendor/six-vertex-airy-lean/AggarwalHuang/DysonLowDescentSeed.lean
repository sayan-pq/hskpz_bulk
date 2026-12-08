import AggarwalHuang.DysonLowDescentNodeEndpoint
import AggarwalHuang.DysonSteepDirectionComponents
import AggarwalHuang.DysonMorseSegmentGeometry
import AggarwalHuang.DysonPhaseCriticalEndpoint
import AggarwalHuang.DysonMorseComplementSteepBranches

/-!
# A genuine lower descending sheet from the inverse Morse chart

The downward inverse ray has strictly negative imaginary velocity.
The exact derivative of the phase then places it on the supercritical
mass side. This actual seed constructs a global descending sheet whose
other endpoint is an initial source.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dysonMorse_negative_ray_mass_gt {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (hdIm : d.im ≤ -(1/2:ℝ))
    (hDirection : dysonSaddleHessian x u v*d^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    {r : ℝ} (hr : 0 < r) (hrSmall : r ≤ v/1600) :
    let w := G.symm ((r:ℂ)*d)
    t⁻¹ < dysonHeightMass x w.re w.im := by
  intro w
  let C := dysonSaddleMorseCoordinate x t u v
  let V := d*(deriv C w)⁻¹
  let D := deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w
  have hTar : (r:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,hd,mul_one]
    exact hrSmall)
  have hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) := by
    rw [←hSrc]
    exact G.map_target hTar
  have hwWide : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100) := by
    have h := Metric.mem_ball.mp hw
    apply Metric.mem_ball.mpr
    linarith only [h,hv]
  have hwUpper : 0 < w.im := by
    have h := Complex.abs_im_le_norm (w-((u:ℂ)+(v:ℂ)*I))
    simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add] at h
    have hDist := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hDist
    linarith only [(abs_le.mp h).1,hDist,hv]
  have hCw : C w=(r:ℂ)*d := by
    change dysonSaddleMorseCoordinate x t u v w=_
    rw [←hG]
    exact G.right_inv hTar
  have hCError := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hw
  have hCNZ : deriv C w ≠ 0 := by
    intro he
    change ‖deriv C w-1‖ ≤ (1/8:ℝ) at hCError
    rw [he,zero_sub,norm_neg,norm_one] at hCError
    norm_num at hCError
  have hVError := norm_dysonMorse_inverse_velocity_sub_direction_le x ht hv hMass hG hSrc hTarget d hd
    (show |r| ≤ v/1600 by rwa [abs_of_pos hr])
  change ‖V-d‖ ≤ (1/4:ℝ) at hVError
  have hVIm : V.im < 0 := by
    have h := (Complex.abs_im_le_norm (V-d)).trans hVError
    rw [Complex.sub_im] at h
    linarith only [(abs_le.mp h).2,hdIm]
  have hGrad : D=dysonSaddleHessian x u v*C w*deriv C w := by
    dsimp only [D]
    rw [deriv_finiteDysonPhase_eq_phaseGradient_upper x ht _ hwUpper]
    exact dysonPhaseDeriv_eq_morseCoordinate x ht hv hMass hwWide
  have hProd : D*V= -((‖dysonSaddleHessian x u v‖*r:ℝ):ℂ) := by
    rw [hGrad,hCw]
    dsimp only [V]
    calc
      _ = (dysonSaddleHessian x u v*d^2)*(r:ℂ) := by field_simp [hCNZ]
      _ = _ := by rw [hDirection]; push_cast; ring
  have hHP : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hRP : 0 < ‖dysonSaddleHessian x u v‖*r := mul_pos hHP hr
  have hDNZ : D ≠ 0 := by
    intro he
    rw [he,zero_mul] at hProd
    exact (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hRP.ne')) hProd.symm
  have hVForm : V=(‖dysonSaddleHessian x u v‖*r:ℝ)*(-D⁻¹) := by
    calc
      V = (D*V)*D⁻¹ := by field_simp [hDNZ]
      _ = _ := by rw [hProd]; ring
  have hDIm : D.im < 0 := by
    have hNorm : 0 < Complex.normSq D := Complex.normSq_pos.mpr hDNZ
    rw [hVForm,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.neg_im,Complex.inv_im,neg_div,neg_neg] at hVIm
    by_contra hNot
    exact (not_le_of_gt hVIm) (mul_nonneg hRP.le (div_nonneg (le_of_not_gt hNot) hNorm.le))
  dsimp only [D] at hDIm
  rw [deriv_finiteDysonPhase_eq_phaseGradient_upper x ht _ hwUpper] at hDIm
  unfold finiteDysonPhaseGradient at hDIm
  rw [im_finiteDysonPhase_gradient_eq_mass_defect] at hDIm
  by_contra hNot
  exact (not_le_of_gt hDIm) (mul_nonneg hwUpper.le (sub_nonneg.mpr (le_of_not_gt hNot)))

theorem exists_dyson_global_low_descent_to_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ),(∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s-(q.val:ℂ)) ∧ Function.Injective W ∧
      Tendsto W (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s) ∧
      (∀ q,t⁻¹ < dysonHeightMass x (W q).re (W q).im) ∧
      ∃ i : Fin (m+1),Tendsto W atTop (𝓝 (x i:ℂ)) := by
  intro P s
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,c,hb,-,hDes,-,-,hbIm,-⟩ := exists_unit_positive_steep_directions (dysonSaddleHessian x u v)
    (dysonSaddleHessian_re_pos x u hv)
  let d := -b
  have hd : ‖d‖=1 := by simpa only [d,norm_neg] using hb
  have hdIm : d.im ≤ -(1/2:ℝ) := by simpa only [d,Complex.neg_im] using neg_le_neg hbIm
  have hD : dysonSaddleHessian x u v*d^2=-(‖dysonSaddleHessian x u v‖:ℂ) := by
    simpa only [d,neg_sq] using hDes
  let r := v/3200
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrSmall : r ≤ v/1600 := by dsimp only [r]; linarith only [hv]
  let w := G.symm ((r:ℂ)*d)
  let q₀ := ‖dysonSaddleHessian x u v‖*r^2/2
  have hHP : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hq₀ : 0 < q₀ := by dsimp only [q₀]; positivity
  have hTar : (r:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,hd,mul_one]
    exact hrSmall)
  have hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400) := by
    rw [←hSrc]
    exact G.map_target hTar
  have hwUpper : 0 < w.im := by
    have h := Complex.abs_im_le_norm (w-((u:ℂ)+(v:ℂ)*I))
    simp only [Complex.sub_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add] at h
    have hDist := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hDist
    linarith only [(abs_le.mp h).1,hDist,hv]
  have hwPhase : P w=P s+(q₀:ℂ)*((-1:ℝ):ℂ) := by
    have h := dysonSaddleMorse_inverse_phase x ht hv hMass hG hSrc hTar
    change P w-P s=dysonSaddleHessian x u v*((r:ℂ)*d)^2/2 at h
    rw [mul_pow,show dysonSaddleHessian x u v*((r:ℂ)^2*d^2)=
      (dysonSaddleHessian x u v*d^2)*(r:ℂ)^2 by ring,hD] at h
    dsimp only [q₀]
    push_cast at h ⊢
    linear_combination h
  obtain ⟨W,hBase,hUpper,hPhase,hInj⟩ := exists_dyson_global_steep_branch x ht hv hMass k hHalf
    (Or.inr (rfl : (-1:ℝ)= -1)) hq₀ hwUpper hwPhase
  have hMinus (q : Ioi (0:ℝ)) : P (W q)=P s-(q.val:ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg,mul_one,←sub_eq_add_neg] using hPhase q
  have hSeed : t⁻¹ < dysonHeightMass x (W ⟨q₀,hq₀⟩).re (W ⟨q₀,hq₀⟩).im := by
    rw [hBase]
    exact dysonMorse_negative_ray_mass_gt x ht hv hMass hG hSrc hTarget d hd hdIm hD hr hrSmall
  refine ⟨W,hUpper,hMinus,hInj,?_,
    dyson_descent_mass_gt_of_seed x ht hv hMass W hUpper hMinus ⟨q₀,hq₀⟩ hSeed,?_⟩
  · exact dyson_affine_phase_lift_saddle_endpoint x ht hv hMass k hHalf (-1) W hUpper hPhase
  · exact dyson_descending_branch_tendsto_source_of_mass_seed x ht hv hMass W hUpper hMinus ⟨q₀,hq₀⟩ hSeed

end
end AggarwalHuang
