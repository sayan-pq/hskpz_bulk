import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.ComplexNearIdentityQuotient
import AggarwalHuang.StieltjesBoundaryObservationArc
import AggarwalHuang.DysonGeneralHeightContour

/-!
# Positive forward Morse coordinates on the actual local contour directions
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

theorem re_dysonMorse_forward_vertical_projection_ge {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (c : ℂ) (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    {w : ℂ} (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) :
    (1/4:ℝ) ≤ (deriv (dysonSaddleMorseCoordinate x t u v) w/c).re := by
  let J := deriv (dysonSaddleMorseCoordinate x t u v) w
  have hD : ‖J-1‖ ≤ (1/8:ℝ) := norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hw
  have hE : ‖J/c-1/c‖ ≤ (1/8:ℝ) := by
    rw [←sub_div,norm_div,hc,div_one]
    exact hD
  have hNS : Complex.normSq c=1 := by rw [←Complex.sq_norm,hc]; norm_num
  have hRe : ((1:ℂ)/c).re=c.re := by rw [one_div,Complex.inv_re,hNS,div_one]
  have h := (Complex.abs_re_le_norm (J/c-1/c)).trans hE
  rw [Complex.sub_re,hRe] at h
  linarith only [(abs_le.mp h).1,hcRe]

theorem re_normalized_morse_observation_velocity_ge {H A J c : ℂ} {t : ℝ}
    (ht : 0 < t) (hH : 0 < ‖H‖) (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hAsc : H*c^2=(‖H‖:ℂ)) (hA : ‖A-H‖ ≤ ‖H‖/8) (hJ : ‖J-1‖ ≤ (1/8:ℝ)) :
    (1/6:ℝ) ≤ t*‖H‖*(J/((t:ℂ)*c*A)).re := by
  have hHne : H ≠ 0 := norm_pos_iff.mp hH
  have hcNe : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; norm_num)
  have hANorm : 0 < ‖A‖ := by
    have h := norm_add_le (H-A) A
    rw [sub_add_cancel,norm_sub_rev] at h
    linarith only [h,hA,hH]
  have hAne : A ≠ 0 := norm_pos_iff.mp hANorm
  have hNear : ‖A/H-1‖ ≤ (1/8:ℝ) := by
    rw [show A/H-1=(A-H)/H by field_simp,norm_div]
    exact (div_le_iff₀ hH).mpr (by linarith only [hA])
  have hRatio := norm_div_sub_one_le_third hJ hNear
  have hId : (((t*‖H‖:ℝ):ℂ)*(J/((t:ℂ)*c*A)))-c = c*(J/(A/H)-1) := by
    rw [Complex.ofReal_mul,←hAsc]
    field_simp [hHne,hcNe,hAne,Complex.ofReal_ne_zero.mpr ht.ne']
  have hBound : ‖(((t*‖H‖:ℝ):ℂ)*(J/((t:ℂ)*c*A)))-c‖ ≤ (1/3:ℝ) := by
    rw [hId,norm_mul,hc,one_mul]
    exact hRatio
  have hRe := (Complex.abs_re_le_norm
    ((((t*‖H‖:ℝ):ℂ)*(J/((t:ℂ)*c*A)))-c)).trans hBound
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hRe
  linarith only [(abs_le.mp hRe).1,hcRe]

/-- The actual phase derivative supplies a positive observation coordinate in
the forward Morse chart throughout its local disk. This is the derivative
bound needed for a change of parameters on a patched ascent segment. -/
theorem exists_dysonMorse_forward_ascent_projection_ge {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (c : ℂ) (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {w : ℂ} (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) :
    ∃ A : ℂ,
      HasDerivAt (fun z : ℂ => (z-(dysonGraphEdge t x u v:ℂ))/(t:ℂ)+∑ i,(z-(x i:ℂ))⁻¹) A w ∧
      (1/6:ℝ) ≤ t*‖dysonSaddleHessian x u v‖*
        (deriv (dysonSaddleMorseCoordinate x t u v) w/((t:ℂ)*c*A)).re := by
  let s := (u:ℂ)+(v:ℂ)*I
  let H := dysonSaddleHessian x u v
  have hDist : ‖w-s‖ < v/400 := Metric.mem_ball.mp hw
  have hHalf : ‖w-s‖ ≤ v/2 := by linarith only [hDist,hv]
  obtain ⟨A,hDA,hBound⟩ := hasDerivAt_dysonPhaseDeriv_near_saddle x ht hv hMass hHalf
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm H)
  have hNear : ‖A-H‖ ≤ ‖H‖/8 := by
    have h := mul_le_mul_of_nonneg_left hDist.le (show 0 ≤ 9*‖H‖/v by positivity)
    have he : (9*‖H‖/v)*(v/400)=(9/400:ℝ)*‖H‖ := by field_simp
    rw [he] at h
    change ‖A-H‖ ≤ 9*‖H‖/v*‖w-s‖ at hBound
    linarith only [hBound,h,hH]
  exact ⟨A,hDA,re_normalized_morse_observation_velocity_ge ht hH hc hcRe hAsc hNear
    (norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hw)⟩

/-- The forward real Morse coordinate has a strictly positive derivative on the
actual characteristic boundary near the saddle. All inverse-characteristic
derivatives and phase-gradient identities are used for the actual source. -/
theorem hasDerivAt_dysonMorse_boundary_projection {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (c : ℂ) (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (y : ℝ)
    (hw : stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (y:ℂ) ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) :
    let μ : Measure ℝ := dysonEmpiricalLaw x
    let hμ := dysonEmpiricalLaw_ne_zero x
    let hτ := mul_pos ht (criticalCount_pos m)
    let W := stieltjesBoundaryObservationPath μ hμ hτ
    let C := dysonSaddleMorseCoordinate x t u v
    let d := stieltjesBoundaryObservationVelocity μ hμ hτ y
    HasDerivAt (fun r : ℝ => (C (W r)/c).re) (d*deriv C (W y)/c).re y ∧
      (1/6:ℝ) ≤ t*‖dysonSaddleHessian x u v‖*(d*deriv C (W y)/c).re := by
  intro μ hμ hτ W C d
  let E := dysonGraphEdge t x u v
  let s := (u:ℂ)+(v:ℂ)*I
  have hWmem : W y ∈ Metric.ball s (v/400) := hw
  have hDist : ‖W y-s‖ < v/400 := Metric.mem_ball.mp hWmem
  have hPos : 0 < (W y).im := by
    have h := Complex.abs_im_le_norm (W y-s)
    rw [Complex.sub_im,show s.im=v by simp [s]] at h
    linarith only [(abs_le.mp h).1,hDist,hv]
  have hW : HasDerivAt W d y := hasDerivAt_stieltjesBoundaryObservationPath μ hμ hτ hPos
  have hCmem : W y ∈ Metric.ball s (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [hDist,hv]
  have hC := ((dysonSaddleMorseCoordinate_properties x ht hv hMass).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hCmem)).hasDerivAt
  change HasDerivAt C (deriv C (W y)) (W y) at hC
  have hReal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y ((hC.scomp y hW).div_const c)
  refine ⟨hReal,?_⟩
  obtain ⟨A,hDA,hLower⟩ := exists_dysonMorse_forward_ascent_projection_ge x ht hv hMass c hc hcRe hAsc hWmem
  have hAne : A ≠ 0 := by
    intro he
    rw [he,mul_zero,div_zero,Complex.zero_re,mul_zero] at hLower
    norm_num at hLower
  have hComp := hDA.scomp y hW
  have hEq (r : ℝ) :
      ((W r-(E:ℂ))/(t:ℂ)+∑ i,(W r-(x i:ℂ))⁻¹) = ((r:ℂ)-(E:ℂ))/(t:ℂ) :=
    finiteDysonPhaseDeriv_at_subordination x ht E (by simp : 0 ≤ (r:ℂ).im)
  have hComp' : HasDerivAt (fun r : ℝ => ((r:ℂ)-(E:ℂ))/(t:ℂ)) (d*A) y :=
    hComp.congr_of_eventuallyEq (Eventually.of_forall (fun r => (hEq r).symm))
  have hRight : HasDerivAt (fun r : ℝ => ((r:ℂ)-(E:ℂ))/(t:ℂ)) (t:ℂ)⁻¹ y := by
    simpa only [Complex.ofReal_one,one_div] using
      (((hasDerivAt_id y).ofReal_comp.sub_const (E:ℂ)).div_const (t:ℂ))
  have hProduct : d*A=(t:ℂ)⁻¹ := hComp'.unique hRight
  have hDval : d=(t:ℂ)⁻¹/A := (eq_div_iff hAne).mpr hProduct
  have hV : d*deriv C (W y)/c=deriv C (W y)/((t:ℂ)*c*A) := by
    rw [hDval]
    field_simp
  rw [hV]
  exact hLower

end
end AggarwalHuang
