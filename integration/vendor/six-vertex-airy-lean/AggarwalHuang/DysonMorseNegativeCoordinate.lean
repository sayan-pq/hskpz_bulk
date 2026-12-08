import AggarwalHuang.DysonMorseGraphCutOrientation

/-! # A physical left point selects the negative root of a perturbed Morse square -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1400000

theorem complex_near_one_of_two_square_roots {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hDefect : ‖z^2-((r^2:ℝ):ℂ)‖ ≤ r^2/100) :
    ‖z-(r:ℂ)‖ ≤ r/10 ∨ ‖z+(r:ℂ)‖ ≤ r/10 := by
  have hProduct : ‖z-(r:ℂ)‖*‖z+(r:ℂ)‖ ≤ r^2/100 := by
    rw [←norm_mul,show (z-(r:ℂ))*(z+(r:ℂ))=z^2-((r^2:ℝ):ℂ) by push_cast;ring]
    exact hDefect
  by_cases h : ‖z-(r:ℂ)‖ ≤ r/10
  · exact Or.inl h
  · refine Or.inr (le_of_not_gt (fun hBad => ?_))
    have h1 : r/10 < ‖z-(r:ℂ)‖ := lt_of_not_ge h
    have h2 := mul_lt_mul h1 hBad.le (by positivity : 0 < r/10) (norm_nonneg (z-(r:ℂ)))
    nlinarith only [h2,hProduct]

theorem dysonMorse_negative_coordinate_of_small_square_defect {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (hr : 0 < r) {c w : ℂ}
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hw : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400)) (hwLeft : w.re ≤ u)
    (hDefect : ‖(dysonSaddleMorseCoordinate x t u v w/c)^2-((r^2:ℝ):ℂ)‖ ≤ r^2/100) :
    (dysonSaddleMorseCoordinate x t u v w/c).re ≤ -r/8 ∧
      ‖dysonSaddleMorseCoordinate x t u v w‖ ≤ 2*r := by
  let C := dysonSaddleMorseCoordinate x t u v
  let s := stieltjesSpectralPoint u v
  let z := C w/c
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
  have hZC : z*c=C w := div_mul_cancel₀ _ hc0
  have hNorm : ‖z‖=‖C w‖ := by rw [show z=C w/c from rfl,norm_div,hc,div_one]
  have hNearNorm {sign : ℝ} (hSign : |sign|=1) (hNear : ‖z-(sign*r:ℝ)‖ ≤ r/10) :
      ‖C w‖ ≤ 11*r/10 := by
    have hTri := norm_add_le (z-(sign*r:ℝ)) ((sign*r:ℝ):ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_mul,hSign,one_mul,abs_of_pos hr] at hTri
    rw [hNorm] at hTri
    linarith only [hTri,hNear]
  have hNegative : ‖z+(r:ℂ)‖ ≤ r/10 := by
    rcases complex_near_one_of_two_square_roots hr hDefect with hPositive|hNegative
    · have hCNorm := hNearNorm (sign:=1) (by norm_num) (by simpa only [one_mul] using hPositive)
      have hs : s ∈ Metric.ball s (v/400) := Metric.mem_ball_self (by positivity)
      have hZero : C s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
      have hDistance := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hw).2
      change ‖w-s‖ ≤ 2*‖C w-C s‖ at hDistance
      rw [hZero,sub_zero] at hDistance
      have hError := norm_dysonMorseCoordinate_pair_linear_error_le x ht hv hMass hs hw
      change ‖C w-C s-(w-s)‖ ≤ (1/8:ℝ)*‖w-s‖ at hError
      rw [hZero,sub_zero] at hError
      have hErrRe := (Complex.abs_re_le_norm (C w-(w-s))).trans hError
      dsimp only [s] at hErrRe
      simp only [Complex.sub_re,stieltjesSpectralPoint_re] at hErrRe
      have hAxis : ‖C w-(r:ℂ)*c‖ ≤ r/10 := by
        rw [←hZC,←sub_mul,norm_mul,hc,mul_one]
        exact hPositive
      have hAxisRe := (Complex.abs_re_le_norm (C w-(r:ℂ)*c)).trans hAxis
      simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hAxisRe
      have hCRe : 2*r/5 ≤ (C w).re := by nlinarith only [(abs_le.mp hAxisRe).1,hcRe,hr]
      have hFar : ‖w-s‖ ≤ 11*r/5 := hDistance.trans (by linarith only [hCNorm])
      have hPositiveReal := (abs_le.mp hErrRe).2
      have hContr : u < w.re := by linarith only [hCRe,hFar,hPositiveReal,hr]
      exact False.elim ((not_lt_of_ge hwLeft) hContr)
    · exact hNegative
  have hRe := (Complex.abs_re_le_norm (z+(r:ℂ))).trans hNegative
  simp only [Complex.add_re,Complex.ofReal_re] at hRe
  have hCNorm := hNearNorm (sign:= -1) (by norm_num) (by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hNegative)
  exact ⟨by change z.re ≤ -r/8;linarith only [(abs_le.mp hRe).2,hr],by linarith only [hCNorm,hr]⟩

end
end AggarwalHuang
