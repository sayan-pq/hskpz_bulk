import AggarwalHuang.DysonMorseCycleCoreGeometry

/-! # Physical Morse coordinates are controlled by the actual pole scale -/

namespace AggarwalHuang
open Complex Set
noncomputable section

theorem norm_perpendicular_real_coordinates_mul_norm (p q : ℝ) (d : ℂ) :
    |p| *‖d‖ ≤ ‖(p:ℂ)*d-(q:ℂ)*(I*d)‖ ∧
      |q| *‖d‖ ≤ ‖(p:ℂ)*d-(q:ℂ)*(I*d)‖ := by
  have h := norm_perpendicular_real_coordinates p q (1:ℂ) (by simp)
  simp only [mul_one] at h
  rw [show (p:ℂ)*d-(q:ℂ)*(I*d)=((p:ℂ)-(q:ℂ)*I)*d by ring,norm_mul]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (norm_nonneg d),
    mul_le_mul_of_nonneg_right h.2 (norm_nonneg d)⟩

theorem dysonMorse_perpendicular_points_control_of_norm_lower {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v p q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {d w z : ℂ} (hd : (6/7:ℝ) ≤ ‖d‖)
    (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hz : z ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hW : dysonSaddleMorseCoordinate x t u v w=(p:ℂ)*d)
    (hZ : dysonSaddleMorseCoordinate x t u v z=(q:ℂ)*(I*d)) :
    |p| ≤ 2*‖w-z‖ ∧ |q| ≤ 2*‖w-z‖ ∧
      ‖w-((u:ℂ)+(v:ℂ)*I)‖ ≤ 3*‖w-z‖ ∧
      ‖z-((u:ℂ)+(v:ℂ)*I)‖ ≤ 3*‖w-z‖ := by
  let s := (u:ℂ)+(v:ℂ)*I
  let C := dysonSaddleMorseCoordinate x t u v
  change C w=(p:ℂ)*d at hW
  change C z=(q:ℂ)*(I*d) at hZ
  have hs : s ∈ Metric.ball s (v/400) := by rw [Metric.mem_ball,dist_self];positivity
  have hZero : C s=0 := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
  have hPair := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hz hw).1
  change ‖C w-C z‖ ≤ (9/8:ℝ)*‖w-z‖ at hPair
  have hPQ := norm_perpendicular_real_coordinates_mul_norm p q d
  rw [← hW,← hZ] at hPQ
  have hP := hPQ.1.trans hPair
  have hQ := hPQ.2.trans hPair
  have hPL := mul_le_mul_of_nonneg_left hd (abs_nonneg p)
  have hQL := mul_le_mul_of_nonneg_left hd (abs_nonneg q)
  have hWS := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hw).2
  have hZS := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hs hz).2
  change ‖w-s‖ ≤ 2*‖C w-C s‖ at hWS
  change ‖z-s‖ ≤ 2*‖C z-C s‖ at hZS
  rw [hZero,sub_zero,hW,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hWS
  rw [hZero,sub_zero,hZ,norm_mul,norm_mul,norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs] at hZS
  refine ⟨?_,?_,?_,?_⟩ <;>
    nlinarith only [hWS,hZS,hP,hQ,hPL,hQL,norm_nonneg (w-z)]

theorem norm_perpendicular_real_coordinates_eq (p q : ℝ) (d : ℂ) :
    ‖(p:ℂ)*d-(q:ℂ)*(I*d)‖=Real.sqrt (p^2+q^2)*‖d‖ := by
  rw [show (p:ℂ)*d-(q:ℂ)*(I*d)=((p:ℂ)+((-q:ℝ):ℂ)*I)*d by push_cast;ring,
    norm_mul,Complex.norm_add_mul_I,neg_sq]

theorem dysonMorse_perpendicular_pole_majorant {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v p q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {d w z : ℂ} (hd : (6/7:ℝ) ≤ ‖d‖)
    (hw : w ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hz : z ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hW : dysonSaddleMorseCoordinate x t u v w=(p:ℂ)*d)
    (hZ : dysonSaddleMorseCoordinate x t u v z=(q:ℂ)*(I*d)) :
    Real.sqrt (p^2+q^2) ≤ 2*‖w-z‖ := by
  have hPair := (dysonSaddleMorseCoordinate_sub_norm_bounds x ht hv hMass hz hw).1
  rw [hW,hZ,norm_perpendicular_real_coordinates_eq] at hPair
  have hL := mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (p^2+q^2))
  nlinarith only [hPair,hL,norm_nonneg (w-z)]

theorem norm_direction_lower_of_near_unit {d e : ℂ} (hd : ‖d‖=1)
    (hNear : ‖e-d‖ ≤ (1/7:ℝ)) : (6/7:ℝ) ≤ ‖e‖ := by
  have h := norm_sub_norm_le d e
  rw [hd,norm_sub_rev d e] at h
  linarith only [h,hNear]

end
end AggarwalHuang
