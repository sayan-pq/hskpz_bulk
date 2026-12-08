import AggarwalHuang.ComplexHalfLogRoot

/-! # Compatible nearby quadratic directions without a change of sign -/

namespace AggarwalHuang

open Complex

noncomputable section

theorem norm_div_sub_one_le_one_seventh {H K : ℂ} (hK : K ≠ 0)
    (hClose : ‖K-H‖ ≤ ‖H‖/8) : ‖H/K-1‖ ≤ (1/7:ℝ) := by
  have hEq : H/K-1=(H-K)/K := by field_simp
  rw [hEq,norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr hK)).mpr
  have hTri := norm_sub_le K (K-H)
  rw [sub_sub_cancel] at hTri
  rw [norm_sub_rev K H] at hClose hTri
  nlinarith only [hTri,hClose]

theorem nearby_quadratic_direction_properties {H K d L : ℂ} (hH : H ≠ 0) (hK : K ≠ 0)
    (hClose : ‖K-H‖ ≤ ‖H‖/8) (hd : ‖d‖=1) (hPhase : H*d^2=L) :
    let e := d*halfLogRoot (H/K)
    K*e^2=L ∧ ‖e-d‖ ≤ (1/7:ℝ) ∧ ‖e‖ ≤ (8/7:ℝ) := by
  intro e
  have hRoot := halfLogRoot_sq (div_ne_zero hH hK)
  have hNear := (norm_halfLogRoot_sub_one_le (div_ne_zero hH hK)).trans
    (norm_div_sub_one_le_one_seventh hK hClose)
  have hED : ‖e-d‖ ≤ (1/7:ℝ) := by
    rw [show e-d=d*(halfLogRoot (H/K)-1) by dsimp only [e];ring,norm_mul,hd,one_mul]
    exact hNear
  refine ⟨?_,hED,?_⟩
  · dsimp only [e]
    rw [mul_pow,hRoot]
    calc
      _ = H*d^2 := by field_simp
      _ = _ := hPhase
  · have hTri := norm_add_le (e-d) d
    rw [sub_add_cancel,hd] at hTri
    linarith only [hTri,hED]

theorem norm_inverse_ratio_sub_one_le_half {A B : ℂ}
    (hA : ‖A-1‖ ≤ (1/8:ℝ)) (hB : ‖B-1‖ ≤ (1/8:ℝ)) (hInv : ‖B⁻¹‖ ≤ 2) :
    ‖A*B⁻¹-1‖ ≤ (1/2:ℝ) := by
  have hNZ : B ≠ 0 := by intro h;rw [h,zero_sub,norm_neg,norm_one] at hB;norm_num at hB
  have hTri := norm_sub_le (A-1) (B-1)
  have hAB : ‖A-B‖ ≤ (1/4:ℝ) := by
    rw [sub_sub_sub_cancel_right] at hTri
    linarith only [hTri,hA,hB]
  rw [show A*B⁻¹-1=(A-B)*B⁻¹ by field_simp,norm_mul]
  exact (mul_le_mul hAB hInv (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem norm_transferred_nearby_direction_sub_le {A B d e : ℂ}
    (hRatio : ‖A*B⁻¹-1‖ ≤ (1/2:ℝ)) (hNear : ‖e-d‖ ≤ (1/7:ℝ)) (he : ‖e‖ ≤ (8/7:ℝ)) :
    ‖A*B⁻¹*e-d‖ ≤ (5/7:ℝ) := by
  have hId : A*B⁻¹*e-d=(A*B⁻¹-1)*e+(e-d) := by ring
  rw [hId]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hProduct := mul_le_mul hRatio he (norm_nonneg e) (by norm_num : (0:ℝ) ≤ 1/2)
  linarith only [hProduct,hNear]

end
end AggarwalHuang
