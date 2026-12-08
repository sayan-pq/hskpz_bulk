import AggarwalHuang.SmallSupportDysonSaddleRadius
import AggarwalHuang.DysonPairDescentGraph

/-!
# A linear bound on the phase derivative along the full descent path
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem smallSupport_dysonGraphEdge_offset_abs_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hv : 0<v)
    (hM : dysonHeightMass x u v=criticalCount m) :
    |dysonGraphEdge (criticalCount m)⁻¹ x u v-2*u|≤(1/100:ℝ) := by
  let N := criticalCount m
  let D (i : Fin (m+1)) := dysonDistanceSq (u-x i) v
  have hN : 0<N := criticalCount_pos m
  have hD (i : Fin (m+1)) : 0<D i :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hSum : |∑ i, x i*(D i)⁻¹|≤N/100 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hEach (i : Fin (m+1)) : |x i*(D i)⁻¹|≤(1/100:ℝ)*(D i)⁻¹ := by
      rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (hD i).le)]
      exact mul_le_mul_of_nonneg_right (hx i) (inv_nonneg.mpr (hD i).le)
    have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hEach i)
    rw [← Finset.mul_sum,show (∑ i, (D i)⁻¹)=N from hM] at h
    exact h.trans_eq (by ring)
  rw [dysonGraphEdge_eq_weighted_offset x u v hM,sub_sub_cancel_left,abs_neg,abs_mul,
    abs_of_pos (inv_pos.mpr hN)]
  have h := mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hN.le)
  rw [← mul_div_assoc,inv_mul_cancel₀ hN.ne'] at h
  exact h

theorem norm_smallSupport_finiteDysonPhaseDeriv_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {y : ℝ} (hy : |y|≤3) (w : ℂ)
    (hw : w.re∈Icc (3/4:ℝ) 2) :
    ‖(w-(y:ℂ))/((criticalCount m)⁻¹:ℝ)+∑ i, (w-(x i:ℂ))⁻¹‖ ≤
      criticalCount m*(|w.im|+7) := by
  let N := criticalCount m
  have hN : 0<N := criticalCount_pos m
  have hNode (i : Fin (m+1)) : (1/2:ℝ)≤‖w-(x i:ℂ)‖ := by
    have hR : (1/2:ℝ)≤(w-(x i:ℂ)).re := by
      rw [Complex.sub_re,Complex.ofReal_re]
      linarith only [hw.1,(abs_le.mp (hx i)).2]
    exact hR.trans (Complex.re_le_norm _)
  have hSum : ‖∑ i, (w-(x i:ℂ))⁻¹‖≤2*N := by
    refine (norm_sum_le _ _).trans ?_
    have hInv (i : Fin (m+1)) : ‖(w-(x i:ℂ))⁻¹‖≤2 := by
      rw [norm_inv]
      simpa only [one_div,inv_inv] using inv_anti₀ (by norm_num : (0:ℝ)<1/2) (hNode i)
    have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hInv i)
    exact h.trans_eq (by simp [N,criticalCount,nsmul_eq_mul,mul_comm])
  have hRe : |w.re|≤2 := abs_le.mpr ⟨by linarith only [hw.1],hw.2⟩
  have hNorm : ‖w-(y:ℂ)‖≤|w.im|+5 := by
    rw [← Complex.re_add_im (w-(y:ℂ))]
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
    have h := norm_add_le (((w-(y:ℂ)).re:ℝ):ℂ) (((w-(y:ℂ)).im:ℂ)*I)
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at h
    have hR := (abs_sub w.re y).trans (add_le_add hRe hy)
    linarith only [h,hR]
  have hNormDiv : ‖(w-(y:ℂ))/((N⁻¹:ℝ):ℂ)‖≤N*(|w.im|+5) := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right hNorm hN.le).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add hNormDiv hSum).trans_eq (by ring))

theorem norm_smallSupport_finiteDysonPhaseDeriv_descentGraph_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (a : ℝ) :
    let t := (criticalCount m)⁻¹
    let y := dysonGraphEdge t x u v
    let w := (dysonPairDescentGraph u v).path a
    ‖(w-(y:ℂ))/(t:ℂ)+∑ i, (w-(x i:ℂ))⁻¹‖ ≤ criticalCount m*(|a|+7) := by
  intro t y w
  have hU := (smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM).1
  have hY := smallSupport_dysonGraphEdge_offset_abs_le hx hv hM
  have hY' : |y|≤3 := by
    have h := abs_add_le (y-2*u) (2*u)
    rw [sub_add_cancel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg hu] at h
    change |y-2*u|≤(1/100:ℝ) at hY
    linarith only [h,hY,hU.2]
  have hRe : w.re=dysonPairDescentReal u v a := by
    simp [w,dysonPairDescentGraph,Complex.add_re,Complex.mul_re]
  have hBounds := dysonPairDescentReal_bounds u v a
  have hw : w.re∈Icc (3/4:ℝ) 2 := by
    rw [hRe]
    constructor <;> linarith only [hBounds.1,hBounds.2,hU.1,hU.2,hv,hv']
  have h := norm_smallSupport_finiteDysonPhaseDeriv_le hx hY' w hw
  have hIm : w.im=a := (dysonPairDescentGraph u v).im_path a
  rwa [hIm] at h

end
end AggarwalHuang
