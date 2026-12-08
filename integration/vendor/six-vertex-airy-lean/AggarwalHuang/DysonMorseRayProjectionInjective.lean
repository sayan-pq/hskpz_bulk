import AggarwalHuang.DysonMorseInverseLogSlope

/-! # A genuine inverse-Morse ray has injective rotated real projection -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 1800000

theorem injOn_re_dysonSaddleMorse_inverse_ray {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target)
    {d : ℂ} (hd : d ≠ 0) {S : Set ℝ}
    (hMap : ∀ q ∈ S,(q:ℂ)*d ∈ closedBall 0 (v/1600)) :
    InjOn (fun q : ℝ => (G.symm ((q:ℂ)*d)/d).re) S := by
  intro p hp q hq hEq
  dsimp only at hEq
  let D := dslope G.symm ((p:ℂ)*d) ((q:ℂ)*d)
  have hNear : ‖D-1‖ ≤ (1/4:ℝ) :=
    (dysonSaddleMorse_inverse_logSlope_bounds x ht hv hMass hG hSrc hTarget (hMap p hp) (hMap q hq)).1
  have hDR : 0 < D.re := by
    have h := (abs_le.mp ((Complex.abs_re_le_norm (D-1)).trans hNear)).1
    simp only [Complex.sub_re,Complex.one_re] at h
    linarith only [h]
  have hSlope := sub_smul_dslope G.symm ((p:ℂ)*d) ((q:ℂ)*d)
  simp only [smul_eq_mul] at hSlope
  have hQuot : (G.symm ((q:ℂ)*d)-G.symm ((p:ℂ)*d))/d=((q-p:ℝ):ℂ)*D := by
    rw [←hSlope]
    dsimp only [D]
    push_cast
    field_simp [hd]
  have hReal := congrArg Complex.re hQuot
  rw [sub_div,Complex.sub_re,hEq,sub_self] at hReal
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hReal
  have hZero : q-p=0 := (mul_eq_zero.mp hReal.symm).resolve_right hDR.ne'
  linarith only [hZero]

end
end AggarwalHuang
