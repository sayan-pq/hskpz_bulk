import AggarwalHuang.DysonAscentSelfCauchyLocalBound

/-! # Clipping the diagonal interval introduces logarithms only at the true endpoints -/
namespace AggarwalHuang
open Set
noncomputable section

private theorem abs_log_min_le {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) :
    |Real.log (min δ x)| ≤ -Real.log δ+|Real.log (min 1 x)| := by
  have hM : 0 < min (1:ℝ) x := lt_min zero_lt_one hx
  have hProduct : δ*min 1 x ≤ min δ x := le_min
    (mul_le_of_le_one_right hδ.le (min_le_left _ _))
    ((mul_le_of_le_one_left hM.le hδ1).trans (min_le_right _ _))
  have hLog := Real.log_le_log (mul_pos hδ hM) hProduct
  rw [Real.log_mul hδ.ne' hM.ne'] at hLog
  have hNo₁ : Real.log (min δ x) ≤ 0 :=
    Real.log_nonpos (lt_min hδ hx).le ((min_le_left _ _).trans hδ1)
  have hNo₂ : Real.log (min 1 x) ≤ 0 := Real.log_nonpos hM.le (min_le_left _ _)
  rw [abs_of_nonpos hNo₁,abs_of_nonpos hNo₂]
  linarith only [hLog]

theorem dyson_clipped_phase_interval_log_bound {P q Q : ℝ} (hP : 1 ≤ P)
    (hq : (P^2)⁻¹ < q) (hQ : q < Q) :
    let ε := (P^2)⁻¹
    let δ := dysonBandPhaseInverseRadius q/4
    let a := max ε (q-δ)
    let b := min Q (q+δ)
    |Real.log (b-q)-Real.log (q-a)| ≤ 2*(2*Real.log 4+2*Real.log P)+
      |Real.log (min 1 (q-ε))|+|Real.log (min 1 (Q-q))| := by
  intro ε δ a b
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hq0 : 0 < q := hε.trans hq
  have hR := dysonBandPhaseInverseRadius_pos hq0
  have hδ : 0 < δ := div_pos hR (by norm_num)
  have hR1 : dysonBandPhaseInverseRadius q ≤ 1/4 := min_le_right _ _
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith only [hR1]
  have hδLog : -Real.log δ ≤ 2*Real.log 4+2*Real.log P := by
    dsimp only [δ]
    rw [Real.log_div hR.ne' (by norm_num)]
    linarith only [dyson_ascent_inverse_radius_log_bound hP hq.le]
  have hLeft : q-a=min δ (q-ε) := by
    rcases le_total ε (q-δ) with h | h
    · have h' : δ ≤ q-ε := by linarith only [h]
      dsimp only [a]
      rw [max_eq_right h,min_eq_left h']
      ring
    · have h' : q-ε ≤ δ := by linarith only [h]
      dsimp only [a]
      rw [max_eq_left h,min_eq_right h']
  have hRight : b-q=min δ (Q-q) := by
    rcases le_total Q (q+δ) with h | h
    · have h' : Q-q ≤ δ := by linarith only [h]
      dsimp only [b]
      rw [min_eq_left h,min_eq_right h']
    · have h' : δ ≤ Q-q := by linarith only [h]
      dsimp only [b]
      rw [min_eq_right h,min_eq_left h']
      ring
  rw [hLeft,hRight]
  have hL := abs_log_min_le hδ hδ1 (sub_pos.mpr hq)
  have hR := abs_log_min_le hδ hδ1 (sub_pos.mpr hQ)
  have hTri := abs_sub (Real.log (min δ (Q-q))) (Real.log (min δ (q-ε)))
  linarith only [hL,hR,hTri,hδLog]

end
end AggarwalHuang
