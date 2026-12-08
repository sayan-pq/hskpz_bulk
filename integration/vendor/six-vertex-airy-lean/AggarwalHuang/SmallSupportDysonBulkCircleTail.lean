import AggarwalHuang.SmallSupportDysonBulkPhase

/-!
# Completing the ascent contour to the left of its local saddle segment
-/

namespace AggarwalHuang

open Set

noncomputable section

private theorem log_sub_ge_div_difference {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (a-b)/a ≤ Real.log a-Real.log b := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have hA : (a-b)/a=1-b/a := by rw [sub_div,div_self ha.ne']
  rw [hA]
  linarith only [h]

/-- With small initial data, the phase increases uniformly on the left
part of a circle that completes the tilted ascent contour. -/
theorem smallSupport_dysonBulkPhase_circle_left_tail {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v s₀ h₀ s h R : ℝ}
    (hR : (9/10:ℝ)≤R)
    (hC0 : s₀^2+h₀^2=R^2) (hC : s^2+h^2=R^2)
    (hS : s≤s₀) (hS0 : s₀≤u-1/32)
    (hM : dysonHeightMass x u v=criticalCount m)
    (hD : ∀ i, 0<dysonDistanceSq (u-x i) v) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    N*((s₀-s)^2+(s₀-s)/40) ≤
      dysonHeightPhase t y x s h-dysonHeightPhase t y x s₀ h₀ := by
  intro N t y
  let d := s₀-s
  have hd : 0≤d := sub_nonneg.mpr hS
  have hN : 0<N := criticalCount_pos m
  have hDen {a b : ℝ} (hab : a^2+b^2=R^2) (i : Fin (m+1)) :
      (3/4:ℝ)≤dysonDistanceSq (a-x i) b := by
    have hA : |a|≤R := by
      rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq (by linarith : 0≤R)]
      exact Real.sqrt_le_sqrt (by nlinarith only [hab,sq_nonneg b])
    have hX : |x i|≤1/100 := hx i
    have hAX : |a*x i|≤R/100 := by
      rw [abs_mul]
      exact (mul_le_mul hA hX (abs_nonneg _) (by linarith : 0≤R)).trans_eq (by ring)
    have hD' : dysonDistanceSq (a-x i) b=R^2-2*a*x i+(x i)^2 := by
      unfold dysonDistanceSq
      linear_combination hab
    rw [hD']
    have hPos := mul_nonneg (show 0≤R-9/10 by linarith) (show 0≤R+9/10-1/50 by linarith)
    nlinarith only [hPos,(abs_le.mp hAX).2,sq_nonneg (x i)]
  have hLog (i : Fin (m+1)) :
      -d/30 ≤ Real.log (dysonDistanceSq (s-x i) h)-
        Real.log (dysonDistanceSq (s₀-x i) h₀) := by
    let A := dysonDistanceSq (s-x i) h
    let B := dysonDistanceSq (s₀-x i) h₀
    have hA : (3/4:ℝ)≤A := hDen hC i
    have hB : (3/4:ℝ)≤B := hDen hC0 i
    have hDiff : A-B=2*x i*d := by
      unfold A B d dysonDistanceSq
      linear_combination hC-hC0
    have hRatio : -d/30≤(A-B)/A := by
      apply (le_div_iff₀ (by linarith : 0<A)).2
      rw [hDiff]
      have h0 := mul_nonneg hd (sub_nonneg.mpr hA)
      have h1 := mul_nonneg hd (show 0≤x i+1/100 by linarith [(abs_le.mp (hx i)).1])
      nlinarith only [h0,h1,hd]
    exact hRatio.trans (log_sub_ge_div_difference (by linarith : 0<A) (by linarith : 0<B))
  have hLogs : -N*d/30 ≤ (∑ i, Real.log (dysonDistanceSq (s-x i) h))-
      ∑ i, Real.log (dysonDistanceSq (s₀-x i) h₀) := by
    have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hLog i)
    rw [Finset.sum_sub_distrib] at h
    convert h using 1
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold N criticalCount
    push_cast
    ring
  have hY : (2*u-1/100)≤y := by
    have hOffset := dysonGraphEdge_eq_weighted_offset x u v hM
    change y=2*u-N⁻¹*∑ i, x i*(dysonDistanceSq (u-x i) v)⁻¹ at hOffset
    have hSum : (∑ i, x i*(dysonDistanceSq (u-x i) v)⁻¹)≤N/100 := by
      have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
        mul_le_mul_of_nonneg_right (abs_le.mp (hx i)).2 (inv_nonneg.mpr (hD i).le))
      rw [← Finset.mul_sum,show (∑ i, (dysonDistanceSq (u-x i) v)⁻¹)=N from hM] at h
      exact h.trans_eq (by ring)
    have hMul := mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hN.le)
    rw [← mul_div_assoc,inv_mul_cancel₀ hN.ne'] at hMul
    rw [hOffset]
    linarith only [hMul]
  have hDrift : (1/20:ℝ)≤y-2*s₀ := by linarith only [hY,hS0]
  have hQ : ((s-y)^2-h^2)/(2*t)-((s₀-y)^2-h₀^2)/(2*t)=N*(d^2+d*(y-2*s₀)) := by
    rw [show 2*t=2/N from by unfold t; rw [div_eq_mul_inv],div_div_eq_mul_div,div_div_eq_mul_div]
    unfold d
    linear_combination -(N/2)*(hC-hC0)
  unfold dysonHeightPhase
  have hMul := mul_le_mul_of_nonneg_left hDrift (mul_nonneg hN.le hd)
  have hNd := mul_nonneg hN.le hd
  nlinarith only [hLogs,hQ,hMul,hNd]

end
end AggarwalHuang
