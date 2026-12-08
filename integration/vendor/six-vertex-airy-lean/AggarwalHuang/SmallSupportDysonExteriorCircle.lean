import AggarwalHuang.SmallSupportDysonHeightGraph

/-!
# The exterior circle phase for a small initial configuration
-/

namespace AggarwalHuang

open Set

noncomputable section

theorem log_one_add_ge_sub_sq {z : ℝ} (h : |z| ≤ 1/2) :
    z-2*z^2 ≤ Real.log (1+z) := by
  have hp : 0 < 1+z := by linarith [(abs_le.mp h).1]
  have hL := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hL
  have hQ : z-2*z^2 ≤ 1-(1+z)⁻¹ := by
    rw [← one_div,sub_div' (show 1+z ≠ 0 from hp.ne')]
    apply (le_div_iff₀ hp).2
    have h := mul_nonneg (sq_nonneg z) (show 0 ≤ 1+2*z by linarith [(abs_le.mp h).1])
    linarith only [show (z-2*z^2)*(1+z) = z-z^2*(1+2*z) by ring,h]
  linarith only [hL,hQ]

set_option maxHeartbeats 500000 in
/-- The phase on a circle of radius `b-h` enclosing the small
initial configuration is minimized at its right-hand crossing when
the observation is beyond the right edge. -/
theorem smallSupport_dysonExteriorPhase_circle {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {b h y u v : ℝ}
    (hb : b ∈ Icc (99/100:ℝ) (101/100:ℝ))
    (hMass : finiteDysonReciprocalMoment x b 2=criticalCount m)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1/10)
    (hy : dysonGraphEdge (criticalCount m)⁻¹ x b 0 ≤ y)
    (hCircle : u^2+v^2=(b-h)^2) :
    dysonHeightPhase (criticalCount m)⁻¹ y x (b-h) 0 ≤
      dysonHeightPhase (criticalCount m)⁻¹ y x u v := by
  let N := criticalCount m
  let r := b-h
  let d := r-u
  let S (s : ℝ) := ∑ i, x i*((s-x i)^2)⁻¹
  have hN : 0 < N := criticalCount_pos m
  have hr₀ : 0 < r := by unfold r; linarith [hb.1]
  have hr₂ : r ≤ 2 := by unfold r; linarith [hb.2]
  have hR : |u| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq hr₀.le]
    exact Real.sqrt_le_sqrt (by nlinarith only [hCircle,sq_nonneg v])
  have hd : 0 ≤ d := sub_nonneg.mpr (abs_le.mp hR).2
  have hd₂ : d ≤ 4 := by unfold d; linarith [(abs_le.mp hR).1]
  have hbX (i : Fin (m+1)) : 9/10 < b-x i := by linarith [hb.1,(abs_le.mp (hx i)).2]
  have hrX (i : Fin (m+1)) : 4/5 < r-x i := by unfold r; linarith [hb.1,(abs_le.mp (hx i)).2]
  have hSaddle : N*(dysonGraphEdge N⁻¹ x b 0-2*b)+S b=0 := by
    rw [dysonGraphEdge_zero_eq x _ _ (fun i => sub_ne_zero.mp (by linarith [hbX i] : 0 < b-x i).ne')]
    have hSum : finiteDysonReciprocalMoment x b 1+S b = b*N := by
      rw [← show finiteDysonReciprocalMoment x b 2=N from hMass]
      unfold S finiteDysonReciprocalMoment
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [pow_one]
      field_simp [(by linarith [hbX i] : b-x i ≠ 0)]
      ring
    have hInv : N*N⁻¹=1 := mul_inv_cancel₀ hN.ne'
    linear_combination hSum + (finiteDysonReciprocalMoment x b 1)*hInv
  have hBound (i : Fin (m+1)) :
      0 ≤ ((r-x i)^2)⁻¹-((b-x i)^2)⁻¹ ∧ ((r-x i)^2)⁻¹-((b-x i)^2)⁻¹ ≤ 12*h := by
    let p := r-x i
    let q := b-x i
    have hP : (4/5:ℝ)<p := hrX i
    have hQ : (9/10:ℝ)<q := hbX i
    have hK : q-p=h := by unfold p q r; ring
    have hEq : (p^2)⁻¹-(q^2)⁻¹ = h*(q+p)/(p^2*q^2) := by
      rw [← hK]
      field_simp [(by linarith : p ≠ 0),(by linarith : q ≠ 0)]
      ring
    have hD : 0 < p^2*q^2 := by positivity
    have hPQ : p+q ≤ 3 := by
      unfold p q r
      linarith [hb.2,(abs_le.mp (hx i)).1]
    have hDen : (1/4:ℝ) ≤ p^2*q^2 := by
      have hPP := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4/5) hP.le 2
      have hQQ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤9/10) hQ.le 2
      exact (by norm_num : (1/4:ℝ) ≤ (4/5:ℝ)^2*(9/10:ℝ)^2).trans
        (mul_le_mul hPP hQQ (by norm_num) (sq_nonneg _))
    change 0 ≤ (p^2)⁻¹-(q^2)⁻¹ ∧ (p^2)⁻¹-(q^2)⁻¹ ≤ 12*h
    rw [hEq]
    refine ⟨div_nonneg (mul_nonneg hh (by linarith)) hD.le,(div_le_iff₀ hD).2 ?_⟩
    have h₂ := mul_le_mul_of_nonneg_left hDen (show 0 ≤ 12*h by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hPQ hh
    linarith only [h₂,h₃]
  have hSDiff : -(12/100:ℝ)*h*N ≤ S r-S b := by
    unfold S
    rw [← Finset.sum_sub_distrib]
    have hEach (i : Fin (m+1)) : -(12/100:ℝ)*h ≤
        x i*((r-x i)^2)⁻¹-x i*((b-x i)^2)⁻¹ := by
      rw [← mul_sub]
      have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp (hx i)).1 (hBound i).1
      have h₂ := mul_le_mul_of_nonpos_left (hBound i).2 (show -(1/100:ℝ) ≤ 0 by norm_num)
      linarith only [h₁,h₂]
    have hS := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hEach i)
    simpa [N,criticalCount,nsmul_eq_mul,mul_comm,mul_left_comm] using hS
  have hCoeff : 0 ≤ N*(y-2*r)+S r := by
    have hY := mul_le_mul_of_nonneg_left hy hN.le
    unfold r at *
    nlinarith only [hY,hSaddle,hSDiff,mul_nonneg hh hN.le]
  let z (i : Fin (m+1)) := 2*x i*d*((r-x i)^2)⁻¹
  have hz (i : Fin (m+1)) : |z i| ≤ d/20 := by
    have hR := inv_anti₀ (by norm_num : (0:ℝ) < (4/5:ℝ)^2)
      (pow_le_pow_left₀ (by norm_num) (hrX i).le 2)
    unfold z
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg hd,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (r-x i)))]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx i) (by norm_num : (0:ℝ)≤2)) hd
    calc
      _ ≤ ((2*(1/100:ℝ))*d)*(((4/5:ℝ)^2)⁻¹) :=
        mul_le_mul h1 hR (by positivity) (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (by norm_num : (2*(1/100:ℝ))*(((4/5:ℝ)^2)⁻¹) ≤ 1/20) hd
        linarith only [h]
  have hL (i : Fin (m+1)) : Real.log (dysonDistanceSq (u-x i) v)-
      Real.log ((r-x i)^2) ≥ z i-2*(d/20)^2 := by
    have hz₀ : |z i| ≤ 1/2 := (hz i).trans (by linarith only [hd₂])
    have hp : 0 < 1+z i := by linarith [(abs_le.mp hz₀).1]
    have hD : 0 < (r-x i)^2 := by linarith only [sq_pos_of_pos (by linarith [hrX i] : 0 < r-x i)]
    have he : dysonDistanceSq (u-x i) v = (r-x i)^2*(1+z i) := by
      unfold dysonDistanceSq z
      have he := mul_inv_cancel₀ hD.ne'
      unfold d
      have hC : u^2+v^2=r^2 := hCircle
      linear_combination hC - (2*x i*(r-u))*he
    rw [he,Real.log_mul hD.ne' hp.ne']
    have hLog := log_one_add_ge_sub_sq hz₀
    have hSq : (z i)^2 ≤ (d/20)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
    linarith only [hLog,hSq]
  have hLsum : (∑ i, z i)-2*(d/20)^2*N ≤
      (∑ i, Real.log (dysonDistanceSq (u-x i) v))-(∑ i, Real.log ((r-x i)^2)) := by
    have hI := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hL i)
    simpa [Finset.sum_sub_distrib,N,criticalCount,nsmul_eq_mul,mul_comm,mul_left_comm] using hI
  have hZ : (∑ i, z i)=2*d*S r := by
    unfold z S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hQ : (((u-y)^2-v^2)/(2*N⁻¹))-((r-y)^2/(2*N⁻¹)) =
      N*d*(y-2*r)+N*d^2 := by
    rw [show (2*N⁻¹:ℝ) = 2/N by rw [div_eq_mul_inv],div_div_eq_mul_div,div_div_eq_mul_div]
    unfold d
    have hC : u^2+v^2=r^2 := hCircle
    linear_combination -(N/2)*hC
  change dysonHeightPhase N⁻¹ y x r 0 ≤ dysonHeightPhase N⁻¹ y x u v
  unfold dysonHeightPhase
  have hZero (i : Fin (m+1)) : dysonDistanceSq (r-x i) 0 = (r-x i)^2 := by simp [dysonDistanceSq]
  simp only [hZero,
    zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  rw [hZ] at hLsum
  have hLinear := mul_nonneg hd hCoeff
  have hQuad := mul_nonneg hN.le (sq_nonneg d)
  nlinarith only [hLsum,hLinear,hQuad,hQ]

end
end AggarwalHuang
