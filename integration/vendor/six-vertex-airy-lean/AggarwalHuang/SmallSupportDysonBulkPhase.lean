import AggarwalHuang.SmallSupportDysonDensityBounds
import AggarwalHuang.SmallSupportDysonExteriorCircle

/-!
# Quadratic phase bounds at the two contour crossings
-/

namespace AggarwalHuang

open Set

noncomputable section

/-- The phase is minimized on the circular contour at the height-graph
intersections, with a quadratic bound in horizontal distance. -/
theorem smallSupport_dysonBulkPhase_circle {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v s w R : ℝ}
    (hR : 0 ≤ R) (hR₂ : R ≤ 2)
    (hCenter : u^2+v^2=R^2) (hCircle : s^2+w^2=R^2)
    (hp : ∀ i, 0 < dysonDistanceSq (u-x i) v)
    (hMass : dysonHeightMass x u v=criticalCount m) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    N*(s-u)^2/2 ≤ dysonHeightPhase t y x s w-dysonHeightPhase t y x u v := by
  intro N t y
  let d := s-u
  let D (i : Fin (m+1)) := dysonDistanceSq (u-x i) v
  let a (i : Fin (m+1)) := -2*x i*d*(D i)⁻¹
  have hN : 0 < N := criticalCount_pos m
  have hU : |u| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt (by nlinarith only [hCenter,sq_nonneg v])
  have hS : |s| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq hR]
    exact Real.sqrt_le_sqrt (by nlinarith only [hCircle,sq_nonneg w])
  have hd : |d| ≤ 4 := (abs_sub _ _).trans (by linarith only [hU,hS,hR₂])
  have hDen (i : Fin (m+1)) : (9/10:ℝ) ≤ D i :=
    (smallSupport_dysonDistanceSq_bounds hx (hU.trans hR₂) hp hMass i).1
  have ha (i : Fin (m+1)) : |a i| ≤ |d|/25 := by
    have hi : 0 ≤ (D i)⁻¹ := inv_nonneg.mpr (hp i).le
    simp only [a,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg hi]
    have hI := inv_anti₀ (by norm_num : (0:ℝ)<9/10) (hDen i)
    have hBound := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hx i) (by norm_num : (0:ℝ)≤2)) (abs_nonneg d)
    calc
      _ ≤ (2*(1/100:ℝ)*|d|)*((9/10:ℝ)⁻¹) := mul_le_mul hBound hI hi (by positivity)
      _ ≤ _ := by have h := abs_nonneg d; linarith only [h]
  have hLog (i : Fin (m+1)) :
      a i-2*(|d|/25)^2 ≤ Real.log (dysonDistanceSq (s-x i) w)-Real.log (D i) := by
    have ha₀ : |a i| ≤ 1/2 := (ha i).trans (by linarith only [hd])
    have hP : 0 < 1+a i := by linarith [(abs_le.mp ha₀).1]
    have hE : dysonDistanceSq (s-x i) w = D i*(1+a i) := by
      have hi : D i*(D i)⁻¹=1 := mul_inv_cancel₀ (hp i).ne'
      have hG : dysonDistanceSq (s-x i) w = D i-2*x i*d := by
        unfold D d dysonDistanceSq
        linear_combination hCircle-hCenter
      rw [hG]
      change D i-2*x i*d = D i*(1+-2*x i*d*(D i)⁻¹)
      linear_combination (2*x i*d)*hi
    rw [hE,Real.log_mul (hp i).ne' hP.ne']
    have hB := log_one_add_ge_sub_sq ha₀
    have hPow : (a i)^2 ≤ (|d|/25)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
    linarith only [hB,hPow]
  have hL : (∑ i, a i)-2*(|d|/25)^2*N ≤
      (∑ i, Real.log (dysonDistanceSq (s-x i) w))-(∑ i, Real.log (D i)) := by
    have hSum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hLog i)
    simpa [N,criticalCount,Finset.sum_sub_distrib,nsmul_eq_mul,mul_comm,mul_left_comm] using hSum
  let S := ∑ i, x i*(D i)⁻¹
  have hA : (∑ i, a i) = -2*d*S := by
    unfold a S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hMean : N*(2*u-y)=S := by
    have hY : y = 2*u-N⁻¹*S := dysonGraphEdge_eq_weighted_offset x u v hMass
    rw [hY,sub_sub_cancel,← mul_assoc,mul_inv_cancel₀ hN.ne',one_mul]
  have hQ : (((s-y)^2-w^2)/(2*t))-(((u-y)^2-v^2)/(2*t)) =
      N*d*(2*u-y)+N*d^2 := by
    have hT : 2*t=2/N := by unfold t; rw [div_eq_mul_inv]
    rw [hT,div_div_eq_mul_div,div_div_eq_mul_div]
    unfold d
    linear_combination -(N/2)*(hCircle-hCenter)
  rw [hA,div_pow,sq_abs] at hL
  have hCancel : N*d*(2*u-y)=d*S := by rw [mul_right_comm,hMean,mul_comm]
  rw [hCancel] at hQ
  have hProfile : dysonHeightPhase t y x s w-dysonHeightPhase t y x u v =
      d*S+N*d^2+((∑ i, Real.log (dysonDistanceSq (s-x i) w))-(∑ i, Real.log (D i)))/2 := by
    unfold dysonHeightPhase
    change ((s-y)^2-w^2)/(2*t)+(∑ i, Real.log (dysonDistanceSq (s-x i) w))/2-
      (((u-y)^2-v^2)/(2*t)+(∑ i, Real.log (D i))/2) = _
    linarith only [hQ]
  change N*d^2/2 ≤ _
  rw [hProfile]
  have hz := mul_nonneg hN.le (sq_nonneg d)
  nlinarith only [hL,hz]

private theorem log_ratio_quadratic {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hB₁ : B ≤ 11/10) (hAB : A/B ≤ 16) :
    Real.log A-Real.log B ≤ (A-B)/B-(A-B)^2/36 := by
  let z := Real.sqrt (A/B)
  have hz : 0 < z := Real.sqrt_pos.mpr (div_pos hA hB)
  have hS : z^2=A/B := Real.sq_sqrt (div_nonneg hA.le hB.le)
  have hz₄ : z ≤ 4 := (Real.sqrt_le_sqrt hAB).trans_eq (by
    have h := Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)
    norm_num at h
    exact h)
  have hLog := Real.log_le_sub_one_of_pos hz
  rw [show Real.log z = Real.log (A/B)/2 from Real.log_sqrt (div_nonneg hA.le hB.le),Real.log_div hA.ne' hB.ne'] at hLog
  have hEq : A-B = B*(z+1)*(z-1) := by
    have h := (eq_div_iff hB.ne').mp hS
    linear_combination -h
  have hM : B*(z+1) ≤ 6 := by
    have h := mul_le_mul hB₁ (show z+1≤5 by linarith only [hz₄])
      (show 0≤z+1 by linarith only [hz]) (by norm_num)
    linarith only [h]
  have hSq : (A-B)^2 ≤ 36*(z-1)^2 := by
    rw [hEq,mul_pow]
    have h := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (show 0 ≤ B*(z+1) by positivity) hM 2) (sq_nonneg (z-1))
    norm_num at h
    exact h
  have hx : (A-B)/B=z^2-1 := by rw [sub_div,div_self hB.ne',← hS]
  rw [hx]
  nlinarith only [hLog,hSq]

/-- Near the relevant vertical crossings the phase has quartic control
in the difference of the squared imaginary coordinates. -/
theorem smallSupport_dysonBulkPhase_vertical {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v w : ℝ} (hu : |u| ≤ 2) (hw : |w| ≤ 2)
    (hp : ∀ i, 0 < dysonDistanceSq (u-x i) v)
    (hW : ∀ i, 0 < dysonDistanceSq (u-x i) w)
    (hMass : dysonHeightMass x u v=criticalCount m) (y : ℝ) :
    let N := criticalCount m
    let t := N⁻¹
    dysonHeightPhase t y x u w-dysonHeightPhase t y x u v ≤
      -N*(w^2-v^2)^2/72 := by
  intro N t
  let A (i : Fin (m+1)) := dysonDistanceSq (u-x i) w
  let B (i : Fin (m+1)) := dysonDistanceSq (u-x i) v
  let d := w^2-v^2
  have hAB (i : Fin (m+1)) : A i-B i=d := by unfold A B d dysonDistanceSq; ring
  have hLog (i : Fin (m+1)) : Real.log (A i)-Real.log (B i) ≤ d*(B i)⁻¹-d^2/36 := by
    have hDen := smallSupport_dysonDistanceSq_bounds hx hu hp hMass i
    have hR : A i/B i ≤ 16 := by
      have hX : |u-x i| ≤ (201/100:ℝ) := (abs_sub _ _).trans (by linarith only [hu,hx i])
      have hQ : (u-x i)^2 ≤ (201/100:ℝ)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hX 2
      have hW : w^2 ≤ 2^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      apply (div_le_iff₀ (hp i)).2
      change (u-x i)^2+w^2 ≤ 16*B i
      linarith only [hQ,hW,hDen.1]
    have h := log_ratio_quadratic (hW i) (hp i) hDen.2 hR
    rw [hAB,div_eq_mul_inv] at h
    exact h
  have hSum : (∑ i, Real.log (A i))-(∑ i, Real.log (B i)) ≤ d*N-(d^2/36)*N := by
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hLog i)
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hs
    rw [show (∑ i, (B i)⁻¹)=N from hMass] at hs
    simpa [N,criticalCount,nsmul_eq_mul,mul_comm,mul_left_comm] using hs
  have hF : dysonHeightPhase t y x u w-dysonHeightPhase t y x u v =
      -d*N/2+((∑ i, Real.log (A i))-(∑ i, Real.log (B i)))/2 := by
    unfold dysonHeightPhase
    change ((u-y)^2-w^2)/(2*N⁻¹)+(∑ i,Real.log (A i))/2-
      (((u-y)^2-v^2)/(2*N⁻¹)+(∑ i,Real.log (B i))/2) = _
    rw [show (2*N⁻¹:ℝ)=2/N by rw [div_eq_mul_inv],div_div_eq_mul_div,div_div_eq_mul_div]
    unfold d
    ring
  rw [hF]
  change _ ≤ -N*d^2/72
  linarith only [hSum]

end
end AggarwalHuang
