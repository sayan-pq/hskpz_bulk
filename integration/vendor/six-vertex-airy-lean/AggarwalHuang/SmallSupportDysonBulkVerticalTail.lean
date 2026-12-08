import AggarwalHuang.SmallSupportDysonSaddleRadius
import AggarwalHuang.SmallSupportDysonBulkPhase

/-!
# Completing the tilted descent contour by vertical Gaussian tails
-/

namespace AggarwalHuang

open Set

noncomputable section

/-- The upper endpoint of the tilted descent segment already has a
uniform deficit in its resolvent mass. -/
theorem smallSupport_dysonPairRay_endpoint_mass_le {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) :
    dysonHeightMass x (u+1/16-v/2) (1/8) ≤ (24/25:ℝ)*criticalCount m := by
  let N := criticalCount m
  let c := u+1/16-v/2
  have hBounds := smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM
  have hu₂ : |u|≤2 := abs_le.mpr ⟨by linarith [hBounds.1.1],by linarith [hBounds.1.2]⟩
  have hPos (i : Fin (m+1)) : 0<dysonDistanceSq (u-x i) v :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hEach (i : Fin (m+1)) :
      (dysonDistanceSq (c-x i) (1/8))⁻¹ ≤ (24/25:ℝ)*(dysonDistanceSq (u-x i) v)⁻¹ := by
    let D := dysonDistanceSq (u-x i) v
    let E := dysonDistanceSq (c-x i) (1/8)
    have hD : D∈Icc (9/10:ℝ) (11/10) := smallSupport_dysonDistanceSq_bounds hx hu₂ hPos hM i
    have hGap : D+1/20≤E := by
      have h0 : 0≤1/16-v/2 := by linarith only [hv']
      have h1 := mul_nonneg (show 0≤u-x i-(97/100:ℝ) by
        linarith [hBounds.1.1,(abs_le.mp (hx i)).2]) h0
      have hvSq := pow_le_pow_left₀ hv.le hv' 2
      unfold E D dysonDistanceSq c
      nlinarith only [h1,hvSq,sq_nonneg (1/16-v/2),hv']
    have hEP : 0<E := by linarith only [hGap,hD.1]
    have hDP : 0<D := by linarith only [hD.1]
    change E⁻¹≤(24/25:ℝ)*D⁻¹
    apply (mul_le_mul_iff_right₀ hDP).mp
    rw [mul_left_comm D (24/25),mul_inv_cancel₀ hDP.ne',mul_one,← div_eq_mul_inv]
    apply (div_le_iff₀ hEP).2
    have hM' := mul_le_mul_of_nonneg_right hGap (by norm_num : (0:ℝ)≤24/25)
    nlinarith only [hM',hD.2]
  have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hEach i)
  rw [← Finset.mul_sum,show (∑ i, (dysonDistanceSq (u-x i) v)⁻¹)=N from hM] at h
  exact h

/-- Beyond the tilted segment, a vertical continuation has a Gaussian
phase loss with a constant independent of the saddle height. -/
theorem smallSupport_dysonBulkPhase_vertical_tail {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v a : ℝ}
    (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (ha : (1/8:ℝ)≤|a|) (y : ℝ) :
    let N := criticalCount m
    let t := N⁻¹
    let c := u+1/16-v/2
    dysonHeightPhase t y x c a-dysonHeightPhase t y x c (1/8) ≤
      -(N/50)*(a^2-(1/8:ℝ)^2) := by
  intro N t c
  let d := a^2-(1/8:ℝ)^2
  have hd : 0≤d := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) ha 2
    rw [sq_abs] at h
    exact sub_nonneg.mpr h
  have hN := criticalCount_pos m
  have hBounds := smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM
  have hC (i : Fin (m+1)) : 0<c-x i := by
    unfold c
    linarith [hBounds.1.1,(abs_le.mp (hx i)).2,hv']
  have hD0 (i : Fin (m+1)) : 0<dysonDistanceSq (c-x i) (1/8) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (by norm_num)
  have hDa (i : Fin (m+1)) : 0<dysonDistanceSq (c-x i) a :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (hC i)) (sq_nonneg _)
  have hLog (i : Fin (m+1)) :
      Real.log (dysonDistanceSq (c-x i) a)-Real.log (dysonDistanceSq (c-x i) (1/8)) ≤
        d*(dysonDistanceSq (c-x i) (1/8))⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hDa i) (hD0 i))
    rw [Real.log_div (hDa i).ne' (hD0 i).ne'] at h
    have hRatio : dysonDistanceSq (c-x i) a/dysonDistanceSq (c-x i) (1/8)-1 =
        d*(dysonDistanceSq (c-x i) (1/8))⁻¹ := by
      calc
        _ = (dysonDistanceSq (c-x i) a-dysonDistanceSq (c-x i) (1/8))/
            dysonDistanceSq (c-x i) (1/8) := by rw [sub_div,div_self (hD0 i).ne']
        _ = _ := by
          rw [show dysonDistanceSq (c-x i) a-dysonDistanceSq (c-x i) (1/8)=d by
            unfold d dysonDistanceSq; ring,div_eq_mul_inv]
    rwa [hRatio] at h
  have hLogs : (∑ i, Real.log (dysonDistanceSq (c-x i) a))-
      (∑ i, Real.log (dysonDistanceSq (c-x i) (1/8))) ≤ d*((24/25:ℝ)*N) := by
    have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => hLog i)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (smallSupport_dysonPairRay_endpoint_mass_le hx hu hv hv' hM) hd)
  have hQ : ((c-y)^2-a^2)/(2*t)-((c-y)^2-(1/8:ℝ)^2)/(2*t) = -N*d/2 := by
    rw [show 2*t=2/N from by unfold t; rw [div_eq_mul_inv],div_div_eq_mul_div,div_div_eq_mul_div]
    unfold d
    ring
  unfold dysonHeightPhase
  change _≤-(N/50)*d
  nlinarith only [hQ,hLogs]

end
end AggarwalHuang
