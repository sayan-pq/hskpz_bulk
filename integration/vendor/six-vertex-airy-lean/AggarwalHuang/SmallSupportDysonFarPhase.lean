import AggarwalHuang.SmallSupportDysonBulkCircleTail
import AggarwalHuang.SmallSupportDysonBulkVerticalTail
import AggarwalHuang.SmallSupportDysonLocalCount

/-!
# Exponential phase separation on the nonlocal contour pieces
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

private theorem dysonHeightPhase_eq_phase_re_cartesian {n : ℕ}
    (t y : ℝ) (x : Fin n → ℝ) (u v : ℝ) :
    dysonHeightPhase t y x u v=(finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).re := by
  rw [dysonHeightPhase_eq_phase_re,mul_comm I]

private theorem smallSupport_dysonPairRay_endpoint_phase {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v σ : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hσ : σ^2=1) (hM : dysonHeightMass x u v=criticalCount m) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let z := (u:ℂ)+(v:ℂ)*I
    σ*((finiteDysonPhase t y x (dysonPairSaddleRay σ u v (1/8-v))).re-
      (finiteDysonPhase t y x z).re) ≤ -N/61440 := by
  intro N t y z
  have hN : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  have hU := (smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM).1
  have hu' : u∈Icc (3/4:ℝ) (5/4) := ⟨by linarith only [hU.1],by linarith only [hU.2]⟩
  have hV : v≤(1/8:ℝ) := by linarith only [hv']
  have hρ : (1/8:ℝ)-v∈Icc (-v) (1/8-v) := ⟨by linarith,le_rfl⟩
  have hMass : dysonHeightMass x u v=t⁻¹ := by rw [show t⁻¹=N from inv_inv N]; exact hM
  have h := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx ht hu' hv hV hσ hMass hρ
  dsimp only at h
  change σ*((finiteDysonPhase t y x (dysonPairSaddleRay σ u v (1/8-v))).re-
    (finiteDysonPhase t y x z).re)≤-t⁻¹*(v*(1/8-v)^2/40+(max (1/8-v) 0)^3/15) at h
  rw [show t⁻¹=N from inv_inv N,max_eq_left (by linarith only [hv'] : 0≤1/8-v)] at h
  have hPow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/16)
    (show (1/16:ℝ)≤1/8-v by linarith only [hv']) 3
  have hPowN := mul_le_mul_of_nonneg_left hPow hN.le
  have hSqN : 0≤N*v*(1/8-v)^2 := by positivity
  nlinarith only [h,hPowN,hSqN]

/-- The circular completion stays a fixed positive phase distance
above the upper saddle, uniformly as its height tends to zero. -/
theorem smallSupport_finiteDysonPhase_far_circle {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v s h : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m)
    (hCircle : s^2+h^2=(u-1/16+v/2)^2+(1/8:ℝ)^2) (hLeft : s≤u-1/16+v/2) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let z := (u:ℂ)+(v:ℂ)*I
    N/61440 ≤ (finiteDysonPhase t y x ((s:ℂ)+(h:ℂ)*I)).re-(finiteDysonPhase t y x z).re := by
  intro N t y z
  let s₀ := u-1/16+v/2
  let R := Real.sqrt (s₀^2+(1/8:ℝ)^2)
  have hN : 0<N := criticalCount_pos m
  have hR : (9/10:ℝ)≤R := (smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM).2
  have hR2 : R^2=s₀^2+(1/8:ℝ)^2 := Real.sq_sqrt (by positivity)
  have hP (i : Fin (m+1)) : 0<dysonDistanceSq (u-x i) v :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv)
  have hCircle' : s^2+h^2=R^2 := hCircle.trans hR2.symm
  have hTail := smallSupport_dysonBulkPhase_circle_left_tail hx hR hR2.symm hCircle' hLeft
    (show s₀≤u-1/32 by unfold s₀; linarith only [hv']) hM hP
  change N*((s₀-s)^2+(s₀-s)/40)≤dysonHeightPhase t y x s h-
    dysonHeightPhase t y x s₀ (1/8) at hTail
  have hEndpoint := smallSupport_dysonPairRay_endpoint_phase hx hu hv hv'
    (by norm_num : (-1:ℝ)^2=1) hM
  change (-1)*((finiteDysonPhase t y x (dysonPairSaddleRay (-1) u v (1/8-v))).re-
    (finiteDysonPhase t y x z).re)≤-N/61440 at hEndpoint
  have hRay : dysonPairSaddleRay (-1) u v (1/8-v)=(s₀:ℂ)+((1/8:ℝ):ℂ)*I := by
    unfold dysonPairSaddleRay s₀
    push_cast
    ring
  rw [hRay] at hEndpoint
  rw [dysonHeightPhase_eq_phase_re_cartesian,dysonHeightPhase_eq_phase_re_cartesian] at hTail
  have hNonneg : 0≤N*((s₀-s)^2+(s₀-s)/40) := by
    exact mul_nonneg hN.le (add_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr hLeft) (by norm_num)))
  linarith only [hEndpoint,hTail,hNonneg]

/-- The vertical completion retains a fixed exponential loss in
addition to Gaussian decay in the vertical parameter. -/
theorem smallSupport_finiteDysonPhase_far_vertical {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v a : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (ha : (1/8:ℝ)≤|a|) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let z := (u:ℂ)+(v:ℂ)*I
    (finiteDysonPhase t y x (((u+1/16-v/2:ℝ):ℂ)+(a:ℂ)*I)).re-
      (finiteDysonPhase t y x z).re ≤ -N/61440-(N/50)*(a^2-(1/8:ℝ)^2) := by
  intro N t y z
  have hTail := smallSupport_dysonBulkPhase_vertical_tail hx hu hv hv' hM ha y
  change dysonHeightPhase t y x (u+1/16-v/2) a-
    dysonHeightPhase t y x (u+1/16-v/2) (1/8)≤-(N/50)*(a^2-(1/8:ℝ)^2) at hTail
  rw [dysonHeightPhase_eq_phase_re_cartesian,dysonHeightPhase_eq_phase_re_cartesian] at hTail
  have hEndpoint := smallSupport_dysonPairRay_endpoint_phase hx hu hv hv' (by norm_num : (1:ℝ)^2=1) hM
  change 1*((finiteDysonPhase t y x (dysonPairSaddleRay 1 u v (1/8-v))).re-
    (finiteDysonPhase t y x z).re)≤-N/61440 at hEndpoint
  have hRay : dysonPairSaddleRay 1 u v (1/8-v)=((u+1/16-v/2:ℝ):ℂ)+((1/8:ℝ):ℂ)*I := by
    unfold dysonPairSaddleRay
    push_cast
    ring
  rw [hRay] at hEndpoint
  linarith only [hEndpoint,hTail]

end
end AggarwalHuang
