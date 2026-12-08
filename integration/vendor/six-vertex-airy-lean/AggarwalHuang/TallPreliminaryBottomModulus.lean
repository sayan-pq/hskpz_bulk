import AggarwalHuang.TallPreliminaryICECoupling
import AggarwalHuang.TallDensityMeshBudgets

/-!
# The coarse bottom-curve modulus used by Lemma 13.1
-/

namespace AggarwalHuang

open Set
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble

noncomputable section

private theorem sqrt_le_of_one_le {R : ℝ} (hR : 1 ≤ R) : Real.sqrt R ≤ R := by
  have hSquare : R ≤ R^2 := by nlinarith only [hR,sq_nonneg (R-1)]
  simpa only [Real.sqrt_sq (zero_le_one.trans hR)] using Real.sqrt_le_sqrt hSquare

theorem tallPreliminary_log_coarse {R t : ℝ} (hR : 4 ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 4) :
    t*(Real.log (R/t))^2 ≤ 32*R := by
  rcases ht.eq_or_lt with h0 | ht
  · rw [← h0,zero_mul]
    linarith only [hR]
  have hR₀ : 0 < R := by linarith only [hR]
  have hx : 0 < R/t := div_pos hR₀ ht
  have hOne : 1 ≤ R/t := (le_div_iff₀ ht).mpr (by linarith only [ht',hR])
  have hLog := Real.log_nonneg hOne
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hLog (log_le_rpow_div hx (by norm_num : 0 < (1/4:ℝ))) 2) ht.le
  have hEq : t*((R/t)^(1/4:ℝ)/(1/4))^2 = 16*Real.sqrt R*Real.sqrt t := by
    rw [div_pow,← Real.rpow_mul_natCast hx.le,show (1/4:ℝ)*(2:ℕ)=1/2 by norm_num,
      ← Real.sqrt_eq_rpow,Real.sqrt_div hR₀.le]
    have hT := Real.sq_sqrt ht.le
    field_simp [(Real.sqrt_pos.mpr ht).ne']
    nlinarith only [hT]
  refine (h.trans_eq hEq).trans ?_
  have hT : Real.sqrt t ≤ 2 := by
    rw [← show Real.sqrt 4=(2:ℝ) by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt ht'
  have hRRoot := sqrt_le_of_one_le (show 1 ≤ R by linarith only [hR])
  calc
    _ ≤ 16*R*Real.sqrt t := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRRoot (by norm_num)) (Real.sqrt_nonneg t)
    _ ≤ 16*R*2 := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring

/-- The bottom rank, when in the strong Hölder regime, stays within
(35R^2(L')^{7/8}) height units of its left endpoint. -/
theorem tallUnitInitialCouplingEvent_bottom_displacement
    {k N : ℕ} {L L' D B β R S c : ℝ} {p : Block N}
    (hk : 0 < k) (hL' : 1 ≤ L') (hD : 0 ≤ D) (hR : 4 ≤ R)
    (hβ : 0 ≤ β) (hβ' : β ≤ 7/8) (hc : 0 < c)
    (hCount : ((N+1:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ))
    (hRank : L^(3*S*tallRectangleChi/2)*(k:ℝ) ≤ (N:ℝ)+1)
    (hICE : p ∈ tallUnitInitialCouplingEvent k N L D B β R S c) (t : UnitTime) :
    |p (Fin.last N) t-p (Fin.last N) unitTimeZero| ≤
      35*R^2*L'^(7/8:ℝ)*(onScaleTime k^2/c) := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hK₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hLp : 0 < L' := zero_lt_one.trans_le hL'
  let j := Fin.last N
  have ht : 4*(t:ℝ)-2 ∈ Icc (-2:ℝ) 2 :=
    ⟨by linarith only [t.property.1],by linarith only [t.property.2]⟩
  have h := hICE.1 N (Nat.lt_succ_self N) (-2) (by norm_num) _ ht
  have hRk : ((N:ℝ)+1)/(k:ℝ)=L'^(3/2:ℝ) := by
    rw [show (N:ℝ)+1=((N+1:ℕ):ℝ) by norm_num,hCount,mul_div_cancel_right₀ _ hK.ne']
  have hLog := tallPreliminary_log_coarse hR
    (show 0 ≤ 4*(t:ℝ) by linarith only [t.property.1])
    (show 4*(t:ℝ) ≤ 4 by linarith only [t.property.2])
  have hRoot : Real.sqrt (4*(t:ℝ)) ≤ 2 := by
    rw [← show Real.sqrt 4=(2:ℝ) by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    exact Real.sqrt_le_sqrt (by linarith only [t.property.2])
  have hPad : (k:ℝ)^(-D) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK₁ (by linarith only [hD])
  have hPowerRoot : Real.sqrt (L'^(3/2:ℝ))=L'^(3/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hLp.le]
    norm_num
  have hPowerBeta : (L'^(3/2:ℝ))^(2*β/3)=L'^β := by
    rw [← Real.rpow_mul hLp.le]
    congr 1
    ring
  have hAllowance : tallImprovedHolderAllowance k N L D β R S (4*(t:ℝ)) ≤ 35*R^2*L'^(7/8:ℝ) := by
    rw [tallImprovedHolderAllowance,if_pos hRank]
    apply (min_le_right ..).trans
    dsimp only [tallSecondHolderBound]
    rw [hRk,hPowerRoot,hPowerBeta,abs_of_nonneg (show 0 ≤ 4*(t:ℝ) by linarith only [t.property.1])]
    have hP₁ := Real.rpow_le_rpow_of_exponent_le hL' (by norm_num : (3/4:ℝ)≤7/8)
    have hP₂ := Real.rpow_le_rpow_of_exponent_le hL' hβ'
    have hP₀ : 1 ≤ L'^(7/8:ℝ) := Real.one_le_rpow hL' (by norm_num)
    have h₁ := mul_le_mul_of_nonneg_left hLog (Real.rpow_nonneg hLp.le (3/4))
    have h₂ := mul_le_mul hP₂ hRoot (Real.sqrt_nonneg _) (Real.rpow_nonneg hLp.le (7/8))
    have h₃ := mul_le_mul_of_nonneg_right hP₁ (show 0 ≤ 32*R by linarith only [hR])
    have hSum : L'^(3/4:ℝ)*(4*(t:ℝ))*(Real.log (R/(4*(t:ℝ))))^2+
        L'^β*Real.sqrt (4*(t:ℝ))+(k:ℝ)^(-D) ≤ (32*R+3)*L'^(7/8:ℝ) := by
      nlinarith only [h₁,h₂,h₃,hPad,hP₀]
    have hScaled := mul_le_mul_of_nonneg_left hSum (show 0 ≤ R by linarith only [hR])
    have hExtra := mul_nonneg (show 0 ≤ (3*R^2-3*R) by nlinarith only [hR,sq_nonneg (R-1)])
      (Real.rpow_nonneg hLp.le (7/8))
    nlinarith only [hScaled,hExtra]
  have hT₀ : tallBridgeUnitTime (-2)=unitTimeZero := by
    apply Subtype.ext
    rw [tallBridgeUnitTime_coe_of_mem (by norm_num)]
    norm_num [unitTimeZero]
  change |liftTallBlock k N (scaleBridgeFamily c p) j.val ((4*(t:ℝ)-2)*onScaleTime k)-
      liftTallBlock k N (scaleBridgeFamily c p) j.val ((-2)*onScaleTime k)| ≤ _ at h
  rw [liftTallBlock_scaled_unit_eval hk p c j t,liftTallBlock_eval hk,hT₀,
    show 4*(t:ℝ)-2-(-2)=4*(t:ℝ) by ring] at h
  change |c*p j t-c*p j unitTimeZero| ≤ _ at h
  rw [← mul_sub,abs_mul,abs_of_pos hc] at h
  have hBound := h.trans (mul_le_mul_of_nonneg_left hAllowance (sq_nonneg (onScaleTime k)))
  have hFinal := (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using hBound)
  exact hFinal.trans_eq (by ring)

end
end AggarwalHuang
