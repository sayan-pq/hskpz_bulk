import AggarwalHuang.FreeBridgeScaledRandomSource

/-!
# The normalized source interval from the paper's bridge endpoints

The lower endpoint profile and the relation `n/k=L^(3/2)` place
every normalized endpoint above `-2*B*L`.  A nonpositive top endpoint
then gives the interval used for the actual random source.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

theorem normalized_rank_rpow_le_aspect {m k : ℕ} (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L)
    (hAspect : ((m+1:ℕ):ℝ)/(k:ℝ)=L^(3/2:ℝ)) (i : Fin (m+1)) :
    (((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ L := by
  have hRatio : ((i.val:ℝ)+1)/(k:ℝ) ≤ ((m+1:ℕ):ℝ)/(k:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt i.isLt) (Nat.cast_nonneg k)
  have hPower := Real.rpow_le_rpow (by positivity : 0 ≤ ((i.val:ℝ)+1)/(k:ℝ))
    hRatio (by norm_num : (0:ℝ) ≤ 2/3)
  rw [hAspect,←Real.rpow_mul hL,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one] at hPower
  exact hPower

theorem normalized_bridgeEndpoint_mem_source_interval {m k : ℕ} (hk : 0 < k)
    {B L scale : ℝ} (hB : 0 ≤ B) (hL : 1 ≤ L) (hScale : 0 ≤ scale)
    (hAspect : ((m+1:ℕ):ℝ)/(k:ℝ)=L^(3/2:ℝ))
    (x : Fin (m+1) → ℝ) (hx : Antitone x)
    (hLower : ∀ i,-B-B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ scale*x i)
    (hTop : scale*x 0 ≤ 0) :
    ∀ i,scale*x i ∈ Icc (-4*B*L) 0 := by
  intro i
  have hRank := normalized_rank_rpow_le_aspect hk (zero_le_one.trans hL) hAspect i
  have hScaleTop : scale*x i ≤ scale*x 0 := mul_le_mul_of_nonneg_left (hx (Fin.zero_le i)) hScale
  have hBL : B ≤ B*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hB
  have hBRank : B*(((i.val:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ B*L :=
    mul_le_mul_of_nonneg_left hRank hB
  constructor
  · nlinarith only [hLower i,hBL,hBRank,mul_nonneg hB (zero_le_one.trans hL)]
  · exact hScaleTop.trans hTop

end
end AggarwalHuang
