import AggarwalHuang.ProfileMidrankCountMean
import AggarwalHuang.BridgeQuantileLogPadding
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tail growth from the classical-location upper bound

This is the deterministic quantile step used in (11.17). The first
ranks and the midpoint rounding have explicit finite-size costs.
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- A polynomial upper bound on the in-range mid-rank locations gives
polynomial growth of the upper tail, with an explicit first-rank error. -/
theorem tail_growth_of_midrank_upper_bounds
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} (_hn : 0 < n) (hk : 0 < k)
    (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    {a b R : ℝ} (hSupport : ν (Icc a b)ᶜ=0) (hR : 1 ≤ R) (m₀ : ℕ)
    (hUpper : ∀ j < n,m₀ ≤ j →
      upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ)) ≤
        R-R⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) :
    ∀ x : ℝ,x ≤ -1 → ν.real (Ici x) ≤
      ((m₀:ℝ)+2)/(k:ℝ)+(R*(R-x))^(3/2:ℝ) := by
  intro x hx
  let T := ν.real (Ici x)
  let F := (R*(R-x))^(3/2:ℝ)
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hRPos : 0 < R := zero_lt_one.trans_le hR
  have hT : 0 ≤ T := measureReal_nonneg
  have hTMass : T ≤ (n:ℝ)/(k:ℝ) :=
    (measureReal_mono (μ := ν) (subset_univ _)).trans_eq hMass
  have hTk : (k:ℝ)*T ≤ n := by
    have h := (le_div_iff₀ hK).mp hTMass
    simpa only [mul_comm] using h
  have hBaseF : 0 ≤ R*(R-x) := mul_nonneg hRPos.le (by linarith only [hx,hR])
  have hF : 0 ≤ F := Real.rpow_nonneg hBaseF _
  by_cases hSmall : (k:ℝ)*T < 1/2
  · apply (mul_le_mul_iff_left₀ hK).mp
    rw [add_mul,div_mul_cancel₀ _ hK.ne']
    have hFk : 0 ≤ F*(k:ℝ) := mul_nonneg hF hK.le
    change T*(k:ℝ) ≤ (m₀:ℝ)+2+F*(k:ℝ)
    nlinarith only [hSmall,hFk,Nat.cast_nonneg (α := ℝ) m₀]
  · have hArgument : 0 ≤ (k:ℝ)*T-1/2 := by linarith only [le_of_not_gt hSmall]
    let j := ⌊(k:ℝ)*T-1/2⌋₊
    have hFloor : (j:ℝ) ≤ (k:ℝ)*T-1/2 := Nat.floor_le hArgument
    have hFloorHi : (k:ℝ)*T-1/2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have hj : j < n := by
      have hCast : (j:ℝ) < n := by linarith only [hFloor,hTk]
      exact_mod_cast hCast
    by_cases hLow : m₀ ≤ j
    · have hJLevel : 0 < ((j:ℝ)+1/2)/(k:ℝ) := div_pos (by positivity) hK
      have hJMass : ((j:ℝ)+1/2)/(k:ℝ) ≤ ν.real univ := by
        rw [hMass]
        apply div_le_div_of_nonneg_right _ hK.le
        have hJN : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hj
        linarith only [hJN]
      have hLevels := upperTailQuantile_levels_of_compact_support hSupport hJLevel hJMass
      have hLevelAtX : ((j:ℝ)+1/2)/(k:ℝ) ≤ ν.real (Ici x) := by
        apply (div_le_iff₀ hK).mpr
        change (j:ℝ)+1/2 ≤ T*(k:ℝ)
        nlinarith only [hFloor]
      have hQ : x ≤ upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ)) :=
        le_csSup hLevels.2 hLevelAtX
      have hShape := hQ.trans (hUpper j hj hLow)
      have hBase : 0 ≤ ((j:ℝ)+1)/(k:ℝ) := by positivity
      have hDepth : (((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) ≤ R*(R-x) := by
        have hScaled := mul_le_mul_of_nonneg_left hShape hRPos.le
        rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hRPos.ne',one_mul] at hScaled
        nlinarith only [hScaled]
      have hInvert := Real.rpow_le_rpow (Real.rpow_nonneg hBase _) hDepth
        (show (0:ℝ) ≤ 3/2 by norm_num)
      rw [← Real.rpow_mul hBase,show (2/3:ℝ)*(3/2)=1 by norm_num,Real.rpow_one] at hInvert
      have hInvertScaled := (div_le_iff₀ hK).mp hInvert
      apply (mul_le_mul_iff_left₀ hK).mp
      rw [add_mul,div_mul_cancel₀ _ hK.ne']
      change T*(k:ℝ) ≤ (m₀:ℝ)+2+F*(k:ℝ)
      change (j:ℝ)+1 ≤ F*(k:ℝ) at hInvertScaled
      nlinarith only [hFloorHi,hInvertScaled,Nat.cast_nonneg (α := ℝ) m₀]
    · have hLowReal : (j:ℝ)+1 ≤ m₀ := by exact_mod_cast (show j+1 ≤ m₀ by omega)
      apply (mul_le_mul_iff_left₀ hK).mp
      rw [add_mul,div_mul_cancel₀ _ hK.ne']
      have hFk : 0 ≤ F*(k:ℝ) := mul_nonneg hF hK.le
      change T*(k:ℝ) ≤ (m₀:ℝ)+2+F*(k:ℝ)
      nlinarith only [hFloorHi,hLowReal,hFk]

/-- Once the first-rank cost is at most one, the preceding estimate has
exactly the tail-growth form used in Assumption 9.2. -/
theorem polynomial_tail_growth_of_midrank_upper_bounds
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    {a b R : ℝ} (hSupport : ν (Icc a b)ᶜ=0) (hR : 1 ≤ R) (m₀ : ℕ)
    (hRankCost : ((m₀:ℝ)+2)/(k:ℝ) ≤ 1)
    (hUpper : ∀ j < n,m₀ ≤ j →
      upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ)) ≤
        R-R⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) :
    ∀ x : ℝ,x ≤ -1 → ν.real (Ici x) ≤
      (1+(R*(R+1))^(3/2:ℝ))*|x|^(3/2:ℝ) := by
  intro x hx
  have hRPos : 0 < R := zero_lt_one.trans_le hR
  have hX : 1 ≤ |x| := by rw [abs_of_nonpos (by linarith only [hx])]; linarith only [hx]
  have hAbs : |x|= -x := abs_of_nonpos (by linarith only [hx])
  have hBase : 0 ≤ R*(R-x) := mul_nonneg hRPos.le (by linarith only [hx,hR])
  have hCompare : R*(R-x) ≤ (R*(R+1))*|x| := by
    rw [hAbs]
    have hProd := mul_nonneg hRPos.le (show 0 ≤ -x-1 by linarith only [hx])
    have hProdScaled := mul_nonneg hRPos.le hProd
    nlinarith only [hProdScaled]
  have hPow := Real.rpow_le_rpow hBase hCompare (show (0:ℝ) ≤ 3/2 by norm_num)
  rw [Real.mul_rpow (mul_nonneg hRPos.le (by linarith only [hR])) (abs_nonneg x)] at hPow
  have hPowOne : 1 ≤ |x|^(3/2:ℝ) := Real.one_le_rpow hX (by norm_num)
  have hSmall := hRankCost.trans hPowOne
  have hTail := tail_growth_of_midrank_upper_bounds hn hk hMass hSupport hR m₀ hUpper x hx
  exact hTail.trans ((add_le_add hSmall hPow).trans_eq (by ring))

/-- The first controlled classical location bounds the upper tail at
`R`, including when the first-rank cutoff exceeds the particle count. -/
theorem top_tail_le_of_midrank_upper_bounds
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} (_hn : 0 < n) (hk : 0 < k)
    (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    {a b R : ℝ} (hSupport : ν (Icc a b)ᶜ=0) (hR : 0 < R) (m₀ : ℕ)
    (hUpper : ∀ j < n,m₀ ≤ j →
      upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ)) ≤
        R-R⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ)) :
    ν.real (Ici R) ≤ ((m₀:ℝ)+1/2)/(k:ℝ) := by
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases hRange : m₀ < n
  · have hLevelPos : 0 < ((m₀:ℝ)+1/2)/(k:ℝ) := div_pos (by positivity) hK
    have hLevelMass : ((m₀:ℝ)+1/2)/(k:ℝ) ≤ ν.real univ := by
      rw [hMass]
      have hmN : (m₀:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hRange
      exact div_le_div_of_nonneg_right (by linarith only [hmN]) hK.le
    have hLevels := upperTailQuantile_levels_of_compact_support hSupport hLevelPos hLevelMass
    have hPositive : 0 < R⁻¹*(((m₀:ℝ)+1)/(k:ℝ))^(2/3:ℝ) := by positivity
    have hQLt := (hUpper m₀ hRange le_rfl).trans_lt (sub_lt_self _ hPositive)
    by_contra! hTail
    have hQGe : R ≤ upperTailQuantile (fun s => ν.real (Ici s)) (((m₀:ℝ)+1/2)/(k:ℝ)) :=
      le_csSup hLevels.2 hTail.le
    exact (hQGe.trans_lt hQLt).false
  · have hRange' : (n:ℝ) ≤ m₀ := by exact_mod_cast le_of_not_gt hRange
    exact ((measureReal_mono (μ := ν) (subset_univ _)).trans_eq hMass).trans
      (div_le_div_of_nonneg_right (by linarith only [hRange']) hK.le)

/-- The classical-location version of the two tail estimates. -/
theorem tail_bounds_of_classical_upper_bounds
    {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hMass : ν.real univ=(n:ℝ)/(k:ℝ))
    {a b R : ℝ} (hSupport : ν (Icc a b)ᶜ=0) (hR : 1 ≤ R) (m₀ : ℕ)
    (hRankCost : ((m₀:ℝ)+2)/(k:ℝ) ≤ 1)
    (hUpper : ∀ j : ℤ,(m₀:ℤ)+1 ≤ j → j ≤ n →
      finiteClassicalLocation ν n j ≤ ((R-R⁻¹*((j:ℝ)/(k:ℝ))^(2/3:ℝ):ℝ):EReal)) :
    (∀ x : ℝ,x ≤ -1 → ν.real (Ici x) ≤
      (1+(R*(R+1))^(3/2:ℝ))*|x|^(3/2:ℝ)) ∧
    ν.real (Ici R) ≤ ((m₀:ℝ)+1/2)/(k:ℝ) := by
  have hNatUpper (j : ℕ) (hj : j < n) (hm : m₀ ≤ j) :
      upperTailQuantile (fun s => ν.real (Ici s)) (((j:ℝ)+1/2)/(k:ℝ)) ≤
        R-R⁻¹*(((j:ℝ)+1)/(k:ℝ))^(2/3:ℝ) := by
    have h := hUpper ((j:ℤ)+1) (by omega) (by omega)
    rw [finiteClassicalLocation_nat_midrank hn hk hMass j hj] at h
    simpa only [EReal.coe_le_coe_iff,Int.cast_add,Int.cast_natCast,Int.cast_one] using h
  exact ⟨polynomial_tail_growth_of_midrank_upper_bounds hn hk hMass hSupport hR m₀ hRankCost hNatUpper,
    top_tail_le_of_midrank_upper_bounds hn hk hMass hSupport (zero_lt_one.trans_le hR) m₀ hNatUpper⟩

/-- The original logarithmic first-rank cutoff has negligible mass,
uniformly over polynomial particle counts. -/
theorem eventually_logSixthRankCost_le_one {D : ℝ} (hD : 0 < D) :
    ∀ᶠ k : ℕ in Filter.atTop,4 ≤ k ∧ ∀ n : ℕ,k ≤ n → (n:ℝ) ≤ (k:ℝ)^D →
      ((⌊Real.log (n:ℝ)^6⌋₊:ℝ)+2)/(k:ℝ) ≤ 1 := by
  have hGrowth := eventually_mul_logPow_le_sqrt 6 (show 0 < D^6 by positivity)
  filter_upwards [hGrowth,Filter.eventually_ge_atTop (4:ℕ)] with k hkGrow hkFour
  refine ⟨hkFour,?_⟩
  intro n hkn hn
  have hkReal : (4:ℝ) ≤ k := by exact_mod_cast hkFour
  have hkPos : 0 < (k:ℝ) := by linarith only [hkReal]
  have hnPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hLogN : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hLog : Real.log (n:ℝ) ≤ D*Real.log (k:ℝ) := by
    simpa only [Real.log_rpow hkPos] using Real.log_le_log hnPos hn
  have hPow : Real.log (n:ℝ)^6 ≤ D^6*Real.log (k:ℝ)^6 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hLogN hLog 6
  have hFloor : (⌊Real.log (n:ℝ)^6⌋₊:ℝ) ≤ Real.log (n:ℝ)^6 := Nat.floor_le (by positivity)
  have hRoot := Real.sq_sqrt hkPos.le
  have hRootNon := Real.sqrt_nonneg (k:ℝ)
  have hRootTwo : 2 ≤ Real.sqrt (k:ℝ) := by nlinarith only [hkReal,hRoot,hRootNon]
  have hProduct : 0 ≤ (Real.sqrt (k:ℝ)-2)*(Real.sqrt (k:ℝ)+1) :=
    mul_nonneg (sub_nonneg.mpr hRootTwo) (by positivity)
  apply (div_le_one hkPos).mpr
  nlinarith only [hFloor,hPow,hkGrow,hProduct,hRoot]

end
end AggarwalHuang
