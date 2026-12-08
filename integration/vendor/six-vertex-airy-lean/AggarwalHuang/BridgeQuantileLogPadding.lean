import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic padding for bridge quantile bands

The cutoff depends only on the fixed polynomial aspect exponent and
the padding constant. The size of the rank-dependent interval remains
uniform over every bridge rank and every permitted particle count.
-/

namespace AggarwalHuang

open Filter

noncomputable section

/-- Any fixed multiple of a power of the logarithm is eventually below
the square root of the integer scale. -/
theorem eventually_mul_logPow_le_sqrt (p : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ k : ℕ in atTop,A*Real.log (k:ℝ)^p ≤ Real.sqrt (k:ℝ) := by
  have hCast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hAsym := hCast.eventually
    ((isLittleO_log_rpow_rpow_atTop (s := (1/2:ℝ)) (p:ℝ) (by norm_num)).bound
      (inv_pos.mpr hA))
  filter_upwards [hAsym,eventually_ge_atTop (1:ℕ)] with k hk hk₁
  have hkOne : (1:ℝ) ≤ k := by exact_mod_cast hk₁
  change ‖Real.log (k:ℝ)^(p:ℝ)‖ ≤ A⁻¹*‖(k:ℝ)^(1/2:ℝ)‖ at hk
  rw [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hkOne) p),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _),
    ← Real.sqrt_eq_rpow] at hk
  have h := mul_le_mul_of_nonneg_left hk hA.le
  simpa only [← mul_assoc,mul_inv_cancel₀ hA.ne',one_mul] using h

/-- The ceiling padding used in the rank bands satisfies both its upper
rank budget and the count-mean error budget, uniformly for polynomial
particle counts. -/
theorem eventually_bridgeQuantileLogPadding {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∀ᶠ k : ℕ in atTop,2 ≤ k ∧ ∀ n : ℕ,k ≤ n → (n:ℝ) ≤ (k:ℝ)^D →
      ∀ i : Fin n,
        let J := max ((i.val:ℝ)+1) (k:ℝ)
        let ℓ := Real.log (n:ℝ)
        let d := ⌈C*ℓ*Real.sqrt J⌉₊
        (d:ℝ) ≤ J ∧ 3*ℓ^6 ≤ (d:ℝ)/2 ∧ C*ℓ*Real.sqrt J ≤ d := by
  have hUpper := eventually_mul_logPow_le_sqrt 1 (show 0 < 2*C*D by positivity)
  have hLower := eventually_mul_logPow_le_sqrt 5 (show 0 < 6*D^5/C by positivity)
  filter_upwards [hUpper,hLower,eventually_ge_atTop (2:ℕ)] with k hkUpper hkLower hk₂
  refine ⟨hk₂,?_⟩
  intro n hkn hn i J ℓ d
  have hkOne : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkPos : 0 < (k:ℝ) := zero_lt_one.trans_le hkOne
  have hnOne : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : 0 < (n:ℝ) := zero_lt_one.trans_le hnOne
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hnOne
  have hLogK : 0 ≤ Real.log (k:ℝ) := Real.log_nonneg hkOne
  have hLog : ℓ ≤ D*Real.log (k:ℝ) := by
    simpa only [Real.log_rpow hkPos] using Real.log_le_log hnPos hn
  have hKJ : (k:ℝ) ≤ J := le_max_right _ _
  have hJ : 2 ≤ J := (show (2:ℝ) ≤ k by exact_mod_cast hk₂).trans hKJ
  have hSqrt : Real.sqrt (k:ℝ) ≤ Real.sqrt J := Real.sqrt_le_sqrt hKJ
  have hSq : (Real.sqrt J)^2=J := Real.sq_sqrt (by linarith only [hJ])
  have hHalf : C*ℓ ≤ Real.sqrt J/2 := by
    have hLog' := mul_le_mul_of_nonneg_left hLog hC.le
    simp only [pow_one] at hkUpper
    nlinarith only [hLog',hkUpper,hSqrt]
  have hBaseNon : 0 ≤ C*ℓ*Real.sqrt J := by positivity
  have hBaseUpper : C*ℓ*Real.sqrt J ≤ J/2 := by
    have h := mul_le_mul_of_nonneg_right hHalf (Real.sqrt_nonneg J)
    nlinarith only [h,hSq]
  have hCeil : (d:ℝ) ≤ C*ℓ*Real.sqrt J+1 := (Nat.ceil_lt_add_one hBaseNon).le
  have hDUpper : (d:ℝ) ≤ J := by linarith only [hBaseUpper,hCeil,hJ]
  have hDLower : C*ℓ*Real.sqrt J ≤ d := Nat.le_ceil _
  have hLogPow : ℓ^5 ≤ D^5*Real.log (k:ℝ)^5 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hℓ hLog 5
  have hLowerScaled := mul_le_mul_of_nonneg_left hkLower hC.le
  have hCancel : C*((6*D^5/C)*Real.log (k:ℝ)^5)=6*D^5*Real.log (k:ℝ)^5 := by
    field_simp
  rw [hCancel] at hLowerScaled
  have hPowRoot : 6*ℓ^5 ≤ C*Real.sqrt J := by
    have hSqrt' := mul_le_mul_of_nonneg_left hSqrt hC.le
    linarith only [hLogPow,hLowerScaled,hSqrt']
  have hError : 3*ℓ^6 ≤ (d:ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_left hPowRoot hℓ
    nlinarith only [h,hDLower]
  exact ⟨hDUpper,hError,hDLower⟩

/-- The finite union factor in the rank-band estimate is absorbed into
half of its Gaussian logarithmic exponent. -/
theorem eventually_bridgeQuantileLogFailure {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      2*(n:ℝ)*Real.exp (-C^2*Real.log (n:ℝ)^2/48) ≤
        Real.exp (-(C^2/96)*Real.log (n:ℝ)^2) := by
  let q := C^2/96
  have hq : 0 < q := by dsimp only [q]; positivity
  have hLogAt : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLogAt.eventually_ge_atTop (max 1 (2/q)),eventually_ge_atTop (1:ℕ)]
    with n hn hk
  let L := Real.log (n:ℝ)
  have hnPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hL : 1 ≤ L := (le_max_left _ _).trans hn
  have hTwo : 2 ≤ q*L := by
    simpa only [L,mul_comm] using (div_le_iff₀ hq).mp ((le_max_right _ _).trans hn)
  have hTwoMul := mul_le_mul_of_nonneg_right hTwo (zero_le_one.trans hL)
  have hLogTwo : Real.log 2 ≤ (1:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at h
    exact h
  have hExponent : Real.log 2+L-C^2*L^2/48 ≤ -(C^2/96)*L^2 := by
    dsimp only [q] at hTwoMul
    nlinarith only [hTwoMul,hL,hLogTwo]
  calc
    _ = Real.exp (Real.log 2+L-C^2*L^2/48) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2),
        Real.exp_log hnPos]
      simp only [L,neg_mul,neg_div]
    _ ≤ _ := Real.exp_le_exp.mpr hExponent

/-- A single cutoff supplies the rounded padding estimates and the final
failure probability for every admissible polynomial particle count. -/
theorem exists_bridgeQuantileLogPadding_cutoff {D C : ℝ} (hD : 0 < D) (hC : 0 < C) :
    ∃ K : ℕ,2 ≤ K ∧ ∀ k : ℕ,K ≤ k → ∀ n : ℕ,k ≤ n → (n:ℝ) ≤ (k:ℝ)^D →
      2 ≤ n ∧
      (∀ i : Fin n,
        let J := max ((i.val:ℝ)+1) (k:ℝ)
        let ℓ := Real.log (n:ℝ)
        let d := ⌈C*ℓ*Real.sqrt J⌉₊
        (d:ℝ) ≤ J ∧ 3*ℓ^6 ≤ (d:ℝ)/2 ∧ C*ℓ*Real.sqrt J ≤ d) ∧
      2*(n:ℝ)*Real.exp (-C^2*Real.log (n:ℝ)^2/48) ≤
        Real.exp (-(C^2/96)*Real.log (n:ℝ)^2) := by
  obtain ⟨K₁,hK₁⟩ := eventually_atTop.mp (eventually_bridgeQuantileLogPadding hD hC)
  obtain ⟨K₂,hK₂⟩ := eventually_atTop.mp (eventually_bridgeQuantileLogFailure hC)
  let K := max 2 (max K₁ K₂)
  have hKTwo : 2 ≤ K := le_max_left _ _
  have hKOne : K₁ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKOther : K₂ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hKTwo,?_⟩
  intro k hk n hkn hn
  exact ⟨hKTwo.trans (hk.trans hkn),(hK₁ k (hKOne.trans hk)).2 n hkn hn,
    hK₂ n (hKOther.trans (hk.trans hkn))⟩

end
end AggarwalHuang
