import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Error budgets for the random profiles of Proposition 11.2

The cutoff is uniform over the interval aspect, base rank and every
height exponent at least three. The probability estimate has its own
fixed positive prefactor and Gaussian logarithmic decay coefficient.
-/

namespace AggarwalHuang

open Filter

noncomputable section

/-- The density cost of the height tolerance is at most one once the
particle count exceeds the square of the fixed density constant. -/
theorem randomProfile_height_error_le_one
    {n k : ℕ} {R L Dheight : ℝ} (hn : 1 ≤ n) (hk : k ≤ n)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hLn : L ≤ (n:ℝ))
    (hRn : R^2 ≤ (n:ℝ)) (hDheight : 3 ≤ Dheight) :
    (k:ℝ)*(R*(max 1 (-(-R*L)))^(3/4:ℝ))*(n:ℝ)^(-Dheight) ≤ 1 := by
  have hnOne : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : 0 < (n:ℝ) := zero_lt_one.trans_le hnOne
  have hRNon : 0 ≤ R := zero_le_one.trans hR
  have hRL : 1 ≤ R*L := one_le_mul_of_one_le_of_one_le hR hL
  have hArg : max 1 (-(-R*L))=R*L := by rw [neg_mul,neg_neg,max_eq_right hRL]
  have hPow : (R*L)^(3/4:ℝ) ≤ R*L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hRL (by norm_num : (3/4:ℝ) ≤ 1)
  have hCap : R*(max 1 (-(-R*L)))^(3/4:ℝ) ≤ R^2*(n:ℝ) := by
    rw [hArg]
    calc
      _ ≤ R*(R*L) := mul_le_mul_of_nonneg_left hPow hRNon
      _ = R^2*L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLn (sq_nonneg R)
  have hDelta : (n:ℝ)^(-Dheight) ≤ (n:ℝ)^(-(3:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hnOne (neg_le_neg hDheight)
  have hHeight : (k:ℝ)*(R*(max 1 (-(-R*L)))^(3/4:ℝ)) ≤ R^2*(n:ℝ)^2 := by
    calc
      _ ≤ (n:ℝ)*(R^2*(n:ℝ)) := mul_le_mul (by exact_mod_cast hk) hCap
        (by positivity) (Nat.cast_nonneg n)
      _ = _ := by ring
  have hPower : (n:ℝ)^2*(n:ℝ)^(-(3:ℝ))=(n:ℝ)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg n),show (3:ℝ)=((3:ℕ):ℝ) from rfl,Real.rpow_natCast]
    field_simp
  calc
    _ ≤ (R^2*(n:ℝ)^2)*(n:ℝ)^(-(3:ℝ)) := mul_le_mul hHeight hDelta
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by positivity)
    _ = R^2*(n:ℝ)⁻¹ := by rw [mul_assoc,hPower]
    _ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one hnPos).mpr hRn

/-- The rank padding and height tolerance fit the literal count error
budget, uniformly in every height exponent at least three. -/
theorem eventually_randomProfileErrorBudget {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ n : ℕ in atTop,2 ≤ n ∧ ∀ k : ℕ,k ≤ n → ∀ L : ℝ,1 ≤ L → L ≤ (n:ℝ) →
      ∀ Dheight : ℝ,3 ≤ Dheight →
      let a := -R*L
      let δ := (n:ℝ)^(-Dheight)
      let padding := ⌈Real.log (n:ℝ)^6⌉₊
      (padding:ℝ)+1/2+(k:ℝ)*(R*(max 1 (-a))^(3/4:ℝ))*δ ≤
        2*Real.log (n:ℝ)^6 := by
  have hCast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLogAt := Real.tendsto_log_atTop.comp hCast
  filter_upwards [hCast.eventually_ge_atTop (R^2),hLogAt.eventually_ge_atTop 2,
    eventually_ge_atTop (2:ℕ)] with n hnR hnLog hn₂
  refine ⟨hn₂,?_⟩
  intro k hk L hL hLn Dheight hDheight a δ padding
  have hHeight := randomProfile_height_error_le_one (show 1 ≤ n by omega) hk hR hL hLn hnR hDheight
  have hPow : 3 ≤ Real.log (n:ℝ)^6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hnLog 6
    norm_num at h
    linarith only [h]
  have hCeil : (padding:ℝ) ≤ Real.log (n:ℝ)^6+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log (n:ℝ)^6)).le
  change (padding:ℝ)+1/2+(k:ℝ)*(R*(max 1 (-(-R*L)))^(3/4:ℝ))*(n:ℝ)^(-Dheight) ≤ _
  linarith only [hHeight,hCeil,hPow]

/-- The bad-event contribution at the paper's Gaussian logarithmic rate
is eventually smaller than its count-mean error allowance. -/
theorem eventually_randomProfile_badEvent_budget {M c : ℝ} (hM : 0 < M) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*M*Real.exp (-c*Real.log (n:ℝ)^2) ≤ Real.log (n:ℝ)^6 := by
  have hLogAt : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLogAt.eventually_ge_atTop (max 1 (max (2/c) (Real.log M))),
    eventually_ge_atTop (1:ℕ)] with n hn hn₁
  let ℓ := Real.log (n:ℝ)
  have hℓ : 1 ≤ ℓ := (le_max_left _ _).trans hn
  have hℓNon : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hThreshold : 2/c ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hLogM : Real.log M ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hTwo : 2 ≤ c*ℓ := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hThreshold
  have hTwoMul := mul_le_mul_of_nonneg_right hTwo hℓNon
  have hExponent : ℓ+Real.log M-c*ℓ^2 ≤ 0 := by nlinarith only [hLogM,hTwoMul]
  have hnPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  calc
    _ = Real.exp (ℓ+Real.log M-c*ℓ^2) := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log hnPos,Real.exp_log hM]
      simp only [ℓ,neg_mul]
    _ ≤ 1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hExponent
    _ ≤ _ := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hℓ 6

/-- One cutoff verifies both error budgets for the fixed density and
probability constants in the original random-profile statement. -/
theorem exists_randomProfileErrorBudget_cutoff {R M c : ℝ}
    (hR : 1 ≤ R) (hM : 0 < M) (hc : 0 < c) :
    ∃ N : ℕ,2 ≤ N ∧ ∀ n : ℕ,N ≤ n →
      (∀ k : ℕ,k ≤ n → ∀ L : ℝ,1 ≤ L → L ≤ (n:ℝ) →
        ∀ Dheight : ℝ,3 ≤ Dheight →
        let a := -R*L
        let δ := (n:ℝ)^(-Dheight)
        let padding := ⌈Real.log (n:ℝ)^6⌉₊
        (padding:ℝ)+1/2+(k:ℝ)*(R*(max 1 (-a))^(3/4:ℝ))*δ ≤
          2*Real.log (n:ℝ)^6) ∧
      (n:ℝ)*M*Real.exp (-c*Real.log (n:ℝ)^2) ≤ Real.log (n:ℝ)^6 := by
  have hBoth : ∀ᶠ n : ℕ in atTop,
      (2 ≤ n ∧ ∀ k : ℕ,k ≤ n → ∀ L : ℝ,1 ≤ L → L ≤ (n:ℝ) →
        ∀ Dheight : ℝ,3 ≤ Dheight →
        let a := -R*L
        let δ := (n:ℝ)^(-Dheight)
        let padding := ⌈Real.log (n:ℝ)^6⌉₊
        (padding:ℝ)+1/2+(k:ℝ)*(R*(max 1 (-a))^(3/4:ℝ))*δ ≤
          2*Real.log (n:ℝ)^6) ∧
      (n:ℝ)*M*Real.exp (-c*Real.log (n:ℝ)^2) ≤ Real.log (n:ℝ)^6 :=
    (eventually_randomProfileErrorBudget hR).and (eventually_randomProfile_badEvent_budget hM hc)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hBoth
  refine ⟨max 2 N,le_max_left _ _,?_⟩
  intro n hn
  exact ⟨(hN n ((le_max_right _ _).trans hn)).1.2,(hN n ((le_max_right _ _).trans hn)).2⟩

end
end AggarwalHuang
