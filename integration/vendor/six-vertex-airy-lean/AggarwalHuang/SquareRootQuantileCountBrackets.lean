import AggarwalHuang.SquareRootQuantileCountSeparation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Mean and variance brackets in the paper's logarithmic rank windows
-/

namespace AggarwalHuang

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

theorem edgeQuantile_lower_countBracket {f Mean Var : ℝ → ℝ} (hf : Continuous f)
    {L E a b x N k ℓ Err V : ℝ} (ha : 0<a) (hb : 0<b)
    (h : ∀ y∈Icc L E,a*Real.sqrt (E-y)≤f y ∧ f y≤b*Real.sqrt (E-y))
    (hx : x∈Icc L E) (hN : 0<N) (hk : 0<k) (hℓ : 0≤ℓ)
    (hMass : (∫ y in x..E,f y)=k/N)
    (hLeft : L≤x-ℓ^17*k^(-(1/3:ℝ))/N^(2/3:ℝ))
    (hMean : ∀ y≥L,|Mean y-N*(∫ z in min y E..E,f z)|≤Err)
    (hVar : ∀ y,Var y≤V*ℓ^2)
    (hBudget : Err+(V+1)*ℓ^2≤edgeLeftCountSlope a b*ℓ^17) :
    let ε := ℓ^17*k^(-(1/3:ℝ))/N^(2/3:ℝ)
    k-1+Var (x-ε)+ℓ^2≤Mean (x-ε) := by
  intro ε
  have hε : 0≤ε := by unfold ε; positivity
  have hInc := edgeQuantile_left_countMass_increase hf ha hb h hx hN hk (pow_nonneg hℓ _) hMass hLeft
  rw [hMass] at hInc
  have hM := (abs_le.mp (hMean (x-ε) hLeft)).1
  rw [min_eq_left (by linarith only [hε,hx.2] : x-ε≤E)] at hM
  have hV := hVar (x-ε)
  have hKN : N*(k/N)=k := by field_simp
  nlinarith only [hInc,hM,hV,hBudget,hKN,sq_nonneg ℓ]

theorem edgeQuantile_upper_countBracket {f Mean Var : ℝ → ℝ} (hf : Continuous f)
    {L E a b x N k ℓ Err V : ℝ} (ha : 0<a) (hb : 0<b)
    (h : ∀ y∈Icc L E,a*Real.sqrt (E-y)≤f y ∧ f y≤b*Real.sqrt (E-y))
    (hx : x∈Icc L E) (hN : 0<N) (hk : 0<k) (hℓ : 1≤ℓ) (hkLarge : ℓ^6≤k)
    (hMass : (∫ y in x..E,f y)=k/N)
    (hMean : ∀ y≥L,|Mean y-N*(∫ z in min y E..E,f z)|≤Err)
    (hVar : ∀ y,Var y≤V*ℓ^2)
    (hBudget : Err+(V+1)*ℓ^2≤edgeCountWindowSlope a b*ℓ^6) :
    let ε := ℓ^17*k^(-(1/3:ℝ))/N^(2/3:ℝ)
    Mean (x+ε)+Var (x+ε)+ℓ^2≤k := by
  intro ε
  have hε : 0≤ε := by unfold ε; have h0 := zero_le_one.trans hℓ; positivity
  have hDec := edgeQuantile_right_countMass_decrease_logWindow hf ha hb h hx hN hk hℓ hkLarge hMass
  rw [hMass] at hDec
  have hM := (abs_le.mp (hMean (x+ε) (by linarith only [hx.1,hε]))).2
  have hV := hVar (x+ε)
  have hKN : N*(k/N)=k := by field_simp
  nlinarith only [hDec,hM,hV,hBudget,hKN]

theorem exists_logSix_countBudget {c Err V : ℝ} (hc : 0<c) :
    ∃ L₀ : ℝ,1≤L₀ ∧ ∀ ℓ≥L₀,Err+(V+1)*ℓ^2≤c*ℓ^6 := by
  let L₀ := max 1 ((|Err|+|V|+2)/c)
  refine ⟨L₀,le_max_left _ _,?_⟩
  intro ℓ hℓ
  have hOne : 1≤ℓ := (le_max_left _ _).trans hℓ
  have hL : (|Err|+|V|+2)/c≤ℓ := (le_max_right _ _).trans hℓ
  have hCoef : |Err|+|V|+2≤c*ℓ := by simpa only [mul_comm] using (div_le_iff₀ hc).mp hL
  have hL4 : ℓ≤ℓ^4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hOne (by norm_num : (1:ℕ)≤4)
  have hL2 : 1≤ℓ^2 := by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hOne 2
  have hCoef4 : |Err|+|V|+2≤c*ℓ^4 := hCoef.trans (mul_le_mul_of_nonneg_left hL4 hc.le)
  have hMul := mul_le_mul_of_nonneg_right hCoef4 (sq_nonneg ℓ)
  have hErr := mul_le_mul_of_nonneg_left hL2 (abs_nonneg Err)
  have hV := mul_le_mul_of_nonneg_right (le_abs_self V) (sq_nonneg ℓ)
  nlinarith only [hMul,hErr,hV,le_abs_self Err,sq_nonneg ℓ]

theorem eventually_edgeQuantile_countBudgets {a b Err V : ℝ} (ha : 0<a) (hb : 0<b) :
    ∀ᶠ n : ℕ in atTop,
      1≤Real.log (n:ℝ) ∧
      Err+(V+1)*(Real.log (n:ℝ))^2≤edgeLeftCountSlope a b*(Real.log (n:ℝ))^17 ∧
      Err+(V+1)*(Real.log (n:ℝ))^2≤edgeCountWindowSlope a b*(Real.log (n:ℝ))^6 := by
  obtain ⟨L₀,hL₀,hBudget⟩ := exists_logSix_countBudget (Err:=Err) (V:=V) (edgeCountWindowSlope_pos ha hb)
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLog.eventually_ge_atTop L₀] with n hn
  have hOne : 1≤Real.log (n:ℝ) := hL₀.trans hn
  refine ⟨hOne,?_,hBudget _ hn⟩
  have hPow : (Real.log (n:ℝ))^6≤(Real.log (n:ℝ))^17 := pow_le_pow_right₀ hOne (by norm_num : (6:ℕ)≤17)
  exact (hBudget _ hn).trans (mul_le_mul (min_le_left _ _) hPow
    (pow_nonneg (zero_le_one.trans hOne) _) (edgeCountSlopes_pos ha hb).1.le)

theorem tendsto_logSeventeen_div_twoThirdPower :
    Tendsto (fun n : ℕ => (Real.log (n:ℝ))^17/(n:ℝ)^(2/3:ℝ)) atTop (𝓝 0) := by
  have hLog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (17:ℝ) (2/3) (by norm_num)).comp hLog
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hN : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  change (Real.log (n:ℝ))^((17:ℕ):ℝ)*Real.exp (-(2/3:ℝ)*Real.log (n:ℝ))=
    (Real.log (n:ℝ))^17/(n:ℝ)^(2/3:ℝ)
  rw [Real.rpow_natCast,Real.rpow_def_of_pos hN]
  simp only [div_eq_mul_inv,←Real.exp_neg]
  congr 2
  ring

end
end AggarwalHuang
