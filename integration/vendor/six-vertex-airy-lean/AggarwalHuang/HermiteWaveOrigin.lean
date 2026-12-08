import AggarwalHuang.HermiteWaveEnergy
import Mathlib.Analysis.Real.Pi.Wallis

/-!
# Quantitative normalization of the Hermite energy at the origin
-/

namespace AggarwalHuang

open Polynomial
open scoped Nat

noncomputable section

private def centralRatio (k : ℕ) : ℝ :=
  ((2*k).factorial:ℝ)/(4^k*(k.factorial:ℝ)^2)

private theorem centralRatio_pos (k : ℕ) : 0 < centralRatio k := by
  unfold centralRatio
  positivity

theorem eval_realHermite_zero_odd (k : ℕ) : (realHermite (2*k+1)).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero,realHermite,coeff_map]
  have h : Odd (2*k+1+0) := ⟨k,by omega⟩
  rw [coeff_hermite_of_odd_add h,map_zero]

private theorem eval_realHermite_zero_even (k : ℕ) :
    (realHermite (2*k)).eval 0 = (-1:ℝ)^k*((2*k-1)‼:ℝ) := by
  rw [← coeff_zero_eq_eval_zero,realHermite,coeff_map]
  have h := coeff_hermite_explicit k 0
  simpa only [Nat.add_zero, Nat.choose_zero_right,Int.cast_ofNat,Int.cast_pow,Int.cast_neg,
    Int.cast_one,Int.cast_natCast,Nat.cast_one,mul_one,Int.cast_mul,Int.coe_castRingHom] using
    congrArg (fun z : ℤ => (z:ℝ)) h

private theorem factorial_even_eq (k : ℕ) :
    ((2*k).factorial:ℝ) = (2:ℝ)^k*(k.factorial:ℝ)*((2*k-1)‼:ℝ) := by
  have h : (2*k).factorial = (2*k)‼*(2*k-1)‼ := by
    by_cases hk : k = 0
    · simp [hk]
    · have hP : (2*k-1)+1 = 2*k := by omega
      simpa only [hP] using Nat.factorial_eq_mul_doubleFactorial (2*k-1)
  rw [h,Nat.doubleFactorial_two_mul]
  push_cast
  ring

private theorem gaussianHermite_zero_even_sq (k : ℕ) :
    gaussianHermite (2*k) 0 ^ 2 = centralRatio k := by
  rw [gaussianHermite,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),eval_realHermite_zero_even,centralRatio,
    mul_pow,← pow_mul, Nat.mul_comm k 2,pow_mul,show (-1:ℝ)^2 = 1 by norm_num,one_pow,one_mul,
    factorial_even_eq]
  have hD : (((2*k-1)‼:ℕ):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.doubleFactorial_pos (2*k-1)).ne'
  have hF : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [show (4:ℝ)^k = ((2:ℝ)^k)^2 by rw [← pow_mul,Nat.mul_comm k 2,pow_mul]; norm_num]
  field_simp

private theorem gaussianHermite_zero_odd (k : ℕ) : gaussianHermite (2*k+1) 0 = 0 := by
  simp only [gaussianHermite,eval_realHermite_zero_odd,zero_div]

private theorem hermiteWaveScale_zero_sq : hermiteWaveScale 0 ^ 2 = (Real.sqrt (2*Real.pi))⁻¹ := by
  rw [hermiteWaveScale_sq]
  simp [ProbabilityTheory.gaussianPDFReal]

private theorem hermiteWave_zero_even_sq (k : ℕ) :
    hermiteWave (2*k) 0 ^ 2 = (Real.sqrt (2*Real.pi))⁻¹*centralRatio k := by
  rw [hermiteWave,mul_pow,hermiteWaveScale_zero_sq,gaussianHermite_zero_even_sq]

private theorem hermiteWave_zero_odd (k : ℕ) : hermiteWave (2*k+1) 0 = 0 := by
  simp only [hermiteWave,gaussianHermite_zero_odd,mul_zero]

private theorem hermiteWave_deriv_zero_even (k : ℕ) : deriv (hermiteWave (2*k)) 0 = 0 := by
  rw [(hasDerivAt_hermiteWave (2*k) 0).deriv]
  rcases k with _ | k
  · simp [realHermite,Polynomial.hermite_zero]
  · have h : 2*(k+1)=2*k+1+1 := by omega
    rw [h,derivative_realHermite_succ,eval_mul,eval_C,eval_realHermite_zero_odd]
    simp

private theorem hermiteWave_deriv_zero_odd_sq (k : ℕ) :
    deriv (hermiteWave (2*k+1)) 0 ^ 2 = (2*(k:ℝ)+1)*(Real.sqrt (2*Real.pi))⁻¹*centralRatio k := by
  have hE := hermiteWave_zero_even_sq k
  unfold hermiteWave gaussianHermite at hE
  rw [mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hE
  rw [(hasDerivAt_hermiteWave (2*k+1) 0).deriv,derivative_realHermite_succ,eval_mul,eval_C]
  simp only [zero_div,zero_mul,sub_zero,div_pow,mul_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg (2*k+1).factorial),Nat.factorial_succ (n := 2*k)]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw [mul_assoc (2*(k:ℝ)+1),← hE]
  have hF : (((2*k).factorial:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*k)
  have hN : (2:ℝ)*(k:ℝ)+1 ≠ 0 := by positivity
  field_simp

private theorem hermiteWaveEnergy_zero_even (k : ℕ) :
    hermiteWaveEnergy (2*k) 0 =
      Real.sqrt (2*(k:ℝ)+1/2)*(Real.sqrt (2*Real.pi))⁻¹*centralRatio k := by
  unfold hermiteWaveEnergy hermiteWaveCorrectedDerivative hermiteWaveLogCorrection hermiteWaveFrequencySq
  rw [hermiteWave_deriv_zero_even,hermiteWave_zero_even_sq]
  simp only [neg_zero,zero_div,zero_mul,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,sub_zero,
    Nat.cast_mul,Nat.cast_ofNat]
  let p := (2:ℝ)*(k:ℝ)+1/2
  have hp : 0 < p := by unfold p; positivity
  change p*((Real.sqrt (2*Real.pi))⁻¹*centralRatio k)/Real.sqrt p =
    Real.sqrt p*(Real.sqrt (2*Real.pi))⁻¹*centralRatio k
  have hp' : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  apply (div_eq_iff hp').mpr
  calc
    _ = (Real.sqrt p)^2*((Real.sqrt (2*Real.pi))⁻¹*centralRatio k) := by rw [Real.sq_sqrt hp.le]
    _ = _ := by ring

private theorem hermiteWaveEnergy_zero_odd (k : ℕ) :
    hermiteWaveEnergy (2*k+1) 0 =
      ((2*(k:ℝ)+1)/Real.sqrt (2*(k:ℝ)+1+1/2))*(Real.sqrt (2*Real.pi))⁻¹*centralRatio k := by
  unfold hermiteWaveEnergy hermiteWaveCorrectedDerivative hermiteWaveLogCorrection hermiteWaveFrequencySq
  simp only [hermiteWave_zero_odd,mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,hermiteWave_deriv_zero_odd_sq]
  ring

private theorem centralRatio_sq_wallis (k : ℕ) :
    Real.Wallis.W k = 1/(centralRatio k^2*(2*(k:ℝ)+1)) := by
  rw [Real.Wallis.W_eq_factorial_ratio, centralRatio,div_pow]
  have hF : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hL : (((2*k).factorial:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*k)
  have hK : 2*(k:ℝ)+1 ≠ 0 := by positivity
  rw [show (2:ℝ)^(4*k) = ((4:ℝ)^k)^2 by
    calc
      _ = ((2:ℝ)^4)^k := pow_mul _ _ _
      _ = ((4:ℝ)^2)^k := by congr 1; norm_num
      _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2 k]]
  field_simp

private theorem centralRatio_sq_bounds (k : ℕ) :
    2/(Real.pi*(2*(k:ℝ)+1)) ≤ centralRatio k^2 ∧
      centralRatio k^2 ≤ 2*(2*(k:ℝ)+2)/(Real.pi*(2*(k:ℝ)+1)^2) := by
  let b := centralRatio k^2
  let n := (2:ℝ)*(k:ℝ)+1
  have hb : 0 < b := pow_pos (centralRatio_pos _) _
  have hn : 0 < n := by unfold n; positivity
  have hn₁ : 0 < n+1 := add_pos hn zero_lt_one
  have hUp : 1/(b*n) ≤ Real.pi/2 := by rw [← centralRatio_sq_wallis]; exact Real.Wallis.W_le _
  have hLo : n/(n+1)*(Real.pi/2) ≤ 1/(b*n) := by
    rw [← centralRatio_sq_wallis]
    simpa only [n,add_assoc,one_add_one_eq_two] using Real.Wallis.le_W k
  rw [show 2*(k:ℝ)+2 = n+1 by unfold n; ring]
  change 2/(Real.pi*n) ≤ b ∧ b ≤ 2*(n+1)/(Real.pi*n^2)
  have hUp' := (div_le_iff₀ (mul_pos hb hn)).mp hUp
  have hLo' := (le_div_iff₀ (mul_pos hb hn)).mp hLo
  have hLo'' := (div_le_iff₀ hn₁).mp
    (show n*(Real.pi/2)*(b*n)/(n+1) ≤ 1 by
      calc
        _ = n/(n+1)*(Real.pi/2)*(b*n) := by ring
        _ ≤ 1 := hLo')
  exact ⟨(div_le_iff₀ (mul_pos Real.pi_pos hn)).mpr (by nlinarith only [hUp']),
    (le_div_iff₀ (mul_pos Real.pi_pos (pow_pos hn 2))).mpr (by nlinarith only [hLo''])⟩

private theorem hermiteWaveEnergy_zero_even_scaled_sq (k : ℕ) :
    (Real.pi*hermiteWaveEnergy (2*k) 0)^2 =
      (Real.pi/2)*(2*(k:ℝ)+1/2)*centralRatio k^2 := by
  rw [hermiteWaveEnergy_zero_even]
  simp only [mul_pow,inv_pow]
  rw [Real.sq_sqrt (show 0 ≤ 2*(k:ℝ)+1/2 by positivity),
    Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)]
  field_simp [Real.pi_ne_zero]

private theorem hermiteWaveEnergy_zero_odd_scaled_sq (k : ℕ) :
    (Real.pi*hermiteWaveEnergy (2*k+1) 0)^2 =
      (Real.pi/2)*((2*(k:ℝ)+1)^2/(2*(k:ℝ)+1+1/2))*centralRatio k^2 := by
  rw [hermiteWaveEnergy_zero_odd]
  simp only [mul_pow,div_pow,inv_pow]
  rw [Real.sq_sqrt (show 0 ≤ 2*(k:ℝ)+1+1/2 by positivity),
    Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)]
  have h : 2*(k:ℝ)+1+1/2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero]

/-- The initial normalized energy is (1/pi) to order (1/n). -/
theorem hermiteWaveEnergy_zero_error (n : ℕ) :
    |Real.pi*hermiteWaveEnergy n 0-1| ≤ 2/((n:ℝ)+1) := by
  have hP : 0 < hermiteWaveFrequencySq n 0 := by unfold hermiteWaveFrequencySq; simp; positivity
  have hE : 0 ≤ Real.pi*hermiteWaveEnergy n 0 :=
    mul_nonneg Real.pi_pos.le (hermiteWaveEnergy_nonneg _ _ hP)
  have hSelf : |Real.pi*hermiteWaveEnergy n 0-1| ≤ |(Real.pi*hermiteWaveEnergy n 0)^2-1| := by
    rw [show (Real.pi*hermiteWaveEnergy n 0)^2-1 =
      (Real.pi*hermiteWaveEnergy n 0-1)*(Real.pi*hermiteWaveEnergy n 0+1) by ring,abs_mul,
      abs_of_nonneg (add_nonneg hE zero_le_one)]
    exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_left hE)
  refine hSelf.trans (abs_le.mpr ?_)
  rcases Nat.even_or_odd n with ⟨k,hk⟩ | ⟨k,hk⟩
  · rw [show n=2*k by omega,hermiteWaveEnergy_zero_even_scaled_sq,Nat.cast_mul,Nat.cast_ofNat]
    let x := 2*(k:ℝ)
    have hx : 0 ≤ x := by unfold x; positivity
    obtain ⟨hL,hU⟩ := centralRatio_sq_bounds k
    let a := Real.pi/2*(x+1/2)
    have ha : 0 ≤ a := by unfold a; positivity
    have hLower := mul_le_mul_of_nonneg_left hL ha
    have hUpper := mul_le_mul_of_nonneg_left hU ha
    have hA : a*(2/(Real.pi*(x+1))) = (x+1/2)/(x+1) := by
      unfold a
      have h : x+1 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero]
    have hB : a*(2*(x+2)/(Real.pi*(x+1)^2)) = (x+1/2)*(x+2)/(x+1)^2 := by
      unfold a
      have h : x+1 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero]
    rw [show 2*(k:ℝ) = x from rfl] at hLower hUpper ⊢
    rw [hA] at hLower
    rw [hB] at hUpper
    constructor
    · refine le_trans ?_ (sub_le_sub_right hLower _)
      have hd : x+1 ≠ 0 := by positivity
      have hh : (x+1/2)/(x+1)-1 = -(1/2)/(x+1) := by field_simp; ring
      rw [hh,neg_div]
      linarith only [div_le_div_of_nonneg_right (show (1/2:ℝ) ≤ 2 by norm_num) (by positivity : 0 ≤ x+1)]
    · refine (sub_le_sub_right hUpper _).trans ?_
      have hd : x+1 ≠ 0 := by positivity
      have he : (x+1/2)*(x+2)/(x+1)^2-1 = (x/2)/(x+1)^2 := by field_simp; ring
      rw [he,le_div_iff₀ (by positivity : 0 < x+1)]
      have he' : x/2/(x+1)^2*(x+1) = (x/2)/(x+1) := by field_simp
      rw [he',div_le_iff₀ (by positivity : 0 < x+1)]
      linarith only [hx]
  · rw [hk,hermiteWaveEnergy_zero_odd_scaled_sq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    let x := 2*(k:ℝ)+1
    have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx' : 0 < x := zero_lt_one.trans_le hx
    obtain ⟨hL,hU⟩ := centralRatio_sq_bounds k
    let a := Real.pi/2*(x^2/(x+1/2))
    have ha : 0 ≤ a := by unfold a; positivity
    have hLower := mul_le_mul_of_nonneg_left hL ha
    have hUpper := mul_le_mul_of_nonneg_left hU ha
    have hA : a*(2/(Real.pi*x)) = x/(x+1/2) := by
      unfold a
      have h : x+1/2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero,hx'.ne']
    have hB : a*(2*(x+1)/(Real.pi*x^2)) = (x+1)/(x+1/2) := by
      unfold a
      have h : x+1/2 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero,hx'.ne']
    have hX : 2*(k:ℝ)+2 = x+1 := by unfold x; ring
    rw [show 2*(k:ℝ)+1 = x from rfl] at hLower ⊢
    rw [hX,show 2*(k:ℝ)+1 = x from rfl] at hUpper
    rw [hA] at hLower
    rw [hB] at hUpper
    have hd : x+1/2 ≠ 0 := by positivity
    have he₁ : x/(x+1/2)-1 = -(1/2)/(x+1/2) := by field_simp; ring
    have he₂ : (x+1)/(x+1/2)-1 = (1/2)/(x+1/2) := by field_simp; ring
    have he : (1/2)/(x+1/2) ≤ 2/(x+1) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hx])
    have he' : -(2/(x+1)) ≤ x/(x+1/2)-1 := by
      rw [he₁,neg_div]
      exact neg_le_neg he
    exact ⟨he'.trans (sub_le_sub_right hLower _),
      (sub_le_sub_right hUpper _).trans (he₂.symm ▸ he)⟩

end
end AggarwalHuang
