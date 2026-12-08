import AggarwalHuang.DysonLinearBottomTail

/-!
# The bottom particle estimate of Lemma 4.25
-/

namespace AggarwalHuang

open MeasureTheory Set SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

/-- The three error scales in (4.16), for positive scaled time. -/
def dysonLemma425_error (B L M s : ℝ) (k n : ℕ) : ℝ :=
  (1000000*(6*B+Real.sqrt (3*B)+16))* (k:ℝ)^(2/3:ℝ) *
    (s*L^(3/4:ℝ)*(Real.log (2/s))^2 +
      Real.sqrt (M*s)*L^(3/8:ℝ)+Real.sqrt (s*(k:ℝ)⁻¹)*(Real.log (n:ℝ))^3)

private theorem half_le_log_of_two_le {u : ℝ} (hu : 2 ≤ u) : 1/2 ≤ Real.log u := by
  refine le_trans ?_ (Real.log_le_log (by norm_num) hu)
  exact (show (1/2:ℝ) = 1-(2:ℝ)⁻¹ by norm_num).le.trans
    (Real.one_sub_inv_le_log_of_pos (by norm_num))

theorem dysonScaledLinearBottomError_le (n : ℕ)
    {B M s q r H : ℝ} (hB : 1 ≤ B) (hM : 1 ≤ M) (hs : 0 < s)
    (hH₀ : 2 ≤ H) (hH : 1+1/s ≤ H)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hn : 2 ≤ n)
    (hDim : (n:ℝ) = r^4*q^3) :
    dysonLinearBottomError n (1/(B*r^2*q)) (M*q^2) (s*q) (4*Real.log (n:ℝ)) ≤
      (1000000*(6*B+Real.sqrt (3*B)+16))*q^2 *
        (s*r^2*(Real.log H)^2 +
          Real.sqrt (M*s)*r+Real.sqrt (s/(q^3))*(Real.log (n:ℝ))^3) := by
  let ell := Real.log H
  let N := Real.log (n:ℝ)
  let a := 1/(B*r^2*q)
  let U := s*r^2*ell^2
  let V := Real.sqrt (M*s)*r
  let W := Real.sqrt (s/(q^3))*N^3
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have ha : 0 < a := by dsimp only [a]; positivity
  have hEll : 1/2 ≤ ell := half_le_log_of_two_le hH₀
  have hL : 1/2 ≤ N := half_le_log_of_two_le (by exact_mod_cast hn)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hN₀ : 0 ≤ N := (by norm_num : (0:ℝ) ≤ 1/2).trans hL
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hA2 : a^2*(n:ℝ)/(s*q) = 1/(B^2*s) := by
    rw [hDim]
    dsimp only [a]
    field_simp
  have hAB : 1+a^2*(n:ℝ)/(s*q) ≤ H := by
    rw [hA2]
    have hPow : 1 ≤ B^2 := (one_pow 2).symm.le.trans (pow_le_pow_left₀ zero_le_one hB 2)
    have hInv : 1/(B^2*s) ≤ 1/s :=
      one_div_le_one_div_of_le hs (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPow hs.le)
    exact (add_le_add_right hInv 1).trans hH
  have hLog : Real.log (1+a^2*(n:ℝ)/(s*q)) ≤ ell :=
    Real.log_le_log (by positivity) hAB
  have hSq : 1+ell ≤ 6*ell^2 := by
    nlinarith only [hEll,sq_nonneg (ell-1/2)]
  have hPref : (s*q)/a=B*q^2*(s*r^2) := by
    dsimp only [a]
    rw [div_div_eq_mul_div,div_one]
    ring
  have hFirst : (s*q)/a*(1+Real.log (1+a^2*(n:ℝ)/(s*q))) ≤ (6*B)*q^2*U := by
    rw [hPref]
    refine (mul_le_mul_of_nonneg_left ((add_le_add_right hLog 1).trans hSq) (by positivity)).trans_eq ?_
    dsimp only [U]
    ring
  have hMass : 1 ≤ M*q^2/a := by
    rw [show M*q^2/a = ((M*B)*r^2)*q^3 by
      dsimp only [a]; rw [div_div_eq_mul_div,div_one]; ring]
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hM hB) ?_) ?_
    · exact (one_pow 2).symm.le.trans (pow_le_pow_left₀ zero_le_one hr 2)
    · exact (one_pow 3).symm.le.trans (pow_le_pow_left₀ zero_le_one hq 3)
  have hSecond : Real.sqrt ((s*q)*(M*q^2/a+2)) ≤ Real.sqrt (3*B)*q^2*V := by
    have hDom : (s*q)*(M*q^2/a+2) ≤ (s*q)*(3*(M*q^2/a)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hMass]) (by positivity)
    refine (Real.sqrt_le_sqrt hDom).trans_eq ?_
    have hEq : (s*q)*(3*(M*q^2/a)) = (3*B)*(q^2)^2*(M*s)*r^2 := by
      dsimp only [a]
      rw [div_div_eq_mul_div,div_one]
      ring
    rw [hEq,Real.sqrt_mul (by positivity : 0 ≤ (3*B)*(q^2)^2*(M*s)),
      Real.sqrt_mul (by positivity : 0 ≤ (3*B)*(q^2)^2),
      Real.sqrt_mul (by positivity : 0 ≤ 3*B),
      Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq hr₀.le]
    exact mul_assoc _ _ _
  have hTime : Real.sqrt (s*q) = q^2*Real.sqrt (s/q^3) := by
    have hEq : s*q = (q^2)^2*(s/q^3) := by field_simp
    conv_lhs => rw [hEq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
  have hCube : 4*N ≤ 16*N^3 := by
    have hsN := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hL 2
    have h := mul_le_mul_of_nonneg_right hsN hN₀
    nlinarith only [h]
  have hThird : Real.sqrt (s*q)*(4*N) ≤ 16*q^2*W := by
    rw [hTime]
    refine (mul_le_mul_of_nonneg_left hCube (by positivity)).trans_eq ?_
    dsimp only [W]
    ring
  have h1 : 6*B ≤ 6*B+Real.sqrt (3*B)+16 := by linarith only [Real.sqrt_nonneg (3*B)]
  have h2 : Real.sqrt (3*B) ≤ 6*B+Real.sqrt (3*B)+16 := by linarith only [hB₀]
  have h3 : 16 ≤ 6*B+Real.sqrt (3*B)+16 := by linarith only [hB₀,Real.sqrt_nonneg (3*B)]
  change 1000000*((s*q)/a*(1+Real.log (1+a^2*(n:ℝ)/(s*q)))+
    Real.sqrt ((s*q)*(M*q^2/a+2))+Real.sqrt (s*q)*(4*N)) ≤
      (1000000*(6*B+Real.sqrt (3*B)+16))*q^2*(U+V+W)
  calc
    _ ≤ 1000000*((6*B)*q^2*U+Real.sqrt (3*B)*q^2*V+16*q^2*W) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hFirst hSecond) hThird) (by norm_num)
    _ ≤ 1000000*((6*B+Real.sqrt (3*B)+16)*q^2*U+
          (6*B+Real.sqrt (3*B)+16)*q^2*V+(6*B+Real.sqrt (3*B)+16)*q^2*W) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hU)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) hV))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) hW)
    _ = _ := by ring

private theorem dyson425_tail_weight_le {n : ℕ} (hn : 2 ≤ n) :
    4*(n:ℝ)^2*Real.exp (-(4*Real.log (n:ℝ))^2) ≤
      4*Real.exp (-2*(Real.log (n:ℝ))^2) := by
  let N := Real.log (n:ℝ)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : 1/2 ≤ N := half_le_log_of_two_le (by exact_mod_cast hn)
  have hN₀ : 0 ≤ N := (by norm_num : (0:ℝ) ≤ 1/2).trans hN
  rw [show (n:ℝ)^2 = Real.exp (2*N) by rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_log hn₀]]
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  change 2*N+ -(4*N)^2 ≤ -2*N^2
  nlinarith only [mul_le_mul_of_nonneg_left hN hN₀,sq_nonneg N]

/-- Equation (4.16) for positive time, using increasing rather than
decreasing ranks. It suffices that (4.15) hold for gaps measured from
the bottom particle. No upper restriction on the aspect is needed. -/
theorem dysonMotionMeasure_bottom_le_lemma425 {n k : ℕ}
    (hN : 2 ≤ n+1) (hk : 2 ≤ k) {B L M s : ℝ}
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hM : 1 ≤ M) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hAspect : ((n+1:ℕ):ℝ) = L^(3/2:ℝ)*(k:ℝ))
    (x : closedChamber (n+1))
    (hGap : ∀ i : Fin (n+1), ((i.val:ℝ)/(B*L^(3/4:ℝ)*(k:ℝ))-M)*(k:ℝ)^(2/3:ℝ) ≤
      x.val i-x.val 0) :
    dysonMotionMeasure (s*(k:ℝ)^(1/3:ℝ)) x
      {v | v 0 ≤ x.val 0-dysonLemma425_error B L M s k (n+1)} ≤
      ENNReal.ofReal (4*Real.exp (-2*(Real.log ((n+1:ℕ):ℝ))^2)) := by
  let q := (k:ℝ)^(1/3:ℝ)
  let r := L^(3/8:ℝ)
  let a := 1/(B*r^2*q)
  let t := 4*Real.log ((n+1:ℕ):ℝ)
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hq : 1 ≤ q := Real.one_le_rpow hk₁ (by norm_num)
  have hr : 1 ≤ r := Real.one_le_rpow hL (by norm_num)
  have hq₂ : q^2 = (k:ℝ)^(2/3:ℝ) := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (k:ℝ))]
    norm_num
  have hq₃ : q^3 = k := by
    dsimp only [q]
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (k:ℝ))]
    norm_num
  have hr₂ : r^2 = L^(3/4:ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hL)]
    norm_num
  have hr₄ : r^4 = L^(3/2:ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hL)]
    norm_num
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have ha : 0 < a := by dsimp only [a]; positivity
  have ht : 0 ≤ t := mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n+1 by omega)))
  have hGap' (i : Fin (n+1)) : a*(i.val:ℝ)-M*q^2 ≤ x.val i-x.val 0 := by
    refine le_trans ?_ (hGap i)
    rw [← hr₂,← hq₂,← hq₃]
    dsimp only [a]
    apply le_of_eq
    field_simp
  have hErr := dysonScaledLinearBottomError_le (n+1) (H := 2/s) hB hM hs
    ((le_div_iff₀ hs).mpr (by linarith only [hs₁]))
    ((le_div_iff₀ hs).mpr (by rw [add_mul,one_mul,div_mul_cancel₀ _ hs.ne']; linarith only [hs₁]))
    hq hr hN
    (by rw [hr₄,hq₃]; exact hAspect)
  have hErr' : dysonLinearBottomError (n+1) a (M*q^2) (s*q) t ≤
      dysonLemma425_error B L M s k (n+1) := by
    refine hErr.trans_eq ?_
    rw [hq₂,hr₂,hq₃,div_eq_mul_inv]
    rfl
  have hSub : {v : Fin (n+1) → ℝ | v 0 ≤ x.val 0-dysonLemma425_error B L M s k (n+1)} ⊆
      {v | v 0 ≤ x.val 0-dysonLinearBottomError (n+1) a (M*q^2) (s*q) t} := by
    intro v hv
    exact hv.trans (sub_le_sub_left hErr' _)
  exact (measure_mono hSub).trans ((dysonMotionMeasure_bottom_le_of_linear_separation
    x ha (by positivity) (mul_pos hs hq₀) ht hGap').trans
      (ENNReal.ofReal_le_ofReal (dyson425_tail_weight_le hN)))

end
end AggarwalHuang
