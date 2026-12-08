import AggarwalHuang.InverseHeightLinearization
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An exponential barrier on a thin rectangle
-/

namespace AggarwalHuang

open Set

noncomputable section

def thinRectangleBarrier (L rate M : ℝ) (p : ℝ × ℝ) : ℝ :=
  M*(1-(L*p.1-1/2)^2)*(Real.exp (rate*(p.2-1))+Real.exp (-rate*(p.2+1)))

theorem contDiff_thinRectangleBarrier (L rate M : ℝ) : ContDiff ℝ 2 (thinRectangleBarrier L rate M) := by
  unfold thinRectangleBarrier
  fun_prop

theorem thinRectangleBarrier_time_deriv (L rate M y t : ℝ) :
    deriv (fun s => thinRectangleBarrier L rate M (s,y)) t =
      -2*M*L*(L*t-1/2)*(Real.exp (rate*(y-1))+Real.exp (-rate*(y+1))) := by
  have h := (((((hasDerivAt_id t).const_mul L).sub_const (1/2)).pow 2).const_sub 1).const_mul M
  have h' := h.mul_const (Real.exp (rate*(y-1))+Real.exp (-rate*(y+1)))
  have hd := h'.deriv
  change deriv (fun s => thinRectangleBarrier L rate M (s,y)) t = _ at hd
  rw [hd]
  simp only [id_eq,mul_one,pow_one,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem inverseHeightSecondT_thinRectangleBarrier (L rate M : ℝ) (p : ℝ × ℝ) :
    inverseHeightSecondT (thinRectangleBarrier L rate M) p =
      -2*M*L^2*(Real.exp (rate*(p.2-1))+Real.exp (-rate*(p.2+1))) := by
  unfold inverseHeightSecondT
  change deriv (fun t => deriv (fun s => thinRectangleBarrier L rate M (s,p.2)) t) p.1 = _
  simp_rw [thinRectangleBarrier_time_deriv]
  have h := ((((hasDerivAt_id p.1).const_mul L).sub_const (1/2)).const_mul (-2*M*L)).mul_const
    (Real.exp (rate*(p.2-1))+Real.exp (-rate*(p.2+1)))
  convert h.deriv using 1 <;> simp only [id_eq,mul_one]
  ring

theorem inverseHeightPartialY_thinRectangleBarrier (L rate M : ℝ) (p : ℝ × ℝ) :
    inverseHeightPartialY (thinRectangleBarrier L rate M) p =
      M*(1-(L*p.1-1/2)^2)*rate*(Real.exp (rate*(p.2-1))-Real.exp (-rate*(p.2+1))) := by
  have hP := (((hasDerivAt_id p.2).sub_const 1).const_mul rate).exp
  have hN := (((hasDerivAt_id p.2).add_const 1).const_mul (-rate)).exp
  have h := (hP.add hN).const_mul (M*(1-(L*p.1-1/2)^2))
  unfold inverseHeightPartialY thinRectangleBarrier
  convert h.deriv using 1
  · rfl
  · simp only [id_eq,mul_one]
    ring

theorem inverseHeightSecondY_thinRectangleBarrier (L rate M : ℝ) (p : ℝ × ℝ) :
    inverseHeightSecondY (thinRectangleBarrier L rate M) p =
      M*(1-(L*p.1-1/2)^2)*rate^2*(Real.exp (rate*(p.2-1))+Real.exp (-rate*(p.2+1))) := by
  unfold inverseHeightSecondY
  change deriv (fun y => inverseHeightPartialY (thinRectangleBarrier L rate M) (p.1,y)) p.2 = _
  simp_rw [inverseHeightPartialY_thinRectangleBarrier]
  have hP := (((hasDerivAt_id p.2).sub_const 1).const_mul rate).exp
  have hN := (((hasDerivAt_id p.2).add_const 1).const_mul (-rate)).exp
  have h := (hP.sub hN).const_mul (M*(1-(L*p.1-1/2)^2)*rate)
  convert h.deriv using 1
  · rfl
  · simp only [id_eq,mul_one]
    ring

theorem thinRectangleBarrier_factor_bounds {L t : ℝ} (ht : 0 ≤ L*t) (ht' : L*t ≤ 1) :
    3/4 ≤ 1-(L*t-1/2)^2 ∧ 1-(L*t-1/2)^2 ≤ 1 := by
  constructor
  · nlinarith only [mul_nonneg ht (sub_nonneg.mpr ht')]
  · linarith only [sq_nonneg (L*t-1/2)]

theorem verticalDriftEllipticOperator_thinRectangleBarrier
    (a b : ℝ × ℝ → ℝ) (L rate M : ℝ) (p : ℝ × ℝ) :
    verticalDriftEllipticOperator a b (thinRectangleBarrier L rate M) p =
      M*((-2*L^2+(1-(L*p.1-1/2)^2)*a p*rate^2)*
          (Real.exp (rate*(p.2-1))+Real.exp (-rate*(p.2+1)))+
        (1-(L*p.1-1/2)^2)*b p*rate*
          (Real.exp (rate*(p.2-1))-Real.exp (-rate*(p.2+1)))) := by
  rw [verticalDriftEllipticOperator,inverseHeightPartialY_thinRectangleBarrier,
    inverseHeightSecondT_thinRectangleBarrier,inverseHeightSecondY_thinRectangleBarrier]
  ring

theorem thinRectangleBarrier_operator_nonpos
    {a b : ℝ × ℝ → ℝ} {L rate M A D : ℝ} {p : ℝ × ℝ}
    (hM : 0 ≤ M) (hRate : 0 ≤ rate) (ht : 0 ≤ L*p.1) (ht' : L*p.1 ≤ 1)
    (ha : 0 ≤ a p) (hA : a p ≤ A) (hD : |b p| ≤ D)
    (hBudget : A*rate^2+D*rate ≤ 2*L^2) :
    verticalDriftEllipticOperator a b (thinRectangleBarrier L rate M) p ≤ 0 := by
  let C := 1-(L*p.1-1/2)^2
  let eP := Real.exp (rate*(p.2-1))
  let eN := Real.exp (-rate*(p.2+1))
  have hC := thinRectangleBarrier_factor_bounds ht ht'
  have hC₀ : 0 ≤ C := le_trans (by norm_num) hC.1
  have hC₁ : C ≤ 1 := hC.2
  have hP : 0 ≤ eP := (Real.exp_pos _).le
  have hN : 0 ≤ eN := (Real.exp_pos _).le
  have hS : 0 ≤ eP+eN := add_nonneg hP hN
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans hD
  have hDiff : |eP-eN| ≤ eP+eN := by
    simpa only [abs_of_nonneg hP,abs_of_nonneg hN] using abs_sub eP eN
  have hDrift : b p*(eP-eN) ≤ D*(eP+eN) :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hD hDiff (abs_nonneg _) hD₀)
  have hDrift' : C*b p*rate*(eP-eN) ≤ D*rate*(eP+eN) := by
    calc
      _ = C*rate*(b p*(eP-eN)) := by ring
      _ ≤ C*rate*(D*(eP+eN)) := mul_le_mul_of_nonneg_left hDrift (mul_nonneg hC₀ hRate)
      _ ≤ 1*rate*(D*(eP+eN)) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₁ hRate) (mul_nonneg hD₀ hS)
      _ = _ := by ring
  have hDiffusion : C*a p*rate^2 ≤ A*rate^2 :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hC₁ ha).trans (by simpa only [one_mul] using hA)) (sq_nonneg rate)
  rw [verticalDriftEllipticOperator_thinRectangleBarrier]
  change M*((-2*L^2+C*a p*rate^2)*(eP+eN)+C*b p*rate*(eP-eN)) ≤ 0
  apply mul_nonpos_of_nonneg_of_nonpos hM
  have hTerm := mul_le_mul_of_nonneg_right hDiffusion hS
  have hFinal := mul_nonpos_of_nonpos_of_nonneg
    (show -2*L^2+A*rate^2+D*rate ≤ 0 by linarith only [hBudget]) hS
  nlinarith only [hTerm,hDrift',hFinal]

theorem thinRectangleBarrier_rate_budget {A D L : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hL : 1 ≤ L) :
    A*(L/(2*(A+D+1)))^2+D*(L/(2*(A+D+1))) ≤ L^2 := by
  let K := A+D+1
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hA,hD]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hAsq : A ≤ K^2 := by
    have hAK : A ≤ K := by dsimp only [K]; linarith only [hD]
    nlinarith only [hAK,hK,sq_nonneg (K-1)]
  have hDK : D ≤ K := by dsimp only [K]; linarith only [hA]
  have hFirst : A*(L/(2*K))^2 ≤ L^2/4 := by
    rw [div_pow,← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < 2*K))).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hAsq (sq_nonneg L)]
  have hSecond : D*(L/(2*K)) ≤ L^2/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
    have hDL := mul_le_mul_of_nonneg_right hDK (show 0 ≤ L by linarith only [hL])
    have hLSq : L ≤ L^2 := by nlinarith only [hL]
    nlinarith only [hDL,mul_le_mul_of_nonneg_left hLSq hKpos.le]
  change A*(L/(2*K))^2+D*(L/(2*K)) ≤ L^2
  nlinarith only [hFirst,hSecond,sq_nonneg L]

end

end AggarwalHuang
