import AggarwalHuang.DysonPhaseInfinity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit polynomial escape radius of the finite Dyson phase

The radius records all source, observation, time, and rank dependence.
A bounded actual phase therefore gives an explicit polynomial bound
on the complex contour coordinate, without an asymptotic premise.
-/

namespace AggarwalHuang

open Set

noncomputable section

def dysonPhaseEscapeRadius (n : ℕ) (t E A : ℝ) : ℝ :=
  max (1+A) (max (2*|E|) (16*t*((n:ℝ)+1)+16*t*(n:ℝ)*(A+Real.pi)+1))

/-- Explicit quadratic dominance, before invoking the actual phase. -/
theorem dysonPhase_quadratic_lower_ge_radius {n : ℕ} {t A r : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hrOne : 1+A ≤ r)
    (hr : 16*t*((n:ℝ)+1)+16*t*(n:ℝ)*(A+Real.pi)+1 ≤ r) :
    r ≤ r^2/(8*t)-(n:ℝ)*(r+A+Real.pi) := by
  let C := (n:ℝ)*(A+Real.pi)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hR : 1 ≤ r := by linarith only [hrOne,hA]
  have hR0 : 0 ≤ r := zero_le_one.trans hR
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hLarge : 16*t*((n:ℝ)+1)+16*t*C+1 ≤ r := by
    dsimp only [C]
    nlinarith only [hr]
  have hL₁ : 16*t*((n:ℝ)+1) ≤ r := by
    nlinarith only [hLarge,mul_nonneg ht.le hC]
  have hL₂ : 16*t*C ≤ r := by
    nlinarith only [hLarge,mul_nonneg ht.le (add_nonneg hN zero_le_one)]
  have hSq₁ := mul_le_mul_of_nonneg_right hL₁ hR0
  have hSq₂ := mul_le_mul_of_nonneg_left hR (mul_nonneg ht.le hC)
  have hSq₃ := mul_le_mul_of_nonneg_right hL₂ hR0
  rw [le_sub_iff_add_le]
  apply (le_div_iff₀ (by positivity : 0 < 8*t)).mpr
  dsimp only [C] at hSq₁ hSq₂ hSq₃
  nlinarith only [hSq₁,hSq₂,hSq₃]

/-- Outside three explicit cutoffs the actual phase norm dominates
the coordinate norm. -/
theorem norm_le_finiteDysonPhase_of_explicit_cutoffs {n : ℕ} {t E A : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (x : Fin n → ℝ) (hx : ∀ i,|x i| ≤ A)
    {w : ℂ} (hwSource : 1+A ≤ ‖w‖) (hwE : 2*|E| ≤ ‖w‖)
    (hwLarge : 16*t*((n:ℝ)+1)+16*t*(n:ℝ)*(A+Real.pi)+1 ≤ ‖w‖) :
    ‖w‖ ≤ ‖finiteDysonPhase t E x w‖ :=
  (dysonPhase_quadratic_lower_ge_radius ht hA hwSource hwLarge).trans
    (norm_finiteDysonPhase_lower_bound ht x hx hwSource hwE)

theorem norm_le_finiteDysonPhase_of_escapeRadius_le {n : ℕ} {t E A : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (x : Fin n → ℝ) (hx : ∀ i,|x i| ≤ A)
    {w : ℂ} (hw : dysonPhaseEscapeRadius n t E A ≤ ‖w‖) :
    ‖w‖ ≤ ‖finiteDysonPhase t E x w‖ := by
  apply norm_le_finiteDysonPhase_of_explicit_cutoffs ht hA x hx
  · exact (le_max_left _ _).trans hw
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans hw)
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans hw)

/-- Explicit actual phase-sublevel radius, with polynomial dependence
before the final maximum with the prescribed phase bound. -/
theorem norm_le_max_escapeRadius_of_finiteDysonPhase_norm_le {n : ℕ} {t E A M : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (x : Fin n → ℝ) (hx : ∀ i,|x i| ≤ A)
    {w : ℂ} (hw : ‖finiteDysonPhase t E x w‖ ≤ M) :
    ‖w‖ ≤ max (dysonPhaseEscapeRadius n t E A) M := by
  by_cases hLarge : dysonPhaseEscapeRadius n t E A ≤ ‖w‖
  · exact ((norm_le_finiteDysonPhase_of_escapeRadius_le ht hA x hx hLarge).trans hw).trans
      (le_max_right _ _)
  · exact (le_of_not_ge hLarge).trans (le_max_left _ _)

theorem dysonPhaseEscapeRadius_nonneg {n : ℕ} {t E A : ℝ} (hA : 0 ≤ A) :
    0 ≤ dysonPhaseEscapeRadius n t E A :=
  (by linarith : 0 ≤ 1+A).trans (le_max_left _ _)

/-- A maximum-free polynomial upper bound useful when taking
logarithms of contour annulus radii. -/
theorem dysonPhaseEscapeRadius_le_polynomial {n : ℕ} {t E A : ℝ}
    (ht : 0 ≤ t) (hA : 0 ≤ A) :
    dysonPhaseEscapeRadius n t E A ≤
      2+A+2*|E|+16*t*((n:ℝ)+1)+16*t*(n:ℝ)*(A+Real.pi) := by
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have h₁ : 0 ≤ 16*t*((n:ℝ)+1) := by positivity
  have h₂ : 0 ≤ 16*t*(n:ℝ)*(A+Real.pi) := by positivity
  unfold dysonPhaseEscapeRadius
  apply max_le
  · linarith [abs_nonneg E]
  · apply max_le
    · linarith
    · linarith [abs_nonneg E]

theorem norm_finiteDysonPhase_sublevel_le_polynomial {n : ℕ} {t E A M : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| ≤ A) {w : ℂ}
    (hw : ‖finiteDysonPhase t E x w‖ ≤ M) :
    ‖w‖ ≤ 2+A+2*|E|+16*t*((n:ℝ)+1)+16*t*(n:ℝ)*(A+Real.pi)+M := by
  have hR := dysonPhaseEscapeRadius_le_polynomial (n := n) (E := E) ht.le hA
  apply (norm_le_max_escapeRadius_of_finiteDysonPhase_norm_le ht hA x hx hw).trans
  apply max_le
  · exact hR.trans (le_add_of_nonneg_right hM)
  · have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have h₁ : 0 ≤ 16*t*((n:ℝ)+1) := by positivity
    have h₂ : 0 ≤ 16*t*(n:ℝ)*(A+Real.pi) := by positivity
    linarith [abs_nonneg E]

/-- The same explicit radius applies to a bounded horizontal strip
of the actual phase on a fixed imaginary level. -/
theorem norm_finiteDysonPhase_strip_le_explicit {n : ℕ} {t E A a b θ : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (x : Fin n → ℝ) (hx : ∀ i,|x i| ≤ A)
    {w : ℂ} (hwRe : (finiteDysonPhase t E x w).re ∈ Icc a b)
    (hwIm : (finiteDysonPhase t E x w).im=θ) :
    ‖w‖ ≤ max (dysonPhaseEscapeRadius n t E A) (|a|+|b|+|θ|) := by
  apply norm_le_max_escapeRadius_of_finiteDysonPhase_norm_le ht hA x hx
  have hRe : |(finiteDysonPhase t E x w).re| ≤ |a|+|b| := by
    rw [abs_le]
    constructor <;> linarith only [hwRe.1,hwRe.2,neg_abs_le a,le_abs_self b,abs_nonneg a,abs_nonneg b]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by rw [hwIm]; exact add_le_add_left hRe _)

/-- If rank, source radius, observation, time, and phase size are
bounded by a common cap, a universal cubic coordinate bound suffices.
This gives a polynomial radius directly after substituting a power cap. -/
theorem norm_finiteDysonPhase_sublevel_le_commonCap_cube {n : ℕ} {t E A M P : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hP : 1 ≤ P) (hN : (n:ℝ) ≤ P)
    (hT : t ≤ P) (hE : |E| ≤ P) (hAP : A ≤ P) (hM : M ≤ P)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| ≤ A) {w : ℂ}
    (hw : ‖finiteDysonPhase t E x w‖ ≤ M) : ‖w‖ ≤ 128*P^3 := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hN0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hw
  have hP2 : P ≤ P^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) hP0]
  have hP3 : P^2 ≤ P^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sq_nonneg P)]
  have hN1 : (n:ℝ)+1 ≤ 2*P := by linarith
  have hA4 : A+Real.pi ≤ 5*P := by linarith [Real.pi_lt_four]
  have hFirst := mul_le_mul hT hN1 (add_nonneg hN0 zero_le_one) hP0
  have hTN := mul_le_mul hT hN hN0 hP0
  have hTN' : t*(n:ℝ) ≤ P^2 := by nlinarith only [hTN]
  have hSecond := mul_le_mul hTN' hA4 (by positivity : 0 ≤ A+Real.pi) (sq_nonneg P)
  have hBound := norm_finiteDysonPhase_sublevel_le_polynomial ht hA hM0 x hx hw
  nlinarith only [hBound,hFirst,hSecond,hP2,hP3,hP,hAP,hE,hM]

/-- A direct power-cap specialization with every exponent and
constant explicit. -/
theorem norm_finiteDysonPhase_sublevel_le_powerCap {n : ℕ} {t E A M N D : ℝ}
    (ht : 0 < t) (hA : 0 ≤ A) (hN : 1 ≤ N) (hD : 1 ≤ D) (hRank : (n:ℝ) ≤ N)
    (hT : t ≤ N^D) (hE : |E| ≤ N^D) (hAP : A ≤ N^D) (hM : M ≤ N^D)
    (x : Fin n → ℝ) (hx : ∀ i,|x i| ≤ A) {w : ℂ}
    (hw : ‖finiteDysonPhase t E x w‖ ≤ M) : ‖w‖ ≤ 128*N^(3*D) := by
  have hND : N ≤ N^D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hD
  have hP : 1 ≤ N^D := hN.trans hND
  have h := norm_finiteDysonPhase_sublevel_le_commonCap_cube ht hA hP
    (hRank.trans hND) hT hE hAP hM x hx hw
  have hPow : (N^D)^3=N^(3*D) := by
    rw [show 3*D=D*(3:ℕ) by ring,Real.rpow_mul_natCast (zero_le_one.trans hN)]
  rwa [hPow] at h

end
end AggarwalHuang
