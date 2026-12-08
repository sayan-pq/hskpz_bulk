import AggarwalHuang.DysonBoundaryGlobalPhaseStrip
import AggarwalHuang.DysonPhaseLiftEnergy

/-!
# Exact cancellation of the descent velocity in the actual count kernel

True steep phase coordinates remove the descent derivative. At half-integer
phase, conjugating the ascent changes the remaining real sign. Thus the
real count contribution can be integrated by parts using only log norms.
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

theorem deriv_gaussianInverseHeat_eq_mul_deriv_phase_upper {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) {w : ℂ} (hw : 0 < w.im) :
    deriv (gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E) w=
      gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w*deriv (finiteDysonPhase t E x) w := by
  have hSlit (i : Fin n) : w-(x i:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hw.ne'))
  rw [deriv_gaussianInverseHeatIntegrand_eq_mul_phaseDeriv x ht E w hSlit,
    (hasDerivAt_finiteDysonPhase x ht E w hSlit).deriv]

theorem gaussianInverseHeat_ratio_of_opposite_steep_phases {n : ℕ}
    (x : Fin n → ℝ) (t E q r : ℝ) (s : ℂ) {w z : ℂ}
    (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t E x w=finiteDysonPhase t E x s-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=finiteDysonPhase t E x s+(r:ℂ)) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    (F z)⁻¹*F w=(Real.exp (-(q+r)):ℂ) := by
  intro F
  have hNode {a : ℂ} (ha : 0 < a.im) (i : Fin n) : a ≠ (x i:ℂ) := by
    intro he
    exact ha.ne' (by rw [he]; simp)
  have hExp (a : ℂ) (ha : 0 < a.im) : Complex.exp (finiteDysonPhase t E x a)=F a := by
    rw [exp_finiteDysonPhase_eq x t E a (hNode ha)]
    unfold F gaussianInverseHeatIntegrand
    ring
  calc
    _ = Complex.exp (finiteDysonPhase t E x w-finiteDysonPhase t E x z) := by
      rw [Complex.exp_sub,hExp w hw,hExp z hz,div_eq_mul_inv]
      ring
    _ = Complex.exp (((-(q+r):ℝ):ℂ)) := by
      rw [hW,hZ]
      congr 1
      push_cast
      ring
    _ = _ := by rw [Complex.ofReal_exp]

theorem dysonSteepCount_descent_velocity_cancel {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E q r : ℝ) (s : ℂ) {w z : ℂ}
    (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t E x w=finiteDysonPhase t E x s-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=finiteDysonPhase t E x s+(r:ℂ))
    (hDeriv : deriv (finiteDysonPhase t E x) w ≠ 0) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    (-(deriv (finiteDysonPhase t E x) w)⁻¹)*((F z)⁻¹*deriv F w/(w-z))=
      -(Real.exp (-(q+r)):ℂ)/(w-z) := by
  intro F
  rw [deriv_gaussianInverseHeat_eq_mul_deriv_phase_upper x ht E hw]
  calc
    _ = -((deriv (finiteDysonPhase t E x) w)⁻¹*deriv (finiteDysonPhase t E x) w)*
        ((F z)⁻¹*F w)/(w-z) := by ring
    _ = -((F z)⁻¹*F w)/(w-z) := by rw [inv_mul_cancel₀ hDeriv,neg_one_mul]
    _ = _ := by rw [gaussianInverseHeat_ratio_of_opposite_steep_phases x t E q r s hw hz hW hZ]

theorem dysonSteepCount_cross_descent_velocity_cancel {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E q r : ℝ) (s : ℂ) (k : ℕ) {w z : ℂ}
    (hw : 0 < w.im) (hz : 0 < z.im)
    (hHalf : (finiteDysonPhase t E x s).im=Real.pi*((k:ℝ)+1/2))
    (hW : finiteDysonPhase t E x w=finiteDysonPhase t E x s-(q:ℂ))
    (hZ : finiteDysonPhase t E x z=finiteDysonPhase t E x s+(r:ℂ))
    (hDeriv : deriv (finiteDysonPhase t E x) w ≠ 0) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
    (-(deriv (finiteDysonPhase t E x) w)⁻¹)*((F (conj z))⁻¹*deriv F w/(w-conj z))=
      (Real.exp (-(q+r)):ℂ)/(w-conj z) := by
  intro F
  have hZPhase : (finiteDysonPhase t E x z).im=Real.pi*((k:ℝ)+1/2) := by
    rw [hZ,Complex.add_im,Complex.ofReal_im,add_zero,hHalf]
  have hRe : (F z).re=0 := re_gaussianInverseHeatIntegrand_eq_zero_of_halfPhase x t E k hz hZPhase
  have hConj : conj (F z)= -F z := by
    apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,hRe,neg_zero]
  have hFConj : F (conj z)= -F z := by
    exact (gaussianInverseHeatIntegrand_dyson_conj x t E z).trans hConj
  have hRatio := gaussianInverseHeat_ratio_of_opposite_steep_phases x t E q r s hw hz hW hZ
  rw [deriv_gaussianInverseHeat_eq_mul_deriv_phase_upper x ht E hw,hFConj,inv_neg]
  calc
    _ = ((deriv (finiteDysonPhase t E x) w)⁻¹*deriv (finiteDysonPhase t E x) w)*
        ((F z)⁻¹*F w)/(w-conj z) := by ring
    _ = ((F z)⁻¹*F w)/(w-conj z) := by rw [inv_mul_cancel₀ hDeriv,one_mul]
    _ = _ := by rw [hRatio]

end
end AggarwalHuang
