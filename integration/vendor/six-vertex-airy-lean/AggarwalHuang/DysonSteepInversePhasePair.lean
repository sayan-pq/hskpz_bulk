import AggarwalHuang.DysonSteepInversePhaseDerivative
import AggarwalHuang.PuncturedUpperHalfPlanePairBound

/-!
# Actual steep-velocity pair estimates

The two constructed inverse-phase disks give a universal estimate for
the inverse gradients divided by the squared pole distance. The bound
uses only the phase distances from the saddle and a logarithmic ratio.
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

theorem norm_sub_conj_comm (w z : ℂ) : ‖z-conj w‖=‖w-conj z‖ := by
  rw [←Complex.norm_conj (z-conj w)]
  simp only [map_sub,starRingEnd_self_apply]
  exact norm_sub_rev _ _

theorem dyson_opposite_steep_inverse_gradient_pair_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v ε q r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im=Real.pi*((k:ℝ)+1/2))
    (hε : |ε|=1) (hq : 0 < q) (hr : 0 < r)
    {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(ε*q:ℝ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(ε*r:ℝ)) :
    dysonPhaseInverseRadius q*dysonPhaseInverseRadius r*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) z)⁻¹‖/‖w-z‖^2 ≤
        4*(1+(Real.log (‖w-conj z‖/‖w-z‖))^2) := by
  let F := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  have hA := dyson_opposite_steep_inverse_gradient_bound x ht hv hMass k hHalf hε hq hr.le hw hz hW hZ
  have hZ' : F z=F s+((-ε)*r:ℝ) := by
    change F z=F s-(ε*r:ℝ) at hZ
    rw [hZ]
    push_cast
    ring
  have hW' : F w=F s-((-ε)*q:ℝ) := by
    change F w=F s+(ε*q:ℝ) at hW
    rw [hW]
    push_cast
    ring
  have hB := dyson_opposite_steep_inverse_gradient_bound x ht hv hMass k hHalf
    (by simpa only [abs_neg] using hε) hr hq.le hz hw hZ' hW'
  rw [norm_sub_rev z w,norm_sub_conj_comm w z] at hB
  have hNe : w ≠ z := by
    intro he
    have hPhase := hW.symm.trans ((congrArg F he).trans hZ)
    have hReal := congrArg Complex.re hPhase
    simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re] at hReal
    have hε0 : ε ≠ 0 := by intro h;rw [h,abs_zero] at hε;norm_num at hε
    have hProd : ε*(q+r)=0 := by linarith only [hReal]
    exact (mul_ne_zero hε0 (by linarith only [hq,hr])) hProd
  exact puncturedUpperHalfPlane_pair_bound hw hz hNe
    (dysonPhaseInverseRadius_pos hq) (dysonPhaseInverseRadius_pos hr) hA hB

end
end AggarwalHuang
