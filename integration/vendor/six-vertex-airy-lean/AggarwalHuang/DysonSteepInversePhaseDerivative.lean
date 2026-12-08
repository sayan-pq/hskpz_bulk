import AggarwalHuang.DysonComplexPhaseInverseBall

/-!
# Actual inverse-gradient bounds on opposite steep phase levels

The disk radius is fixed by the distance to the critical phase and a
universal band width. Both ascent and descent directions are covered by
the real sign parameter. All holomorphic inverse disks are constructed.
-/

namespace AggarwalHuang

open Complex Set Metric
open scoped ComplexConjugate

noncomputable section

def dysonPhaseInverseRadius (q : ℝ) : ℝ := min (q/2) (1/2)

theorem dysonPhaseInverseRadius_pos {q : ℝ} (hq : 0 < q) :
    0 < dysonPhaseInverseRadius q := by
  unfold dysonPhaseInverseRadius
  exact lt_min (by positivity) (by norm_num)

theorem dysonPhaseInverseRadius_le_half (q : ℝ) : dysonPhaseInverseRadius q ≤ 1/2 := min_le_right _ _

theorem dysonPhaseInverseRadius_le {q : ℝ} (hq : 0 ≤ q) : dysonPhaseInverseRadius q ≤ q :=
  (min_le_left _ _).trans (by linarith only [hq])

theorem dyson_opposite_steep_inverse_gradient_bound {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v ε q r : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x
      (stieltjesSpectralPoint u v)).im=Real.pi*((k:ℝ)+1/2))
    (hε : |ε|=1) (hq : 0 < q) (hr : 0 ≤ r)
    {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im)
    (hW : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(ε*q:ℝ))
    (hZ : finiteDysonPhase t (dysonGraphEdge t x u v) x z=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(ε*r:ℝ)) :
    dysonPhaseInverseRadius q*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) w)⁻¹‖*(2*z.im)/
      (‖w-z‖*‖w-conj z‖) ≤ 2*Real.log (‖w-conj z‖/‖w-z‖) := by
  let E := dysonGraphEdge t x u v
  let F := finiteDysonPhase t E x
  let s := stieltjesSpectralPoint u v
  have hNorm (a : ℝ) (ha : 0 ≤ a) : ‖(ε*a:ℝ)‖=a := by
    rw [Real.norm_eq_abs,abs_mul,hε,one_mul,abs_of_nonneg ha]
  have hHalfW : (F w).im=Real.pi*((k:ℝ)+1/2) := by
    change F w=F s+(ε*q:ℝ) at hW
    rw [hW]
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hHalf
  have hCritical : dysonPhaseInverseRadius q ≤ ‖F w-F s‖ := by
    change F w=F s+(ε*q:ℝ) at hW
    rw [hW,add_sub_cancel_left,Complex.norm_real]
    exact (dysonPhaseInverseRadius_le hq.le).trans_eq (hNorm q hq.le).symm
  have hOpposite : dysonPhaseInverseRadius q ≤ ‖F w-F z‖ := by
    change F w=F s+(ε*q:ℝ) at hW
    change F z=F s-(ε*r:ℝ) at hZ
    have hEq : F w-F z=((ε*(q+r):ℝ):ℂ) := by rw [hW,hZ]; push_cast; ring
    rw [hEq,Complex.norm_real,hNorm (q+r) (by linarith only [hq,hr])]
    exact (dysonPhaseInverseRadius_le hq.le).trans (by linarith only [hr])
  exact dyson_inverse_phase_derivative_punctured_bound x ht hv hMass k hw hz hHalfW
    (dysonPhaseInverseRadius_pos hq) (dysonPhaseInverseRadius_le_half q) hCritical hOpposite

end
end AggarwalHuang
