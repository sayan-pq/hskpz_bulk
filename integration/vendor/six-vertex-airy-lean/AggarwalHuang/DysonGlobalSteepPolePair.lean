import AggarwalHuang.DysonSteepInversePhasePair
import AggarwalHuang.DysonGlobalSteepLogKernel

/-!
# A source-controlled bound for actual global steep pole pairs

The true inverse gradients are controlled by their constructed phase
disks. The verified global logarithmic distance estimates turn the pole
factor into an explicit polynomial in the phase sum and its logarithm.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology ComplexConjugate

noncomputable section

theorem dyson_global_steep_pole_pair_bound_of_commonCap {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v A P : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2)) (hA : 0 ≤ A) (hX : ∀ i, |x i| ≤ A)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInvT : t⁻¹ ≤ P)
    (hAP : A ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ))
    (hWEndpoint : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v)))
    (hZEndpoint : Tendsto Z (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))
      (𝓝 (stieltjesSpectralPoint u v))) (q r : Ioi (0:ℝ)) :
    dysonPhaseInverseRadius q.val*dysonPhaseInverseRadius r.val*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (W q))⁻¹‖*
      ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (Z r))⁻¹‖/‖W q-Z r‖^2 ≤
        4*(1+(2*(Real.log 768+6*Real.log P)+10*(q.val+r.val)+
          |Real.log (q.val+r.val)|)^2) := by
  let F := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  have hW : F (W q)=F s+((-1:ℝ)*q.val:ℝ) := by
    simpa only [F,s,neg_one_mul,Complex.ofReal_neg,sub_eq_add_neg] using hWPhase q
  have hZ : F (Z r)=F s-((-1:ℝ)*r.val:ℝ) := by
    simpa only [F,s,neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZPhase r
  have hPair := dyson_opposite_steep_inverse_gradient_pair_bound x ht hv hMass k hHalf
    (by norm_num : |(-1:ℝ)|=1) q.prop r.prop (hWUpper q) (hZUpper r) hW hZ
  obtain ⟨hSame,hCross⟩ := dyson_global_steep_pair_log_bounds_of_commonCap x ht hv hMass k hHalf hA hX
    hP hN hT hInvT hAP hE W Z hWUpper hZUpper hWPhase hZPhase hWEndpoint hZEndpoint q r
  have hD : 0 < ‖W q-Z r‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hEq := (hWPhase q).symm.trans ((congrArg F (sub_eq_zero.mp he)).trans (hZPhase r))
    have hReal := congrArg Complex.re hEq
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hReal
    have hq : 0 < q.val := q.prop
    have hr : 0 < r.val := r.prop
    linarith only [hReal,hq,hr]
  have hDist := norm_sub_lt_norm_sub_conj_of_im_pos (hWUpper q) (hZUpper r)
  have hDC : 0 < ‖W q-conj (Z r)‖ := hD.trans hDist
  have hLogNonneg : 0 ≤ Real.log (‖W q-conj (Z r)‖/‖W q-Z r‖) :=
    Real.log_nonneg ((le_div_iff₀ hD).mpr (by simpa using hDist.le))
  have hLogBound : Real.log (‖W q-conj (Z r)‖/‖W q-Z r‖) ≤
      2*(Real.log 768+6*Real.log P)+10*(q.val+r.val)+|Real.log (q.val+r.val)| := by
    rw [Real.log_div hDC.ne' hD.ne']
    have hC := le_abs_self (Real.log ‖W q-conj (Z r)‖)
    have hS := neg_le_abs (Real.log ‖W q-Z r‖)
    change |Real.log ‖W q-conj (Z r)‖| ≤ _ at hCross
    linarith only [hCross,hSame,hC,hS]
  have hSq := (sq_le_sq₀ hLogNonneg (hLogNonneg.trans hLogBound)).mpr hLogBound
  exact hPair.trans (by nlinarith only [hSq])

end
end AggarwalHuang
