import AggarwalHuang.DysonCriticalPhaseContinuity
import AggarwalHuang.DysonMidquantileHeightBound
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Actual positive saddles in a polynomial observation window

A real subordination point would have an integer-multiple-of-pi phase.
The actual quarter-unit band around a half-integer phase excludes that
possibility, so the genuine boundary point supplies the shifted saddle.
-/
namespace AggarwalHuang
open Set Filter MeasureTheory Complex
open scoped Topology
noncomputable section

lemma pi_integer_half_distance_ge (j k : ℕ) :
    Real.pi/2 ≤ |Real.pi*(j:ℝ)-Real.pi*((k:ℝ)+1/2)| := by
  have hHalf : (1/2:ℝ) ≤ |(j:ℝ)-((k:ℝ)+1/2)| := by
    by_cases hjk : j ≤ k
    · have h : (j:ℝ) ≤ k := Nat.cast_le.mpr hjk
      linarith [neg_abs_le ((j:ℝ)-((k:ℝ)+1/2))]
    · have hNat : k+1 ≤ j := by omega
      have h : (k:ℝ)+1 ≤ j := by exact_mod_cast hNat
      linarith [le_abs_self ((j:ℝ)-((k:ℝ)+1/2))]
  calc
    Real.pi/2=Real.pi*(1/2) := by ring
    _ ≤ Real.pi*|(j:ℝ)-((k:ℝ)+1/2)| := mul_le_mul_of_nonneg_left hHalf Real.pi_pos.le
    _ = |Real.pi*((j:ℝ)-((k:ℝ)+1/2))| := by rw [abs_mul,abs_of_pos Real.pi_pos]
    _ = _ := by congr 1;ring

theorem dysonSubordination_im_pos_of_phase_half_band {m : ℕ} (x : Fin (m+1) → ℝ)
    {t : ℝ} (ht : 0 < t) (k : ℕ) (a : ℝ)
    (hBand : |dysonCriticalImaginaryPhase x ht a-Real.pi*((k:ℝ)+1/2)| ≤ (1/4:ℝ)) :
    0 < (stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (a:ℂ)).im := by
  let μ : Measure ℝ := dysonEmpiricalLaw x
  let hμ := dysonEmpiricalLaw_ne_zero x
  let hτ := mul_pos ht (criticalCount_pos m)
  let w := stieltjesSubordination μ hμ hτ (a:ℂ)
  have hw : 0 ≤ w.im := by
    change 0 ≤ (stieltjesSubordination μ hμ hτ (a:ℂ)).im
    rw [stieltjesSubordination,if_neg (by simp)]
    simpa only [stieltjesBoundaryPoint,stieltjesSpectralPoint_im] using
      stieltjesVerticalRoot_nonneg μ (t*criticalCount m)⁻¹ (stieltjesSubordinationReal μ hμ hτ (a:ℂ))
  by_contra! hNot
  change w.im ≤ 0 at hNot
  have hw0 : w.im=0 := le_antisymm hNot hw
  have hwReal : w=(w.re:ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hw0)
  have hPhase : dysonCriticalImaginaryPhase x ht a=Real.pi*(gueCountAbove w.re x:ℝ) := by
    change (finiteDysonPhase t a x w).im=_
    rw [hwReal,im_finiteDysonPhase_ofReal_eq_count]
    simp only [Complex.ofReal_re]
  rw [hPhase] at hBand
  have hGap := pi_integer_half_distance_ge (gueCountAbove w.re x) k
  linarith [Real.pi_gt_three]

theorem dysonShiftedPhaseSaddle_data {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v P a : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4)) :
    let w := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
      (mul_pos ht (criticalCount_pos m)) (a:ℂ)
    0 < w.im ∧ dysonHeightMass x w.re w.im=t⁻¹ ∧ dysonGraphEdge t x w.re w.im=a ∧
      |(finiteDysonPhase t a x w).im-Real.pi*((k:ℝ)+1/2)| ≤ (1/4:ℝ) := by
  intro w
  have hReference : dysonCriticalImaginaryPhase x ht (dysonGraphEdge t x u v)=Real.pi*((k:ℝ)+1/2) := by
    unfold dysonCriticalImaginaryPhase
    rw [stieltjesSubordination_at_dysonSaddle x ht hv hMass]
    exact hHalf
  have hBand := dysonCriticalImaginaryPhase_small_shift x ht hP hN hInv hShift
  rw [hReference] at hBand
  have hPos := dysonSubordination_im_pos_of_phase_half_band x ht k a hBand
  have hData := dysonSaddle_of_subordination_im_pos x ht a hPos
  change 0 < w.im at hPos
  change dysonHeightMass x w.re w.im=t⁻¹ ∧ dysonGraphEdge t x w.re w.im=a at hData
  exact ⟨hPos,hData.1,hData.2,hBand⟩

theorem exists_dysonShiftedPhaseSaddle {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v P a : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (k : ℕ) (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hInv : t⁻¹ ≤ P)
    (hShift : |a-dysonGraphEdge t x u v| ≤ 1/(24*P^4)) :
    ∃ uₐ vₐ : ℝ,0 < vₐ ∧ dysonHeightMass x uₐ vₐ=t⁻¹ ∧ dysonGraphEdge t x uₐ vₐ=a ∧
      |(finiteDysonPhase t a x (stieltjesSpectralPoint uₐ vₐ)).im-Real.pi*((k:ℝ)+1/2)| ≤ (1/4:ℝ) := by
  let w := stieltjesSubordination (dysonEmpiricalLaw x : Measure ℝ) (dysonEmpiricalLaw_ne_zero x)
    (mul_pos ht (criticalCount_pos m)) (a:ℂ)
  obtain ⟨hPos,hMassₐ,hEdge,hBand⟩ := dysonShiftedPhaseSaddle_data x ht hv hMass k hHalf hP hN hInv hShift
  refine ⟨w.re,w.im,hPos,hMassₐ,hEdge,?_⟩
  have hEta : stieltjesSpectralPoint w.re w.im=w := by simp [stieltjesSpectralPoint]
  rwa [hEta]

end
end AggarwalHuang
