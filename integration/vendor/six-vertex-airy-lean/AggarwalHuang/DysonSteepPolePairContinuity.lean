import AggarwalHuang.DysonGlobalSteepPolePair

/-!
# Continuity of genuine inverse-gradient pole pairs on positive phases
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

def dysonSteepPolePairKernel {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (W Z : C(Ioi (0:ℝ),ℂ)) (s : ℂ) (p : ℝ × ℝ) : ℝ :=
  ‖(deriv (finiteDysonPhase t E x) (positiveCurveExtension W s p.1))⁻¹‖*
    ‖(deriv (finiteDysonPhase t E x) (positiveCurveExtension Z s p.2))⁻¹‖/
      ‖positiveCurveExtension W s p.1-positiveCurveExtension Z s p.2‖^2

theorem continuousOn_dysonSteepPolePairKernel {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (W Z : C(Ioi (0:ℝ),ℂ)) (hWUpper : ∀ q, 0 < (W q).im) (hZUpper : ∀ r, 0 < (Z r).im)
    (hWPhase : ∀ q, finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (hZPhase : ∀ r, finiteDysonPhase t (dysonGraphEdge t x u v) x (Z r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(r.val:ℂ)) :
    ContinuousOn (dysonSteepPolePairKernel x t (dysonGraphEdge t x u v) W Z
      (stieltjesSpectralPoint u v)) (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := by
  let E := dysonGraphEdge t x u v
  let F := finiteDysonPhase t E x
  let s := stieltjesSpectralPoint u v
  let S := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  let w (p : ℝ × ℝ) := positiveCurveExtension W s p.1
  let z (p : ℝ × ℝ) := positiveCurveExtension Z s p.2
  have hWC : ContinuousOn w S := (continuousOn_positiveCurveExtension_Ioi W s).comp
    continuous_fst.continuousOn (fun _ hp => hp.1)
  have hZC : ContinuousOn z S := (continuousOn_positiveCurveExtension_Ioi Z s).comp
    continuous_snd.continuousOn (fun _ hp => hp.2)
  have hWU (p : ℝ × ℝ) (hp : p ∈ S) : 0 < (w p).im := by
    dsimp only [w]
    rw [positiveCurveExtension_of_pos W s hp.1]
    exact hWUpper _
  have hZU (p : ℝ × ℝ) (hp : p ∈ S) : 0 < (z p).im := by
    dsimp only [z]
    rw [positiveCurveExtension_of_pos Z s hp.2]
    exact hZUpper _
  have hWPhase' (p : ℝ × ℝ) (hp : p ∈ S) : F (w p)=F s-(p.1:ℂ) := by
    dsimp only [w]
    rw [positiveCurveExtension_of_pos W s hp.1]
    exact hWPhase _
  have hZPhase' (p : ℝ × ℝ) (hp : p ∈ S) : F (z p)=F s+(p.2:ℂ) := by
    dsimp only [z]
    rw [positiveCurveExtension_of_pos Z s hp.2]
    exact hZPhase _
  have hWS (p : ℝ × ℝ) (hp : p ∈ S) : w p ≠ s := by
    intro he
    have h := hWPhase' p hp
    rw [he] at h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.ofReal_re] at hr
    have hp0 : 0 < p.1 := hp.1
    linarith only [hr,hp0]
  have hZS (p : ℝ × ℝ) (hp : p ∈ S) : z p ≠ s := by
    intro he
    have h := hZPhase' p hp
    rw [he] at h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re] at hr
    have hp0 : 0 < p.2 := hp.2
    linarith only [hr,hp0]
  have hWDeriv : ContinuousOn (fun p => (deriv F (w p))⁻¹) S :=
    ((continuousOn_deriv_finiteDysonPhase_upper x ht E).comp hWC hWU).inv₀
      (fun p hp => deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass (hWU p hp) (hWS p hp))
  have hZDeriv : ContinuousOn (fun p => (deriv F (z p))⁻¹) S :=
    ((continuousOn_deriv_finiteDysonPhase_upper x ht E).comp hZC hZU).inv₀
      (fun p hp => deriv_finiteDysonPhase_ne_zero_off_saddle x ht hv hMass (hZU p hp) (hZS p hp))
  have hDistinct (p : ℝ × ℝ) (hp : p ∈ S) : w p-z p ≠ 0 := by
    intro he
    have h := (hWPhase' p hp).symm.trans ((congrArg F (sub_eq_zero.mp he)).trans (hZPhase' p hp))
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re] at hr
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    linarith only [hr,hp1,hp2]
  exact (hWDeriv.norm.mul hZDeriv.norm).div ((hWC.sub hZC).norm.pow 2)
    (fun p hp => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hDistinct p hp)))

theorem inv_dysonPhaseInverseRadius_le {q : ℝ} (hq : 0 < q) :
    (dysonPhaseInverseRadius q)⁻¹ ≤ 2*(1+q⁻¹) := by
  by_cases hq1 : q ≤ 1
  · rw [dysonPhaseInverseRadius,min_eq_left (by linarith only [hq1]),inv_div,div_eq_mul_inv]
    have hInv : 0 ≤ q⁻¹ := inv_nonneg.mpr hq.le
    linarith only [hInv]
  · rw [dysonPhaseInverseRadius,min_eq_right (by linarith only [hq1])]
    have hInv : 0 ≤ q⁻¹ := inv_nonneg.mpr hq.le
    norm_num only [one_div,inv_div,inv_one]
    linarith only [hInv]

theorem polePair_le_of_phaseInverseRadii {q r K B : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hB : 0 ≤ B)
    (h : dysonPhaseInverseRadius q*dysonPhaseInverseRadius r*K ≤ 4*B) :
    K ≤ 16*(1+q⁻¹)*(1+r⁻¹)*B := by
  have hRq := dysonPhaseInverseRadius_pos hq
  have hRr := dysonPhaseInverseRadius_pos hr
  have hK' : K=(dysonPhaseInverseRadius q*dysonPhaseInverseRadius r*K)*
      ((dysonPhaseInverseRadius q)⁻¹*(dysonPhaseInverseRadius r)⁻¹) := by
    field_simp [hRq.ne',hRr.ne']
  have hInv := mul_le_mul (inv_dysonPhaseInverseRadius_le hq) (inv_dysonPhaseInverseRadius_le hr)
    (inv_nonneg.mpr hRr.le) (by positivity : 0 ≤ 2*(1+q⁻¹))
  calc
    K ≤ (4*B)*((dysonPhaseInverseRadius q)⁻¹*(dysonPhaseInverseRadius r)⁻¹) := by
      rw [hK']
      exact mul_le_mul_of_nonneg_right h (mul_nonneg (inv_nonneg.mpr hRq.le) (inv_nonneg.mpr hRr.le))
    _ ≤ (4*B)*((2*(1+q⁻¹))*(2*(1+r⁻¹))) :=
      mul_le_mul_of_nonneg_left hInv (mul_nonneg (by norm_num) hB)
    _ = _ := by ring

end
end AggarwalHuang
