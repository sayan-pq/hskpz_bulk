import AggarwalHuang.HighRegionDerivativeBarrier
import AggarwalHuang.DysonMorseComplementCurveRegularity
import AggarwalHuang.DysonMorseComplementGradientEnds

/-!
# A descending phase branch cannot return from high imaginary height

Above the scale `sqrt (n*t)`, the imaginary phase gradient is positive.
The true descending velocity therefore points upward. A clipped-max
barrier handles every possible crossing of the high-height threshold.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem dysonHeightMass_mul_height_sq_le_count {n : ℕ} (x : Fin n → ℝ)
    (u : ℝ) {v : ℝ} (hv : 0 < v) : dysonHeightMass x u v*v^2 ≤ (n:ℝ) := by
  have hEach (i : Fin n) : (dysonDistanceSq (u-x i) v)⁻¹*v^2 ≤ 1 := by
    have hD : 0 < dysonDistanceSq (u-x i) v := by
      dsimp only [dysonDistanceSq]
      nlinarith only [sq_nonneg (u-x i),sq_pos_of_pos hv]
    rw [inv_mul_eq_div]
    apply (div_le_one hD).mpr
    dsimp only [dysonDistanceSq]
    nlinarith only [sq_nonneg (u-x i)]
  unfold dysonHeightMass
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun i _ => hEach i)).trans_eq (by simp)

theorem im_deriv_finiteDysonPhase_pos_of_high {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) {w : ℂ} (hw : 0 < w.im)
    (hHigh : (n:ℝ)*t < w.im^2) : 0 < (deriv (finiteDysonPhase t E x) w).im := by
  have hV : 0 < w.im^2 := sq_pos_of_pos hw
  have hJ : dysonHeightMass x w.re w.im ≤ (n:ℝ)/w.im^2 :=
    (le_div_iff₀ hV).mpr (dysonHeightMass_mul_height_sq_le_count x w.re hw)
  have hSmall : dysonHeightMass x w.re w.im < t⁻¹ := hJ.trans_lt (by
    rw [←one_div]
    exact (div_lt_div_iff₀ hV ht).mpr (by simpa only [one_mul] using hHigh))
  rw [deriv_finiteDysonPhase_eq_phaseGradient_upper x ht E hw]
  unfold finiteDysonPhaseGradient
  rw [im_finiteDysonPhase_gradient_eq_mass_defect]
  exact mul_pos hw (sub_pos.mpr hSmall)

theorem im_negative_inv_deriv_finiteDysonPhase_pos_of_high {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) {w : ℂ} (hw : 0 < w.im)
    (hHigh : (n:ℝ)*t < w.im^2) : 0 < (-(deriv (finiteDysonPhase t E x) w)⁻¹).im := by
  have hIm := im_deriv_finiteDysonPhase_pos_of_high x ht E hw hHigh
  have hNZ : deriv (finiteDysonPhase t E x) w ≠ 0 := by
    intro he
    rw [he] at hIm
    exact (lt_irrefl (0:ℝ)) hIm
  rw [Complex.neg_im,Complex.inv_im,neg_div,neg_neg]
  exact div_pos hIm (Complex.normSq_pos.mpr hNZ)

theorem dyson_descending_branch_im_ge_of_high_seed {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)-(q.val:ℂ))
    (q₀ : Ioi (0:ℝ)) (hSeed : Real.sqrt ((m+1:ℕ)*t) < (W q₀).im)
    {q : Ioi (0:ℝ)} (hq : q₀ ≤ q) : (W q₀).im ≤ (W q).im := by
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let Z := positiveCurveExtension W s
  let y (r : ℝ) := (Z r).im
  let D (r : ℝ) := (-(deriv Φ (Z r))⁻¹).im
  have hNeg (r : Ioi (0:ℝ)) : Φ (W r)=Φ s+(r.val:ℂ)*((-1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_neg,Complex.ofReal_one,mul_neg_one,sub_eq_add_neg] using hPhase r
  have hC : ContinuousOn y (Icc q₀.val q.val) := Complex.continuous_im.comp_continuousOn
    ((continuousOn_positiveCurveExtension_Ioi W s).mono (fun _ hr => mem_Ioi.mpr (q₀.prop.trans_le hr.1)))
  have hDeriv (r : ℝ) (hr : r ∈ Ico q₀.val q.val) :
      HasDerivWithinAt y (D r) (Ioi r) r := by
    have h := hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass (σ := -1)
      (by norm_num) W hUpper hNeg (q₀.prop.trans_le hr.1)
    have hD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h
    unfold y D Z Φ s
    simpa only [Function.comp_def,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,Complex.imCLM_apply] using hD.hasDerivWithinAt
  have hHigh (r : ℝ) (hr : r ∈ Ico q₀.val q.val)
      (hR : Real.sqrt ((m+1:ℕ)*t) < y r) : 0 ≤ D r := by
    have hPos : 0 < (Z r).im := by
      rw [show Z r= W ⟨r,mem_Ioi.mpr (q₀.prop.trans_le hr.1)⟩ by exact positiveCurveExtension_of_pos W s _]
      exact hUpper _
    have hSq : ((m+1:ℕ):ℝ)*t < (Z r).im^2 := by
      have hNN : 0 ≤ ((m+1:ℕ):ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht.le
      have hS := Real.sq_sqrt hNN
      have hSNN := Real.sqrt_nonneg (((m+1:ℕ):ℝ)*t)
      change Real.sqrt (((m+1:ℕ):ℝ)*t) < (Z r).im at hR
      nlinarith only [hS,hSNN,hR]
    exact (im_negative_inv_deriv_finiteDysonPhase_pos_of_high x ht _ hPos hSq).le
  have hStart : Real.sqrt (((m+1:ℕ):ℝ)*t) < y q₀.val := by
    simpa only [y,Z,positiveCurveExtension_of_pos W s q₀.prop] using hSeed
  have h := le_endpoint_of_nonneg_right_derivative_above_threshold hq hC hDeriv hHigh hStart
  simpa only [y,Z,positiveCurveExtension_of_pos W s q₀.prop,positiveCurveExtension_of_pos W s q.prop] using h

end
end AggarwalHuang
