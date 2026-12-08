import AggarwalHuang.ReflectedCurveRightTailIntegral
import AggarwalHuang.DysonCriticalPhaseRange
import AggarwalHuang.DysonFarRightAscentVelocityCone
import AggarwalHuang.DysonGlobalSteepArcs

/-! # Genuine L1 of an actual far-right reflected ascent resolvent tail -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_reflected_right_ascent_tail_integrable_integral_norm_le
    {m : ℕ} (x : Fin (m+1) → ℝ) {t u v P a R : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (hP : 0 < P) (hN : ((m+1:ℕ):ℝ) ≤ P) (hT : t ≤ P)
    (hSource : ∀ i,|x i| ≤ P) (hE : |dysonGraphEdge t x u v| ≤ P)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (ha : 0 < a) (hR : 3*P ≤ R)
    (hFar : ∀ q ∈ Ici a,R ≤ (positiveCurveExtension W (stieltjesSpectralPoint u v) q).re)
    (w : ℂ) (hW : |w.re| ≤ R/2) :
    let U := positiveCurveExtension W (stieltjesSpectralPoint u v)
    let V := fun q => (deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (U q))⁻¹
    let g := fun q => V q/(w-U q)-conj (V q)/(w-conj (U q))
    IntegrableOn g (Ioi a) volume ∧
      (∫ q in Ioi a,‖g q‖) ≤ 16*((U a).im/(U a).re) ∧
      (∫ q in Ioi a,‖g q‖) ≤ 24*t*((m+1:ℕ):ℝ)*Real.pi/(U a).re^2 := by
  intro U V g
  have hRange := im_finiteDysonPhase_at_saddle_mem_count_interval x ht hv hSource hMass
  have hR0 : 0 < R := (by positivity : (0:ℝ) < 3*P).trans_le hR
  have hPos (q : ℝ) (hq : q ∈ Ici a) : 0 < q := ha.trans_le hq
  have hUC : ContinuousOn U (Ici a) :=
    (continuousOn_positiveCurveExtension_Ioi W (stieltjesSpectralPoint u v)).mono (fun q hq => hPos q hq)
  have hVC : ContinuousOn V (Ici a) := by
    simpa only [Complex.ofReal_one,one_mul] using
      (continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass (σ:=1) (by norm_num)
        W hUpper (fun q => by simpa only [Complex.ofReal_one,mul_one] using hPhase q)).mono
          (fun q hq => hPos q hq)
  have hD (q : ℝ) (hq : a < q) : HasDerivAt U (V q) q := by
    simpa only [Complex.ofReal_one,one_mul] using hasDerivAt_positiveCurveExtension_of_steepPhase
      x ht hv hMass (σ:=1) (by norm_num) W hUpper
        (fun r => by simpa only [Complex.ofReal_one,mul_one] using hPhase r) (ha.trans hq)
  have hUU (q : ℝ) (hq : q ∈ Ici a) : 0 < (U q).im := by
    simpa only [U,positiveCurveExtension_of_pos W _ (hPos q hq)] using hUpper ⟨q,hPos q hq⟩
  have hData (q : ℝ) (hq : q ∈ Ici a) :
      0 < (V q).re ∧ (V q).im ≤ 0 ∧ ‖V q‖ ≤ 2*(V q).re ∧
      (U q).im ≤ t*((m+1:ℕ):ℝ)*Real.pi/((U q).re-dysonGraphEdge t x u v) := by
    apply dyson_far_right_ascent_velocity_cone x ht hP hN hT hSource hE hRange.2 (hUU q hq)
      (by linarith only [hFar q hq,hR])
    rw [show U q=W ⟨q,hPos q hq⟩ from positiveCurveExtension_of_pos W _ (hPos q hq),hPhase]
    simp only [Complex.add_im,Complex.ofReal_im,add_zero]
  have hI := integrable_reflected_curve_resolvent_right_tail_and_integral_norm_le hR0 U V w hUC hVC hD
    (fun q hq => (hUU q hq).le) hFar (fun q hq => (hData q hq).2.1)
    (fun q hq => (hData q hq).2.2.1) hW
  refine ⟨hI.1,hI.2,hI.2.trans ?_⟩
  let u₀ := (U a).re
  let d₀ := (U a).re-dysonGraphEdge t x u v
  have hu₀ : 0 < u₀ := by dsimp only [u₀];linarith only [hFar a (mem_Ici.mpr le_rfl),hR0]
  have hd₀ : 0 < d₀ := by
    dsimp only [d₀]
    linarith only [hFar a (mem_Ici.mpr le_rfl),hR,(abs_le.mp hE).2,hP]
  have hRatio : 16*u₀ ≤ 24*d₀ := by
    dsimp only [u₀,d₀]
    linarith only [hFar a (mem_Ici.mpr le_rfl),hR,(abs_le.mp hE).2]
  have hHeight := (le_div_iff₀ hd₀).mp (hData a (mem_Ici.mpr le_rfl)).2.2.2
  have hScaled := mul_le_mul_of_nonneg_left hRatio (hUU a (mem_Ici.mpr le_rfl)).le
  have hBudget : 16*(U a).im*u₀ ≤ 24*(t*((m+1:ℕ):ℝ)*Real.pi) := by
    nlinarith only [hScaled,hHeight]
  apply (le_div_iff₀ (sq_pos_of_pos hu₀)).mpr
  have hEq : (16*((U a).im/u₀))*u₀^2=16*(U a).im*u₀ := by field_simp [hu₀.ne']
  change (16*((U a).im/u₀))*u₀^2 ≤ _
  rw [hEq]
  exact hBudget.trans_eq (by ring)

end
end AggarwalHuang
