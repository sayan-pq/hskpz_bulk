import AHMeasureCompat
import AggarwalHuang.DeterministicProfileAverage

/-!
# The expectation comparison in Equation 11.20
-/

namespace AggarwalHuang

open Set MeasureTheory

noncomputable section

/-- A bounded particle count and a nearby random profile tail on a
good event have the stated expectation error against its conditional average. -/
theorem abs_integral_sub_conditional_profile_mean_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {G : Set Ω} (hG : MeasurableSet G) {H T : Ω → ℝ} (hHI : Integrable H P)
    (hTI : IntegrableOn T G P) {n ε a : ℝ} (hn : 0 ≤ n) (hε : 0 ≤ ε)
    (hH : ∀ ω,0 ≤ H ω ∧ H ω ≤ n) (ha : a ∈ Icc (0:ℝ) n)
    (hNear : ∀ ω ∈ G,|H ω-T ω| ≤ ε)
    (hMean : (∫ ω in G,T ω ∂P)=P.real G*a) :
    |(∫ ω,H ω ∂P)-a| ≤ ε+n*P.real Gᶜ := by
  have hMass : P.real G+P.real Gᶜ=1 := by
    simpa only [measureReal_univ_eq_one] using measureReal_add_measureReal_compl (μ := P) hG
  have hSplit := integral_add_compl hG hHI
  have hEq : (∫ ω in G,H ω-T ω ∂P)+(∫ ω in Gᶜ,H ω-a ∂P)=(∫ ω,H ω ∂P)-a := by
    rw [integral_sub hHI.integrableOn hTI,
      integral_sub hHI.integrableOn (integrable_const a),setIntegral_const,smul_eq_mul,hMean]
    have hMassA := congrArg (fun z : ℝ => z*a) hMass
    nlinarith only [hSplit,hMassA]
  have hGood : |∫ ω in G,H ω-T ω ∂P| ≤ ε*P.real G := by
    simpa only [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const (f := fun ω => H ω-T ω) (C := ε) (measure_ne_top P G).lt_top
      (fun ω hω => by simpa only [Real.norm_eq_abs] using hNear ω hω)
  have hBad : |∫ ω in Gᶜ,H ω-a ∂P| ≤ n*P.real Gᶜ := by
    have hPoint (ω : Ω) (_ : ω ∈ Gᶜ) : ‖H ω-a‖ ≤ n := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [(hH ω).1,ha.2],by linarith only [(hH ω).2,ha.1]⟩
    simpa only [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const
      (f := fun ω => H ω-a) (C := n) (measure_ne_top P Gᶜ).lt_top hPoint
  have hG₁ : P.real G ≤ 1 := by
    have hNon : 0 ≤ P.real Gᶜ := measureReal_nonneg
    linarith only [hMass,hNon]
  calc
    _ = |(∫ ω in G,H ω-T ω ∂P)+(∫ ω in Gᶜ,H ω-a ∂P)| := congrArg abs hEq.symm
    _ ≤ |∫ ω in G,H ω-T ω ∂P|+|∫ ω in Gᶜ,H ω-a ∂P| := abs_add_le _ _
    _ ≤ ε*P.real G+n*P.real Gᶜ := add_le_add hGood hBad
    _ ≤ _ := add_le_add_left ((mul_le_mul_of_nonneg_left hG₁ hε).trans_eq (mul_one ε)) _

/-- The normalized good-event average has the exact set-integral
identity needed for the profile mean comparison. -/
theorem setIntegral_eq_mass_mul_normalizedRestriction
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (G : Set Ω) (hPos : 0 < P G) (T : Ω → ℝ) :
    (∫ ω in G,T ω ∂P)=P.real G*(∫ ω,T ω ∂normalizedRestriction P G) := by
  have hMass : (P G).toReal ≠ 0 := (ENNReal.toReal_pos hPos.ne' (measure_ne_top P G)).ne'
  rw [normalizedRestriction,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    measureReal_def,← mul_assoc,mul_inv_cancel₀ hMass,one_mul]

end
end AggarwalHuang
