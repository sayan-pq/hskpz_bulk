import AggarwalHuang.ExponentialCutoffShiftedLogMomentLargeScale
import AggarwalHuang.HalfExponentialQuarticPoleMoment

/-! # Genuine shifted-log integration on the intermediate phase annulus -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000

theorem halfQuartic_weight_le_cutoff_weight_on_unit {q : ℝ} (hq : 0 < q) (hqOne : q ≤ 1) :
    halfExponentialQuarticPoleWeight q ≤ 48*exponentialCutoffPoleWeight q := by
  have hExp : Real.exp (q/2) ≤ 3 :=
    (Real.exp_le_exp.mpr (by linarith only [hqOne] : q/2 ≤ 1)).trans (by linarith only [Real.exp_one_lt_d9])
  have hPower : (1+q)^4 ≤ 16 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+q) (by linarith only [hqOne] : 1+q ≤ 2) 4
    norm_num at h
    exact h
  have h := mul_le_mul hExp hPower (pow_nonneg (by positivity : 0 ≤ 1+q) 4) (by norm_num : (0:ℝ) ≤ 3)
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.exp (-q)*(1+q⁻¹))
  have hE : Real.exp (-q/2)=Real.exp (-q)*Real.exp (q/2) := by
    rw [←Real.exp_add]
    congr 1
    ring
  dsimp only [halfExponentialQuarticPoleWeight,exponentialCutoffPoleWeight]
  rw [hE]
  nlinarith only [h']

theorem source_phase_annulus_log_cutoff_bound {P : ℝ} (hP : 1000000 ≤ P) :
    |Real.log ((P^2)⁻¹/10000)| ≤ 3*Real.log P ∧ (1/2:ℝ) ≤ Real.log P := by
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹/10000 := by positivity
  have hε1 : (P^2)⁻¹/10000 ≤ 1 := by
    have h := inv_le_one_of_one_le₀ (one_le_pow₀ hP1 (n:=2))
    linarith only [h]
  have hLog : Real.log ((P^2)⁻¹/10000)= -2*Real.log P-Real.log 10000 := by
    rw [Real.log_div (by positivity : (P^2)⁻¹ ≠ 0) (by norm_num),Real.log_inv,Real.log_pow]
    ring
  have hCompare := Real.log_le_log (by norm_num : (0:ℝ)<10000) (by linarith only [hP] : 10000 ≤ P)
  have hHalf : (1/2:ℝ) ≤ Real.log P := by
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have hP₂ := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith only [hP] : 2 ≤ P)
    norm_num at h₂
    linarith only [h₂,hP₂]
  rw [abs_of_nonpos (Real.log_nonpos hε.le hε1),hLog]
  exact ⟨by linarith only [hCompare],hHalf⟩

theorem halfQuartic_phase_cutoff_integrable_integral_le {P : ℝ} (hP : 1000000 ≤ P) :
    IntegrableOn halfExponentialQuarticPoleWeight (Ioi ((P^2)⁻¹/10000)) volume ∧
      (∫ q in Ioi ((P^2)⁻¹/10000),halfExponentialQuarticPoleWeight q) ≤ 6000*Real.log P := by
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε : 0 < (P^2)⁻¹/10000 := by positivity
  have hε1 : (P^2)⁻¹/10000 ≤ 1 := by
    have h := inv_le_one_of_one_le₀ (one_le_pow₀ hP1 (n:=2))
    linarith only [h]
  obtain ⟨hI,hB⟩ := halfExponentialQuarticPoleWeight_integrable_integral_le hε hε1
  have hLog := source_phase_annulus_log_cutoff_bound hP
  refine ⟨hI,?_⟩
  have hLower := neg_abs_le (Real.log ((P^2)⁻¹/10000))
  linarith only [hB,hLog.1,hLog.2,hLower]

theorem halfQuartic_shiftedLog_phase_annulus_integrable_integral_le {P c : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1) :
    let T := Ioc ((P^2)⁻¹/10000) (100*(P^2)⁻¹)
    let F := fun q : ℝ => halfExponentialQuarticPoleWeight q*|Real.log (|q-c|)|
    IntegrableOn F T volume ∧ (∫ q in T,F q) ≤ 12000000000*(Real.log P)^2 := by
  intro T F
  let ε := (P^2)⁻¹/10000
  let G := fun q : ℝ => exponentialCutoffPoleWeight q*|Real.log (|q-c|)|
  have hP0 : 0 < P := by linarith only [hP]
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hc : 0 < c := (by positivity : 0 < (P^2)⁻¹/2).trans_le hcLower
  have hεc : ε ≤ c := by dsimp only [ε];linarith only [hcLower,inv_pos.mpr (sq_pos_of_pos hP0)]
  have hcScale : c ≤ 20000*ε := by dsimp only [ε];linarith only [hcUpper]
  obtain ⟨hGI,hGB⟩ := exponentialCutoff_shiftedLog_integrable_integral_le_twenty_thousand hε hc hεc hcScale hcOne
  have hSub : T ⊆ Ioi ε := fun _ h => h.1
  have hFM : Measurable F := by dsimp only [F,halfExponentialQuarticPoleWeight];fun_prop
  have hPoint (q : ℝ) (hq : q ∈ T) : F q ≤ 48*G q := by
    have hq0 : 0 < q := hε.trans hq.1
    have hScale : 100*(P^2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      apply (div_le_one (sq_pos_of_pos hP0)).mpr
      nlinarith only [hP,sq_nonneg (P-10)]
    have hqOne : q ≤ 1 := hq.2.trans hScale
    have h := mul_le_mul_of_nonneg_right (halfQuartic_weight_le_cutoff_weight_on_unit hq0 hqOne)
      (abs_nonneg (Real.log |q-c|))
    exact h.trans_eq (by dsimp only [F,G];ring)
  have hMajor : IntegrableOn (fun q => 48*G q) T volume := (hGI.mono_set hSub).const_mul 48
  have hFI : IntegrableOn F T volume := hMajor.mono' hFM.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun q hq => by
      have hNonneg : 0 ≤ F q := mul_nonneg
        (halfExponentialQuarticPoleWeight_nonneg (hε.trans hq.1).le) (abs_nonneg _)
      rw [Real.norm_of_nonneg hNonneg]
      exact hPoint q hq)
  have hComp := integral_mono_ae hFI hMajor ((ae_restrict_mem measurableSet_Ioc).mono hPoint)
  rw [integral_const_mul] at hComp
  have hGSub := setIntegral_mono_set hGI
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => by
      dsimp only [G,exponentialCutoffPoleWeight]
      have hq0 : 0 < q := hε.trans hq
      positivity) (ae_of_all _ fun _ h => hSub h)
  have hBound := hComp.trans (mul_le_mul_of_nonneg_left (hGSub.trans hGB) (by norm_num : (0:ℝ) ≤ 48))
  have hLogs := source_phase_annulus_log_cutoff_bound hP
  have hTerm : 1+|Real.log ε| ≤ 5*Real.log P := by
    dsimp only [ε]
    linarith only [hLogs.1,hLogs.2]
  have hSq := (sq_le_sq₀ (by positivity : 0 ≤ 1+|Real.log ε|)
    (by linarith only [hLogs.2] : 0 ≤ 5*Real.log P)).mpr hTerm
  refine ⟨hFI,hBound.trans ?_⟩
  nlinarith only [hSq]

end
end AggarwalHuang
