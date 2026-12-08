import AggarwalHuang.HalfQuarticFirstMoment
import AggarwalHuang.HalfQuarticShiftedLogAnnulus
import AggarwalHuang.UndampedEndpointLogCutoff

/-! # Shifted endpoint logarithms on the full positive far-phase domain -/
namespace AggarwalHuang
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

theorem halfQuartic_shiftedLog_phase_far_integrable_integral_le {P c : ℝ}
    (hP : 1000000 ≤ P) (hcLower : (P^2)⁻¹/2 ≤ c) (hcUpper : c ≤ 2*(P^2)⁻¹) (hcOne : c ≤ 1) :
    let F := fun q : ℝ => halfExponentialQuarticPoleWeight q*|Real.log (|q-c|)|
    IntegrableOn F (Ioi ((P^2)⁻¹/10000)) volume ∧
      (∫ q in Ioi ((P^2)⁻¹/10000),F q) ≤ 100000000000*(Real.log P)^2 := by
  intro F
  let ε := (P^2)⁻¹/10000
  let Q := 100*(P^2)⁻¹
  let g := halfExponentialQuarticPoleWeight
  let M := fun q : ℝ => (2*Real.log P)*g q+g q*q
  have hP0 : 0 < P := by linarith only [hP]
  have hP1 : 1 ≤ P := by linarith only [hP]
  have hε₀ : 0 < (P^2)⁻¹ := by positivity
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hεQ : ε ≤ Q := by dsimp only [ε,Q];linarith only [hε₀]
  have hLog : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hHalf : (1/2:ℝ) ≤ Real.log P := (source_phase_annulus_log_cutoff_bound hP).2
  have hHalfSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hHalf 2
  have hεOne : (P^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hP1 (n:=2))
  have hc : 0 < c := (by positivity : 0 < (P^2)⁻¹/2).trans_le hcLower
  obtain ⟨hAnnI,hAnnB⟩ := halfQuartic_shiftedLog_phase_annulus_integrable_integral_le hP hcLower hcUpper hcOne
  change IntegrableOn F (Ioc ε Q) volume at hAnnI
  change (∫ q in Ioc ε Q,F q) ≤ 12000000000*(Real.log P)^2 at hAnnB
  obtain ⟨hGI,hGB⟩ := halfQuartic_phase_cutoff_integrable_integral_le hP
  have hSub : Ioi Q ⊆ Ioi ε := fun q hq => hεQ.trans_lt hq
  have hGTail : IntegrableOn g (Ioi Q) volume := hGI.mono_set hSub
  have hGBTail : (∫ q in Ioi Q,g q) ≤ 6000*Real.log P :=
    (setIntegral_mono_set hGI ((ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
      halfExponentialQuarticPoleWeight_nonneg (hε.trans hq).le) (ae_of_all _ fun _ hmem => hSub hmem)).trans hGB
  obtain ⟨hFirstI,hFirstB⟩ := halfQuartic_first_moment_integrable_integral_le
  have hSub0 : Ioi Q ⊆ Ioi (0:ℝ) := fun q hq => hQ.trans hq
  have hFirstTail : IntegrableOn (fun q => g q*q) (Ioi Q) volume := hFirstI.mono_set hSub0
  have hFirstBTail : (∫ q in Ioi Q,g q*q) ≤ 250000 :=
    (setIntegral_mono_set hFirstI ((ae_restrict_mem measurableSet_Ioi).mono fun q hq =>
      mul_nonneg (halfExponentialQuarticPoleWeight_nonneg hq.le) hq.le) (ae_of_all _ fun _ hmem => hSub0 hmem)).trans hFirstB
  have hMI : IntegrableOn M (Ioi Q) volume := (hGTail.const_mul (2*Real.log P)).add hFirstTail
  have hFM : Measurable F := by dsimp only [F,halfExponentialQuarticPoleWeight];fun_prop
  have hPoint (q : ℝ) (hq : q ∈ Ioi Q) : F q ≤ M q := by
    have hq0 : 0 < q := hQ.trans hq
    have hFar := abs_log_sub_far_phase_le hε₀ hεOne hcUpper hc.le hq.le
    have hLogBound : |Real.log (|q-c|)| ≤ 2*Real.log P+q := by
      have h := hFar.2
      rw [Real.log_inv,Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h]
    have h := mul_le_mul_of_nonneg_left hLogBound (halfExponentialQuarticPoleWeight_nonneg hq0.le)
    exact h.trans_eq (by dsimp only [F,M,g];ring)
  have hTailI : IntegrableOn F (Ioi Q) volume := hMI.mono' hFM.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun q hq => by
      rw [Real.norm_of_nonneg (mul_nonneg (halfExponentialQuarticPoleWeight_nonneg (hQ.trans hq).le) (abs_nonneg _))]
      exact hPoint q hq)
  have hCompare := integral_mono_ae hTailI hMI ((ae_restrict_mem measurableSet_Ioi).mono hPoint)
  have hMIntegral : (∫ q in Ioi Q,M q)=(2*Real.log P)*(∫ q in Ioi Q,g q)+(∫ q in Ioi Q,g q*q) := by
    dsimp only [M]
    rw [integral_add (hGTail.const_mul (2*Real.log P)) hFirstTail,integral_const_mul]
  rw [hMIntegral] at hCompare
  have hScale := mul_le_mul_of_nonneg_left hGBTail (by positivity : 0 ≤ 2*Real.log P)
  have hTailB : (∫ q in Ioi Q,F q) ≤ 2000000*(Real.log P)^2 := by
    nlinarith only [hCompare,hScale,hFirstBTail,hHalfSq]
  have hUnion : Ioc ε Q ∪ Ioi Q=Ioi ε := Ioc_union_Ioi_eq_Ioi hεQ
  have hAll : IntegrableOn F (Ioi ε) volume := by rw [←hUnion];exact hAnnI.union hTailI
  refine ⟨hAll,?_⟩
  change (∫ q in Ioi ε,F q) ≤ _
  rw [←hUnion,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hAnnI hTailI]
  nlinarith only [hAnnB,hTailB,pow_nonneg hLog 2]

theorem halfQuartic_shiftedLog_full_far_integrable_integral_le {P c : ℝ}
    (hP : 1000000 ≤ P)
    (hcLower : 5000*((P^2)⁻¹/10000) ≤ c)
    (hcUpper : c ≤ 20000*((P^2)⁻¹/10000)) (hcOne : c ≤ 1) :
    let F := fun q : ℝ => halfExponentialQuarticPoleWeight q*|Real.log (|q-c|)|
    IntegrableOn F (Ioi ((P^2)⁻¹/10000)) volume ∧
      (∫ q in Ioi ((P^2)⁻¹/10000),F q) ≤ 100000000000*(Real.log P)^2 := by
  exact halfQuartic_shiftedLog_phase_far_integrable_integral_le hP (by linarith only [hcLower])
    (by linarith only [hcUpper]) hcOne

end
end AggarwalHuang
