module

public import HalfSpaceKPZ.Polymer.OConnellYorDurationNoise
public import HalfSpaceKPZ.Polymer.OConnellYorHistoryClockDilation

/-! # Exact duration dilation of the ordinary rescaled O’Connell–Yor partition -/

noncomputable section
public section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- A uniform single-path clock remains uniform after multiplication by
a positive duration factor. -/
theorem measurePreserving_oyJumpLaw_dilation (k : ℕ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    MeasurePreserving (fun (u : Fin k → ℝ) i ↦ α*u i) (oyJumpLaw k 0 t) (oyJumpLaw k 0 (α*t)) := by
  let C (u : Fin k → ℝ) (i : Fin k) := α*u i
  let μ := (volume : Measure (Fin k → ℝ)).restrict (oyJumpSimplex k 0 t)
  let ν := (volume : Measure (Fin k → ℝ)).restrict (oyJumpSimplex k 0 (α*t))
  let c := ENNReal.ofReal ((α^k)⁻¹)
  have hm : Measurable C := Measurable.of_eval fun _ ↦ measurable_const.mul (measurable_pi_apply _)
  have hMap : μ.map C = c • ν := map_restrict_oyJumpSimplex_dilation k hα t
  have hMass : μ univ = c * ν univ := by
    have h := congrArg (fun ρ : Measure (Fin k → ℝ) ↦ ρ univ) hMap
    rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,smul_apply,smul_eq_mul] at h
    exact h
  have h0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hα _))).ne'
  have hTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨hm,?_⟩
  change Measure.map C ((volume (oyJumpSimplex k 0 t))⁻¹ • μ) =
    (volume (oyJumpSimplex k 0 (α*t)))⁻¹ • ν
  rw [←show μ univ = volume (oyJumpSimplex k 0 t) from Measure.restrict_apply_univ _,
    ←show ν univ = volume (oyJumpSimplex k 0 (α*t)) from Measure.restrict_apply_univ _]
  rw [Measure.map_smul _ hm.aemeasurable,hMap,smul_smul,hMass,ENNReal.mul_inv (Or.inl h0) (Or.inl hTop),
    mul_comm c⁻¹,mul_assoc,ENNReal.inv_mul_cancel h0 hTop,mul_one]

private theorem oyWickPathIndicator_of_dilation (β : ℝ) (b k : ℕ) {α : ℝ} (hα : 0 < α)
    (t : ℝ) (u : Fin k → ℝ) (p : ℝ × ℝ) :
    oyWickPathIndicator β b k 0 (α*t) (fun i ↦ α*u i,p) =
      (√α)⁻¹ * oyWickPathIndicator (β*√α) b k 0 t (u,(p.1,p.2/α)) := by
  rw [oyWickPathIndicator,oyWickPathIndicator,oyPathTimes_dilation]
  have hS : ∑ i : Fin (k+1), (oySpatialStrip (b+(k-i.val)) ×ˢ
       Ioc (α*oyPathTimes 0 t u i.castSucc) (α*oyPathTimes 0 t u i.succ)).indicator
       (fun _ ↦ (1:ℝ)) p =
     ∑ i : Fin (k+1), (oySpatialStrip (b+(k-i.val)) ×ˢ
       Ioc (oyPathTimes 0 t u i.castSucc) (oyPathTimes 0 t u i.succ)).indicator
       (fun _ ↦ (1:ℝ)) (p.1,p.2/α) := by
    apply Finset.sum_congr rfl
    intro i _
    let a := oyPathTimes 0 t u i.castSucc
    let d := oyPathTimes 0 t u i.succ
    let S := oySpatialStrip (b+(k-i.val))
    have hM : p ∈ S ×ˢ Ioc (α*a) (α*d) ↔ (p.1,p.2/α) ∈ S ×ˢ Ioc a d := by
      simp only [Set.mem_prod,Set.mem_Ioc,lt_div_iff₀ hα,div_le_iff₀ hα]
      rw [mul_comm a,mul_comm d]
    change (S ×ˢ Ioc (α*a) (α*d)).indicator (fun _ ↦ (1:ℝ)) p =
      (S ×ˢ Ioc a d).indicator (fun _ ↦ (1:ℝ)) (p.1,p.2/α)
    by_cases hp : p ∈ S ×ˢ Ioc (α*a) (α*d)
    · rw [indicator_of_mem hp,indicator_of_mem (hM.mp hp)]
    · rw [indicator_of_notMem hp,indicator_of_notMem (hM.not.mp hp)]
  rw [hS,← mul_assoc]
  congr 1
  field_simp [(sqrt_pos.mpr hα).ne']

private theorem oyRescaledWickPathTest_dilation {N : ℕ} (hN : 0 < N)
    (β : ℝ) (b k : ℕ) {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t)
    (u : Fin k → ℝ) (hu : u ∈ oyJumpSimplex k 0 t) :
    oyDiffusiveNoisePullback N (oyWickPathTest β b k (oyPathTimes 0 (α*t) (fun i ↦ α*u i))) =
      oyDurationNoisePullback N hα (oyDiffusiveNoisePullback N (oyWickPathTest (β*√α) b k (oyPathTimes 0 t u))) := by
  let P := oyDiffusivePoint N
  let Q := oyDurationPoint N α
  have hQ : QuasiMeasurePreserving Q (volume : Measure (ℝ × ℝ)) volume :=
    quasiMeasurePreserving_oyDurationPoint N hα
  have hP : QuasiMeasurePreserving P (volume : Measure (ℝ × ℝ)) volume :=
    ⟨(measurable_oyDiffusivePoint N).aemeasurable,
      (map_volume_oyDiffusivePoint hN).symm ▸ Measure.smul_absolutelyContinuous⟩
  let v (i : Fin k) := α*u i
  have hv : v ∈ oyJumpSimplex k 0 (α*t) := by
    change u ∈ (fun w : Fin k → ℝ ↦ fun i ↦ α*w i) ⁻¹' oyJumpSimplex k 0 (α*t)
    rwa [oyJumpSimplex_preimage_dilation _ hα]
  let F := oyWickPathTest β b k (oyPathTimes 0 (α*t) v)
  let G := oyWickPathTest (β*√α) b k (oyPathTimes 0 t u)
  have hF := ae_oyWickPathTest_eq_indicator β b k (show (0:ℝ) ≤ 0 by rfl) (mul_pos hα ht) hv
  have hG := ae_oyWickPathTest_eq_indicator (β*√α) b k (show (0:ℝ) ≤ 0 by rfl) ht hu
  change oyDiffusiveNoisePullback N F = oyDurationNoisePullback N hα (oyDiffusiveNoisePullback N G)
  apply Lp.ext
  filter_upwards [coeFn_oyDiffusiveNoisePullback N F,hP.ae_eq_comp hF,
    coeFn_oyDurationNoisePullback N hα (oyDiffusiveNoisePullback N G),
    hQ.ae_eq_comp (coeFn_oyDiffusiveNoisePullback N G),hQ.ae (hP.ae_eq_comp hG)]
    with z h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply] at h₂ h₄ h₅
  rw [h₁,h₂,h₃,h₄,h₅,oyWickPathIndicator_of_dilation β b k hα t u (P z)]
  have hGeom : P (Q z) = ((P z).1,(P z).2/α) := oyDiffusivePoint_oyDurationPoint N hα z
  rw [←hGeom,mul_left_comm]

private theorem integrable_oyRescaledWickPath {N : ℕ} (hN : 0 < N) (β : ℝ) (b k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun u ↦ whiteNoiseWickExpL2 (oyDiffusiveNoisePullback N
      (oyWickPathTest β b k (oyPathTimes 0 t u)))) (oyJumpLaw k 0 t) := by
  have := isProbabilityMeasure_oyJumpLaw k ht
  have hc := (continuous_oyDiffusiveNoisePullback hN).comp
    ((continuous_oyWickPathTest β b k).comp (continuous_oyPathTimes (k := k) 0 t))
  refine integrable_whiteNoiseWickExpL2_comp hc.stronglyMeasurable
    (C := √((t-0)*β^2)) ?_
  filter_upwards [Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k 0 t).measurableSet)
    (volume (oyJumpSimplex k 0 t))⁻¹] with u hu
  have hSq : ‖oyDiffusiveNoisePullback N (oyWickPathTest β b k (oyPathTimes 0 t u))‖^2 =
      ‖oyWickPathTest β b k (oyPathTimes 0 t u)‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_oyDiffusiveNoisePullback hN,real_inner_self_eq_norm_sq]
  rw [←norm_sq_oyWickPathTest β b k (show (0:ℝ) ≤ 0 by rfl) (oyPathTimes_mem_lineEnsembleJumpTimes ht hu),
    ←hSq,Real.sqrt_sq (norm_nonneg _)]

/-- Exact dilation for the single-path Wick mixture on the common noise. -/
theorem oyRescaledWickPartitionL2_duration_dilation {N : ℕ} (hN : 0 < N)
    (β : ℝ) (b k : ℕ) {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) :
    oyRescaledWickPartitionL2 N β b k 0 (α*t) =
      Lp.compMeasurePreserving (oyDurationNoiseReindex N hα) (measurePreserving_oyDurationNoiseReindex N hα)
        (oyRescaledWickPartitionL2 N (β*√α) b k 0 t) := by
  let μ := oyJumpLaw k 0 t
  let ν := oyJumpLaw k 0 (α*t)
  let C (u : Fin k → ℝ) (i : Fin k) := α*u i
  let he := measurePreserving_oyDurationNoiseReindex N hα
  let Z : Lp ℝ 2 whiteNoiseLaw →L[ℝ] Lp ℝ 2 whiteNoiseLaw :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ he).toContinuousLinearMap
  let F (u : Fin k → ℝ) := oyDiffusiveNoisePullback N (oyWickPathTest (β*√α) b k (oyPathTimes 0 t u))
  let G (u : Fin k → ℝ) := oyDiffusiveNoisePullback N (oyWickPathTest β b k (oyPathTimes 0 (α*t) u))
  have hMap : MeasurePreserving C μ ν := measurePreserving_oyJumpLaw_dilation k hα t
  have hI : Integrable (fun u ↦ whiteNoiseWickExpL2 (F u)) μ :=
    integrable_oyRescaledWickPath hN (β*√α) b k ht
  have hG : StronglyMeasurable (fun u ↦ whiteNoiseWickExpL2 (G u)) :=
    (continuous_whiteNoiseWickExpL2.comp ((continuous_oyDiffusiveNoisePullback hN).comp
      ((continuous_oyWickPathTest β b k).comp (continuous_oyPathTimes 0 (α*t))))).stronglyMeasurable
  change (∫ u,whiteNoiseWickExpL2 (G u) ∂ν) = Z (∫ u,whiteNoiseWickExpL2 (F u) ∂μ)
  rw [← Z.integral_comp_comm hI,← hMap.map_eq,integral_map hMap.measurable.aemeasurable hG.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k 0 t).measurableSet)
    (volume (oyJumpSimplex k 0 t))⁻¹] with u hu
  change whiteNoiseWickExpL2 (G (C u)) = Lp.compMeasurePreserving (oyDurationNoiseReindex N hα) he
    (whiteNoiseWickExpL2 (F u))
  rw [compMeasurePreserving_oyDurationWickExp]
  exact congrArg whiteNoiseWickExpL2 (oyRescaledWickPathTest_dilation hN β b k hα ht u hu)

end HalfSpaceKPZ.Polymer
