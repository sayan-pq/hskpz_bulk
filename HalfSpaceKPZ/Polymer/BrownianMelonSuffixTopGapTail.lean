module

public import HalfSpaceKPZ.Polymer.BrownianMelonDriverRowLink
public import HalfSpaceKPZ.Polymer.GelfandTsetlinTopGapTail

/-! # Exponential gap control at a Brownian suffix terminal -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Conditional on any observed compact melon event, the gap between
the full top and the shorter suffix top, normalized by the terminal
width divided by the number of remaining gaps, has exponential tail. -/
theorem measure_brownianMelonDriver_suffixTopGap_le
    (d : ℕ) (hd : 0 < d) {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a)
    (A : Set C(Fin (d+2) × Iic T,ℝ)) (mA : MeasurableSet A) :
    let V := brownianMelonDriverCompactVisible (d+1) T
    let Y (w : ℕ → C(ℝ≥0,ℝ)) := lineEnsembleTropicalMelon
      (fun j ↦ brownianMelonDriverLines w (j+1)) 0 d 0 0 (T:ℝ)
    let X (w : ℕ → C(ℝ≥0,ℝ)) := tropicalBrownianVisibleTerminalRow (V w)
    brownianMelonDriverLaw {w | V w ∈ A ∧
      a*(X w (Fin.last (d+1))-X w 0)/(d:ℝ) < X w (Fin.last (d+1))-Y w} ≤
      ENNReal.ofReal (Real.exp (-a))*brownianMelonDriverLaw (V ⁻¹' A) := by
  intro V Y X
  let μ := brownianMelonDriverLaw
  let P := C(Fin (d+2) × Iic T,ℝ)
  let Q := Fin (d+1) → ℝ
  let x : P → Fin (d+2) → ℝ := tropicalBrownianVisibleTerminalRow
  let U (f : P) := x f (Fin.last (d+1))
  let D (f : P) := U f-x f 0
  let G (w : ℕ → C(ℝ≥0,ℝ)) : Q := fun i ↦ lineEnsembleTropicalMelon
    (fun j ↦ brownianMelonDriverLines w (j+1)) 0 d 0 i.rev.val (T:ℝ)
  let R (w : ℕ → C(ℝ≥0,ℝ)) := brownianRankedDriver (d := d+1) (fun i ↦ w i.val)
  have mR : Measurable R := measurable_brownianRankedDriver.comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)
  have hV : V = tropicalBrownianCompactVisible (d+1) T ∘ R :=
    funext (brownianMelonDriverCompactVisible_eq_rankedDriver (d+1) T)
  have mV : Measurable V := hV ▸ (continuous_tropicalBrownianCompactVisible _ _).measurable.comp mR
  have mG : Measurable G := by
    let g (w : ℕ → C(ℝ≥0,ℝ)) j := brownianMelonDriverLines w (j+1)
    have mg : Measurable g := Measurable.of_eval fun j ↦
      (measurable_pi_apply (j+1)).comp measurable_brownianMelonDriverLines
    apply Measurable.of_eval
    intro i
    exact ((((continuous_eval_const (T:ℝ)).comp (continuous_apply i.rev.val)).comp
      (continuous_lineEnsembleTropicalMelon 0 0 d)).measurable).comp mg
  have hStrict : ∀ᵐ f ∂μ.map V, StrictMono (x f) := by
    rw [hV,← Measure.map_map (continuous_tropicalBrownianCompactVisible _ _).measurable mR]
    have hR : μ.map R = (brownianRankedDriverLaw (d+1)).toMeasure :=
      map_brownianMelonDriverLaw_rankedDriver (d+1)
    rw [hR,← ProbabilityMeasure.toMeasure_map]
    exact ae_tropicalBrownianVisibleTerminalRow_strict (d+1) hT
  let C := ENNReal.ofReal (Real.exp (-a))
  let E : Set (P × Q) := {z | z.1 ∈ A ∧ a*D z.1/(d:ℝ) < U z.1-z.2 (Fin.last d)}
  have mx : Measurable x := measurable_tropicalBrownianVisibleTerminalRow (d+1) T
  have mU : Measurable U := (measurable_pi_apply (Fin.last (d+1))).comp mx
  have mD : Measurable D := mU.sub ((measurable_pi_apply (0 : Fin (d+2))).comp mx)
  have mE : MeasurableSet E := (mA.preimage measurable_fst).inter
    (measurableSet_lt (((mD.const_mul a).div_const _).comp measurable_fst)
      ((mU.comp measurable_fst).sub ((measurable_pi_apply _).comp measurable_snd)))
  have hMap := map_brownianMelonDriverLaw_visible_suffixTerminal_eq_compProd d hT
  have hRead : {w | V w ∈ A ∧
      a*(X w (Fin.last (d+1))-X w 0)/(d:ℝ) < X w (Fin.last (d+1))-Y w} =
      (fun w ↦ (V w,G w)) ⁻¹' E := by
    ext w
    change (V w ∈ A ∧ a*D (V w)/(d:ℝ) < U (V w)-Y w) ↔
      (V w ∈ A ∧ a*D (V w)/(d:ℝ) < U (V w)-G w (Fin.last d))
    simp only [G,Y,Fin.rev_last,Fin.val_zero]
  let ν := μ.map V
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mV.aemeasurable).mpr inferInstance
  change μ _ ≤ C*μ (V ⁻¹' A)
  rw [hRead,← Measure.map_apply (mV.prodMk mG) mE, hMap, Measure.compProd_apply mE,
    ← Measure.map_apply mV mA]
  have he : C*ν A = ∫⁻ f, A.indicator (fun _ ↦ C) f ∂ν := by
    rw [lintegral_indicator_const mA,mul_comm]
  change (∫⁻ f, ((gelfandTsetlinRowKernel (d+1)).comap
    tropicalBrownianVisibleTerminalRow (measurable_tropicalBrownianVisibleTerminalRow (d+1) T))
      f (Prod.mk f ⁻¹' E) ∂ν) ≤ C*ν A
  rw [he]
  apply lintegral_mono_ae
  filter_upwards [hStrict] with f hfx
  rw [Kernel.comap_apply]
  by_cases hf : f ∈ A
  · rw [indicator_of_mem hf]
    have hD : 0 < D f := sub_pos.mpr (hfx Fin.last_pos)
    have hTest : 0 ≤ a*D f/(d:ℝ) := div_nonneg (mul_nonneg ha hD.le) (Nat.cast_nonneg _)
    have hSet : Prod.mk f ⁻¹' E =
        {y | a*D f/(d:ℝ) < x f (Fin.last (d+1))-y (Fin.last d)} := by
      ext y
      exact ⟨fun h ↦ h.2,fun h ↦ ⟨hf,h⟩⟩
    rw [hSet]
    refine (gelfandTsetlinRowKernel_topGap_tail_le hfx hTest).trans_eq ?_
    have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    change ENNReal.ofReal (Real.exp (-((d:ℝ)*(a*D f/(d:ℝ))/D f))) =
      ENNReal.ofReal (Real.exp (-a))
    congr 3
    field_simp
  · have h : Prod.mk f ⁻¹' E = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hy ↦ hf hy.1
    rw [indicator_of_notMem hf,h,measure_empty]

end HalfSpaceKPZ.Polymer
