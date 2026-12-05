module

public import HalfSpaceKPZ.Polymer.BrownianMelonDriverRowLink
public import HalfSpaceKPZ.Polymer.GelfandTsetlinCoordinateTail

/-! # Fixed-rank deletion tails on the actual Brownian driver array -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

@[expose] def brownianMelonDriverTerminalDiameter (d : ℕ) (T : ℝ≥0)
    (w : ℕ → C(ℝ≥0,ℝ)) : ℝ :=
  let x := tropicalBrownianVisibleTerminalRow (brownianMelonDriverCompactVisible (d+1) T w)
  x (Fin.last (d+1))-x 0

@[expose] def brownianMelonDriverDeletionGap (d : ℕ) (T : ℝ≥0) (i : Fin (d+1))
    (w : ℕ → C(ℝ≥0,ℝ)) : ℝ :=
  tropicalBrownianVisibleTerminalRow (brownianMelonDriverCompactVisible (d+1) T w) i.succ -
    lineEnsembleTropicalMelon (fun j ↦ brownianMelonDriverLines w (j+1)) 0 d 0 i.rev.val (T:ℝ)

private theorem measurable_driverCompactVisible (d : ℕ) (T : ℝ≥0) :
    Measurable (brownianMelonDriverCompactVisible d T) := by
  have h : brownianMelonDriverCompactVisible d T =
      tropicalBrownianCompactVisible d T ∘ fun (w : ℕ → C(ℝ≥0,ℝ)) ↦
        brownianRankedDriver (fun i ↦ w i.val) :=
    funext (brownianMelonDriverCompactVisible_eq_rankedDriver d T)
  rw [h]
  exact (continuous_tropicalBrownianCompactVisible d T).measurable.comp
    (measurable_brownianRankedDriver.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.val))

private theorem ae_terminalRow_strict (d : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ f ∂brownianMelonDriverLaw.map (brownianMelonDriverCompactVisible d T),
      StrictMono (tropicalBrownianVisibleTerminalRow f) := by
  let R (w : ℕ → C(ℝ≥0,ℝ)) := brownianRankedDriver (d := d) (fun i ↦ w i.val)
  have mR : Measurable R := measurable_brownianRankedDriver.comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)
  have hV : brownianMelonDriverCompactVisible d T = tropicalBrownianCompactVisible d T ∘ R :=
    funext (brownianMelonDriverCompactVisible_eq_rankedDriver d T)
  rw [hV,← Measure.map_map (continuous_tropicalBrownianCompactVisible _ _).measurable mR]
  have hR : brownianMelonDriverLaw.map R = (brownianRankedDriverLaw d).toMeasure :=
    map_brownianMelonDriverLaw_rankedDriver d
  rw [hR,← ProbabilityMeasure.toMeasure_map]
  exact ae_tropicalBrownianVisibleTerminalRow_strict d hT

private theorem measurable_suffixTerminal (d : ℕ) (T : ℝ≥0) :
    Measurable (fun (w : ℕ → C(ℝ≥0,ℝ)) (i : Fin (d+1)) ↦ lineEnsembleTropicalMelon
      (fun j ↦ brownianMelonDriverLines w (j+1)) 0 d 0 i.rev.val (T:ℝ)) := by
  let g (w : ℕ → C(ℝ≥0,ℝ)) j := brownianMelonDriverLines w (j+1)
  have mg : Measurable g := Measurable.of_eval fun j ↦
    (measurable_pi_apply (j+1)).comp measurable_brownianMelonDriverLines
  apply Measurable.of_eval
  intro i
  exact ((((continuous_eval_const (T:ℝ)).comp (continuous_apply i.rev.val)).comp
    (continuous_lineEnsembleTropicalMelon 0 0 d)).measurable).comp mg

/-- A deterministic diameter cap gives an unconditional tail for deletion
at any rank, on the same Brownian driver array as the clock recursion. -/
theorem measure_brownianMelonDriver_deletionGap_le (d : ℕ) {T : ℝ≥0} (hT : 0 < T)
    (i : Fin (d+1)) {a L : ℝ} (ha : 0 ≤ a) :
    brownianMelonDriverLaw
      {w | brownianMelonDriverTerminalDiameter d T w ≤ L ∧
        a < brownianMelonDriverDeletionGap d T i w} ≤
      ENNReal.ofReal ((2:ℝ)^(d-i.val)*Real.exp (-((i.val:ℝ)*a/(2*L)))) := by
  let V := brownianMelonDriverCompactVisible (d+1) T
  let P := C(Fin (d+2) × Iic T,ℝ)
  let Q := Fin (d+1) → ℝ
  let x : P → Fin (d+2) → ℝ := tropicalBrownianVisibleTerminalRow
  let D (f : P) := x f (Fin.last (d+1))-x f 0
  let G (w : ℕ → C(ℝ≥0,ℝ)) : Q := fun j ↦ lineEnsembleTropicalMelon
    (fun j ↦ brownianMelonDriverLines w (j+1)) 0 d 0 j.rev.val (T:ℝ)
  let μ := brownianMelonDriverLaw
  let ν := μ.map V
  let B := ENNReal.ofReal ((2:ℝ)^(d-i.val)*Real.exp (-((i.val:ℝ)*a/(2*L))))
  let E : Set (P × Q) := {z | D z.1 ≤ L ∧ a < x z.1 i.succ-z.2 i}
  have mV : Measurable V := measurable_driverCompactVisible (d+1) T
  have mG : Measurable G := measurable_suffixTerminal d T
  have mx : Measurable x := measurable_tropicalBrownianVisibleTerminalRow (d+1) T
  have mD : Measurable D := ((measurable_pi_apply (Fin.last (d+1))).comp mx).sub
    ((measurable_pi_apply (0 : Fin (d+2))).comp mx)
  have mE : MeasurableSet E := (measurableSet_le (mD.comp measurable_fst) measurable_const).inter
    (measurableSet_lt measurable_const
      (((measurable_pi_apply _).comp (mx.comp measurable_fst)).sub
        ((measurable_pi_apply _).comp measurable_snd)))
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mV.aemeasurable).mpr inferInstance
  change μ ((fun w ↦ (V w,G w)) ⁻¹' E) ≤ B
  rw [← Measure.map_apply (mV.prodMk mG) mE,
    map_brownianMelonDriverLaw_visible_suffixTerminal_eq_compProd d hT,Measure.compProd_apply mE]
  calc
    _ ≤ ∫⁻ _ : P, B ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_terminalRow_strict (d+1) hT] with f hfx
      rw [Kernel.comap_apply]
      by_cases hf : D f ≤ L
      · have hSet : Prod.mk f ⁻¹' E = {y | a < x f i.succ-y i} := by
          ext y
          exact ⟨fun h ↦ h.2,fun h ↦ ⟨hf,h⟩⟩
        rw [hSet]
        refine (gelfandTsetlinRowKernel_coordinateGap_tail_le hfx i ha).trans ?_
        apply ENNReal.ofReal_le_ofReal
        have hD : 0 < D f := sub_pos.mpr (hfx Fin.last_pos)
        change (2:ℝ)^(d-i.val)*Real.exp (-((i.val:ℝ)*a/(2*D f))) ≤
          (2:ℝ)^(d-i.val)*Real.exp (-((i.val:ℝ)*a/(2*L)))
        gcongr
      · have hSet : Prod.mk f ⁻¹' E = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ hy ↦ hf hy.1
        rw [hSet,measure_empty]
        exact zero_le
    _ = B := by rw [lintegral_const,measure_univ,mul_one]

/-- In the coupled Brownian melons, deleting the first driver decreases
each ranked value at a deterministic positive time. -/
theorem ae_brownianMelonDriver_deletionGap_nonneg (d : ℕ) {T : ℝ≥0} (hT : 0 < T)
    (i : Fin (d+1)) :
    ∀ᵐ w ∂brownianMelonDriverLaw, 0 ≤ brownianMelonDriverDeletionGap d T i w := by
  let V := brownianMelonDriverCompactVisible (d+1) T
  let P := C(Fin (d+2) × Iic T,ℝ)
  let Q := Fin (d+1) → ℝ
  let G (w : ℕ → C(ℝ≥0,ℝ)) : Q := fun j ↦ lineEnsembleTropicalMelon
    (fun j ↦ brownianMelonDriverLines w (j+1)) 0 d 0 j.rev.val (T:ℝ)
  let x : P → Fin (d+2) → ℝ := tropicalBrownianVisibleTerminalRow
  let E : Set (P × Q) := {z | z.2 i ≤ x z.1 i.succ}
  have mx : Measurable x := measurable_tropicalBrownianVisibleTerminalRow (d+1) T
  have mE : MeasurableSet E := measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
    ((measurable_pi_apply i.succ).comp (mx.comp measurable_fst))
  have mVG : Measurable (fun w ↦ (V w,G w)) :=
    (measurable_driverCompactVisible (d+1) T).prodMk (measurable_suffixTerminal d T)
  have h := map_brownianMelonDriverLaw_visible_suffixTerminal_eq_compProd d hT
  change brownianMelonDriverLaw.map (fun w ↦ (V w,G w)) = _ at h
  have hAE : ∀ᵐ z ∂brownianMelonDriverLaw.map (fun w ↦ (V w,G w)), z ∈ E := by
    rw [h]
    apply Measure.ae_compProd_of_ae_ae mE
    filter_upwards [ae_terminalRow_strict (d+1) hT] with f hf
    rw [Kernel.comap_apply]
    filter_upwards [ae_gelfandTsetlinRowKernel_mem_interlacing hf] with y hy
    exact (hy i (mem_univ _)).2.le
  filter_upwards [(ae_map_iff mVG.aemeasurable mE).mp hAE] with w hw
  exact sub_nonneg.mpr hw

end HalfSpaceKPZ.Polymer
