module

public import HalfSpaceKPZ.Polymer.TropicalBrownianMarkedCompactLaw
public import HalfSpaceKPZ.Polymer.TropicalBrownianFiberRowKernel

/-! # The row-chain representation of the actual Brownian terminal marks -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The terminal readout of the observed paths, in increasing order. -/
@[expose] def tropicalBrownianVisibleTerminalRow {d : ℕ} {T : ℝ≥0}
    (f : C(Fin (d+1) × Iic T,ℝ)) (i : Fin (d+1)) : ℝ :=
  f (i.rev,⟨T,le_rfl⟩)

theorem measurable_tropicalBrownianVisibleTerminalRow (d : ℕ) (T : ℝ≥0) :
    Measurable (tropicalBrownianVisibleTerminalRow (d := d) (T := T)) :=
  Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i.rev,(⟨T,le_rfl⟩ : Iic T))

theorem ae_tropicalBrownianVisibleTerminalRow_strict (d : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ f ∂((brownianRankedDriverLaw d).map (tropicalBrownianCompactVisible d T)).toMeasure,
      StrictMono (tropicalBrownianVisibleTerminalRow f) := by
  let P := tropicalBrownianCompactVisible d T
  let V := C(Fin (d+1) × Iic T,ℝ)
  let ρ := ((brownianRankedDriverLaw d).map P).toMeasure
  let G (f : V) (_ : Fin 1) := tropicalBrownianVisibleTerminalRow f
  have mG : Measurable G := Measurable.of_eval fun _ ↦
    measurable_tropicalBrownianVisibleTerminalRow d T
  have hEq : ρ.map G = (brownianRankedDriverLaw d).toMeasure.map
      (fun f ↦ (tropicalBrownianMarkedReadout (fun _ : Fin 1 ↦ T) T f).1) := by
    unfold ρ
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map mG (continuous_tropicalBrownianCompactVisible d T).measurable]
    rfl
  have ht : StrictMono (fun _ : Fin 1 ↦ T) := fun i j hij ↦ (hij.ne (Subsingleton.elim i j)).elim
  have hGrid := brownianMarkedReadout_terminal_strict d 0 (fun _ ↦ T) ht (fun _ ↦ hT)
  rw [← hEq] at hGrid
  have mE : Measurable (fun y : Fin 1 → Fin (d+1) → ℝ ↦ y (Fin.last 0)) :=
    measurable_pi_apply _
  have hS : MeasurableSet {y : Fin 1 → Fin (d+1) → ℝ | StrictMono (y (Fin.last 0))} :=
    mE (measurableSet_tropicalStrictRows (d+1))
  exact (ae_map_iff mG.aemeasurable hS).mp hGrid

/-- Given the full compact visible melon path, the terminal hidden
triangle can be sampled by the canonical neighboring-row chain starting
from the visible terminal row. -/
theorem brownianCompactMarked_eq_compProd_rowChain (d : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    ((brownianRankedDriverLaw d).map (tropicalBrownianCompactMarked d T)).toMeasure =
      ((brownianRankedDriverLaw d).map (tropicalBrownianCompactVisible d T)).toMeasure.compProd
        ((gelfandTsetlinTriangleKernel d).comap
          tropicalBrownianVisibleTerminalRow (measurable_tropicalBrownianVisibleTerminalRow d T)) := by
  rw [brownianCompactMarked_eq_compProd d hT]
  apply Measure.compProd_congr
  filter_upwards [ae_tropicalBrownianVisibleTerminalRow_strict d hT] with f hf
  exact (gelfandTsetlinTriangleKernel_eq_terminalFiber hf).symm

/-- The joint law of the observed visible melon and its highest hidden
row uses just one neighboring-row link, conditional on the terminal
visible row. -/
theorem brownianCompactMarked_firstRow_eq_compProd (d : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    (((brownianRankedDriverLaw (d+1)).map (tropicalBrownianCompactMarked (d+1) T)).toMeasure).map
        (fun p ↦ (p.1,fun (i : Fin (d+1)) ↦ p.2 (.inr i.rev))) =
      ((brownianRankedDriverLaw (d+1)).map (tropicalBrownianCompactVisible (d+1) T)).toMeasure.compProd
        ((gelfandTsetlinRowKernel (d+1)).comap
          tropicalBrownianVisibleTerminalRow (measurable_tropicalBrownianVisibleTerminalRow (d+1) T)) := by
  let Y := TropicalHiddenIndex (d+2) → ℝ
  let V := C(Fin (d+2) × Iic T,ℝ)
  let R (z : Y) (i : Fin (d+1)) := z (.inr i.rev)
  have mR : Measurable R := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  let ρ := ((brownianRankedDriverLaw (d+1)).map (tropicalBrownianCompactVisible (d+1) T)).toMeasure
  let K := (tropicalBrownianTerminalFiberKernel (d+2)).comap tropicalBrownianVisibleTerminalRow
    (measurable_tropicalBrownianVisibleTerminalRow (d+1) T)
  let W := (gelfandTsetlinRowKernel (d+1)).comap tropicalBrownianVisibleTerminalRow
    (measurable_tropicalBrownianVisibleTerminalRow (d+1) T)
  rw [brownianCompactMarked_eq_compProd (d+1) hT]
  change (ρ.compProd K).map (Prod.map (id : V → V) R) = ρ.compProd W
  rw [← Measure.compProd_map mR]
  apply Measure.compProd_congr
  filter_upwards [ae_tropicalBrownianVisibleTerminalRow_strict (d+1) hT] with f hf
  rw [Kernel.map_apply _ mR,show K f = tropicalBrownianTerminalFiberKernel (d+2)
    (tropicalBrownianVisibleTerminalRow f) from Kernel.comap_apply _ _ _]
  exact map_tropicalBrownianTerminalFiberKernel_firstRow hf

/-- In the exact first-row law, each hidden coordinate is the visible
melon's terminal coordinate after removing its first Brownian driver. -/
theorem tropicalBrownianCompactMarked_firstRow_eq_suffix (d : ℕ) (T : ℝ≥0)
    (f : C(Fin (d+2) × ℝ,ℝ)) (i : Fin (d+1)) :
    (tropicalBrownianCompactMarked (d+1) T f).2 (.inr i.rev) =
      lineEnsembleTropicalMelon (fun j ↦ tropicalDriverLineSequence f (j+1))
        0 d 0 i.rev.val (T:ℝ) := by
  change tropicalPackedMelon (fun j ↦ tropicalDriverLineSequence f (j+1))
    0 (d+1) i.rev.val (T:ℝ) = _
  rw [tropicalPackedMelon_eq_lineEnsembleTropicalMelon]

end HalfSpaceKPZ.Polymer
