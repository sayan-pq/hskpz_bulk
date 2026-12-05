module

public import HalfSpaceKPZ.Polymer.TropicalBrownianDysonGridTests
public import HalfSpaceKPZ.Polymer.BrownianMelonShiftedRectangle

/-! # Consistency of the finite and countable Brownian driver carriers -/

noncomputable section
public section

open MeasureTheory
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private theorem map_brownianMelonDriverLaw_initialRanks (d : ℕ) :
    brownianMelonDriverLaw.map (fun p (i : Fin (d+1)) ↦ p i.val) =
      Measure.pi (fun _ : Fin (d+1) ↦ brownianPathLaw) := by
  rw [brownianMelonDriverLaw,Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]

theorem map_brownianMelonDriverLaw_rankedDriver (d : ℕ) :
    brownianMelonDriverLaw.map (fun p ↦ brownianRankedDriver (d:=d) (fun i ↦ p i.val)) =
      (brownianRankedDriverLaw d : Measure C(Fin (d+1) × ℝ,ℝ)) := by
  have hM : Measurable (fun p (i : Fin (d+1)) ↦ p i.val : (ℕ → C(ℝ≥0,ℝ)) → _) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.val
  let P (_ : Fin (d+1)) : ProbabilityMeasure C(ℝ≥0,ℝ) := ⟨brownianPathLaw,inferInstance⟩
  change _ = ((ProbabilityMeasure.pi P).map (brownianRankedDriver (d:=d))).toMeasure
  rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_pi]
  change _ = (Measure.pi (fun _ : Fin (d+1) ↦ brownianPathLaw)).map brownianRankedDriver
  rw [← map_brownianMelonDriverLaw_initialRanks d,Measure.map_map measurable_brownianRankedDriver hM]
  rfl

/-- Native melon evaluation has the same finite-grid law on the original
independent Brownian driver array as on the packed finite driver law. -/
theorem map_brownianMelonDriverLaw_grid_eq_tropicalBrownianMelonLaw {r : ℕ}
    (d : ℕ) (T : Fin r → ℝ) :
    brownianMelonDriverLaw.map (fun p j (i : Fin (d+1)) ↦
      lineEnsembleTropicalMelon (brownianMelonDriverLines p) 0 d 0 i.rev.val (T j)) =
      (tropicalBrownianMelonLaw d : Measure C(Fin (d+1) × ℝ,ℝ)).map
        (fun f j (i : Fin (d+1)) ↦ f (i.rev,T j)) := by
  let R (p : ℕ → C(ℝ≥0,ℝ)) := brownianRankedDriver (d:=d) (fun i ↦ p i.val)
  let G (f : C(Fin (d+1) × ℝ,ℝ)) (j : Fin r) (i : Fin (d+1)) := f (i.rev,T j)
  have hR : Measurable R := measurable_brownianRankedDriver.comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)
  have hM := (continuous_tropicalNativeMelonPath d).measurable
  have hG : Measurable G := Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦
    ContinuousMap.measurable_eval _
  change _ = (tropicalBrownianMelonLaw d : Measure _).map G
  rw [tropicalBrownianMelonLaw,ProbabilityMeasure.toMeasure_map,
    ← map_brownianMelonDriverLaw_rankedDriver d,Measure.map_map hM hR,Measure.map_map hG (hM.comp hR)]
  congr 1
  funext p j i
  change lineEnsembleTropicalMelon (brownianMelonDriverLines p) 0 d 0 i.rev.val (T j) =
    lineEnsembleTropicalMelon (tropicalDriverLineSequence (R p)) 0 d 0 i.rev.val (T j)
  have he : ∀ u<d+1, brownianMelonDriverLines p u = tropicalDriverLineSequence (R p) u := by
    intro u hu
    rw [tropicalDriverLineSequence,dite_eq_left hu]
    rfl
  rw [lineEnsembleTropicalMelon_congr_active d 0 he i.rev]

end HalfSpaceKPZ.Polymer
