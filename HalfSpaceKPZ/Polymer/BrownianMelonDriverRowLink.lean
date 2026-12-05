module

public import HalfSpaceKPZ.Polymer.TropicalBrownianMarkedRowChain

/-! # The terminal suffix row link on the original Brownian driver array -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- The compact native melon on the actual infinite Brownian driver
array, retaining only its active lines. -/
@[expose] def brownianMelonDriverCompactVisible (d : ℕ) (T : ℝ≥0)
    (w : ℕ → C(ℝ≥0,ℝ)) : C(Fin (d+1) × Iic T,ℝ) where
  toFun p := lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 d 0 p.1.val (p.2.val:ℝ)
  continuous_toFun := by
    rw [continuous_prod_of_discrete_left]
    intro i
    exact (lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 d 0 i.val).continuous.comp
      (NNReal.continuous_coe.comp continuous_subtypeVal)

private theorem tropicalDriverLineSequence_rankedDriver_active (d : ℕ)
    (w : ℕ → C(ℝ≥0,ℝ)) (i : ℕ) (hi : i < d+1) :
    tropicalDriverLineSequence (brownianRankedDriver (d := d) (fun j ↦ w j.val)) i =
      brownianMelonDriverLines w i := by
  rw [tropicalDriverLineSequence,dite_eq_left hi]
  rfl

theorem brownianMelonDriverCompactVisible_eq_rankedDriver (d : ℕ) (T : ℝ≥0)
    (w : ℕ → C(ℝ≥0,ℝ)) :
    brownianMelonDriverCompactVisible d T w =
      tropicalBrownianCompactVisible d T (brownianRankedDriver (fun i ↦ w i.val)) := by
  ext p
  change lineEnsembleTropicalMelon (brownianMelonDriverLines w) 0 d 0 p.1.val (p.2.val:ℝ) =
    lineEnsembleTropicalMelon
      (tropicalDriverLineSequence (brownianRankedDriver (d := d) (fun i ↦ w i.val)))
      0 d 0 p.1.val (p.2.val:ℝ)
  rw [lineEnsembleTropicalMelon_congr_active d 0
    (tropicalDriverLineSequence_rankedDriver_active d w) p.1]

/-- Conditional on the full original melon on the compact interval, the
terminal row of the native melon formed by removing the first Brownian
driver has the exact neighboring-row kernel. -/
theorem map_brownianMelonDriverLaw_visible_suffixTerminal_eq_compProd
    (d : ℕ) {T : ℝ≥0} (hT : 0 < T) :
    brownianMelonDriverLaw.map (fun w ↦
      (brownianMelonDriverCompactVisible (d+1) T w,
        fun i : Fin (d+1) ↦ lineEnsembleTropicalMelon
          (fun j ↦ brownianMelonDriverLines w (j+1)) 0 d 0 i.rev.val (T:ℝ))) =
      (brownianMelonDriverLaw.map (brownianMelonDriverCompactVisible (d+1) T)).compProd
        ((gelfandTsetlinRowKernel (d+1)).comap
          tropicalBrownianVisibleTerminalRow (measurable_tropicalBrownianVisibleTerminalRow (d+1) T)) := by
  let R (w : ℕ → C(ℝ≥0,ℝ)) := brownianRankedDriver (d := d+1) (fun i ↦ w i.val)
  let P := tropicalBrownianCompactVisible (d+1) T
  let G := tropicalBrownianCompactMarked (d+1) T
  let V := C(Fin (d+2) × Iic T,ℝ)
  let H (p : V × (TropicalHiddenIndex (d+2) → ℝ)) :=
    (p.1,fun i : Fin (d+1) ↦ p.2 (.inr i.rev))
  have mR : Measurable R := measurable_brownianRankedDriver.comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)
  have mH : Measurable H := measurable_fst.prodMk
    (Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd)
  have hVisible : brownianMelonDriverCompactVisible (d+1) T = P ∘ R :=
    funext (brownianMelonDriverCompactVisible_eq_rankedDriver (d+1) T)
  have hFull : (fun w ↦ (brownianMelonDriverCompactVisible (d+1) T w,
        fun i : Fin (d+1) ↦ lineEnsembleTropicalMelon
          (fun j ↦ brownianMelonDriverLines w (j+1)) 0 d 0 i.rev.val (T:ℝ))) = H ∘ G ∘ R := by
    funext w
    refine Prod.ext (congrFun hVisible w) ?_
    funext i
    change lineEnsembleTropicalMelon (fun j ↦ brownianMelonDriverLines w (j+1))
      0 d 0 i.rev.val (T:ℝ) = (G (R w)).2 (.inr i.rev)
    have he (j : ℕ) (hj : j < d+1) :
        tropicalDriverLineSequence (R w) (j+1) = brownianMelonDriverLines w (j+1) :=
      tropicalDriverLineSequence_rankedDriver_active _ _ _ (by omega)
    rw [tropicalBrownianCompactMarked_firstRow_eq_suffix,
      lineEnsembleTropicalMelon_congr_active d 0 he i.rev]
  have mP : Measurable P := (continuous_tropicalBrownianCompactVisible _ _).measurable
  have mG : Measurable G := (continuous_tropicalBrownianCompactMarked _ _).measurable
  rw [hFull,hVisible]
  change brownianMelonDriverLaw.map ((H ∘ G) ∘ R) = _
  rw [← Measure.map_map (mH.comp mG) mR,← Measure.map_map mP mR]
  have hR : brownianMelonDriverLaw.map R = (brownianRankedDriverLaw (d+1)).toMeasure :=
    map_brownianMelonDriverLaw_rankedDriver (d+1)
  rw [hR,← Measure.map_map mH mG]
  exact brownianCompactMarked_firstRow_eq_compProd d hT

end HalfSpaceKPZ.Polymer
