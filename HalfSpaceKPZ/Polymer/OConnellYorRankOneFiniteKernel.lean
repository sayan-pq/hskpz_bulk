module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoInsertionCoordinates
import Mathlib.Probability.Kernel.Composition.Prod

/-! # The one-line finite-start Brownian path kernel -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

@[expose] def oyRankOneFiniteDriverMap (p : (Fin 1 → ℝ) × C(ℝ≥0,ℝ)) :
    Fin 1 → C(ℝ,ℝ) := oyRankOneFiniteDriver (p.1 0) p.2

private theorem measurable_oyRankOneFiniteDriverMap : Measurable oyRankOneFiniteDriverMap := by
  have m : Measurable (fun p : (Fin 1 → ℝ) × C(ℝ≥0,ℝ) ↦ (p.1 0,p.2)) :=
    ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
  exact measurable_oyRankOneFiniteDriver.comp m

/-- Restart the lower one-line path at its specified value. -/
@[expose] def oyRankOneFiniteKernel : Kernel (Fin 1 → ℝ) (Fin 1 → C(ℝ,ℝ)) :=
  (Kernel.id.prod (Kernel.const _ brownianPathLaw)).map oyRankOneFiniteDriverMap

instance isMarkovKernel_oyRankOneFiniteKernel : IsMarkovKernel oyRankOneFiniteKernel := by
  unfold oyRankOneFiniteKernel
  exact Kernel.IsMarkovKernel.map _ measurable_oyRankOneFiniteDriverMap

theorem oyRankOneFiniteKernel_apply (a : Fin 1 → ℝ) :
    oyRankOneFiniteKernel a = brownianPathLaw.map (oyRankOneFiniteDriver (a 0)) := by
  rw [oyRankOneFiniteKernel,Kernel.map_apply _ measurable_oyRankOneFiniteDriverMap,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_oyRankOneFiniteDriverMap measurable_prodMk_left]
  rfl

theorem map_oyRankTwoHiddenKernel_compProd_rankOneFiniteKernel (c x : ℝ) :
    ((oyGiventalRankHiddenKernel 0 (oyRankTwoRow c x)).compProd oyRankOneFiniteKernel).snd =
      ((oyRankTwoHiddenKernel x).prod brownianPathLaw).map
        (fun p ↦ oyRankOneFiniteDriver (c+p.1) p.2) := by
  let q (v : ℝ) (_ : Fin 1) := c+v
  let B := oyGiventalRankHiddenKernel 0 (oyRankTwoRow c x)
  let V := oyRankTwoHiddenKernel x
  let P := brownianPathLaw
  let F (p : ℝ × C(ℝ≥0,ℝ)) := oyRankOneFiniteDriver (c+p.1) p.2
  have mV : Measurable q := Measurable.of_eval fun _ ↦ measurable_id.const_add _
  have mF : Measurable F := measurable_oyRankOneFiniteDriver.comp
    ((measurable_fst.const_add _).prodMk measurable_snd)
  have hB : V.map q = B := map_oyRankTwoHiddenKernel_eq_givental c x
  let _ : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  let _ : IsMarkovKernel (oyGiventalRankHiddenKernel 0) := isMarkovKernel_oyGiventalRankHiddenKernel 0
  apply Measure.ext_of_lintegral
  intro f mf
  change (∫⁻ y, f y ∂(B.compProd oyRankOneFiniteKernel).map Prod.snd) = ∫⁻ y, f y ∂(V.prod P).map F
  have m : Measurable (fun p : (Fin 1 → ℝ) × (Fin 1 → C(ℝ,ℝ)) ↦ f p.2) := mf.comp measurable_snd
  have mG : Measurable (fun p : ℝ × C(ℝ≥0,ℝ) ↦ f (F p)) := mf.comp mF
  rw [lintegral_map mf measurable_snd,Measure.lintegral_compProd m,lintegral_map mf mF,
    lintegral_prod _ mG.aemeasurable]
  let h (y : Fin 1 → ℝ) := ∫⁻ p, f p ∂oyRankOneFiniteKernel y
  have mh : Measurable h := mf.lintegral_kernel
  change (∫⁻ y, h y ∂B) = ∫⁻ v, ∫⁻ p, f (F (v,p)) ∂P ∂V
  rw [←hB,lintegral_map mh mV]
  apply lintegral_congr
  intro v
  have mP' : Measurable (oyRankOneFiniteDriver (c+v)) :=
    measurable_oyRankOneFiniteDriver.comp (measurable_const.prodMk measurable_id)
  simp only [h,oyRankOneFiniteKernel_apply,q,lintegral_map mf mP',F]
  rfl

end HalfSpaceKPZ.Polymer
