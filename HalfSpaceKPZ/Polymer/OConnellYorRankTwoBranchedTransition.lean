module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoRelativeKernel
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Finite-start two-line transition with its terminal hidden coordinate -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem oyRankTwoHiddenKernel_eq_const_withDensity :
    oyRankTwoHiddenKernel =
      (Kernel.const ℝ (volume : Measure ℝ)).withDensity
        (fun y w ↦ ENNReal.ofReal (oyRankTwoHiddenWeight y w/oyRankTwoHiddenGroundState y)) := by
  have m : Measurable (fun z : ℝ × ℝ ↦
      ENNReal.ofReal (oyRankTwoHiddenWeight z.1 z.2/oyRankTwoHiddenGroundState z.1)) :=
    (measurable_oyRankTwoHiddenWeight.div (measurable_oyRankTwoHiddenGroundState.comp
      measurable_fst)).ennreal_ofReal
  ext1 y
  rw [oyRankTwoHiddenKernel_eq_withDensity,Kernel.withDensity_apply _ m,Kernel.const_apply]
  congr 1
  funext w
  rw [ENNReal.ofReal_div_of_pos (oyRankTwoHiddenGroundState_pos y),div_eq_mul_inv,mul_comm]

/-- Starting a relative Toda transition with the hidden link at the
initial half-gap gives the same hidden link at the terminal half-gap. -/
theorem map_oyRankTwoCarrierStep_branched {T : ℝ≥0} (hT : 0 < T) (x : ℝ) :
    ((oyRankTwoHiddenKernel x).prod brownianPathLaw).map
      (fun q ↦ oyRankTwoCarrierStep T x q.1 q.2) =
      (oyRankTwoRelativeTodaKernel T x).compProd oyRankTwoHiddenKernel := by
  let B := Kernel.const ℝ (volume : Measure ℝ)
  let D (y : ℝ) := ENNReal.ofReal (oyRankTwoRelativeHTransition T x y)
  let G (z : ℝ × ℝ) :=
    ENNReal.ofReal (oyRankTwoHiddenWeight z.1 z.2/oyRankTwoHiddenGroundState z.1)
  let J (z : ℝ × ℝ) := ENNReal.ofReal
    (oyRankTwoRelativeTodaDensity T x z.1*oyRankTwoHiddenWeight z.1 z.2/oyRankTwoHiddenGroundState x)
  have mS : Measurable (fun y : ℝ ↦ (x,y)) := measurable_const.prodMk measurable_id
  have mD : Measurable D := ((measurable_oyRankTwoRelativeHTransition hT).comp mS).ennreal_ofReal
  have mG : Measurable G :=
    (measurable_oyRankTwoHiddenWeight.div (measurable_oyRankTwoHiddenGroundState.comp
      measurable_fst)).ennreal_ofReal
  let _ : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  have hB : oyRankTwoHiddenKernel = B.withDensity (Function.curry G) :=
    oyRankTwoHiddenKernel_eq_const_withDensity
  let _ : IsMarkovKernel (B.withDensity (Function.curry G)) :=
    hB ▸ inferInstanceAs (IsMarkovKernel oyRankTwoHiddenKernel)
  rw [oyRankTwoRelativeTodaKernel_apply hT x]
  change _ = (volume.withDensity D).compProd oyRankTwoHiddenKernel
  have hJoint : ((oyRankTwoHiddenKernel x).prod brownianPathLaw).map
      (fun q ↦ oyRankTwoCarrierStep T x q.1 q.2) = (volume : Measure (ℝ × ℝ)).withDensity J :=
    oyRankTwoHiddenSemigroupIntertwining T hT x
  rw [hJoint]
  conv_rhs => rw [hB]
  rw [Measure.withDensity_compProd_withDensity mD mG,
    show volume.compProd B = volume.prod volume from Measure.compProd_const,
    ←Measure.volume_eq_prod ℝ ℝ]
  congr 1
  funext z
  have hR : 0 ≤ oyRankTwoRelativeHTransition T x z.1 :=
    div_nonneg (mul_nonneg (mul_nonneg (heatKernel_nonneg _ _)
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) (oyRankTwoHiddenGroundState_pos z.1).le)
      (oyRankTwoHiddenGroundState_pos x).le
  change J z = D z.1 * G z
  rw [←ENNReal.ofReal_mul hR]
  unfold oyRankTwoRelativeHTransition
  field_simp [(oyRankTwoHiddenGroundState_pos z.1).ne']
  ring

end HalfSpaceKPZ.Polymer
