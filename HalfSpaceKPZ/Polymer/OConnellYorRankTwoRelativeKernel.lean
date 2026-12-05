module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoTodaTransition
public import HalfSpaceKPZ.Probability.KernelHistoryProjection

/-! # The relative-coordinate rank-two Toda probability kernel -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Relative-coordinate transition after averaging the hidden endpoint. -/
@[expose] def oyRankTwoRelativeHTransition (T : ℝ≥0) (x y : ℝ) : ℝ :=
  oyRankTwoRelativeTodaDensity T x y * oyRankTwoHiddenGroundState y / oyRankTwoHiddenGroundState x

theorem measurable_oyRankTwoHiddenGroundState : Measurable oyRankTwoHiddenGroundState :=
  measurable_oyRankTwoHiddenWeight.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_oyRankTwoRelativeHTransition {T : ℝ≥0} (hT : 0 < T) :
    Measurable (fun z : ℝ × ℝ ↦ oyRankTwoRelativeHTransition T z.1 z.2) :=
  ((measurable_oyRankTwoRelativeTodaDensity hT).mul
    (measurable_oyRankTwoHiddenGroundState.comp measurable_snd)).div
      (measurable_oyRankTwoHiddenGroundState.comp measurable_fst)

@[expose] def oyRankTwoRelativeTodaKernel (T : ℝ≥0) : Kernel ℝ ℝ :=
  (Kernel.const ℝ volume).withDensity (fun x y ↦ ENNReal.ofReal (oyRankTwoRelativeHTransition T x y))

theorem oyRankTwoRelativeTodaKernel_apply {T : ℝ≥0} (hT : 0 < T) (x : ℝ) :
    oyRankTwoRelativeTodaKernel T x = volume.withDensity (fun y ↦
      ENNReal.ofReal (oyRankTwoRelativeHTransition T x y)) := by
  unfold oyRankTwoRelativeTodaKernel
  rw [Kernel.withDensity_apply _ (measurable_oyRankTwoRelativeHTransition hT).ennreal_ofReal,
    Kernel.const_apply]

private theorem lintegral_rankTwoRelativeSection (T : ℝ≥0) (x y : ℝ) :
    (∫⁻ w : ℝ, ENNReal.ofReal
      (oyRankTwoRelativeTodaDensity T x y*oyRankTwoHiddenWeight y w/oyRankTwoHiddenGroundState x)) =
      ENNReal.ofReal (oyRankTwoRelativeHTransition T x y) := by
  let R := oyRankTwoRelativeTodaDensity T x y
  let W := oyRankTwoHiddenWeight y
  let C := oyRankTwoHiddenGroundState x
  have hR : 0 ≤ R := mul_nonneg (heatKernel_nonneg _ _) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
  have hC : 0 < C := oyRankTwoHiddenGroundState_pos x
  have hW (w : ℝ) : 0 ≤ W w := (Real.exp_pos _).le
  have mW : Measurable (fun w ↦ ENNReal.ofReal (W w)) :=
    (measurable_oyRankTwoHiddenWeight.comp measurable_prodMk_left).ennreal_ofReal
  have hEq (w : ℝ) : ENNReal.ofReal (R*W w/C) = ENNReal.ofReal (R/C)*ENNReal.ofReal (W w) := by
    rw [←ENNReal.ofReal_mul (div_nonneg hR hC.le)]
    congr 1
    ring
  change (∫⁻ w, ENNReal.ofReal (R*W w/C)) = _
  simp_rw [hEq]
  rw [lintegral_const_mul _ mW,
    ←ofReal_integral_eq_lintegral_ofReal (integrable_oyRankTwoHiddenWeight y) (ae_of_all _ hW),
    ←ENNReal.ofReal_mul (div_nonneg hR hC.le)]
  change ENNReal.ofReal ((R/C)*oyRankTwoHiddenGroundState y) =
    ENNReal.ofReal (R*oyRankTwoHiddenGroundState y/C)
  congr 1
  ring

theorem map_oyRankTwoCarrierStep_visible {T : ℝ≥0} (hT : 0 < T) (x : ℝ) :
    ((oyRankTwoHiddenKernel x).prod brownianPathLaw).map (fun p ↦ (oyRankTwoCarrierStep T x p.1 p.2).1) =
      oyRankTwoRelativeTodaKernel T x := by
  let A (z : ℝ × C(ℝ≥0,ℝ)) := oyRankTwoCarrierStep T x z.1 z.2
  let G (z : ℝ × ℝ) := ENNReal.ofReal (oyRankTwoRelativeTodaDensity T x z.1 *
    oyRankTwoHiddenWeight z.1 z.2/oyRankTwoHiddenGroundState x)
  have mA : Measurable A := measurable_oyRankTwoCarrierStep T x
  have mS : Measurable (fun y : ℝ ↦ (x,y)) := measurable_const.prodMk measurable_id
  have mK : Measurable ((fun z : ℝ × ℝ ↦ oyRankTwoRelativeTodaDensity T z.1 z.2) ∘
      (fun y : ℝ ↦ (x,y))) := (measurable_oyRankTwoRelativeTodaDensity hT).comp mS
  have mG : Measurable G :=
    (((mK.comp measurable_fst).mul measurable_oyRankTwoHiddenWeight).div_const _).ennreal_ofReal
  let μ : Measure (ℝ × C(ℝ≥0,ℝ)) := (oyRankTwoHiddenKernel x).prod brownianPathLaw
  let ν : Measure ℝ := volume
  have hJoint : μ.map A = (volume : Measure (ℝ × ℝ)).withDensity G :=
    oyRankTwoHiddenSemigroupIntertwining T hT x
  have hVol : (volume : Measure (ℝ × ℝ)) = ν.prod ν := Measure.volume_eq_prod ℝ ℝ
  have hD : (fun y ↦ ∫⁻ w : ℝ, G (y,w) ∂ν) =
      fun y ↦ ENNReal.ofReal (oyRankTwoRelativeHTransition T x y) :=
    funext (lintegral_rankTwoRelativeSection T x)
  change μ.map (Prod.fst ∘ A) = _
  calc
    μ.map (Prod.fst ∘ A) = (μ.map A).map Prod.fst := (Measure.map_map measurable_fst mA).symm
    _ = ((ν.prod ν).withDensity G).map Prod.fst :=
      (congrArg (Measure.map (Prod.fst : ℝ × ℝ → ℝ)) hJoint).trans
        (congrArg (fun m : Measure (ℝ × ℝ) ↦ (m.withDensity G).map Prod.fst) hVol)
    _ = ν.withDensity (fun y ↦ ∫⁻ w, G (y,w) ∂ν) := map_fst_withDensity_prod ν ν mG
    _ = oyRankTwoRelativeTodaKernel T x := (congrArg (Measure.withDensity ν) hD).trans
      (oyRankTwoRelativeTodaKernel_apply hT x).symm

theorem isMarkovKernel_oyRankTwoRelativeTodaKernel {T : ℝ≥0} (hT : 0 < T) :
    IsMarkovKernel (oyRankTwoRelativeTodaKernel T) := by
  let : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  constructor
  intro x
  rw [←map_oyRankTwoCarrierStep_visible hT]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.comp (measurable_oyRankTwoCarrierStep T x)).aemeasurable).mpr inferInstance

end HalfSpaceKPZ.Polymer
