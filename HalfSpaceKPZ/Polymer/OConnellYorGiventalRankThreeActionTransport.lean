module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeTransport

/-! # The full Toda energy through two Brownian pair transformations -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The adjacent Toda action on one pair of paths. -/
@[expose] def oyGiventalPairAction (T : ℝ≥0) (u v : C(ℝ,ℝ)) : ℝ :=
  ∫ s in 0..(T:ℝ), exp (v s-u s)

theorem continuous_oyGiventalPairAction (T : ℝ≥0) :
    Continuous (fun q : C(ℝ,ℝ) × C(ℝ,ℝ) ↦ oyGiventalPairAction T q.1 q.2) := by
  let F (q : C(ℝ,ℝ) × C(ℝ,ℝ)) (s : ℝ) := exp (q.2 s-q.1 s)
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (fun p : (C(ℝ,ℝ) × C(ℝ,ℝ)) × ℝ ↦ exp (p.1.2 p.2-p.1.1 p.2))
    fun_prop
  exact (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
    (a₀ := (0:ℝ)) hF).comp (continuous_id.prodMk (continuous_const (y := (T:ℝ))))

private theorem oyGiventalPairAction_congr (T : ℝ≥0) (u v u' v' : C(ℝ,ℝ))
    (hu : EqOn u u' (Icc 0 (T:ℝ))) (hv : EqOn v v' (Icc 0 (T:ℝ))) :
    oyGiventalPairAction T u v = oyGiventalPairAction T u' v' := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le T.coe_nonneg] at hs
  change exp (v s-u s) = exp (v' s-u' s)
  rw [hu hs,hv hs]

@[expose] def oyGiventalThreeLeftAction (T : ℝ≥0) (U : Fin 3 → C(ℝ,ℝ)) (z : Fin 2 → ℝ) : ℝ :=
  exp (U 1 T-z 0)+exp (U 2 T-z 1)+oyGiventalPairAction T (U 0) (U 1)+
    oyGiventalPairAction T (U 1) (U 2)

theorem measurable_oyGiventalThreeLeftAction (T : ℝ≥0) :
    Measurable (fun p : (Fin 3 → C(ℝ,ℝ)) × (Fin 2 → ℝ) ↦ oyGiventalThreeLeftAction T p.1 p.2) := by
  have mU (i : Fin 3) : Measurable (fun p : (Fin 3 → C(ℝ,ℝ)) × (Fin 2 → ℝ) ↦ p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have mz (i : Fin 2) : Measurable (fun p : (Fin 3 → C(ℝ,ℝ)) × (Fin 2 → ℝ) ↦ p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have mD (i : Fin 3) (j : Fin 2) : Measurable
      (fun p : (Fin 3 → C(ℝ,ℝ)) × (Fin 2 → ℝ) ↦ exp (p.1 i T-p.2 j)) :=
    (((ContinuousMap.measurable_eval _).comp (mU i)).sub (mz j)).exp
  have mA (i j : Fin 3) : Measurable
      (fun p : (Fin 3 → C(ℝ,ℝ)) × (Fin 2 → ℝ) ↦ oyGiventalPairAction T (p.1 i) (p.1 j)) :=
    (continuous_oyGiventalPairAction T).measurable.comp ((mU i).prodMk (mU j))
  exact (((mD 1 0).add (mD 2 1)).add (mA 0 1)).add (mA 1 2)

theorem oyGiventalThreeWindow_leftAction (T : ℝ≥0) (x : Fin 3 → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin 2 → C(ℝ,ℝ)) :
    let Q := oyGiventalThreeWindow T x d y
    oyGiventalThreeLeftAction T Q.1 Q.2 =
      exp (x 1-y 0 0)+exp (x 2-y 1 0)+oyGiventalPairAction T (y 0) (y 1) := by
  intro Q
  have h0 : (0:ℝ) ∈ Icc 0 (T:ℝ) := ⟨le_rfl,T.coe_nonneg⟩
  have hStart (i : Fin 3) : Q.1 i 0 = x i := by
    change (oyGiventalThreeWindow T x d y).1 i 0 = _
    rw [oyGiventalThreeWindow_eq_insertion,oyPathWindowStop_apply_of_mem T _ h0,
      oyGiventalFiniteInsertion_zero]
  let Y := oyGiventalRankThreeRecoverLower T Q.1 Q.2
  have hY (i : Fin 2) : EqOn (Y i) (y i) (Icc 0 (T:ℝ)) :=
    oyGiventalThreeWindow_recover T x d y i
  have h := (oyGiventalRankThreeRecover_leftAction T Q.1 Q.2).2
  change exp (Q.1 1 0-Y 0 0)+exp (Q.1 2 0-Y 1 0)+oyGiventalPairAction T (Y 0) (Y 1) =
    oyGiventalThreeLeftAction T Q.1 Q.2 at h
  rw [hStart 1,hStart 2,hY 0 h0,hY 1 h0,
    oyGiventalPairAction_congr T (Y 0) (Y 1) (y 0) (y 1) (hY 0) (hY 1)] at h
  exact h.symm

theorem oyGiventalThreeLeftAction_stopped (T : ℝ≥0) (U : Fin 3 → C(ℝ,ℝ)) (z : Fin 2 → ℝ) :
    oyGiventalThreeLeftAction T (fun i ↦ oyPathWindowStop T (U i)) z =
      oyGiventalThreeLeftAction T U z := by
  have hT : (T:ℝ) ∈ Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  have h i : EqOn (oyPathWindowStop T (U i)) (U i) (Icc 0 (T:ℝ)) :=
    fun _ hs ↦ oyPathWindowStop_apply_of_mem T _ hs
  unfold oyGiventalThreeLeftAction
  rw [h 1 hT,h 2 hT,oyGiventalPairAction_congr T _ _ _ _ (h 0) (h 1),
    oyGiventalPairAction_congr T _ _ _ _ (h 1) (h 2)]

end HalfSpaceKPZ.Polymer
