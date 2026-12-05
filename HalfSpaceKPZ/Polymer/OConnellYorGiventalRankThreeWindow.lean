module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalPairWindow
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeInverse

/-! # The two adjacent stopped windows of three-line geometric insertion -/

noncomputable section
public section

open MeasureTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

@[expose] def oyGiventalJoinPair (u : C(ℝ,ℝ)) (z : ℝ) (q : (Fin 2 → C(ℝ,ℝ)) × ℝ) :
    (Fin 3 → C(ℝ,ℝ)) × (Fin 2 → ℝ) :=
  (Fin.cons u q.1,![z,q.2])

theorem measurable_oyGiventalJoinPair :
    Measurable (fun p : C(ℝ,ℝ) × ℝ × ((Fin 2 → C(ℝ,ℝ)) × ℝ) ↦
      oyGiventalJoinPair p.1 p.2.1 p.2.2) := by
  refine (Measurable.of_eval ?_).prodMk (Measurable.of_eval ?_)
  · intro i
    refine Fin.cases measurable_fst (fun j ↦ ?_) i
    exact (measurable_pi_apply j).comp measurable_snd.snd.fst
  · intro i
    fin_cases i
    · exact measurable_snd.fst
    · exact measurable_snd.snd.snd

/-- Compose the two consecutive adjacent stopped insertions. -/
@[expose] def oyGiventalThreeWindow (T : ℝ≥0) (x : Fin 3 → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin 2 → C(ℝ,ℝ)) : (Fin 3 → C(ℝ,ℝ)) × (Fin 2 → ℝ) :=
  let U := oyGiventalPairWindow T (x 0) (x 1) d (y 0)
  let V := oyGiventalPairWindow T (x 1) (x 2) (U.1 1) (y 1)
  oyGiventalJoinPair (U.1 0) U.2 V

theorem oyGiventalThreeWindow_eq_insertion (T : ℝ≥0) (x : Fin 3 → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin 2 → C(ℝ,ℝ)) :
    oyGiventalThreeWindow T x d y =
      (fun i ↦ oyPathWindowStop T (oyGiventalFiniteInsertion 2 x y d i),fun i ↦ y i T) := by
  let D := finiteInsertionDriver (x 0) d
  let L := finiteInsertionCorrection D (y 0)
  let W := finiteInsertionDriver (x 1) (y 0-L)
  let U := oyGiventalPairWindow T (x 0) (x 1) d (y 0)
  let V := oyGiventalPairWindow T (x 1) (x 2) (U.1 1) (y 1)
  obtain ⟨h₀,h₁⟩ := oyGiventalPairWindow_paths T (x 0) (x 1) d (y 0)
  change U.1 0 = oyPathWindowStop T (D+L) at h₀
  change U.1 1 = oyPathWindowStop T W at h₁
  have hV : V = oyGiventalPairWindow T (x 1) (x 2) W (y 1) := by
    change oyGiventalPairWindow T (x 1) (x 2) (U.1 1) (y 1) = _
    rw [h₁,oyGiventalPairWindow_stop_fresh]
  have hW : finiteInsertionDriver (x 1) W = W := by
    ext t
    nth_rw 1 [finiteInsertionDriver_apply]
    have h : W 0 = x 1 := by rw [show W = finiteInsertionDriver (x 1) (y 0-L) from rfl,
      finiteInsertionDriver_apply,add_sub_cancel_right]
    rw [h]
    ring
  obtain ⟨h₂,h₃⟩ := oyGiventalPairWindow_paths T (x 1) (x 2) W (y 1)
  rw [hW] at h₂ h₃
  obtain ⟨hW₀,hW₁,hW₂⟩ := oyGiventalFiniteInsertion_rankThree_paths x y d
  change oyGiventalJoinPair (U.1 0) U.2 V = _
  apply Prod.ext
  · funext i
    fin_cases i
    · change U.1 0 = oyPathWindowStop T (oyGiventalFiniteInsertion 2 x y d 0)
      rw [h₀,hW₀]
    · change V.1 0 = oyPathWindowStop T (oyGiventalFiniteInsertion 2 x y d 1)
      rw [hV,h₂,hW₁]
    · change V.1 1 = oyPathWindowStop T (oyGiventalFiniteInsertion 2 x y d 2)
      rw [hV,h₃,hW₂]
  · funext i
    fin_cases i <;> rfl

theorem oyGiventalThreeWindow_recover (T : ℝ≥0) (x : Fin 3 → ℝ)
    (d : C(ℝ,ℝ)) (y : Fin 2 → C(ℝ,ℝ)) (i : Fin 2) :
    let Q := oyGiventalThreeWindow T x d y
    EqOn (oyGiventalRankThreeRecoverLower T Q.1 Q.2 i) (y i) (Icc 0 (T:ℝ)) := by
  intro Q s hs
  let U := oyGiventalPairWindow T (x 0) (x 1) d (y 0)
  let V := oyGiventalPairWindow T (x 1) (x 2) (U.1 1) (y 1)
  have h0 : U.1 1 0 = x 1 := oyGiventalPairWindow_zero T (x 0) (x 1) d (y 0) 1
  have hW : finiteInsertionDriver (x 1) (U.1 1) = U.1 1 := by
    ext t
    rw [finiteInsertionDriver_apply,h0]
    ring
  have hF : EqOn (oyGiventalPairRecoverFresh T (V.1 0) (V.1 1) V.2) (U.1 1)
      (Icc 0 (T:ℝ)) := by
    intro t ht
    have h := (oyGiventalPairWindow_recover T (x 1) (x 2) (U.1 1) (y 1) ht).2
    change oyGiventalPairRecoverFresh T (V.1 0) (V.1 1) V.2 t =
      finiteInsertionDriver (x 1) (U.1 1) t at h
    rw [h,hW]
  fin_cases i
  · change oyGiventalPairRecoverLower T (U.1 0)
      (oyGiventalPairRecoverFresh T (V.1 0) (V.1 1) V.2) U.2 s = y 0 s
    have h := (oyGiventalPairWindow_recover T (x 0) (x 1) d (y 0) hs).1
    change oyGiventalPairRecoverLower T (U.1 0) (U.1 1) U.2 s = y 0 s at h
    rw [←h]
    let R := oyGiventalPairRecoverFresh T (V.1 0) (V.1 1) V.2
    change R s - log (oyGiventalPairInverseMass T (U.1 0) R U.2 s) =
      U.1 1 s - log (oyGiventalPairInverseMass T (U.1 0) (U.1 1) U.2 s)
    rw [hF hs]
    congr 2
    simp only [oyGiventalPairInverseMass,max_eq_right hs.1,min_eq_left hs.2,
      show R T = U.1 1 T from hF ⟨T.coe_nonneg,le_rfl⟩]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2] at ht
    change exp (R t-U.1 0 t) = exp (U.1 1 t-U.1 0 t)
    rw [hF ⟨hs.1.trans ht.1,ht.2⟩]
  · exact (oyGiventalPairWindow_recover T (x 1) (x 2) (U.1 1) (y 1) hs).1

end HalfSpaceKPZ.Polymer
