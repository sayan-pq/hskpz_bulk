module

public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Geometric last-passage characterization of the parabolic Airy sheet -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The source on line `k+1` for a positive Airy-sheet coordinate. -/
@[expose] noncomputable def airySheetLastPassageStart (x : ℝ) (k : ℕ) : ℝ :=
  -Real.sqrt ((k+1:ℕ)/(2*x))

theorem tendsto_airySheetLastPassageStart_atBot {x : ℝ} (hx : 0 < x) :
    Tendsto (airySheetLastPassageStart x) atTop atBot := by
  have h : Tendsto (fun k : ℕ ↦ ((k+1:ℕ):ℝ)) atTop atTop := by
    push_cast
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact tendsto_neg_atTop_atBot.comp
    (Real.tendsto_sqrt_atTop.comp (h.atTop_div_const (mul_pos two_pos hx)))

/-- The comparison obtained from two endpoints reached from the same
distant point of the continuum line ensemble. -/
@[expose] noncomputable def airySheetLastPassageIncrement (f : ℕ → C(ℝ,ℝ)) (x y z : ℝ) (k : ℕ) : ℝ :=
  lineEnsembleLastPassage f 0 k (airySheetLastPassageStart x k) z -
    lineEnsembleLastPassage f 0 k (airySheetLastPassageStart x k) y

theorem continuous_airySheetLastPassageIncrement (x y z : ℝ) (k : ℕ) :
    Continuous (fun f ↦ airySheetLastPassageIncrement f x y z k) := by
  have h (v : ℝ) : Continuous (fun (f : ℕ → C(ℝ,ℝ)) ↦
      lineEnsembleLastPassage f 0 k (airySheetLastPassageStart x k) v) :=
    (continuous_lineEnsembleLastPassage 0 k).comp
      (continuous_id.prodMk (continuous_const (y := (airySheetLastPassageStart x k,v))))
  exact (h z).sub (h y)

/-- The top row and the eventual last-passage difference identities in
the Airy-sheet coupling. The supplied ensemble uses the parabolic scaling. -/
@[expose] def IsAirySheetLastPassagePair (f : ℕ → C(ℝ,ℝ)) (A : C(ℝ × ℝ,ℝ)) : Prop :=
  (∀ y : ℝ, A (0,y) = f 0 y) ∧
    ∀ x : {x : ℚ // 0 < x}, ∀ y z : ℚ, ∀ᶠ k : ℕ in atTop,
      airySheetLastPassageIncrement f x.val y z k = A (x.val,z) - A (x.val,y)

theorem isMeasurableSet_airySheetLastPassagePairs :
    MeasurableSet {p : (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ) | IsAirySheetLastPassagePair p.1 p.2} := by
  let E := (ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)
  let : OpensMeasurableSpace E :=
    inferInstanceAs (OpensMeasurableSpace ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)))
  let A (y : ℝ) : Set E := {p | p.2 (0,y) = p.1 0 y}
  let B (x : {x : ℚ // 0 < x}) (y z : ℚ) (k : ℕ) : Set E :=
    {p | airySheetLastPassageIncrement p.1 x.val y z k = p.2 (x.val,z)-p.2 (x.val,y)}
  have hEq : {p : E | IsAirySheetLastPassagePair p.1 p.2} =
      (⋂ y, A y) ∩ ⋂ x, ⋂ y, ⋂ z, ⋃ n : ℕ, ⋂ k : {k : ℕ // n ≤ k}, B x y z k.val := by
    ext p
    simp [IsAirySheetLastPassagePair,eventually_atTop,A,B]
  have hA (y : ℝ) : IsClosed (A y) := isClosed_eq
    (continuous_snd.eval_const _) (((continuous_apply 0).comp continuous_fst).eval_const _)
  have hB (x : {x : ℚ // 0 < x}) (y z : ℚ) (k : ℕ) : IsClosed (B x y z k) :=
    isClosed_eq ((continuous_airySheetLastPassageIncrement _ y z k).comp continuous_fst)
      ((continuous_snd.eval_const _).sub (continuous_snd.eval_const _))
  rw [hEq]
  exact (isClosed_iInter hA).measurableSet.inter
    (MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦ MeasurableSet.iInter fun z ↦
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun k : {k : ℕ // n ≤ k} ↦
        (hB x y z k.val).measurableSet)

/-- Diagonal spatial translation preserves the parabolic coordinate
convention in the geometric characterization. -/
@[expose] def airySheetDiagonalShift (a : ℝ) (A : C(ℝ × ℝ,ℝ)) : C(ℝ × ℝ,ℝ) :=
  A.comp ⟨fun w ↦ (a+w.1,a+w.2),by fun_prop⟩

theorem continuous_airySheetDiagonalShift (a : ℝ) : Continuous (airySheetDiagonalShift a) :=
  ContinuousMap.continuous_precomp _

/-- The characterized sheet law relative to a specified parabolic Airy
line ensemble law, with the coupling on compact-open path spaces. -/
@[expose] def IsParabolicAirySheetLawRelativeTo (ν : Measure (ℕ → C(ℝ,ℝ)))
    (σ : Measure C(ℝ × ℝ,ℝ)) : Prop :=
  (∀ a : ℝ, σ.map (airySheetDiagonalShift a) = σ) ∧
    ∃ π : ProbabilityMeasure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ)),
      π.toMeasure.map Prod.fst = ν ∧ π.toMeasure.map Prod.snd = σ ∧
      ∀ᵐ p ∂(π : Measure ((ℕ → C(ℝ,ℝ)) × C(ℝ × ℝ,ℝ))), IsAirySheetLastPassagePair p.1 p.2

/-- For a common ensemble the geometric identities determine the full
increments of every row with positive rational starting coordinate. -/
theorem airySheet_row_increments_eq_of_same_ensemble {f : ℕ → C(ℝ,ℝ)} {A B : C(ℝ × ℝ,ℝ)}
    (hA : IsAirySheetLastPassagePair f A) (hB : IsAirySheetLastPassagePair f B)
    {x : ℚ} (hx : 0 < x) (y z : ℝ) :
    A (x,z)-A (x,y) = B (x,z)-B (x,y) := by
  let a (q : ℝ × ℝ) := A (x,q.2)-A (x,q.1)
  let b (q : ℝ × ℝ) := B (x,q.2)-B (x,q.1)
  have ha : Continuous a := (A.continuous.comp (continuous_const.prodMk continuous_snd)).sub
    (A.continuous.comp (continuous_const.prodMk continuous_fst))
  have hb : Continuous b := (B.continuous.comp (continuous_const.prodMk continuous_snd)).sub
    (B.continuous.comp (continuous_const.prodMk continuous_fst))
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have he : a = b := hd.equalizer ha hb (by
    funext q
    obtain ⟨k,hAk,hBk⟩ := ((hA.2 ⟨x,hx⟩ q.1 q.2).and (hB.2 ⟨x,hx⟩ q.1 q.2)).exists
    exact hAk.symm.trans hBk)
  exact congrFun he (y,z)

end HalfSpaceKPZ.Polymer
