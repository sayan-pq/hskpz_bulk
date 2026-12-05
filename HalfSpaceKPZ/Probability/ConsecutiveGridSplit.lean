module

public import HalfSpaceKPZ.Probability.ConsecutiveGridDensity
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Reindexing a finite grid into exterior and interior observations -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ

/-- The exterior keeps its original order, followed by the interior
coordinates in the product of the two readout spaces. -/
@[expose] def consecutiveGridSplitIndex (l m r : ℕ) :
    Fin (l+r) ⊕ Fin m ≃ Fin (l+(m+r)) :=
  ((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin m))).trans
    (Equiv.sumAssoc (Fin l) (Fin r) (Fin m))).trans
      (((Equiv.refl (Fin l)).sumCongr ((Equiv.sumComm (Fin r) (Fin m)).trans finSumFinEquiv)).trans
        finSumFinEquiv)

theorem consecutiveGridSplitIndex_left (l m r : ℕ) (i : Fin l) :
    consecutiveGridSplitIndex l m r (.inl (Fin.castAdd r i)) = Fin.castAdd (m+r) i := by
  have h : (finSumFinEquiv.symm (Fin.castAdd r i) : Fin l ⊕ Fin r) = .inl i :=
    finSumFinEquiv.symm_apply_apply (.inl i)
  simp [consecutiveGridSplitIndex,h]

theorem consecutiveGridSplitIndex_right (l m r : ℕ) (i : Fin r) :
    consecutiveGridSplitIndex l m r (.inl (Fin.natAdd l i)) = Fin.natAdd l (Fin.natAdd m i) := by
  have h : (finSumFinEquiv.symm (Fin.natAdd l i) : Fin l ⊕ Fin r) = .inr i :=
    finSumFinEquiv.symm_apply_apply (.inr i)
  simp [consecutiveGridSplitIndex,h]

theorem consecutiveGridSplitIndex_middle (l m r : ℕ) (i : Fin m) :
    consecutiveGridSplitIndex l m r (.inr i) = Fin.natAdd l (Fin.castAdd r i) := rfl

/-- Separate a grid into the original exterior and the observations
strictly between the retained endpoints. -/
@[expose] def consecutiveGridSplitEquiv {X : Type*} [MeasurableSpace X] (l m r : ℕ) :
    (Fin (l+(m+r)) → X) ≃ᵐ ((Fin (l+r) → X) × (Fin m → X)) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ X) (consecutiveGridSplitIndex l m r)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi _)

theorem consecutiveGridSplitEquiv_apply {X : Type*} [MeasurableSpace X] (l m r : ℕ)
    (x : Fin (l+(m+r)) → X) :
    consecutiveGridSplitEquiv l m r x =
      (fun i ↦ x (consecutiveGridSplitIndex l m r (.inl i)),
        fun j ↦ x (consecutiveGridSplitIndex l m r (.inr j))) := rfl

theorem consecutiveGridSplitEquiv_symm_apply {X : Type*} [MeasurableSpace X] (l m r : ℕ)
    (p : (Fin (l+r) → X) × (Fin m → X)) :
    (consecutiveGridSplitEquiv l m r).symm p =
      Fin.append (fun i ↦ p.1 (Fin.castAdd r i))
        (Fin.append p.2 (fun i ↦ p.1 (Fin.natAdd l i))) := by
  let E := consecutiveGridSplitEquiv (X := X) l m r
  apply E.injective
  rw [E.apply_symm_apply]
  apply Prod.ext
  · funext i
    change p.1 i = Fin.append (fun i ↦ p.1 (Fin.castAdd r i))
      (Fin.append p.2 (fun i ↦ p.1 (Fin.natAdd l i))) (consecutiveGridSplitIndex l m r (.inl i))
    refine Fin.addCases (m := l) (n := r) (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [consecutiveGridSplitIndex_left,Fin.append_left]
    · rw [consecutiveGridSplitIndex_right,Fin.append_right,Fin.append_right]
  · funext j
    change p.2 j = Fin.append (fun i ↦ p.1 (Fin.castAdd r i))
      (Fin.append p.2 (fun i ↦ p.1 (Fin.natAdd l i))) (consecutiveGridSplitIndex l m r (.inr j))
    rw [consecutiveGridSplitIndex_middle,Fin.append_right,Fin.append_left]

/-- This reindexing preserves the product reference measure. -/
theorem measurePreserving_consecutiveGridSplitEquiv {X : Type*} [MeasurableSpace X]
    (l m r : ℕ) (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (consecutiveGridSplitEquiv l m r)
      (Measure.pi fun _ : Fin (l+(m+r)) ↦ μ)
      ((Measure.pi fun _ : Fin (l+r) ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : Fin (l+r) ⊕ Fin m ↦ μ)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (l+(m+r)) ↦ μ)
      (consecutiveGridSplitIndex l m r)).symm

/-- Transport a density along a measurable equivalence preserving the
reference measure. -/
theorem map_withDensity_eq_of_measurePreserving_equiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (E : X ≃ᵐ Y)
    (μ : Measure X) (ν : Measure Y) (hE : MeasurePreserving E μ ν)
    (f : X → ℝ≥0∞) (mf : Measurable f) :
    (μ.withDensity f).map E = ν.withDensity (f ∘ E.symm) := by
  apply Measure.ext_of_lintegral
  intro g mg
  have mGE : Measurable (fun x ↦ g (E x)) := mg.comp E.measurable
  rw [lintegral_map mg E.measurable,lintegral_withDensity_eq_lintegral_mul _ mf mGE,
    lintegral_withDensity_eq_lintegral_mul _ (mf.comp E.symm.measurable) mg,← hE.map_eq,
    lintegral_map ((mf.comp E.symm.measurable).mul mg) E.measurable]
  simp only [Pi.mul_apply,Function.comp_apply,MeasurableEquiv.symm_apply_apply]

end HalfSpaceKPZ
