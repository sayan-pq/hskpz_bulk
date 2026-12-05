module

public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Splitting a finite tuple of spacetime points into space and time -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

private theorem measurePreserving_spaceTimeInterleave (n : ℕ) :
    MeasurePreserving (fun p : ((ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ))) ↦
      ((p.1.1,p.2.1),(p.1.2,p.2.2))) volume volume := by
  let a : Measure ℝ := volume
  let b : Measure (Fin n → ℝ) := volume
  have h₁ := measurePreserving_prodAssoc a b (a.prod b)
  have h₂ := (MeasurePreserving.id a).prod
    ((measurePreserving_prodAssoc b a b).symm MeasurableEquiv.prodAssoc)
  have h₃ := (MeasurePreserving.id a).prod
    ((Measure.measurePreserving_swap (μ := b) (ν := a)).prod (MeasurePreserving.id b))
  have h₄ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc a b b)
  have h₅ := (measurePreserving_prodAssoc a a (b.prod b)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- Joining the vectors of spatial and temporal coordinates preserves
the finite-product Lebesgue measure. -/
theorem measurePreserving_zipSpaceTime (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ (p.1 i,p.2 i))
      ((volume : Measure (Fin n → ℝ)).prod volume) volume := by
  induction n with
  | zero =>
    have hm : Measurable (fun p : (Fin 0 → ℝ) × (Fin 0 → ℝ) ↦
        fun i : Fin 0 ↦ (p.1 i,p.2 i)) := Measurable.of_eval fun i ↦ Fin.elim0 i
    refine ⟨hm,?_⟩
    rw [Measure.volume_pi_eq_dirac,Measure.dirac_prod_dirac,Measure.map_dirac' hm,Measure.volume_pi_eq_dirac]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
    let f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ × ℝ) 0
    have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
    have hf : MeasurePreserving f volume volume := volume_preserving_piFinSuccAbove _ _
    have H := (hf.symm f).comp ((MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod ih)
      |>.comp (measurePreserving_spaceTimeInterleave n)
      |>.comp (he.prod he)
    convert H using 1
    funext p i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [e,f,MeasurableEquiv.piFinSuccAbove_symm_apply,MeasurableEquiv.piFinSuccAbove_apply,
        Fin.cons_zero]
    · simp [e,f,MeasurableEquiv.piFinSuccAbove_symm_apply,MeasurableEquiv.piFinSuccAbove_apply,
        Fin.cons_succ,Fin.tail]

end HalfSpaceKPZ.Polymer
