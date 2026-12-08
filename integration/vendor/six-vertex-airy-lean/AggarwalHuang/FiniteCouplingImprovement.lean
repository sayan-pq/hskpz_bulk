import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite iteration of coupling improvements with an additive defect
-/

namespace AggarwalHuang

open MeasureTheory
open scoped ENNReal

noncomputable section

theorem exists_coupling_after_finite_improvements
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (C : ℕ → Set (X × Y)) (M : ℕ)
    (δ ε : ℝ≥0∞)
    (hBase : ∃ π : ProbabilityMeasure (X × Y),
      π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧ π.toMeasure (C 0)ᶜ ≤ δ)
    (hStep : ∀ j < M, ∀ π : ProbabilityMeasure (X × Y),
      π.toMeasure.fst=μ → π.toMeasure.snd=ν →
      ∃ γ : ProbabilityMeasure (X × Y),
        γ.toMeasure.fst=μ ∧ γ.toMeasure.snd=ν ∧
          γ.toMeasure (C (j+1))ᶜ ≤ π.toMeasure (C j)ᶜ+ε) :
    ∃ π : ProbabilityMeasure (X × Y),
      π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧ π.toMeasure (C M)ᶜ ≤ δ+(M:ℝ≥0∞)*ε := by
  have hAll : ∀ j ≤ M, ∃ π : ProbabilityMeasure (X × Y),
      π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧ π.toMeasure (C j)ᶜ ≤ δ+(j:ℝ≥0∞)*ε := by
    intro j hj
    induction j with
    | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using hBase
    | succ j ih =>
      obtain ⟨π,hL,hR,hP⟩ := ih (by omega)
      obtain ⟨γ,hγL,hγR,hγ⟩ := hStep j (by omega) π hL hR
      refine ⟨γ,hγL,hγR,hγ.trans ((add_le_add_left hP _).trans_eq ?_)⟩
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
  exact hAll M le_rfl

end
end AggarwalHuang
