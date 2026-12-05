module

public import HalfSpaceKPZ.Polymer.TropicalDysonGridBackward

/-! # Exact visible tests on the actual chronological word prefixes -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer.IntegralTropicalTriangle

/-- Cumulative bin indices including the supplied initial index. -/
@[expose] def wordGridClock {n : ℕ} : (grid : WordGrid n) → ℕ → Fin (grid.length+1) → ℕ
  | [],s => fun _ ↦ s
  | (k,_)::rest,s => Fin.cons s (wordGridClock rest (s+k))

@[simp] theorem wordGridClock_zero {n : ℕ} (grid : WordGrid n) (s : ℕ) :
    wordGridClock grid s 0 = s := by cases grid <;> rfl

theorem wordGridClock_step {n : ℕ} (grid : WordGrid n) (s : ℕ) (i : Fin grid.length) :
    wordGridClock grid s i.succ = wordGridClock grid s i.castSucc+(grid.get i).1 := by
  induction grid generalizing s with
  | nil => exact Fin.elim0 i
  | cons p rest ih =>
    obtain ⟨k,G⟩ := p
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change wordGridClock rest (s+k) 0 = s+k
      rw [wordGridClock_zero]
    · exact ih (s+k) j

theorem monotone_wordGridClock {n : ℕ} (grid : WordGrid n) (s : ℕ) :
    Monotone (wordGridClock grid s) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [wordGridClock_step]
  exact Nat.le_add_right _ _

theorem wordGridClock_gap {n : ℕ} (grid : WordGrid n) (s : ℕ) (i : Fin grid.length) :
    wordGridClock grid s i.succ-wordGridClock grid s i.castSucc = (grid.get i).1 := by
  rw [wordGridClock_step]
  omega

/-- The consecutive blocks of the actual clock process seen by the grid. -/
@[expose] def wordGridBlocks {n : ℕ} (grid : WordGrid n) (s : ℕ)
    (ω : ℕ → TropicalWord n) (i : Fin grid.length) : TropicalWord n :=
  tropicalPoissonBlockWord (wordGridClock grid s i.castSucc) (grid.get i).1 ω

theorem hasLaw_wordGridBlocks {n : ℕ} (grid : WordGrid n) (s : ℕ) :
    HasLaw (wordGridBlocks grid s)
      (Measure.pi fun i ↦ tropicalPoissonWordLaw n (((n+1:ℕ):ℝ≥0)*((grid.get i).1:ℝ≥0)))
      (tropicalPoissonClockLaw n : Measure (ℕ → TropicalWord n)) := by
  change HasLaw (fun ω i ↦ tropicalPoissonBlockWord (wordGridClock grid s i.castSucc) (grid.get i).1 ω) _ _
  simpa only [wordGridClock_gap] using
    hasLaw_tropicalPoissonBlockWords (d:=n) (wordGridClock grid s) (monotone_wordGridClock grid s)

/-- Evaluate all tests on the global chronological word from the origin. -/
@[expose] def chronologicalWordGridValue {n : ℕ} (q : IntegralTropicalTriangle (n+1))
    (ω : ℕ → TropicalWord n) : WordGrid n → ℕ → ℝ
  | [],_ => 1
  | (k,G)::rest,s =>
    G (dysonUpperLevels (q.insertWord (tropicalChronologicalLetters ω (s+k)))) *
      chronologicalWordGridValue q ω rest (s+k)

theorem groupedWordGridProduct_eq_chronological {n : ℕ}
    (q : IntegralTropicalTriangle (n+1)) (ω : ℕ → TropicalWord n) (grid : WordGrid n) (s : ℕ) :
    groupedWordGridProduct grid (q.insertWord (tropicalChronologicalLetters ω s))
        (wordGridBlocks grid s ω) = chronologicalWordGridValue q ω grid s := by
  induction grid generalizing s with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k,G⟩ := p
    have hHead : wordGridBlocks ((k,G)::rest) s ω 0 = tropicalPoissonBlockWord s k ω := rfl
    have hTail : Fin.tail (wordGridBlocks ((k,G)::rest) s ω) = wordGridBlocks rest (s+k) ω := by
      funext i
      rfl
    have hNew :
        (q.insertWord (tropicalChronologicalLetters ω s)).insertWord
          (List.ofFn (tropicalPoissonBlockWord s k ω).letters) =
        q.insertWord (tropicalChronologicalLetters ω (s+k)) := by
      rw [← insertWord_append,← tropicalChronologicalLetters_add]
    rw [groupedWordGridProduct,hHead,hTail,hNew,chronologicalWordGridValue]
    dsimp only
    rw [ih]

/-- The actual chronological insertion from zero has the joint visible
Poisson Dyson law when observed at every chosen microscopic grid. -/
theorem integral_chronologicalWordGridValue_zero {n : ℕ} (grid : WordGrid n)
    (hG : ∀ p ∈ grid, ∀ a, p.2 a ∈ Icc (0:ℝ) 1) :
    (∫ ω, chronologicalWordGridValue (zero (n+1)) ω grid 0
        ∂(tropicalPoissonClockLaw n : Measure (ℕ → TropicalWord n))) =
      dysonGridBackward grid (oyConsecutiveParticleConfiguration (n+1) 0) := by
  let H := groupedWordGridProduct grid (zero (n+1))
  have hM : Measurable H := Measurable.of_discrete
  have hLaw := (hasLaw_wordGridBlocks grid 0).integral_comp hM.aestronglyMeasurable
  have hEq : (fun ω ↦ chronologicalWordGridValue (zero (n+1)) ω grid 0) =
      H ∘ wordGridBlocks grid 0 := by
    funext ω
    exact (groupedWordGridProduct_eq_chronological (zero (n+1)) ω grid 0).symm
  rw [hEq,hLaw,integral_groupedWordGridProduct grid hG,wordGridBackward_zero grid hG]

end HalfSpaceKPZ.Polymer.IntegralTropicalTriangle
