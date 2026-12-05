module

public import HalfSpaceKPZ.Polymer.PoissonDriverIndependentCells
public import HalfSpaceKPZ.Polymer.TropicalPoissonWords
public import Mathlib.Probability.Independence.InfinitePi

/-! # The functional Brownian limit of the actual Poissonized word drivers -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Independent uniform words at the alphabet’s total rate for all microscopic bins. -/
@[expose] def tropicalPoissonClockLaw (d : ℕ) : ProbabilityMeasure (ℕ → TropicalWord d) :=
  ⟨Measure.infinitePi (fun _ : ℕ ↦ tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0)),inferInstance⟩

/-- The number of occurrences of one label in one microscopic bin. -/
@[expose] def tropicalPoissonClockCell {d : ℕ} (p : Fin (d+1) × ℕ) (ω : ℕ → TropicalWord d) : ℕ :=
  tropicalWordCounts (ω p.2) p.1

theorem measurable_tropicalPoissonClockCell {d : ℕ} (p : Fin (d+1) × ℕ) :
    Measurable (tropicalPoissonClockCell p) :=
  (measurable_pi_apply p.1).comp ((Measurable.of_discrete : Measurable tropicalWordCounts).comp
    (measurable_pi_apply p.2))

/-- A single microscopic count in the genuine word process is Poisson
with rate one. -/
theorem hasLaw_tropicalPoissonClockCell {d : ℕ} (p : Fin (d+1) × ℕ) :
    HasLaw (tropicalPoissonClockCell p) (poissonMeasure 1)
      (tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d)) := by
  have h₀ : HasLaw (fun ω : ℕ → TropicalWord d ↦ ω p.2) (tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0))
      (tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d)) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0)) p.2).hasLaw
  have h₁ : HasLaw tropicalWordCounts (Measure.pi fun _ : Fin (d+1) ↦ poissonMeasure 1)
      (tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0)) := ⟨Measurable.of_discrete.aemeasurable,by
    simpa only [div_self (by positivity : ((d+1:ℕ):ℝ≥0) ≠ 0)] using map_tropicalWordCounts_poissonWordLaw d ((d+1:ℕ):ℝ≥0)⟩
  have h₂ := (measurePreserving_eval (fun _ : Fin (d+1) ↦ poissonMeasure 1) p.1).hasLaw
  exact h₂.comp (h₁.comp h₀)

/-- Counts at all distinct label-bin cells in the actual word process
are independent. -/
theorem iIndepFun_tropicalPoissonClockCell (d : ℕ) :
    iIndepFun tropicalPoissonClockCell (tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d)) := by
  classical
  let μ := (tropicalPoissonClockLaw d : Measure (ℕ → TropicalWord d))
  have hW : iIndepFun (fun k (ω : ℕ → TropicalWord d) ↦ ω k) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0))
      (X := fun _ ω ↦ ω) (fun _ ↦ measurable_id)
  have hV := hW.comp (fun _ ↦ tropicalWordCounts) (fun _ ↦ Measurable.of_discrete)
  rw [iIndepFun_iff_finset]
  intro S
  let B := S.image Prod.snd
  let J := Σ _ : B, Fin (d+1)
  let F (ω : ℕ → TropicalWord d) (q : J) := tropicalPoissonClockCell (q.2,q.1.val) ω
  let G (ω : ℕ → TropicalWord d) (b : B) := tropicalWordCounts (ω b.val)
  let P : Measure (J → ℕ) := Measure.pi (fun _ ↦ poissonMeasure 1)
  let Q : Measure (B → Fin (d+1) → ℕ) := Measure.pi (fun _ ↦ Measure.pi fun _ : Fin (d+1) ↦ poissonMeasure 1)
  let C (f : J → ℕ) (b : B) (i : Fin (d+1)) := f ⟨b,i⟩
  let U (f : B → Fin (d+1) → ℕ) (q : J) := f q.1 q.2
  have mC : Measurable C := Measurable.of_eval fun b ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (⟨b,i⟩ : J)
  have mU : Measurable U := Measurable.of_eval fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  have mG : Measurable G := Measurable.of_eval fun b ↦
    (Measurable.of_discrete : Measurable tropicalWordCounts).comp (measurable_pi_apply b.val)
  have hG : μ.map G = Q := by
    have hB := hV.precomp (show Function.Injective (fun b : B ↦ b.val) from Subtype.val_injective)
    refine (show μ.map G = Measure.pi (fun b : B ↦ μ.map (fun ω ↦ G ω b)) from
      hB.map_fun_eq_pi_map (fun b ↦ ((measurable_pi_apply b).comp mG).aemeasurable)).trans ?_
    apply congrArg (fun M : B → Measure (Fin (d+1) → ℕ) ↦ Measure.pi M)
    funext b
    have hLaw : HasLaw (fun ω : ℕ → TropicalWord d ↦ ω b.val)
        (tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0)) μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0)) b.val).hasLaw
    have hCounts : HasLaw tropicalWordCounts (Measure.pi fun _ : Fin (d+1) ↦ poissonMeasure 1)
        (tropicalPoissonWordLaw d ((d+1:ℕ):ℝ≥0)) := ⟨Measurable.of_discrete.aemeasurable,by
      simpa only [div_self (by positivity : ((d+1:ℕ):ℝ≥0) ≠ 0)] using map_tropicalWordCounts_poissonWordLaw d ((d+1:ℕ):ℝ≥0)⟩
    exact (hCounts.comp hLaw).map_eq
  have hC : P.map C = Q := map_pi_sigma_curry_nat (fun _ _ ↦ poissonMeasure 1)
  have hF : μ.map F = P := by
    change μ.map (U ∘ G) = P
    rw [← Measure.map_map mU mG,hG,← hC,Measure.map_map mU mC]
    rw [show U ∘ C = id from funext fun f ↦ funext fun q ↦ by cases q; rfl,Measure.map_id]
  have hFlat : iIndepFun (fun q ω ↦ F ω q) μ := by
    have mF (q : J) : AEMeasurable (fun ω ↦ F ω q) μ :=
      (measurable_tropicalPoissonClockCell (q.2,q.1.val)).aemeasurable
    apply (iIndepFun_iff_map_fun_eq_pi_map mF).mpr
    change μ.map F = _
    rw [hF]
    apply congrArg (fun M : J → Measure ℕ ↦ Measure.pi M)
    funext q
    exact (hasLaw_tropicalPoissonClockCell (q.2,q.1.val)).map_eq.symm
  let ij (p : S) : J := ⟨⟨p.val.2,Finset.mem_image_of_mem _ p.property⟩,p.val.1⟩
  have hIJ : Function.Injective ij := by
    intro a b he
    have h₁ := congrArg (fun q : J ↦ q.2) he
    have h₂ := congrArg (fun q : J ↦ q.1.val) he
    apply Subtype.ext
    exact Prod.ext h₁ h₂
  exact (show iIndepFun (fun p : S ↦ fun ω ↦ F ω (ij p)) μ from hFlat.precomp hIJ)

/-- The centered polygonal drivers from independent Poisson words converge
to independent Brownian paths for every finite alphabet. -/
theorem tendsto_tropicalPoissonClockWordDrivers (d : ℕ) :
    Tendsto (fun N : ℕ ↦ (tropicalPoissonClockLaw d).map
      (poissonCenteredRankedDriver N (cumulativePoissonCells tropicalPoissonClockCell)))
      atTop (𝓝 (brownianRankedDriverLaw d)) :=
  tendsto_poissonCenteredRankedDriverLaw_of_independentCells (fun _ ↦ tropicalPoissonClockLaw d)
    (fun _ ↦ tropicalPoissonClockCell) (fun _ ↦ measurable_tropicalPoissonClockCell)
    (fun _ ↦ iIndepFun_tropicalPoissonClockCell d) (fun _ ↦ hasLaw_tropicalPoissonClockCell)

end HalfSpaceKPZ.Polymer
