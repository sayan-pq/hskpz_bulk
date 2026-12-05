module

public import HalfSpaceKPZ.Polymer.PoissonDriverIndependentCells
public import HalfSpaceKPZ.Polymer.TropicalRankThreePoissonClocks
public import Mathlib.Probability.Independence.InfinitePi

/-! # The functional Brownian limit of the actual Poissonized word drivers -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Independent rate-three uniform words for all microscopic bins. -/
@[expose] def rankThreePoissonClockProductLaw : ProbabilityMeasure (ℕ → RankThreeWord) :=
  ⟨Measure.infinitePi (fun _ : ℕ ↦ rankThreePoissonWordLaw 3),inferInstance⟩

/-- The number of occurrences of one label in one microscopic bin. -/
@[expose] def rankThreePoissonClockCell (p : Fin 3 × ℕ) (ω : ℕ → RankThreeWord) : ℕ :=
  rankThreeWordCounts (ω p.2) p.1

theorem measurable_rankThreePoissonClockCell (p : Fin 3 × ℕ) :
    Measurable (rankThreePoissonClockCell p) :=
  (measurable_pi_apply p.1).comp ((Measurable.of_discrete : Measurable rankThreeWordCounts).comp
    (measurable_pi_apply p.2))

/-- A single microscopic count in the genuine word process is Poisson
with rate one. -/
theorem hasLaw_rankThreePoissonClockCell (p : Fin 3 × ℕ) :
    HasLaw (rankThreePoissonClockCell p) (poissonMeasure 1)
      (rankThreePoissonClockProductLaw : Measure (ℕ → RankThreeWord)) := by
  have h₀ : HasLaw (fun ω : ℕ → RankThreeWord ↦ ω p.2) (rankThreePoissonWordLaw 3)
      (rankThreePoissonClockProductLaw : Measure (ℕ → RankThreeWord)) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rankThreePoissonWordLaw 3) p.2).hasLaw
  have h₁ : HasLaw rankThreeWordCounts (Measure.pi fun _ : Fin 3 ↦ poissonMeasure 1)
      (rankThreePoissonWordLaw 3) := ⟨Measurable.of_discrete.aemeasurable,by
    simpa only [show (3:ℝ≥0)/3 = 1 by norm_num] using map_rankThreeWordCounts_poissonWordLaw (3:ℝ≥0)⟩
  have h₂ := (measurePreserving_eval (fun _ : Fin 3 ↦ poissonMeasure 1) p.1).hasLaw
  exact h₂.comp (h₁.comp h₀)

/-- Counts at all distinct label-bin cells in the actual word process
are independent. -/
theorem iIndepFun_rankThreePoissonClockCell :
    iIndepFun rankThreePoissonClockCell (rankThreePoissonClockProductLaw : Measure (ℕ → RankThreeWord)) := by
  classical
  let μ := (rankThreePoissonClockProductLaw : Measure (ℕ → RankThreeWord))
  have hW : iIndepFun (fun k (ω : ℕ → RankThreeWord) ↦ ω k) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ rankThreePoissonWordLaw 3)
      (X := fun _ ω ↦ ω) (fun _ ↦ measurable_id)
  have hV := hW.comp (fun _ ↦ rankThreeWordCounts) (fun _ ↦ Measurable.of_discrete)
  rw [iIndepFun_iff_finset]
  intro S
  let B := S.image Prod.snd
  let J := Σ _ : B, Fin 3
  let F (ω : ℕ → RankThreeWord) (q : J) := rankThreePoissonClockCell (q.2,q.1.val) ω
  let G (ω : ℕ → RankThreeWord) (b : B) := rankThreeWordCounts (ω b.val)
  let P : Measure (J → ℕ) := Measure.pi (fun _ ↦ poissonMeasure 1)
  let Q : Measure (B → Fin 3 → ℕ) := Measure.pi (fun _ ↦ Measure.pi fun _ : Fin 3 ↦ poissonMeasure 1)
  let C (f : J → ℕ) (b : B) (i : Fin 3) := f ⟨b,i⟩
  let U (f : B → Fin 3 → ℕ) (q : J) := f q.1 q.2
  have mC : Measurable C := Measurable.of_eval fun b ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (⟨b,i⟩ : J)
  have mU : Measurable U := Measurable.of_eval fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  have mG : Measurable G := Measurable.of_eval fun b ↦
    (Measurable.of_discrete : Measurable rankThreeWordCounts).comp (measurable_pi_apply b.val)
  have hG : μ.map G = Q := by
    have hB := hV.precomp (show Function.Injective (fun b : B ↦ b.val) from Subtype.val_injective)
    refine (show μ.map G = Measure.pi (fun b : B ↦ μ.map (fun ω ↦ G ω b)) from
      hB.map_fun_eq_pi_map (fun b ↦ ((measurable_pi_apply b).comp mG).aemeasurable)).trans ?_
    apply congrArg (fun M : B → Measure (Fin 3 → ℕ) ↦ Measure.pi M)
    funext b
    have hLaw : HasLaw (fun ω : ℕ → RankThreeWord ↦ ω b.val)
        (rankThreePoissonWordLaw 3) μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rankThreePoissonWordLaw 3) b.val).hasLaw
    have hCounts : HasLaw rankThreeWordCounts (Measure.pi fun _ : Fin 3 ↦ poissonMeasure 1)
        (rankThreePoissonWordLaw 3) := ⟨Measurable.of_discrete.aemeasurable,by
      simpa only [show (3:ℝ≥0)/3 = 1 by norm_num] using map_rankThreeWordCounts_poissonWordLaw (3:ℝ≥0)⟩
    exact (hCounts.comp hLaw).map_eq
  have hC : P.map C = Q := map_pi_sigma_curry_nat (fun _ _ ↦ poissonMeasure 1)
  have hF : μ.map F = P := by
    change μ.map (U ∘ G) = P
    rw [← Measure.map_map mU mG,hG,← hC,Measure.map_map mU mC]
    rw [show U ∘ C = id from funext fun f ↦ funext fun q ↦ by cases q; rfl,Measure.map_id]
  have hFlat : iIndepFun (fun q ω ↦ F ω q) μ := by
    have mF (q : J) : AEMeasurable (fun ω ↦ F ω q) μ :=
      (measurable_rankThreePoissonClockCell (q.2,q.1.val)).aemeasurable
    apply (iIndepFun_iff_map_fun_eq_pi_map mF).mpr
    change μ.map F = _
    rw [hF]
    apply congrArg (fun M : J → Measure ℕ ↦ Measure.pi M)
    funext q
    exact (hasLaw_rankThreePoissonClockCell (q.2,q.1.val)).map_eq.symm
  let ij (p : S) : J := ⟨⟨p.val.2,Finset.mem_image_of_mem _ p.property⟩,p.val.1⟩
  have hIJ : Function.Injective ij := by
    intro a b he
    have h₁ := congrArg (fun q : J ↦ q.2) he
    have h₂ := congrArg (fun q : J ↦ q.1.val) he
    apply Subtype.ext
    exact Prod.ext h₁ h₂
  exact (show iIndepFun (fun p : S ↦ fun ω ↦ F ω (ij p)) μ from hFlat.precomp hIJ)

/-- The three centered, polygonal driving clocks from independent
rate-three Poissonized words converge to three independent Brownian paths. -/
theorem tendsto_rankThreePoissonClockWordDrivers :
    Tendsto (fun N : ℕ ↦ rankThreePoissonClockProductLaw.map
      (poissonCenteredRankedDriver N (cumulativePoissonCells rankThreePoissonClockCell)))
      atTop (𝓝 (brownianRankedDriverLaw 2)) :=
  tendsto_poissonCenteredRankedDriverLaw_of_independentCells (fun _ ↦ rankThreePoissonClockProductLaw)
    (fun _ ↦ rankThreePoissonClockCell) (fun _ ↦ measurable_rankThreePoissonClockCell)
    (fun _ ↦ iIndepFun_rankThreePoissonClockCell) (fun _ ↦ hasLaw_rankThreePoissonClockCell)

end HalfSpaceKPZ.Polymer
