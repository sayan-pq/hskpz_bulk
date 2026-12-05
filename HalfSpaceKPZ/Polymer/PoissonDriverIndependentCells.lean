module

public import HalfSpaceKPZ.Polymer.PoissonDriverFunctionalCLT
public import HalfSpaceKPZ.Probability.PoissonIndependentBins

/-! # Functional convergence from independent unit-rate microscopic counts -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Cumulative driver counts from the independent counts per microscopic
cell and line. -/
@[expose] def cumulativePoissonCells {Ω : Type*} {d : ℕ}
    (X : (Fin (d+1) × ℕ) → Ω → ℕ) (i : Fin (d+1)) (j : ℕ) (ω : Ω) : ℕ :=
  ∑ k ∈ range j, X (i,k) ω

private theorem cumulativePoissonCells_sub {Ω : Type*} {d : ℕ}
    (X : (Fin (d+1) × ℕ) → Ω → ℕ) (i : Fin (d+1)) {j k : ℕ} (hjk : j ≤ k) (ω : Ω) :
    cumulativePoissonCells X i k ω - cumulativePoissonCells X i j ω =
      ∑ b ∈ Ico j k, X (i,b) ω := by
  unfold cumulativePoissonCells
  rw [← sum_range_add_sum_Ico (fun b ↦ X (i,b) ω) hjk,Nat.add_sub_cancel_left]

private theorem hasLaw_cumulativePoissonCells_sub {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} (X : (Fin (d+1) × ℕ) → Ω → ℕ) (mX : ∀ i, Measurable (X i))
    (hI : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (poissonMeasure 1) μ)
    (i : Fin (d+1)) {j k : ℕ} (hjk : j ≤ k) :
    HasLaw (fun ω ↦ cumulativePoissonCells X i k ω - cumulativePoissonCells X i j ω)
      (poissonMeasure ((k-j:ℕ):ℝ≥0)) μ := by
  have h := hasLaw_finset_sum_poisson (fun b : ℕ ↦ mX (i,b))
    (hI.precomp (show Function.Injective (fun b : ℕ ↦ (i,b)) from fun _ _ h ↦ congrArg Prod.snd h))
    (r := fun _ ↦ 1) (fun b ↦ hX (i,b)) (Ico j k)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico] at h
  exact h.congr (ae_of_all _ fun ω ↦ cumulativePoissonCells_sub X i hjk ω)

private theorem monotone_poissonDriverVertex (N : ℕ) : Monotone (poissonDriverVertex N) :=
  fun _ _ h ↦ Int.toNat_le_toNat (Int.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))

/-- Grouping independent microscopic counts by consecutive queried
interval and line gives the exact product of Poisson increment laws. -/
theorem hasLaw_rankedPoissonGridIncrements_cumulativePoissonCells {Ω : Type*} [MeasurableSpace Ω]
    {d r : ℕ} {μ : Measure Ω} (N : ℕ)
    (X : (Fin (d+1) × ℕ) → Ω → ℕ) (mX : ∀ i, Measurable (X i))
    (hI : iIndepFun X μ) (hX : ∀ i, HasLaw (X i) (poissonMeasure 1) μ)
    (τ : Fin (r+1) → ℝ≥0) (hτ : Monotone τ) :
    HasLaw (rankedPoissonGridIncrements N (cumulativePoissonCells X) τ)
      (rankedPoissonGridIncrementMeasure d N τ) μ := by
  let L (j : Fin r) := poissonDriverVertex N (τ j.castSucc)
  let U (j : Fin r) := poissonDriverVertex N (τ j.succ)
  have hOrd (j : Fin r) : L j ≤ U j := monotone_poissonDriverVertex N (hτ (Fin.castSucc_le_succ j))
  let J := Σ _ : Fin (d+1), Fin r
  let S (z : J) := (Ico (L z.2) (U z.2)).image (fun k ↦ (z.1,k))
  have hS : Pairwise (fun z w : J ↦ Disjoint (S z) (S w)) := by
    intro z w hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨k,hk,he⟩ := mem_image.mp hp
    obtain ⟨l,hl,hf⟩ := mem_image.mp hq
    have ji := congrArg Prod.fst (he.trans hf.symm)
    have kl := congrArg Prod.snd (he.trans hf.symm)
    have hneq : z.2 ≠ w.2 := by
      intro hj
      obtain ⟨i,j⟩ := z
      obtain ⟨i',j'⟩ := w
      change i=i' at ji
      subst i'
      exact hne (congrArg (Sigma.mk i) hj)
    rcases lt_or_gt_of_ne hneq with hj | hj
    · have hU : U z.2 ≤ L w.2 :=
        monotone_poissonDriverVertex N (hτ (show z.2.succ ≤ w.2.castSucc from
          Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hj))))
      have h₁ := (mem_Ico.mp hk).2
      have h₂ := (mem_Ico.mp hl).1
      omega
    · have hU : U w.2 ≤ L z.2 :=
        monotone_poissonDriverVertex N (hτ (show w.2.succ ≤ z.2.castSucc from
          Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hj))))
      have h₁ := (mem_Ico.mp hk).1
      have h₂ := (mem_Ico.mp hl).2
      omega
  have hGroup := hasLaw_disjoint_grouped_poisson mX hI (r := fun _ ↦ 1) hX S hS
  have hCount (z : J) : (∑ _ ∈ S z, (1:ℝ≥0)) = ((U z.2-L z.2:ℕ):ℝ≥0) := by
    unfold S
    rw [sum_const,nsmul_eq_mul,mul_one,
      card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),Nat.card_Ico]
  have hProd : HasLaw (fun ω (z : J) ↦ ∑ q ∈ S z, X q ω)
      (Measure.pi fun z : J ↦ poissonMeasure ((U z.2-L z.2:ℕ):ℝ≥0)) μ := by
    simpa only [hCount] using hGroup
  let C (f : J → ℕ) (i : Fin (d+1)) (j : Fin r) := f ⟨i,j⟩
  have mC : Measurable C := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_pi_apply (⟨i,j⟩ : J)
  have hCL : HasLaw C (rankedPoissonGridIncrementMeasure d N τ)
      (Measure.pi fun z : J ↦ poissonMeasure ((U z.2-L z.2:ℕ):ℝ≥0)) :=
    ⟨mC.aemeasurable, map_pi_sigma_curry_nat (fun _ j ↦ poissonMeasure ((U j-L j:ℕ):ℝ≥0))⟩
  apply (hCL.comp hProd).congr
  apply ae_of_all
  intro ω
  funext i j
  simp only [C,Function.comp_apply,rankedPoissonGridIncrements]
  rw [cumulativePoissonCells_sub X i (hOrd j)]
  unfold S L U
  rw [sum_image (fun a _ b _ h ↦ congrArg Prod.snd h)]

/-- The polygonal cumulative sums of independent Poisson-one cell counts
converge on the compact-open path space to independent Brownian motion. -/
theorem tendsto_poissonCenteredRankedDriverLaw_of_independentCells
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (μ : ℕ → ProbabilityMeasure Ω)
    (X : ℕ → (Fin (d+1) × ℕ) → Ω → ℕ)
    (mX : ∀ N i, Measurable (X N i))
    (hIndep : ∀ N, iIndepFun (X N) (μ N : Measure Ω))
    (hX : ∀ N i, HasLaw (X N i) (poissonMeasure 1) (μ N : Measure Ω)) :
    Tendsto (fun N ↦ (μ N).map (poissonCenteredRankedDriver N (cumulativePoissonCells (X N))))
      atTop (𝓝 (brownianRankedDriverLaw d)) := by
  apply tendsto_poissonCenteredRankedDriverLaw_of_sortedIncrements μ
  · intro N i j
    exact Finset.measurable_sum _ fun b _ ↦ mX N (i,b)
  · intro N i
    exact ae_of_all _ fun ω ↦ by simp [cumulativePoissonCells]
  · intro N i
    exact ae_of_all _ fun ω j k hjk ↦ Finset.sum_le_sum_of_subset (range_mono hjk)
  · intro N i j k hjk
    exact hasLaw_cumulativePoissonCells_sub (X N) (mX N) (hIndep N) (hX N) i hjk
  · intro N r τ hτ _
    exact hasLaw_rankedPoissonGridIncrements_cumulativePoissonCells N (X N) (mX N)
      (hIndep N) (hX N) τ hτ.monotone

end HalfSpaceKPZ.Polymer
