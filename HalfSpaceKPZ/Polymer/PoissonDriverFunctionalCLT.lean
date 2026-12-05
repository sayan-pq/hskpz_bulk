module

public import HalfSpaceKPZ.Polymer.PoissonDriverSortedFdd

/-! # Functional Poisson limit from the independent cell count laws -/

noncomputable section
public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The independent Poisson increment laws on sorted finite windows
determine the limit of all finite microscopic-floor evaluations. -/
theorem tendsto_poissonCenteredRankedFloor_of_sortedIncrements {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : ℕ → ProbabilityMeasure Ω) (Z : ℕ → Fin (d+1) → ℕ → Ω → ℕ)
    (mZ : ∀ N i j, Measurable (Z N i j))
    (hZero : ∀ N i, ∀ᵐ ω ∂(μ N : Measure Ω), Z N i 0 ω=0)
    (hMono : ∀ N i, ∀ᵐ ω ∂(μ N : Measure Ω), Monotone (fun j ↦ Z N i j ω))
    (hLaw : ∀ N (r : ℕ) (τ : Fin (r+1) → ℝ≥0), StrictMono τ → τ 0=0 →
      HasLaw (rankedPoissonGridIncrements N (Z N) τ)
        (rankedPoissonGridIncrementMeasure d N τ) (μ N : Measure Ω))
    (S : Finset (Fin (d+1) × ℝ)) :
    Tendsto (fun N ↦ (μ N).map (fun ω (x : S) ↦ poissonCenteredRankedFloor N (Z N) x.val ω)) atTop
      (𝓝 ((brownianRankedDriverLaw d).map (fun f ↦ S.restrict (⇑f)))) := by
  let J : Finset ℝ≥0 := insert 0 (S.image fun x ↦ x.2.toNNReal)
  have hJ : 0 ∈ J := mem_insert_self _ _
  let r : ℕ := J.card-1
  have hR : J.card = r+1 := by
    have h := Finset.card_pos.mpr (show J.Nonempty from ⟨0,hJ⟩)
    unfold r
    omega
  let e := J.orderIsoOfFin hR
  let τ (j : Fin (r+1)) : ℝ≥0 := (e j).val
  have hτ : StrictMono τ := e.strictMono
  have h₀ : τ 0 = 0 := by
    obtain ⟨i,hi⟩ := e.surjective ⟨0,hJ⟩
    have hI : τ i = 0 := congrArg Subtype.val hi
    have hL := hτ.monotone (Fin.zero_le i)
    rw [hI] at hL
    exact le_antisymm hL (by positivity)
  let pick (x : S) : Fin (r+1) := e.symm ⟨x.val.2.toNNReal,
    mem_insert_of_mem (mem_image_of_mem _ x.property)⟩
  have hPick (x : S) : τ (pick x) = x.val.2.toNNReal :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let E (N : ℕ) (ω : Ω) (i : Fin (d+1)) (j : Fin (r+1)) :=
    poissonCenteredRankedFloor N (Z N) (i,(τ j:ℝ)) ω
  let E₀ (f : C(Fin (d+1) × ℝ,ℝ)) (i : Fin (d+1)) (j : Fin (r+1)) := f (i,(τ j:ℝ))
  let Q (z : Fin (d+1) → Fin (r+1) → ℝ) (x : S) := z x.val.1 (pick x)
  have hQ : Continuous Q := continuous_pi fun x ↦ (continuous_apply (pick x)).comp (continuous_apply x.val.1)
  have mE (N : ℕ) : Measurable (E N) := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_poissonCenteredRankedFloor N (Z N) (mZ N) (i,(τ j:ℝ))
  have mE₀ : Measurable E₀ := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ContinuousMap.measurable_eval _
  have hT := tendsto_poissonCenteredRankedFloor_sorted_grid μ Z mZ hZero hMono τ hτ h₀
    (fun N ↦ hLaw N r τ hτ h₀)
  have hMap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun N ↦ (μ N).map (E N)) ((brownianRankedDriverLaw d).map E₀) hT hQ
  have hEval (N : ℕ) : ((μ N).map (E N)).map Q =
      (μ N).map (fun ω (x : S) ↦ poissonCenteredRankedFloor N (Z N) x.val ω) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
      Measure.map_map hQ.measurable (mE N)]
    congr 1
    funext ω x
    change poissonCenteredRankedFloor N (Z N) (x.val.1,(τ (pick x):ℝ)) ω =
      poissonCenteredRankedFloor N (Z N) x.val ω
    rw [hPick]
    unfold poissonCenteredRankedFloor
    rw [max_eq_right (x.val.2.toNNReal).coe_nonneg,Real.coe_toNNReal',max_comm x.val.2 0]
  have hLimit : ((brownianRankedDriverLaw d).map E₀).map Q =
      (brownianRankedDriverLaw d).map (fun f ↦ S.restrict (⇑f)) := by
    let brownianProduct := ProbabilityMeasure.pi (fun _ : Fin (d+1) ↦
      (⟨brownianPathLaw,inferInstance⟩ : ProbabilityMeasure C(ℝ≥0,ℝ)))
    let B : (Fin (d+1) → C(ℝ≥0,ℝ)) → C(Fin (d+1) × ℝ,ℝ) := brownianRankedDriver
    let H (f : C(Fin (d+1) × ℝ,ℝ)) := S.restrict (⇑f)
    have mH : Measurable H := Measurable.of_eval fun x ↦ ContinuousMap.measurable_eval x.val
    apply ProbabilityMeasure.toMeasure_injective
    change (((brownianProduct.map B).map E₀).map Q).toMeasure = ((brownianProduct.map B).map H).toMeasure
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hQ.measurable mE₀,
      Measure.map_map (hQ.measurable.comp mE₀) measurable_brownianRankedDriver,
      Measure.map_map mH measurable_brownianRankedDriver]
    congr 1
    funext p x
    change p x.val.1 ((τ (pick x):ℝ).toNNReal) = p x.val.1 x.val.2.toNNReal
    rw [Real.toNNReal_coe,hPick]
  simpa only [hEval,hLimit] using hMap

/-- Functional central limit theorem for the polygonal clock drivers.
The hypothesis is the exact independent Poisson count law on every
ordered collection of microscopic cell bins. -/
theorem tendsto_poissonCenteredRankedDriverLaw_of_sortedIncrements
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : ℕ → ProbabilityMeasure Ω) (Z : ℕ → Fin (d+1) → ℕ → Ω → ℕ)
    (mZ : ∀ N i j, Measurable (Z N i j))
    (hZero : ∀ N i, ∀ᵐ ω ∂(μ N : Measure Ω), Z N i 0 ω=0)
    (hMono : ∀ N i, ∀ᵐ ω ∂(μ N : Measure Ω), Monotone (fun j ↦ Z N i j ω))
    (hInc : ∀ N i j k, j ≤ k →
      HasLaw (fun ω ↦ Z N i k ω-Z N i j ω) (poissonMeasure ((k-j:ℕ):ℝ≥0)) (μ N : Measure Ω))
    (hLaw : ∀ N (r : ℕ) (τ : Fin (r+1) → ℝ≥0), StrictMono τ → τ 0=0 →
      HasLaw (rankedPoissonGridIncrements N (Z N) τ)
        (rankedPoissonGridIncrementMeasure d N τ) (μ N : Measure Ω)) :
    Tendsto (fun N ↦ (μ N).map (poissonCenteredRankedDriver N (Z N))) atTop (𝓝 (brownianRankedDriverLaw d)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_poissonCenteredRankedDriverLaw_of_floorFdd (fun n ↦ n+1) (fun n ↦ Nat.succ_pos n)
    (tendsto_add_atTop_nat 1) (fun n ↦ μ (n+1)) (fun n ↦ Z (n+1))
    (fun n ↦ mZ (n+1)) (fun n ↦ hMono (n+1)) (fun n ↦ hInc (n+1))
  exact fun S ↦ (tendsto_poissonCenteredRankedFloor_of_sortedIncrements μ Z mZ hZero hMono hLaw S).comp
    (tendsto_add_atTop_nat 1)

end HalfSpaceKPZ.Polymer
