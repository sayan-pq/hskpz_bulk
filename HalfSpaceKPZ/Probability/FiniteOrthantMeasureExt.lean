module

public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Finite-dimensional real laws are determined by strict lower orthants -/

noncomputable section
public section

open MeasureTheory MeasurableSpace Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- The joint strict lower orthants determine any finite measure on a
finite real product, including measures with atoms. -/
theorem measure_eq_of_finset_lowerOrthants {ι : Type*} [Finite ι]
    {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ]
    (h : ∀ r : ι → ℝ, μ {x | ∀ i, x i < r i} = ν {x | ∀ i, x i < r i}) : μ = ν := by
  classical
  let S : Set (Set ℝ) := range Iio
  let A : Set (Set (ι → ℝ)) := range (fun r : ι → ℝ ↦ pi univ (fun i ↦ Iio (r i)))
  have hS : IsCountablySpanning S := by
    refine ⟨fun n : ℕ ↦ Iio (n:ℝ), fun n ↦ mem_range_self (n:ℝ), ?_⟩
    ext x
    simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
    exact exists_nat_gt x
  have hA : pi univ '' pi univ (fun _ : ι ↦ S) = A := by
    ext q
    constructor
    · rintro ⟨c,hc,rfl⟩
      have hc' (i : ι) : c i ∈ S := hc i (mem_univ _)
      choose r hr using hc'
      exact ⟨r, congrArg (pi univ) (funext hr)⟩
    · rintro ⟨r,rfl⟩
      exact ⟨(fun i ↦ Iio (r i)), fun i _ ↦ mem_range_self (r i), rfl⟩
  have hGen : (inferInstance : MeasurableSpace (ι → ℝ)) = generateFrom A := by
    rw [← hA]
    exact (generateFrom_eq_pi (fun _ : ι ↦ (borel_eq_generateFrom_Iio (α := ℝ)).symm)
      (fun _ ↦ hS)).symm
  have hPi : IsPiSystem A := by
    rw [← hA]
    exact IsPiSystem.pi (fun _ : ι ↦ isPiSystem_Iio)
  let B (n : ℕ) := pi univ (fun _ : ι ↦ Iio (n:ℝ))
  have hB : ⋃ n, B n = univ := by
    ext x
    simp only [B, mem_iUnion, mem_univ_pi, mem_Iio, mem_univ, iff_true]
    obtain ⟨y,hy⟩ := (finite_range x).bddAbove
    obtain ⟨n,hn⟩ := exists_nat_gt y
    exact ⟨n, fun i ↦ (hy (mem_range_self i)).trans_lt hn⟩
  apply Measure.ext_of_generateFrom_of_iUnion A B hGen hPi hB
    (fun n ↦ mem_range_self (fun _ : ι ↦ (n:ℝ))) (fun n ↦ measure_ne_top μ (B n))
  rintro q ⟨r,rfl⟩
  convert h r using 2 <;> ext x <;> simp

/-- Mixed rectangles with a strict lower orthant in their second component
determine a finite measure on the product. -/
theorem measure_eq_of_prod_lowerOrthants {X ι : Type*} [MeasurableSpace X] [Finite ι]
    {μ ν : Measure (X × (ι → ℝ))} [IsFiniteMeasure μ]
    (h : ∀ (S : Set X), MeasurableSet S →
      ∀ r : ι → ℝ, μ (S ×ˢ {x | ∀ i, x i < r i}) = ν (S ×ˢ {x | ∀ i, x i < r i})) : μ = ν := by
  apply Measure.ext_prod
  intro S T mS mT
  let μS := (μ.restrict (S ×ˢ univ)).map Prod.snd
  let νS := (ν.restrict (S ×ˢ univ)).map Prod.snd
  have mR : MeasurableSet (S ×ˢ (univ : Set (ι → ℝ))) := mS.prod MeasurableSet.univ
  have hRead (ρ : Measure (X × (ι → ℝ))) (U : Set (ι → ℝ)) (mU : MeasurableSet U) :
      (ρ.restrict (S ×ˢ univ)).map Prod.snd U = ρ (S ×ˢ U) := by
    rw [Measure.map_apply measurable_snd mU, Measure.restrict_apply (measurable_snd mU)]
    congr 1
    ext p
    simp [and_comm]
  have : IsFiniteMeasure μS := Measure.isFiniteMeasure_map _ _
  have hS : μS = νS := by
    apply measure_eq_of_finset_lowerOrthants
    intro r
    let U : Set (ι → ℝ) := {x | ∀ i, x i < r i}
    have mU : MeasurableSet U := by
      rw [show U = ⋂ i, {x : ι → ℝ | x i < r i} by ext x; simp [U]]
      exact .iInter fun i ↦ measurableSet_lt (measurable_pi_apply i) measurable_const
    change μS U = νS U
    rw [hRead μ U mU,hRead ν U mU]
    exact h S mS r
  rw [← hRead μ T mT, ← hRead ν T mT]
  exact congrArg (fun ρ : Measure (ι → ℝ) ↦ ρ T) hS

end HalfSpaceKPZ
