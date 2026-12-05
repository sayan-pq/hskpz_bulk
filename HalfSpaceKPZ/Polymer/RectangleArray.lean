module

public import HalfSpaceKPZ.Polymer.ArrayCharacteristic
public import HalfSpaceKPZ.Polymer.NoiseCells
import Mathlib.Tactic.Positivity

/-! # A discrete rectangle increment and its Gaussian limit -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- The square root of the cell mass is the coefficient of each standardized site noise. -/
@[expose] noncomputable def noiseCellCoefficient (N : ℕ) : ℝ :=
  Real.sqrt (2 / ((N : ℝ) * Real.sqrt N))

theorem tendsto_noiseCellCoefficient : Tendsto noiseCellCoefficient atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ ↦ 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop (2 : ℝ)
  have hs : Tendsto (fun N : ℕ ↦ 2 / ((N : ℝ) * Real.sqrt N)) atTop (𝓝 0) := by
    refine squeeze_zero' (g0 := ht) (Eventually.of_forall fun N ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hs₁ : 1 ≤ Real.sqrt (N : ℝ) := by simpa using Real.sqrt_le_sqrt hN₁
    exact div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hN₁)
      (le_mul_of_one_le_right (by positivity) hs₁)
  change Tendsto (fun N : ℕ ↦ Real.sqrt (2 / ((N : ℝ) * Real.sqrt N))) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hs

theorem tendsto_rectangleNoiseSites_sum_coefficient_sq (a b c d : ℝ) :
    Tendsto (fun N ↦ ∑ _p ∈ rectangleNoiseSites N a b c d, (noiseCellCoefficient N) ^ 2) atTop
      (𝓝 ((volume (Ico a b ×ˢ Ico c d)).toReal)) := by
  refine (tendsto_normalized_noiseCell_count a b c d).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  rw [Finset.sum_const, nsmul_eq_mul, rectangleNoiseSites_card (Nat.pos_of_ne_zero (by omega))]
  simp only [noiseCellCoefficient, Real.sq_sqrt (by positivity : 0 ≤ 2 / ((N : ℝ) * Real.sqrt N))]

/-- The coefficient of a shared lattice site in a real projection of the vector of
rectangle increments. -/
@[expose] noncomputable def rectangleProjectionCoefficient {J : Type*} [Fintype J]
    (a b c d t : J → ℝ) (N : ℕ) (p : Site) : ℝ :=
  ∑ j, if p ∈ rectangleNoiseSites N (a j) (b j) (c j) (d j)
    then t j * noiseCellCoefficient N else 0

/-- Every site coefficient of the projection vanishes uniformly with cell size. -/
theorem abs_rectangleProjectionCoefficient_le {J : Type*} [Fintype J] (a b c d t : J → ℝ)
    (N : ℕ) (p : Site) :
    |rectangleProjectionCoefficient a b c d t N p| ≤ (∑ j, |t j|) * noiseCellCoefficient N := by
  rw [rectangleProjectionCoefficient, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hcoef : 0 ≤ noiseCellCoefficient N := Real.sqrt_nonneg _
  split_ifs
  · rw [abs_mul, abs_of_nonneg hcoef]
  · rw [abs_zero]
    exact mul_nonneg (abs_nonneg _) hcoef

/-- The Gaussian projection variance for a family of rectangles, including the
covariance from intersections when rectangles overlap. -/
@[expose] noncomputable def rectangleProjectionVariance {J : Type*} [Fintype J]
    (a b c d t : J → ℝ) : ℝ :=
  ∑ j, ∑ l, t j * t l * (volume ((Ico (a j) (b j) ×ˢ Ico (c j) (d j)) ∩
    (Ico (a l) (b l) ×ˢ Ico (c l) (d l)))).toReal

theorem tendsto_rectangleProjection_sum_sq_of_overlap {J : Type*} [Fintype J]
    (a b c d t : J → ℝ) :
    Tendsto (fun N ↦
      ∑ p ∈ Finset.univ.biUnion (fun j ↦ rectangleNoiseSites N (a j) (b j) (c j) (d j)),
        (rectangleProjectionCoefficient a b c d t N p) ^ 2) atTop
      (𝓝 (rectangleProjectionVariance a b c d t)) := by
  have hlim := tendsto_finsetSum Finset.univ fun (j : J) _ ↦
    tendsto_finsetSum Finset.univ fun (l : J) _ ↦
      (tendsto_rectangleNoiseSites_sum_coefficient_sq (max (a j) (a l)) (min (b j) (b l))
        (max (c j) (c l)) (min (d j) (d l))).const_mul (t j * t l)
  simp only [rectangleProjectionVariance, Set.prod_inter_prod, Ico_inter_Ico]
  refine hlim.congr fun N ↦ ?_
  let sites (j : J) := rectangleNoiseSites N (a j) (b j) (c j) (d j)
  let U := Finset.univ.biUnion sites
  let C (j : J) (p : Site) := if p ∈ sites j then t j * noiseCellCoefficient N else 0
  change (∑ j, ∑ l, t j * t l * ∑ p ∈ rectangleNoiseSites N (max (a j) (a l)) (min (b j) (b l))
      (max (c j) (c l)) (min (d j) (d l)), (noiseCellCoefficient N) ^ 2) =
    ∑ p ∈ U, (∑ j, C j p) ^ 2
  symm
  have hsplit (p : Site) : (∑ j, C j p) ^ 2 = ∑ j, ∑ l, C j p * C l p := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  simp only [hsplit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsites : sites j ∩ sites l = rectangleNoiseSites N (max (a j) (a l)) (min (b j) (b l))
      (max (c j) (c l)) (min (d j) (d l)) :=
    rectangleNoiseSites_inter N _ _ _ _ _ _ _ _
  rw [← hsites, Finset.mul_sum]
  have hsub : sites j ∩ sites l ⊆ U :=
    fun p hp ↦ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, (Finset.mem_inter.1 hp).1⟩
  rw [← Finset.sum_subset hsub (f := fun p ↦ C j p * C l p)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpj, hpl⟩ := Finset.mem_inter.1 hp
    simp only [C, ite_eq_left hpj, ite_eq_left hpl]
    ring
  · intro p _ hp
    by_cases hpj : p ∈ sites j
    · have hpl : p ∉ sites l := fun h ↦ hp (Finset.mem_inter.2 ⟨hpj, h⟩)
      simp only [C, ite_eq_right hpl, mul_zero]
    · simp only [C, ite_eq_right hpj, zero_mul]

end HalfSpaceKPZ.Polymer
