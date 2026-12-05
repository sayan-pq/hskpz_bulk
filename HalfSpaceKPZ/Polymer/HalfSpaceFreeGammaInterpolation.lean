module

public import HalfSpaceKPZ.Polymer.HalfSpaceFreeGammaWalkMoments
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Fourth-moment modulus for an interpolated free walk -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- Fraction of a unit lattice step completed by the observation time. -/
@[expose] def stepFraction (x : ℝ) (i : ℕ) : ℝ := min 1 (max 0 (x-i))

private theorem stepFraction_eq (x : ℝ) (i : ℕ) :
    stepFraction x i = max 0 (x-i)-max 0 (x-((i:ℝ)+1)) := by
  unfold stepFraction
  by_cases h₁ : x ≤ i
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),min_eq_right (by norm_num),sub_zero]
  · have h₁' : 0 ≤ x-i := sub_nonneg.mpr (le_of_not_ge h₁)
    by_cases h₂ : x ≤ (i:ℝ)+1
    · rw [max_eq_right h₁',max_eq_left (by linarith),min_eq_right (by linarith),sub_zero]
    · rw [max_eq_right h₁',max_eq_right (by linarith),min_eq_left (by linarith)]
      ring

private theorem sum_stepFraction {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : x ≤ n) :
    ∑ i ∈ range n, stepFraction x i = x := by
  simp_rw [stepFraction_eq,← Nat.cast_succ]
  rw [Finset.sum_range_sub' (fun i : ℕ => max 0 (x-i)),Nat.cast_zero,sub_zero,
    max_eq_right hx,max_eq_left (sub_nonpos.mpr hn),sub_zero]

private theorem stepFraction_mono (i : ℕ) : Monotone (fun x => stepFraction x i) := by
  intro x y h
  change min 1 (max 0 (x-(i:ℝ))) ≤ min 1 (max 0 (y-(i:ℝ)))
  gcongr

private theorem stepFraction_nonneg (x : ℝ) (i : ℕ) : 0 ≤ stepFraction x i := by
  unfold stepFraction
  positivity

private theorem stepFraction_le_one (x : ℝ) (i : ℕ) : stepFraction x i ≤ 1 := min_le_left _ _

/-- The polygonal walk with `n` steps of mesh `δ` and deterministic
starting value `z`, defined as a continuous function of display time. -/
@[expose] def polygonalFreeWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (δ z : ℝ) (ω : Ω) : C(ℝ,ℝ) :=
  ⟨fun t => z+∑ i ∈ range n, stepFraction (t/δ) i*X i ω, by
    unfold stepFraction
    fun_prop⟩

theorem measurable_polygonalFreeWalk {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (mX : ∀ i, Measurable (X i)) (n : ℕ) (δ z : ℝ) : Measurable (polygonalFreeWalk X n δ z) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  change Measurable (fun ω => z+∑ i ∈ range n, stepFraction (t/δ) i*X i ω)
  exact (Finset.measurable_sum _ (fun i _ => (mX i).const_mul _)).const_add _

/-- The polygonal extension differs from the walk at the previous lattice
site only by the corresponding fractional increment. -/
theorem polygonalFreeWalk_apply_floor {Ω : Type*} (X : ℕ → Ω → ℝ)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (z : ℝ) (ω : Ω) {t : ℝ} (ht₀ : 0 ≤ t) (ht : t ≤ δ*n) :
    let x := t/δ
    let m := ⌊x⌋₊
    polygonalFreeWalk X n δ z ω t = z+(∑ i ∈ range m, X i ω)+(x-m)*X m ω := by
  intro x m
  have hx : 0 ≤ x := div_nonneg ht₀ hδ.le
  have hm : (m:ℝ) ≤ x := Nat.floor_le hx
  have hx' : x < (m:ℝ)+1 := Nat.lt_floor_add_one x
  have hn : x ≤ n := (div_le_iff₀ hδ).2 (ht.trans_eq (mul_comm _ _))
  have hmn : m ≤ n := Nat.cast_le.mp (hm.trans hn)
  have hf₁ (i : ℕ) (hi : i < m) : stepFraction x i = 1 := by
    have h : (i:ℝ)+1 ≤ x := (by exact_mod_cast Nat.succ_le_of_lt hi : (i:ℝ)+1 ≤ m).trans hm
    unfold stepFraction
    rw [max_eq_right (by linarith),min_eq_left (by linarith)]
  have hf₂ (i : ℕ) (hi : m < i) : stepFraction x i = 0 := by
    have h : x ≤ i := hx'.le.trans (by exact_mod_cast Nat.succ_le_of_lt hi)
    unfold stepFraction
    rw [max_eq_left (sub_nonpos.mpr h),min_eq_right (by norm_num)]
  have hf₃ : stepFraction x m = x-m := by
    unfold stepFraction
    rw [max_eq_right (sub_nonneg.mpr hm),min_eq_right (by linarith)]
  have hS : ∑ i ∈ range m, stepFraction x i*X i ω = ∑ i ∈ range m, X i ω := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hf₁ i (Finset.mem_range.mp hi),one_mul]
  change z+(∑ i ∈ range n, stepFraction x i*X i ω) = _
  by_cases hlt : m < n
  · rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_of_lt hlt))
      (fun i _ hi => by
        rw [hf₂ i (by
          have h := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
          omega),zero_mul]),Finset.sum_range_succ,hS,hf₃,← add_assoc]
  · have hEq : m = n := le_antisymm hmn (le_of_not_gt hlt)
    have he : x-(m:ℝ)=0 := sub_eq_zero.mpr (le_antisymm (by rwa [hEq]) hm)
    rw [← hEq,hS,he,zero_mul,add_zero]

/-- The interpolated free walk has a uniform fourth-moment modulus at all
scales, including differences shorter than one lattice mesh. -/
theorem integral_polygonalFreeWalk_sub_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (mX : ∀ i, Measurable (X i)) (hI : iIndepFun X μ)
    (hL : ∀ i, MemLp (X i) 4 μ) (hX : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ)
    (h₂ : ∀ i, (∫ ω, (X i ω)^2 ∂μ) ≤ A*δ)
    (h₄ : ∀ i, (∫ ω, (X i ω)^4 ∂μ) ≤ B*δ^2) (n : ℕ) (z : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ δ*n) :
    (∫ ω, (polygonalFreeWalk X n δ z ω t-polygonalFreeWalk X n δ z ω s)^4 ∂μ) ≤
      (B+3*A^2)*(t-s)^2 := by
  let w (i : ℕ) := stepFraction (t/δ) i-stepFraction (s/δ) i
  have hw (i : ℕ) (_ : i ∈ range n) : 0 ≤ w i ∧ w i ≤ 1 := by
    dsimp [w]
    exact ⟨sub_nonneg.mpr (stepFraction_mono i (div_le_div_of_nonneg_right hst hδ.le)),
      (sub_le_self _ (stepFraction_nonneg _ _)).trans (stepFraction_le_one _ _)⟩
  have hsum : δ*(∑ i ∈ range n, w i) = t-s := by
    unfold w
    rw [Finset.sum_sub_distrib,sum_stepFraction (div_nonneg (hs.trans hst) hδ.le)
      ((div_le_iff₀ hδ).2 (ht.trans_eq (mul_comm _ _))),sum_stepFraction (by positivity : 0 ≤ s/δ)
      ((div_le_iff₀ hδ).2 ((hst.trans ht).trans_eq (mul_comm _ _)))]
    field_simp [hδ.ne']
  have h := integral_weighted_sum_pow_four_le_indep_centered X mX hI hL hX hA hB hδ.le h₂ h₄ (range n) w hw
  rw [hsum] at h
  refine (le_of_eq ?_).trans h
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    change (z+(∑ i ∈ range n, stepFraction (t/δ) i*X i ω)-
      (z+∑ i ∈ range n, stepFraction (s/δ) i*X i ω))^4 = (∑ i ∈ range n, w i*X i ω)^4
    rw [add_sub_add_left_eq_sub]
    simp_rw [w,sub_mul,Finset.sum_sub_distrib]

end HalfSpaceKPZ.Polymer
