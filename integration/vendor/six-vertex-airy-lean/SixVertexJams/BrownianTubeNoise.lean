import SixVertexJams.BrownianNoiseBounds

/-!
# Positive cylinders with controlled future levels

A neighborhood of any finite collection of midpoint coordinates has
positive Gaussian product mass. The remaining level failures have a
uniform summable bound, also when restricted to such a cylinder.
-/

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

theorem gaussianReal_Ioo_pos {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 1 (Ioo a b) := by
  by_contra! h
  have hzero : gaussianReal 0 1 (Ioo a b) = 0 := le_antisymm h zero_le
  have hvol := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)) hzero
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
  exact (sub_pos.mpr hab).not_ge hvol

def initialCylinder (N : ℕ) (ω : NoiseSpace) (δ : ℝ) : Set NoiseSpace :=
  Set.pi (↑(noiseHistory N) : Set NoiseIndex) (fun i => Ioo (ω i - δ) (ω i + δ))

theorem normalProduct_initialCylinder_pos (N : ℕ) (ω : NoiseSpace) {δ : ℝ}
    (hδ : 0 < δ) :
    0 < normalProduct (initialCylinder N ω δ) := by
  classical
  unfold initialCylinder normalProduct
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioo)]
  apply pos_iff_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (gaussianReal_Ioo_pos (by linarith)).ne')

private theorem normalProduct_cylinder_inter_coord {S : Finset NoiseIndex}
    (R : NoiseIndex → Set ℝ) (hR : ∀ i, MeasurableSet (R i))
    {j : NoiseIndex} (hj : j ∉ S) {E : Set ℝ} (hE : MeasurableSet E) :
    normalProduct (Set.pi (↑S : Set NoiseIndex) R ∩ {ω | ω j ∈ E}) =
      normalProduct (Set.pi (↑S : Set NoiseIndex) R) * gaussianReal 0 1 E := by
  classical
  let Q : NoiseIndex → Set ℝ := fun i => if i = j then E else R i
  have hQ (i : NoiseIndex) : MeasurableSet (Q i) := by
    by_cases hi : i = j
    · simp only [Q, if_pos hi]; exact hE
    · simp only [Q, if_neg hi]; exact hR i
  have hSet : Set.pi (↑S : Set NoiseIndex) R ∩ {ω | ω j ∈ E} =
      Set.pi (↑(insert j S) : Set NoiseIndex) Q := by
    ext ω
    change ((∀ i ∈ S, ω i ∈ R i) ∧ ω j ∈ E) ↔ ∀ i ∈ insert j S, ω i ∈ Q i
    constructor
    · rintro ⟨hS, hJ⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Q, eq_self, if_true]; exact hJ
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp only [Q, if_neg hne]
        exact hS i hi
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have hne : i ≠ j := fun he => hj (he ▸ hi)
        simpa only [Q, if_neg hne] using h i (Finset.mem_insert_of_mem hi)
      · simpa only [Q, eq_self, if_true] using h j (Finset.mem_insert_self _ _)
  rw [hSet, normalProduct, Measure.infinitePi_pi _ (fun i _ => hQ i),
    Measure.infinitePi_pi _ (fun i _ => hR i), Finset.prod_insert hj, mul_comm]
  simp only [Q, eq_self, if_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i ≠ j := fun he => hj (he ▸ hi)
  rw [if_neg hne]

def normalNoiseDecay : ℝ≥0∞ := 2 * (ENNReal.ofReal (3 / 4 : ℝ)) ^ (4 : ℕ)

theorem normalNoiseDecay_lt_one : normalNoiseDecay < 1 := by
  unfold normalNoiseDecay
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3 / 4),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 (by norm_num)

/-- A deterministic measure bound for the union of bad future levels. -/
def normalNoiseTailMass (N : ℕ) : ℝ≥0∞ :=
  normalFourthMoment * normalNoiseDecay ^ N * (1 - normalNoiseDecay)⁻¹

theorem tendsto_normalNoiseTailMass : Tendsto normalNoiseTailMass atTop (𝓝 0) := by
  have hh : (1 - normalNoiseDecay)⁻¹ ≠ ∞ :=
    ((ENNReal.tsum_geometric normalNoiseDecay) ▸ (tsum_geometric_lt_top.2 normalNoiseDecay_lt_one)).ne
  unfold normalNoiseTailMass
  have h := ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one normalNoiseDecay_lt_one) (Or.inr normalFourthMoment_ne_top)
  rw [mul_zero] at h
  simpa only [zero_mul] using ENNReal.Tendsto.mul_const h (Or.inr hh)

def badFuture (N : ℕ) : Set NoiseSpace := ⋃ k : ℕ, normalLevelFailure (N + k)

private theorem normalProduct_initialCylinder_inter_level_le (N m : ℕ) (ω : NoiseSpace)
    (δ : ℝ) (hNm : N ≤ m) :
    normalProduct (initialCylinder N ω δ ∩ normalLevelFailure m) ≤
      normalProduct (initialCylinder N ω δ) * normalFourthMoment * normalNoiseDecay ^ m := by
  let A := initialCylinder N ω δ
  let E := {x : ℝ | levelNoiseBound m < |x|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  have hEach (j : Fin (2 ^ m)) :
      normalProduct (A ∩ {η | η (freshIndex m j) ∈ E}) ≤
        normalProduct A * (normalFourthMoment * (ENNReal.ofReal (3 / 4 : ℝ) ^ (4 : ℕ)) ^ m) := by
    have hmem : freshIndex m j ∉ noiseHistory N := by
      intro h
      have hd : m + 1 ≤ N := noiseDepth_le_of_mem_history h
      omega
    have hcyl := normalProduct_cylinder_inter_coord
      (fun i => Ioo (ω i - δ) (ω i + δ)) (fun _ => measurableSet_Ioo) hmem hE
    change normalProduct (A ∩ {η | η (freshIndex m j) ∈ E}) =
      normalProduct A * gaussianReal 0 1 E at hcyl
    rw [hcyl]
    exact mul_le_mul_right (gaussian_tail_level m) _
  unfold normalLevelFailure
  rw [inter_iUnion]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hEach j).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    normalNoiseDecay, mul_pow]
  simp only [A, mul_left_comm, mul_assoc, mul_comm]

theorem normalProduct_initialCylinder_inter_badFuture_le (N : ℕ) (ω : NoiseSpace) (δ : ℝ) :
    normalProduct (initialCylinder N ω δ ∩ badFuture N) ≤
      normalProduct (initialCylinder N ω δ) * normalNoiseTailMass N := by
  unfold badFuture
  rw [inter_iUnion]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum
    (fun k => normalProduct_initialCylinder_inter_level_le N (N+k) ω δ (Nat.le_add_right _ _))).trans_eq ?_)
  simp_rw [pow_add, mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, normalNoiseTailMass]
  rw [mul_assoc normalFourthMoment]

/-- A positive finite cylinder still has positive mass when all future
Gaussian levels satisfy the prescribed cutoff, once the tail is small. -/
theorem normalProduct_initialCylinder_diff_badFuture_pos (N : ℕ) (ω : NoiseSpace)
    {δ : ℝ} (hδ : 0 < δ) (hN : normalNoiseTailMass N < 1) :
    0 < normalProduct (initialCylinder N ω δ \ badFuture N) := by
  let A := initialCylinder N ω δ
  let B := badFuture N
  have hpos : 0 < normalProduct A := normalProduct_initialCylinder_pos N ω hδ
  have hfin : normalProduct A ≠ ∞ := measure_ne_top _ _
  have hle := normalProduct_initialCylinder_inter_badFuture_le N ω δ
  have hlt : normalProduct (A ∩ B) < normalProduct A := by
    refine hle.trans_lt ?_
    calc
      normalProduct A * normalNoiseTailMass N < normalProduct A * 1 :=
        ENNReal.mul_lt_mul_right hpos.ne' hfin hN
      _ = _ := mul_one _
  by_contra! hzero
  have hz : normalProduct (A \ B) = 0 := le_antisymm hzero zero_le
  have hAs : A = (A ∩ B) ∪ (A \ B) := by
    ext η
    change η ∈ A ↔ (η ∈ A ∧ η ∈ B) ∨ (η ∈ A ∧ η ∉ B)
    tauto
  have h := measure_union_le (μ := normalProduct) (A ∩ B) (A \ B)
  rw [← hAs, hz, add_zero] at h
  exact hlt.not_ge h

end

end SixVertexJams.Brownian
