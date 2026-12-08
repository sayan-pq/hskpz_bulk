import AggarwalHuang.HermitianSnapshot
import AggarwalHuang.GaussianMeshGapReduction

/-!
# Reduction of uniform bridge rigidity to Gaussian snapshots and a modulus
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

private theorem sq_abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x-Real.sqrt y|^2 ≤ |x-y| := by
  by_cases h : y ≤ x
  · rw [sq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
    have hs := Real.sqrt_le_sqrt h
    have hm := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg y)
    nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,hm]
  · have hxy : x ≤ y := (lt_of_not_ge h).le
    rw [sq_abs,abs_of_nonpos (sub_nonpos.mpr hxy)]
    have hs := Real.sqrt_le_sqrt hxy
    have hm := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x)
    nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,hm]

theorem bridgeSnapshotScale_abs_sub_le (s t : UnitTime) :
    |bridgeSnapshotScale t-bridgeSnapshotScale s| ≤ Real.sqrt |(t:ℝ)-(s:ℝ)| := by
  unfold bridgeSnapshotScale
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (abs_nonneg _)]
  refine (sq_abs_sqrt_sub_sqrt_le (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))
    (mul_nonneg s.property.1 (sub_nonneg.mpr s.property.2))).trans ?_
  rw [show (t:ℝ)*(1-(t:ℝ))-(s:ℝ)*(1-(s:ℝ)) =
    ((t:ℝ)-(s:ℝ))*(1-(t:ℝ)-(s:ℝ)) by ring,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith only [t.property.1,t.property.2,s.property.1,s.property.2]

theorem bridgeSnapshotScale_le_half (t : UnitTime) : bridgeSnapshotScale t ≤ 1/2 := by
  apply (sq_le_sq₀ (bridgeSnapshotScale_nonneg t) (by norm_num : (0:ℝ) ≤ 1/2)).mp
  unfold bridgeSnapshotScale
  rw [Real.sq_sqrt (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2))]
  nlinarith only [sq_nonneg ((t:ℝ)-1/2)]

theorem exists_heatMeshTime_near {T : ℕ} (hT : 0 < T) (t : UnitTime) :
    ∃ i : Fin (T+1), |(t:ℝ)-(heatMeshTime T i : ℝ)| ≤ (T:ℝ)⁻¹ := by
  let j := ⌊(t:ℝ)*(T:ℝ)⌋₊
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  have hj : j ≤ T :=
    Nat.floor_le_of_le (mul_le_of_le_one_left hT'.le t.property.2)
  refine ⟨⟨j,Nat.lt_succ_of_le hj⟩,?_⟩
  have hLower : (j:ℝ) ≤ (t:ℝ)*(T:ℝ) :=
    Nat.floor_le (mul_nonneg t.property.1 hT'.le)
  have hUpper : (t:ℝ)*(T:ℝ) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  change |(t:ℝ)-(j:ℝ)/(T:ℝ)| ≤ (T:ℝ)⁻¹
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hT').mpr hLower))]
  rw [← one_div]
  apply (le_div_iff₀ hT').mpr
  rw [sub_mul,div_mul_cancel₀ _ hT'.ne']
  linarith

/-- The large-increment event for one ordered spectral path. -/
def hermitianEigenModulusFailure {n : ℕ} (i : Fin (Fintype.card (Fin n))) (B : ℝ) :
    Set (HermitianEigenPath n) :=
  {p | ∃ s t : UnitTime, B*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t i-p s i|}

/-- A fixed-time GUE rigidity bound and a one-third modulus imply a
uniform bound around the corresponding semicircle profile of the bridge. -/
theorem hermitianBridge_uniform_location_tail {n T : ℕ} (hT : 0 < T)
    (i : Fin (Fintype.card (Fin n))) (γ : ℝ) {ε B : ℝ} (hε : 0 ≤ ε) (hB : 0 ≤ B)
    {q : ℝ≥0∞}
    (hGUE : standardGaussianCoordinates (HermitianCoordinate n)
      {z | 2*ε < |sortedEigenvalues (hermitianOfCoordinates z) i - γ|} ≤ q) :
    hermitianBridgeEigenMeasure n
      {p | ∃ t : UnitTime,
        ε + B*((T:ℝ)⁻¹)^(1/3:ℝ) + |γ| * Real.sqrt ((T:ℝ)⁻¹) <
          |p t i-bridgeSnapshotScale t*γ|} ≤
      hermitianBridgeEigenMeasure n (hermitianEigenModulusFailure i B) + (T+1 : ℕ)*q := by
  let μ := hermitianBridgeEigenMeasure n
  let A := hermitianEigenModulusFailure i B
  let E (j : Fin (T+1)) := {p : HermitianEigenPath n |
    ε < |p (heatMeshTime T j) i-bridgeSnapshotScale (heatMeshTime T j)*γ|}
  have hPoint (j : Fin (T+1)) : μ (E j) ≤ q := by
    let t := heatMeshTime T j
    let G : Set (Fin (Fintype.card (Fin n)) → ℝ) :=
      {x | ε < |x i-bridgeSnapshotScale t*γ|}
    let S (z : HermitianCoordinate n → ℝ) :=
      bridgeSnapshotScale t • sortedEigenvalues (hermitianOfCoordinates z)
    have hG : MeasurableSet G := measurableSet_lt measurable_const (((measurable_pi_apply i).sub_const _).abs)
    have hS : Measurable S := by
      have hC : Continuous S := by
        unfold S
        exact (continuous_sortedEigenvalues.comp continuous_hermitianOfCoordinates).const_smul
          (bridgeSnapshotScale t)
      exact hC.measurable
    change μ ((fun p : HermitianEigenPath n => p t) ⁻¹' G) ≤ q
    rw [← Measure.map_apply (continuous_eval_const t).measurable hG,show μ = hermitianBridgeEigenMeasure n from rfl,
      hermitianBridgeEigenMeasure_map_eval,Measure.map_apply hS hG]
    refine (measure_mono ?_).trans hGUE
    intro z hz
    change ε < |bridgeSnapshotScale t * sortedEigenvalues (hermitianOfCoordinates z) i -
      bridgeSnapshotScale t*γ| at hz
    by_contra! he
    rw [← mul_sub,abs_mul,abs_of_nonneg (bridgeSnapshotScale_nonneg _)] at hz
    have he' : |sortedEigenvalues (hermitianOfCoordinates z) i - γ| ≤ 2*ε := le_of_not_gt he
    have h := mul_le_mul (bridgeSnapshotScale_le_half t) he' (abs_nonneg _) (by norm_num)
    nlinarith
  have hS :
      {p : HermitianEigenPath n | ∃ t : UnitTime,
        ε + B*((T:ℝ)⁻¹)^(1/3:ℝ) + |γ| * Real.sqrt ((T:ℝ)⁻¹) <
          |p t i-bridgeSnapshotScale t*γ|} ⊆ A ∪ ⋃ j, E j := by
    rintro p ⟨t,ht⟩
    by_contra! h
    have hA : p ∉ A := fun he => h (Or.inl he)
    obtain ⟨j,hj⟩ := exists_heatMeshTime_near hT t
    have hE : p ∉ E j := fun he => h (Or.inr (mem_iUnion.mpr ⟨j,he⟩))
    let s := heatMeshTime T j
    have hInc : |p t i-p s i| ≤ B*((T:ℝ)⁻¹)^(1/3:ℝ) :=
      (le_of_not_gt fun bad => hA ⟨s,t,bad⟩).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hj (by norm_num)) hB)
    have hProf : |bridgeSnapshotScale t*γ-bridgeSnapshotScale s*γ| ≤
        |γ| * Real.sqrt ((T:ℝ)⁻¹) := by
      rw [← sub_mul,abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left ((bridgeSnapshotScale_abs_sub_le s t).trans (Real.sqrt_le_sqrt hj))
        (abs_nonneg _)
    have hErr : |p s i-bridgeSnapshotScale s*γ| ≤ ε := le_of_not_gt hE
    have hAll : |p t i-bridgeSnapshotScale t*γ| ≤
        |p t i-p s i| + |p s i-bridgeSnapshotScale s*γ| +
          |bridgeSnapshotScale s*γ-bridgeSnapshotScale t*γ| :=
      (abs_sub_le _ _ _).trans (add_le_add_left (abs_sub_le _ _ _) _)
    rw [abs_sub_comm (bridgeSnapshotScale s*γ) (bridgeSnapshotScale t*γ)] at hAll
    linarith
  refine (measure_mono hS).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => hPoint j).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

end
end AggarwalHuang
