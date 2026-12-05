module

public import HalfSpaceKPZ.Polymer.BulkNoiseArray
public import HalfSpaceKPZ.Polymer.RectangleWhiteNoise

/-! # Joint Gaussian limits for rectangle increments of the bulk array -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal InnerProductSpace Topology

namespace HalfSpaceKPZ.Polymer

instance (N : ℕ) : IsProbabilityMeasure (environmentLaw (latticeTheta (N : ℝ))) :=
  isProbabilityMeasure_environmentLaw (by unfold latticeTheta; positivity)

/-- A rectangle increment of the bulk noise with the square-root cell-volume
normalization in (2.16). -/
@[expose] noncomputable def bulkRectangleIncrement (N : ℕ) (a b c d : ℝ) (ω : Environment) : ℝ :=
  ∑ p ∈ rectangleNoiseSites N a b c d, noiseCellCoefficient N * bulkNoise N p ω

theorem measurable_bulkRectangleIncrement (N : ℕ) (a b c d : ℝ) :
    Measurable (bulkRectangleIncrement N a b c d) :=
  Finset.measurable_fun_sum _ fun p _ ↦ (measurable_bulkNoise N p).const_mul _

/-- The product of anchored rectangle increments expands into one noise factor
per rectangle, with precisely the cell-volume normalization for that order. -/
theorem prod_bulkRectangleIncrement_eq_sum {J : Type*} [Fintype J] [DecidableEq J] (a b c d : J → ℝ)
    (N : ℕ) (ω : Environment) :
    (∏ j, bulkRectangleIncrement N (a j) (b j) (c j) (d j) ω) =
      (noiseCellCoefficient N) ^ Fintype.card J *
        ∑ p ∈ Fintype.piFinset (fun j ↦ rectangleNoiseSites N (a j) (b j) (c j) (d j)),
          ∏ j, bulkNoise N (p j) ω := by
  simp only [bulkRectangleIncrement]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- If the rectangles are time-ordered then every tuple in their lattice sum
has strictly increasing discrete times. -/
theorem strictMono_time_of_mem_rectangleSites {J : Type*} [Fintype J] [DecidableEq J] [Preorder J]
    {a b c d : J → ℝ} (horder : ∀ ⦃j k⦄, j < k → b j ≤ a k) {N : ℕ} (hN : 0 < N)
    {p : J → Site}
    (hp : p ∈ Fintype.piFinset (fun j ↦ rectangleNoiseSites N (a j) (b j) (c j) (d j))) :
    StrictMono (fun j ↦ time (p j)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  intro j k hjk
  have hj := (mem_rectangleNoiseSites hN).1 (Fintype.mem_piFinset.1 hp j)
  have hk := (mem_rectangleNoiseSites hN).1 (Fintype.mem_piFinset.1 hp k)
  have htime := hj.1.2.trans_le ((horder hjk).trans hk.1.1)
  exact_mod_cast ((div_lt_div_iff_of_pos_right hN').1 htime)

private theorem tendsto_bulkRectangleProjection_charFun {J : Type*} [Fintype J]
    (a b c d t : J → ℝ) :
    Tendsto (fun N : ℕ ↦ charFun ((environmentLaw (latticeTheta N)).map
      (fun ω ↦ ∑ j, t j * bulkRectangleIncrement N (a j) (b j) (c j) (d j) ω)) 1)
      atTop (𝓝 (charFun (gaussianReal 0
        (rectangleProjectionVariance a b c d t).toNNReal) 1)) := by
  classical
  let μ (N : ℕ) := environmentLaw (latticeTheta N)
  let sites (N : ℕ) (j : J) := rectangleNoiseSites N (a j) (b j) (c j) (d j)
  let U (N : ℕ) := Finset.univ.biUnion (sites N)
  let s (N : ℕ) := if 6 ≤ 2 * sqrt (N : ℝ) then U N else ∅
  let ρ (N : ℕ) := sqrt (bulkNoiseVariance N)
  let X (N : ℕ) (p : Site) (ω : Environment) := (ρ N)⁻¹ * bulkNoise N p ω
  let coef (N : ℕ) (p : Site) := ρ N * rectangleProjectionCoefficient a b c d t N p
  let L := rectangleProjectionVariance a b c d t
  have hvar := tendsto_rectangleProjection_sum_sq_of_overlap a b c d t
  have hL : 0 ≤ L := ge_of_tendsto hvar (Eventually.of_forall fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlarge : ∀ᶠ N : ℕ in atTop, 6 ≤ 2 * sqrt (N : ℝ) := by
    have hs : Tendsto (fun N : ℕ ↦ sqrt N) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hs.eventually_ge_atTop 3] with N hN
    linarith
  have hs (N : ℕ) (p : Site) (hp : p ∈ s N) : 6 ≤ 2 * sqrt (N : ℝ) := by
    by_contra! h
    simp only [s, ite_eq_right h.not_ge, Finset.notMem_empty] at hp
  have hσ (N : ℕ) (hN : 6 ≤ 2 * sqrt (N : ℝ)) : 1 ≤ bulkNoiseVariance N :=
    one_le_bulkNoiseVariance (by linarith)
  have hρ (N : ℕ) (hN : 6 ≤ 2 * sqrt (N : ℝ)) : 1 ≤ ρ N := by
    simpa only [sqrt_one] using sqrt_le_sqrt (hσ N hN)
  have hind (N : ℕ) : iIndepFun (X N) (μ N) :=
    (iIndepFun_bulkNoise N).comp (fun _ (x : ℝ) ↦ (ρ N)⁻¹ * x) (fun _ ↦ measurable_id.const_mul _)
  have hmeas (N : ℕ) (p : Site) : Measurable (X N p) :=
    (measurable_bulkNoise N p).const_mul _
  have hi (N : ℕ) (p : Site) (hp : p ∈ s N) : Integrable (fun ω ↦ X N p ω ^ 4) (μ N) := by
    simp only [X, mul_pow]
    exact (bulkNoise_moments (hs N p hp) p).1.const_mul _
  have hmean (N : ℕ) (p : Site) (hp : p ∈ s N) : (∫ ω, X N p ω ∂(μ N)) = 0 := by
    simp only [X, integral_const_mul, (bulkNoise_moments (hs N p hp) p).2.1, mul_zero, μ]
  have hstd (N : ℕ) (p : Site) (hp : p ∈ s N) : (∫ ω, X N p ω ^ 2 ∂(μ N)) = 1 := by
    have hN := hs N p hp
    have hσ₀ := zero_lt_one.trans_le (hσ N hN)
    simp only [X, mul_pow, integral_const_mul, (bulkNoise_moments hN p).2.2.1, μ]
    rw [inv_pow, show (ρ N) ^ 2 = bulkNoiseVariance N from sq_sqrt hσ₀.le, inv_mul_cancel₀ hσ₀.ne']
  have hfour (N : ℕ) (p : Site) (hp : p ∈ s N) : (∫ ω, X N p ω ^ 4 ∂(μ N)) ≤ 48 := by
    have hN := hs N p hp
    have hρ₀ := zero_lt_one.trans_le (hρ N hN)
    have hi₁ : (ρ N)⁻¹ ≤ 1 := by
      rw [← one_div, div_le_iff₀ hρ₀, one_mul]
      exact hρ N hN
    simp only [X, mul_pow, integral_const_mul]
    calc
      _ ≤ (ρ N)⁻¹ ^ 4 * 48 :=
        mul_le_mul_of_nonneg_left (bulkNoise_moments hN p).2.2.2.1 (by positivity)
      _ ≤ 48 := mul_le_of_le_one_left (by norm_num)
        (pow_le_one₀ (inv_nonneg.mpr hρ₀.le) hi₁)
  have hρlim : Tendsto ρ atTop (𝓝 1) := by
    simpa only [Function.comp_def, sqrt_one] using continuous_sqrt.continuousAt.tendsto.comp tendsto_bulkNoiseVariance
  have hv : Tendsto (fun N ↦ ∑ p ∈ s N, coef N p ^ 2) atTop (𝓝 L) := by
    have h := (hρlim.pow 2).mul hvar
    refine (by simpa only [one_pow, one_mul] using h :
      Tendsto (fun N ↦ (ρ N) ^ 2 * ∑ p ∈ U N, (rectangleProjectionCoefficient a b c d t N p) ^ 2)
        atTop (𝓝 L)).congr' ?_
    filter_upwards [hlarge] with N hN
    simp only [s, ite_eq_left hN, coef, mul_pow, Finset.mul_sum]
  let δ (N : ℕ) := ρ N * ((∑ j, |t j|) * noiseCellCoefficient N)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, mul_zero] using hρlim.mul (tendsto_noiseCellCoefficient.const_mul (∑ j, |t j|))
  have hrows : ∀ᶠ N in atTop, (∀ p ∈ s N, |coef N p| ≤ δ N) ∧
      (∑ p ∈ s N, coef N p ^ 2) ≤ L + 1 ∧ ∀ p ∈ s N, (∫ ω, X N p ω ^ 4 ∂(μ N)) ≤ 48 := by
    filter_upwards [hv.eventually_le_const (lt_add_one L)] with N hV
    refine ⟨fun p _ ↦ ?_, hV, hfour N⟩
    have hn : 0 ≤ ρ N := sqrt_nonneg _
    simp only [coef, δ, abs_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left (abs_rectangleProjectionCoefficient_le a b c d t N p) hn
  have hclt := tendstoInDistribution_weighted_indep_sum_gaussian (μ := μ) s X coef hind
    (fun N p _ ↦ hmeas N p) hi hmean hstd (by norm_num : 0 ≤ (48 : ℝ)) δ hδ
    (σ := L.toNNReal) (by rwa [Real.coe_toNNReal _ hL]) hrows
  have hchar := hclt.tendsto_charFun 1
  rw [Measure.map_id] at hchar
  refine hchar.congr' ?_
  filter_upwards [hlarge] with N hN
  congr 2
  funext ω
  have hρ₀ : ρ N ≠ 0 := (zero_lt_one.trans_le (hρ N hN)).ne'
  have heq (p : Site) :
      coef N p * X N p ω = rectangleProjectionCoefficient a b c d t N p * bulkNoise N p ω := by
    simp only [coef, X]
    rw [mul_comm (ρ N) _, mul_assoc, ← mul_assoc (ρ N), mul_inv_cancel₀ hρ₀, one_mul]
  simp only [s, ite_eq_left hN, heq, rectangleProjectionCoefficient, Finset.sum_mul, bulkRectangleIncrement]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  have hsub : sites N j ⊆ U N := fun p hp ↦ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hp⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [ite_eq_left hp, mul_assoc]
  · intro p _ hp
    change p ∉ rectangleNoiseSites N (a j) (b j) (c j) (d j) at hp
    simp only [ite_eq_right hp, zero_mul]

/-- Under the actual coupled log-gamma row laws, the vector of rectangle
increments converges to the same vector of integrals against one white noise. -/
theorem tendstoInDistribution_bulkRectangleIncrements {J : Type*} [Fintype J]
    (a b c d : J → ℝ) :
    TendstoInDistribution
      (fun N ω ↦ WithLp.toLp 2 (fun j ↦ bulkRectangleIncrement N (a j) (b j) (c j) (d j) ω))
      atTop (fun ω ↦ WithLp.toLp 2 (fun j ↦
        whiteNoiseIntegral (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val ω))
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  let e := MeasurableEquiv.toLp 2 (J → ℝ)
  have hm (N : ℕ) :
      Measurable (fun ω ↦ e (fun j ↦ bulkRectangleIncrement N (a j) (b j) (c j) (d j) ω)) :=
    e.measurable.comp (Measurable.of_eval fun j ↦ measurable_bulkRectangleIncrement N (a j) (b j) (c j) (d j))
  have hY : Measurable (fun ω ↦ e (fun j ↦
      whiteNoiseIntegral (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val ω)) :=
    e.measurable.comp (Measurable.of_eval fun _ ↦ (Lp.stronglyMeasurable _).measurable)
  refine TendstoInDistribution.of_tendsto_charFun (fun N ↦ (hm N).aemeasurable) hY.aemeasurable fun t ↦ ?_
  have hproj (N : ℕ) (ω : Environment) :
      ⟪e (fun j ↦ bulkRectangleIncrement N (a j) (b j) (c j) (d j) ω), t⟫_ℝ =
        ∑ j, t j * bulkRectangleIncrement N (a j) (b j) (c j) (d j) ω := by
    simp only [PiLp.inner_apply, Real.inner_apply, e, MeasurableEquiv.toLp_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hprojY (ω : NoiseTests → ℝ) :
      ⟪e (fun j ↦ whiteNoiseIntegral (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val ω), t⟫_ℝ =
        ∑ j, t j * whiteNoiseIntegral (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val ω := by
    simp only [PiLp.inner_apply, Real.inner_apply, e, MeasurableEquiv.toLp_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  change Tendsto (fun N : ℕ ↦ charFun ((environmentLaw (latticeTheta N)).map
    (fun ω ↦ e (fun j ↦ bulkRectangleIncrement N (a j) (b j) (c j) (d j) ω))) t)
    atTop (𝓝 (charFun (whiteNoiseLaw.map (fun ω ↦ e (fun j ↦
      whiteNoiseIntegral (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val ω))) t))
  simp_rw [charFun_map_eq_charFun_map_inner_one (hm _).aemeasurable t,
    charFun_map_eq_charFun_map_inner_one hY.aemeasurable t, hproj, hprojY]
  rw [(hasLaw_rectangleWhiteNoise_projection a b c d (fun j ↦ t j)).map_eq]
  exact tendsto_bulkRectangleProjection_charFun a b c d (fun j ↦ t j)

theorem tendstoInDistribution_finite_coordinate_products {I J Ω Ω' : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ℕ → Measure Ω} [∀ N, IsProbabilityMeasure (μ N)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X : ℕ → Ω → J → ℝ} {Y : Ω' → J → ℝ}
    (h : TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (X N ω)) atTop
      (fun ω ↦ WithLp.toLp 2 (Y ω)) μ ν)
    (k : I → ℕ) (labels : ∀ i, Fin (k i) → J) :
    TendstoInDistribution (fun N ω i ↦ ∏ j, X N ω (labels i j))
      atTop (fun ω i ↦ ∏ j, Y ω (labels i j)) μ ν := by
  let F (x : WithLp 2 (J → ℝ)) (i : I) : ℝ := ∏ j, x (labels i j)
  have hF : Continuous F := continuous_pi fun i ↦
    continuous_finsetProd _ fun j _ ↦ PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) (labels i j)
  exact TendstoInDistribution.continuous_comp hF h

/-- Any finite list of products of rectangle increments has a joint limit obtained
by taking the same products of the common white-noise increments. -/
theorem tendstoInDistribution_bulkRectangleProducts {I J : Type*} [Fintype I] [Fintype J]
    (a b c d : J → ℝ)
    (k : I → ℕ) (labels : ∀ i, Fin (k i) → J) :
    TendstoInDistribution
      (fun N ω i ↦ ∏ j, bulkRectangleIncrement N
        (a (labels i j)) (b (labels i j)) (c (labels i j)) (d (labels i j)) ω)
      atTop (fun ω i ↦ ∏ j, whiteNoiseIntegral (rectangleWhiteNoiseTest
        (a (labels i j)) (b (labels i j)) (c (labels i j)) (d (labels i j))).val ω)
      (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw :=
  tendstoInDistribution_finite_coordinate_products (tendstoInDistribution_bulkRectangleIncrements a b c d) k labels

end HalfSpaceKPZ.Polymer
