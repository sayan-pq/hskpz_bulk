module

public import HalfSpaceKPZ.Polymer.OrderedRectangleChaos
import Mathlib.Tactic.FieldSimp

/-! # Mean-square control of product-cell averages -/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The product of the time-space cells corresponding to a tuple of sites. -/
@[expose] noncomputable def productNoiseCell {k : ℕ} (N : ℕ) (p : Fin k → Site) :
    Set (Fin k → ℝ × ℝ) :=
  univ.pi fun j ↦ noiseCell N (time (p j)) (position (p j))

theorem measurableSet_productNoiseCell {k : ℕ} (N : ℕ) (p : Fin k → Site) :
    MeasurableSet (productNoiseCell N p) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_noiseCell _ _ _

theorem disjoint_productNoiseCell {k N : ℕ} (hN : 0 < N) {p q : Fin k → Site} (hpq : p ≠ q) :
    Disjoint (productNoiseCell N p) (productNoiseCell N q) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hpq
  exact Set.disjoint_left.2 fun _ hp hq ↦
    Set.disjoint_left.mp (noiseCell_disjoint hN' hj) (hp j (mem_univ j)) (hq j (mem_univ j))

theorem volume_productNoiseCell {k N : ℕ} (hN : 0 < N) (p : Fin k → Site) :
    volume (productNoiseCell N p) = ENNReal.ofReal (2 / ((N : ℝ) * sqrt N)) ^ k := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [productNoiseCell, volume_pi_pi]
  simp only [volume_noiseCell hN', Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem volume_productNoiseCell_ne_top {k N : ℕ} (hN : 0 < N) (p : Fin k → Site) :
    volume (productNoiseCell N p) ≠ ∞ := by
  rw [volume_productNoiseCell hN]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

theorem measureReal_productNoiseCell {k N : ℕ} (hN : 0 < N) (p : Fin k → Site) :
    (volume (productNoiseCell N p)).toReal = ((noiseCellCoefficient N) ^ k) ^ 2 := by
  rw [volume_productNoiseCell hN, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    pow_right_comm, noiseCellCoefficient, sq_sqrt (by positivity)]

/-- The product-cell average multiplied by the square root of its volume, which
is the normalization of the discrete kernel coefficient in (2.16). -/
@[expose] noncomputable def productNoiseCellCoefficient {k : ℕ} (N : ℕ)
    (f : (Fin k → ℝ × ℝ) → ℝ) (p : Fin k → Site) : ℝ :=
  (∫ z in productNoiseCell N p, f z) / (noiseCellCoefficient N) ^ k

private theorem sq_integral_le_measure_mul_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ (μ univ).toReal * ∫ ω, f ω ^ 2 ∂μ := by
  have hH : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hg : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 μ := memLp_const 1
  have h := integral_mul_norm_le_Lp_mul_Lq hH
    (h2.symm ▸ hf) (h2.symm ▸ hg)
  have ha : (∫ ω, ‖f ω‖ ∂μ) ≤ sqrt (∫ ω, f ω ^ 2 ∂μ) * sqrt ((μ univ).toReal) := by
    norm_num only [norm_one, mul_one, one_rpow, integral_const, smul_eq_mul, mul_one,
      measureReal_def, ← sqrt_eq_rpow, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs] at h
    exact h
  have hsq := pow_le_pow_left₀ (norm_nonneg (∫ ω, f ω ∂μ))
    ((norm_integral_le_integral_norm f).trans ha) 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    sq_sqrt ENNReal.toReal_nonneg, mul_comm] at hsq
  exact hsq

theorem sq_productNoiseCellCoefficient_le {k N : ℕ} (hN : 0 < N)
    {f : (Fin k → ℝ × ℝ) → ℝ} (hf : MemLp f 2 volume) (p : Fin k → Site) :
    (productNoiseCellCoefficient N f p) ^ 2 ≤ ∫ z in productNoiseCell N p, f z ^ 2 := by
  let C := productNoiseCell N p
  let μ : Measure (Fin k → ℝ × ℝ) := volume
  let : IsFiniteMeasure (μ.restrict C) := isFiniteMeasure_restrict.2 (volume_productNoiseCell_ne_top hN p)
  have h := sq_integral_le_measure_mul_integral_sq (hf.restrict C)
  rw [Measure.restrict_apply_univ, measureReal_productNoiseCell hN] at h
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcoef : 0 < noiseCellCoefficient N := by unfold noiseCellCoefficient; positivity
  rw [productNoiseCellCoefficient, div_pow]
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using h)

/-- The finite product-cell projection is a contraction from the deterministic
`L²` space to the square-summable coefficients. -/
theorem sum_sq_productNoiseCellCoefficient_le {k N : ℕ} (hN : 0 < N)
    {f : (Fin k → ℝ × ℝ) → ℝ} (hf : MemLp f 2 volume) (S : Finset (Fin k → Site)) :
    (∑ p ∈ S, (productNoiseCellCoefficient N f p) ^ 2) ≤ ∫ z, f z ^ 2 ∂volume := by
  have hd : PairwiseDisjoint (↑S : Set (Fin k → Site)) (productNoiseCell N) :=
    fun _ _ _ _ h ↦ disjoint_productNoiseCell hN h
  have hi := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf
  calc
    _ ≤ ∑ p ∈ S, ∫ z in productNoiseCell N p, f z ^ 2 :=
      Finset.sum_le_sum fun p _ ↦ sq_productNoiseCellCoefficient_le hN hf p
    _ = ∫ z in ⋃ p ∈ S, productNoiseCell N p, f z ^ 2 := by
      rw [integral_biUnion_finset S (fun p _ ↦ measurableSet_productNoiseCell N p) hd
        (fun _ _ ↦ hi.integrableOn)]
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- The cell-average discrete chaos on a finite collection of tuples. -/
@[expose] noncomputable def finiteProductCellChaos {k : ℕ} (N : ℕ) (S : Finset (Fin k → Site))
    (f : (Fin k → ℝ × ℝ) → ℝ) (ω : Environment) : ℝ :=
  ∑ p ∈ S, productNoiseCellCoefficient N f p * ∏ j, bulkNoise N (p j) ω

theorem measurable_finiteProductCellChaos {k : ℕ} (N : ℕ) (S : Finset (Fin k → Site))
    (f : (Fin k → ℝ × ℝ) → ℝ) :
    Measurable (finiteProductCellChaos N S f) :=
  Finset.measurable_fun_sum _ fun p _ ↦
    (Finset.measurable_fun_prod _ fun j _ ↦ measurable_bulkNoise N (p j)).const_mul _

theorem memLp_finiteProductCellChaos {k N : ℕ} (hlarge : 6 ≤ 2 * sqrt (N : ℝ))
    (S : Finset (Fin k → Site)) (horder : ∀ p ∈ S, StrictMono (fun j ↦ time (p j)))
    (f : (Fin k → ℝ × ℝ) → ℝ) :
    MemLp (finiteProductCellChaos N S f) 2 (environmentLaw (latticeTheta N)) := by
  unfold finiteProductCellChaos
  refine memLp_finsetSum _ fun p hp ↦ ?_
  have hI : Function.Injective p := fun _ _ h ↦ (horder p hp).injective (congrArg time h)
  let T := Finset.univ.image p
  let X := bulkNoise N
  have hprod (ω : Environment) : (∏ j, X (p j) ω) = ∏ v ∈ T, X v ω := by
    dsimp only [T]
    rw [Finset.prod_image hI.injOn]
  have hm : Measurable (fun ω ↦ ∏ v ∈ T, X v ω) :=
    Finset.measurable_fun_prod _ fun v _ ↦ measurable_bulkNoise N v
  have hi := integrable_independent_product_pair X (iIndepFun_bulkNoise N) (measurable_bulkNoise N)
    (fun v ↦ (bulkNoise_moments hlarge v).2.2.2.2.1)
    (fun v ↦ (bulkNoise_moments hlarge v).2.2.2.2.2) T T
  change MemLp (fun ω ↦ productNoiseCellCoefficient N f p * ∏ j, X (p j) ω) 2 _
  simp_rw [hprod]
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (by simpa only [sq] using hi)).const_mul _

theorem productNoiseCellCoefficient_sub {k N : ℕ} (hN : 0 < N)
    {f g : (Fin k → ℝ × ℝ) → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (p : Fin k → Site) :
    productNoiseCellCoefficient N (fun z ↦ f z - g z) p =
      productNoiseCellCoefficient N f p - productNoiseCellCoefficient N g p := by
  let C := productNoiseCell N p
  let : IsFiniteMeasure ((volume : Measure (Fin k → ℝ × ℝ)).restrict C) :=
    isFiniteMeasure_restrict.2 (volume_productNoiseCell_ne_top hN p)
  rw [productNoiseCellCoefficient, integral_sub ((hf.restrict C).integrable (by norm_num))
    ((hg.restrict C).integrable (by norm_num)), sub_div]
  rfl

theorem finiteProductCellChaos_sub {k N : ℕ} (hN : 0 < N) (S : Finset (Fin k → Site))
    {f g : (Fin k → ℝ × ℝ) → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (ω : Environment) :
    finiteProductCellChaos N S (fun z ↦ f z - g z) ω =
      finiteProductCellChaos N S f ω - finiteProductCellChaos N S g ω := by
  simp only [finiteProductCellChaos, productNoiseCellCoefficient_sub hN hf hg, sub_mul, Finset.sum_sub_distrib]

theorem finiteProductCellChaos_eq_of_subset {k N : ℕ} {S T : Finset (Fin k → Site)}
    (hS : S ⊆ T) {f : (Fin k → ℝ × ℝ) → ℝ}
    (hzero : ∀ p ∈ T, p ∉ S → productNoiseCellCoefficient N f p = 0) (ω : Environment) :
    finiteProductCellChaos N S f ω = finiteProductCellChaos N T f ω := by
  unfold finiteProductCellChaos
  exact Finset.sum_subset hS fun p hp hnot ↦ by rw [hzero p hp hnot, zero_mul]

/-- For ordered tuples the discrete chaos isometry times the product-cell
contraction controls every finite sum by the test's deterministic second moment. -/
theorem integral_sq_finiteProductCellChaos_le {k N : ℕ} (hN : 0 < N)
    (hlarge : 6 ≤ 2 * sqrt (N : ℝ)) (S : Finset (Fin k → Site))
    (horder : ∀ p ∈ S, StrictMono (fun j ↦ time (p j)))
    {f : (Fin k → ℝ × ℝ) → ℝ} (hf : MemLp f 2 volume) :
    (∫ ω, finiteProductCellChaos N S f ω ^ 2 ∂environmentLaw (latticeTheta N)) ≤
      (bulkNoiseVariance N) ^ k * ∫ z, f z ^ 2 ∂volume := by
  unfold finiteProductCellChaos
  have h := integral_ordered_discreteChaos_mul (bulkNoise N) (iIndepFun_bulkNoise N)
    (measurable_bulkNoise N) (fun p ↦ (bulkNoise_moments hlarge p).2.1)
    (fun p ↦ (bulkNoise_moments hlarge p).2.2.2.2.1) (fun p ↦ (bulkNoise_moments hlarge p).2.2.2.2.2)
    S horder (productNoiseCellCoefficient N f) (productNoiseCellCoefficient N f)
  have hm (p : Site) : (∫ ω, bulkNoise N p ω ^ 2 ∂environmentLaw (latticeTheta N)) =
      bulkNoiseVariance N := (bulkNoise_moments hlarge p).2.2.1
  simp only [hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← sq] at h
  rw [show (∫ ω, (∑ p ∈ S, productNoiseCellCoefficient N f p * ∏ j, bulkNoise N (p j) ω) ^ 2
      ∂environmentLaw (latticeTheta N)) =
      ∑ p ∈ S, productNoiseCellCoefficient N f p ^ 2 * bulkNoiseVariance N ^ k by
        simpa only [sq] using h, ← Finset.sum_mul, mul_comm _ (bulkNoiseVariance N ^ k)]
  exact mul_le_mul_of_nonneg_left (sum_sq_productNoiseCellCoefficient_le hN hf S)
    (pow_nonneg (zero_le_one.trans (one_le_bulkNoiseVariance (by linarith))) _)

theorem productNoiseCellCoefficient_rectangleProductIndicator {k N : ℕ} (hN : 0 < N)
    (a b c d : Fin k → ℝ) (p : Fin k → Site) :
    productNoiseCellCoefficient N (rectangleProductIndicator a b c d) p =
      (noiseCellCoefficient N) ^ k * ∏ j, rectangleCellAverage N (a j) (b j) (c j) (d j) (p j) := by
  have hR : MeasurableSet (univ.pi fun j ↦ Ico (a j) (b j) ×ˢ Ico (c j) (d j)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico.prod measurableSet_Ico
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < noiseCellCoefficient N := by unfold noiseCellCoefficient; positivity
  simp only [productNoiseCellCoefficient, rectangleProductIndicator, setIntegral_indicator hR,
    productNoiseCell, ← Set.pi_inter_distrib, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, volume_pi_pi, ENNReal.toReal_prod, rectangleCellAverage,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_right_comm _ 2 k]
  field_simp [hc.ne']

/-- On a rectangle product, the general product-cell projection gives exactly
the ordered rectangle chaos. -/
theorem finiteProductCellChaos_rectangleProductIndicator {k N : ℕ} (hN : 0 < N)
    (a b c d : Fin k → ℝ) (ω : Environment) :
    finiteProductCellChaos N (orderedRectangleCellTuples N a b c d) (rectangleProductIndicator a b c d) ω =
      orderedRectangleCellAverageChaos N a b c d ω := by
  simp only [finiteProductCellChaos, productNoiseCellCoefficient_rectangleProductIndicator hN,
    orderedRectangleCellAverageChaos, Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc]

theorem productNoiseCellCoefficient_rectangleProductIndicator_eq_zero {k N : ℕ} (hN : 0 < N)
    (a b c d : Fin k → ℝ) (p : Fin k → Site) (hp : StrictMono (fun j ↦ time (p j)))
    (hnot : p ∉ orderedRectangleCellTuples N a b c d) :
    productNoiseCellCoefficient N (rectangleProductIndicator a b c d) p = 0 := by
  classical
  simp only [orderedRectangleCellTuples, Finset.mem_filter, hp, and_true, Fintype.mem_piFinset] at hnot
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  rw [productNoiseCellCoefficient_rectangleProductIndicator hN,
    Finset.prod_eq_zero (Finset.mem_univ j) (rectangleCellAverage_eq_zero_of_not_mem_enlarged hN hj), mul_zero]

end HalfSpaceKPZ.Polymer
