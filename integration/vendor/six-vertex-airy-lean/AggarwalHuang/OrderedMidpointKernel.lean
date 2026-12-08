import AHPortCompat
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditional kernels for ordered Gaussian midpoints

The two-step comparisons in Section 5 first sample a distinguished rank,
then sample the remaining ranks conditioned on that height. Product
disintegration gives the exact kernel for this resampling.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

noncomputable section

section Sections

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Condition a fixed measure on a measurable section of a product set.
The section kernel is completed by a point mass on zero-mass sections. -/
def sectionConditionKernel (ρ : Measure β) [IsFiniteMeasure ρ]
    (R : Set (α × β)) (hR : MeasurableSet R) (default : β) : Kernel α β where
  toFun a := if ρ (Prod.mk a ⁻¹' R) = 0 then Measure.dirac default
    else ρ[|Prod.mk a ⁻¹' R]
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hm : Measurable (fun a => ρ (Prod.mk a ⁻¹' R)) :=
      measurable_measure_prodMk_left hR
    have hsm : Measurable (fun a => ρ (Prod.mk a ⁻¹' R ∩ s)) := by
      convert measurable_measure_prodMk_left (ν := ρ) (hR.inter (measurable_snd hs)) using 1
      funext a
      congr 1
    let p (a : α) : Prop := ρ (Prod.mk a ⁻¹' R) = 0
    letI : DecidablePred p := fun a => Classical.propDecidable (p a)
    have hp : MeasurableSet {a | p a} := hm (measurableSet_singleton 0)
    have hM : Measurable (fun a => if p a then Measure.dirac default s
        else (ρ (Prod.mk a ⁻¹' R))⁻¹ * ρ (Prod.mk a ⁻¹' R ∩ s)) :=
      Measurable.ite hp measurable_const (hm.inv.mul hsm)
    convert hM using 1
    funext a
    by_cases h : ρ (Prod.mk a ⁻¹' R) = 0 <;> simp [p, h, cond_apply' hs]

instance sectionConditionKernel_isMarkov (ρ : Measure β) [IsFiniteMeasure ρ]
    (R : Set (α × β)) (hR : MeasurableSet R) (default : β) :
    IsMarkovKernel (sectionConditionKernel ρ R hR default) := by
  constructor
  intro a
  change IsProbabilityMeasure (if ρ (Prod.mk a ⁻¹' R) = 0 then Measure.dirac default
    else ρ[|Prod.mk a ⁻¹' R])
  split
  · infer_instance
  · rename_i h
    exact cond_isProbabilityMeasure h

theorem sectionConditionKernel_apply_of_ne_zero (ρ : Measure β) [IsFiniteMeasure ρ]
    {R : Set (α × β)} {hR : MeasurableSet R} (default : β) {a : α}
    (ha : ρ (Prod.mk a ⁻¹' R) ≠ 0) :
    sectionConditionKernel ρ R hR default a = ρ[|Prod.mk a ⁻¹' R] := by
  change (if _ then _ else _) = _
  rw [if_neg ha]

/-- The first marginal of a restricted product is the original first
marginal reweighted by the mass of each section. -/
theorem fst_restrict_prod_eq_sectionMass {μ : Measure α} {ρ : Measure β}
    [IsFiniteMeasure ρ] {R : Set (α × β)} (hR : MeasurableSet R) :
    ((μ.prod ρ).restrict R).fst = μ.withDensity (fun a => ρ (Prod.mk a ⁻¹' R)) := by
  ext s hs
  rw [Measure.fst, Measure.map_apply measurable_fst hs,
    Measure.restrict_apply (measurable_fst hs), Measure.prod_apply ((measurable_fst hs).inter hR),
    withDensity_apply _ hs, ← lintegral_indicator hs]
  exact lintegral_congr fun a => by
    by_cases ha : a ∈ s
    · rw [indicator_of_mem ha]
      congr 1
      ext b
      exact and_iff_right ha
    · rw [indicator_of_notMem ha]
      have h : (Prod.mk a) ⁻¹' (Prod.fst ⁻¹' s ∩ R) = ∅ := by
        ext b
        exact iff_false_intro fun hb => ha hb.1
      simp [h]

/-- Product restriction disintegrates exactly into the reweighted first
marginal and the section conditioning kernel. -/
theorem restrict_prod_eq_sectionConditionKernel {μ : Measure α} {ρ : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {R : Set (α × β)} (hR : MeasurableSet R)
    (default : β) :
    (μ.prod ρ).restrict R =
      ((μ.prod ρ).restrict R).fst ⊗ₘ sectionConditionKernel ρ R hR default := by
  let κ := sectionConditionKernel ρ R hR default
  ext s hs
  rw [Measure.compProd_apply hs, fst_restrict_prod_eq_sectionMass hR,
    lintegral_withDensity_eq_lintegral_mul μ (measurable_measure_prodMk_left hR)
      (Kernel.measurable_kernel_prodMk_left hs),
    Measure.restrict_apply hs, Measure.prod_apply (hs.inter hR)]
  refine lintegral_congr fun a => ?_
  change ρ (Prod.mk a ⁻¹' (s ∩ R)) = ρ (Prod.mk a ⁻¹' R) * κ a (Prod.mk a ⁻¹' s)
  by_cases ha : ρ (Prod.mk a ⁻¹' R) = 0
  · rw [ha, zero_mul]
    exact measure_mono_null (preimage_mono inter_subset_right) ha
  · have htop : ρ (Prod.mk a ⁻¹' R) ≠ ∞ := measure_ne_top ρ _
    rw [sectionConditionKernel_apply_of_ne_zero ρ default ha, cond_apply'
      (measurable_prodMk_left hs), ← mul_assoc, ENNReal.mul_inv_cancel ha htop, one_mul]
    rw [preimage_inter, inter_comm]

/-- The normalized restricted product has the same section kernel. -/
theorem cond_prod_eq_sectionConditionKernel {μ : Measure α} {ρ : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {R : Set (α × β)} (hR : MeasurableSet R)
    (default : β) :
    (μ.prod ρ)[|R] =
      ((μ.prod ρ)[|R]).fst ⊗ₘ sectionConditionKernel ρ R hR default := by
  let ω := (μ.prod ρ).restrict R
  let c := ((μ.prod ρ) R)⁻¹
  change c • ω = (c • ω).fst ⊗ₘ _
  have hFst : (c • ω).fst = c • ω.fst := by
    change (c • ω).map Prod.fst = c • ω.map Prod.fst
    rw [Measure.map_smul _ measurable_fst.aemeasurable]
  rw [hFst, Measure.compProd_smul_left, ← restrict_prod_eq_sectionConditionKernel hR]

end Sections

/-- A midpoint vector in the two-step bridge, between its two walls. -/
def orderedMidpointRegion {n : ℕ} (lower upper : ℝ) : Set (Fin n → ℝ) :=
  {x | StrictAnti x ∧ ∀ j, lower < x j ∧ x j < upper}

private theorem isOpen_strictAnti_midpoints {n : ℕ} :
    IsOpen {x : Fin n → ℝ | StrictAnti x} := by
  have hStrictSet : {x : Fin n → ℝ | StrictAnti x} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x | x j < x i} := by
    ext x
    simp [StrictAnti]
  rw [hStrictSet]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun (_ : i < j) =>
      isOpen_lt (continuous_apply j) (continuous_apply i)

theorem isOpen_orderedMidpointRegion {n : ℕ} (lower upper : ℝ) :
    IsOpen (orderedMidpointRegion (n := n) lower upper) := by
  have hWithinSet : {x : Fin n → ℝ | ∀ j, lower < x j ∧ x j < upper} =
      ⋂ j : Fin n, (fun x : Fin n → ℝ => x j) ⁻¹' Ioo lower upper := by
    ext x
    simp
  have hWithin : IsOpen {x : Fin n → ℝ | ∀ j, lower < x j ∧ x j < upper} := by
    rw [hWithinSet]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  exact isOpen_strictAnti_midpoints.inter hWithin

theorem measurableSet_orderedMidpointRegion {n : ℕ} (lower upper : ℝ) :
    MeasurableSet (orderedMidpointRegion (n := n) lower upper) :=
  (isOpen_orderedMidpointRegion lower upper).measurableSet

theorem orderedMidpointRegion_nonempty {n : ℕ} {lower upper : ℝ} (h : lower < upper) :
    (orderedMidpointRegion (n := n) lower upper).Nonempty := by
  let ε := (upper - lower) / ((n : ℝ) + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have hεMul : ε * ((n : ℝ) + 1) = upper - lower := div_mul_cancel₀ _ (by positivity)
  refine ⟨fun j => upper - ε * ((j.val : ℝ) + 1), ?_, ?_⟩
  · intro i j hij
    have hlt : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (add_lt_add_left hlt 1) hε) _
  · intro j
    have hlt : (j.val : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
    have hStep := mul_lt_mul_of_pos_left (add_lt_add_left hlt 1) hε
    rw [hεMul] at hStep
    constructor
    · linarith only [hStep]
    · linarith only [mul_pos hε (show 0 < (j.val : ℝ) + 1 by positivity)]

/-- The last coordinate is the bottom rank. The remaining ranks are still
in their original order. -/
def bottomMidpointSplit (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)

@[simp] theorem bottomMidpointSplit_fst {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (bottomMidpointSplit n x).1 = x (Fin.last n) := rfl

@[simp] theorem bottomMidpointSplit_snd {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin n) :
    (bottomMidpointSplit n x).2 j = x j.castSucc := by
  change x ((Fin.last n).succAbove j) = _
  rw [Fin.succAbove_last]

/-- After fixing the bottom midpoint, the upper coordinates are ordered
above that height, with the same top wall. -/
def bottomMidpointRegion (n : ℕ) (lower upper : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | p.1 ∈ Ioo lower upper ∧ p.2 ∈ orderedMidpointRegion p.1 upper}

theorem preimage_bottomMidpointRegion {n : ℕ} (lower upper : ℝ) :
    bottomMidpointSplit n ⁻¹' bottomMidpointRegion n lower upper =
      orderedMidpointRegion (n := n+1) lower upper := by
  ext x
  simp only [mem_preimage, bottomMidpointRegion, orderedMidpointRegion, mem_setOf_eq]
  constructor
  · rintro ⟨hbottom, hupper, hWalls⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact (lt_irrefl _ hij).elim
        | cast i => simpa only [bottomMidpointSplit_fst, bottomMidpointSplit_snd] using
            (hWalls i).1
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
        | cast i =>
          simpa only [bottomMidpointSplit_snd] using (hupper (Fin.castSucc_lt_castSucc_iff.mp hij))
    · intro i
      induction i using Fin.lastCases with
      | last => exact hbottom
      | cast i =>
        simpa only [bottomMidpointSplit_snd] using
          (show lower < (bottomMidpointSplit n x).2 i ∧ (bottomMidpointSplit n x).2 i < upper
            from ⟨hbottom.1.trans (hWalls i).1, (hWalls i).2⟩)
  · rintro ⟨hStrict, hWalls⟩
    refine ⟨hWalls _, ?_, ?_⟩
    · intro i j hij
      simpa only [bottomMidpointSplit_snd] using (hStrict (Fin.castSucc_lt_castSucc_iff.mpr hij))
    · intro i
      simpa only [bottomMidpointSplit_fst, bottomMidpointSplit_snd] using
        (show x (Fin.last n) < x i.castSucc ∧ x i.castSucc < upper
          from ⟨hStrict (Fin.castSucc_lt_last i), (hWalls i.castSucc).2⟩)

theorem measurableSet_bottomMidpointRegion (n : ℕ) (lower upper : ℝ) :
    MeasurableSet (bottomMidpointRegion n lower upper) := by
  rw [← (bottomMidpointSplit n).measurableSet_preimage, preimage_bottomMidpointRegion]
  exact measurableSet_orderedMidpointRegion lower upper

/-- Independent Gaussian midpoints, prior to conditioning on order. The
variance is half the variance of an unconditioned one-step increment. -/
def independentMidpointLaw {n : ℕ} (means : Fin n → ℝ) (variance : NNReal) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun j => gaussianReal (means j) variance

instance independentMidpointLaw_isProbability {n : ℕ} (means : Fin n → ℝ)
    (variance : NNReal) : IsProbabilityMeasure (independentMidpointLaw means variance) := by
  unfold independentMidpointLaw
  infer_instance

theorem map_bottomMidpointSplit_independentMidpointLaw {n : ℕ}
    (means : Fin (n+1) → ℝ) (variance : NNReal) :
    (independentMidpointLaw means variance).map (bottomMidpointSplit n) =
      (gaussianReal (means (Fin.last n)) variance).prod
        (independentMidpointLaw (fun j => means j.castSucc) variance) := by
  simpa [bottomMidpointSplit, independentMidpointLaw, Fin.succAbove_last] using
    (measurePreserving_piFinSuccAbove
      (fun j => gaussianReal (means j) variance) (Fin.last n)).map_eq

/-- The law of the two-step Gaussian bridge midpoints conditioned on
strict order and the walls. -/
def orderedMidpointLaw {n : ℕ} (means : Fin n → ℝ) (variance : NNReal)
    (lower upper : ℝ) : Measure (Fin n → ℝ) :=
  (independentMidpointLaw means variance)[|orderedMidpointRegion lower upper]

theorem map_bottomMidpointSplit_orderedMidpointLaw {n : ℕ}
    (means : Fin (n+1) → ℝ) (variance : NNReal) (lower upper : ℝ) :
    (orderedMidpointLaw means variance lower upper).map (bottomMidpointSplit n) =
      ((gaussianReal (means (Fin.last n)) variance).prod
        (independentMidpointLaw (fun j => means j.castSucc) variance))[|
          bottomMidpointRegion n lower upper] := by
  rw [← map_bottomMidpointSplit_independentMidpointLaw]
  ext s hs
  have hm := (bottomMidpointSplit n).measurable
  rw [orderedMidpointLaw, Measure.map_apply hm hs, cond_apply' (hm hs),
    cond_apply' hs, Measure.map_apply hm (measurableSet_bottomMidpointRegion _ _ _),
    Measure.map_apply hm ((measurableSet_bottomMidpointRegion _ _ _).inter hs),
    preimage_inter, preimage_bottomMidpointRegion]

/-- The Gaussian order and wall conditioning has positive mass for
a nonempty interval and nondegenerate variance. -/
theorem independentMidpointLaw_orderedMidpointRegion_pos {n : ℕ} (means : Fin n → ℝ)
    {variance : NNReal} (hVariance : variance ≠ 0) {lower upper : ℝ}
    (hWalls : lower < upper) :
    0 < independentMidpointLaw means variance (orderedMidpointRegion lower upper) := by
  letI (j : Fin n) : (gaussianReal (means j) variance).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' (means j) hVariance).isOpenPosMeasure
  letI : (independentMidpointLaw means variance).IsOpenPosMeasure := by
    unfold independentMidpointLaw
    infer_instance
  exact (isOpen_orderedMidpointRegion lower upper).measure_pos _
    (orderedMidpointRegion_nonempty hWalls)

theorem orderedMidpointLaw_isProbability {n : ℕ} (means : Fin n → ℝ)
    {variance : NNReal} (hVariance : variance ≠ 0) {lower upper : ℝ} (hWalls : lower < upper) :
    IsProbabilityMeasure (orderedMidpointLaw means variance lower upper) :=
  cond_isProbabilityMeasure (independentMidpointLaw_orderedMidpointRegion_pos means hVariance hWalls).ne'

theorem ae_orderedMidpointLaw_mem_orderedMidpointRegion {n : ℕ} (means : Fin n → ℝ)
    (variance : NNReal) (lower upper : ℝ) :
    ∀ᵐ x ∂orderedMidpointLaw means variance lower upper,
      x ∈ orderedMidpointRegion lower upper := by
  have hM := measurableSet_orderedMidpointRegion (n := n) lower upper
  unfold orderedMidpointLaw ProbabilityTheory.cond
  exact Measure.ae_smul_measure (ae_restrict_mem hM) _

/-- The measurable conditional law of the upper midpoints given the
height of the bottom midpoint. -/
def orderedMidpointBottomKernel {n : ℕ} (means : Fin n → ℝ) (variance : NNReal)
    (lower upper : ℝ) : Kernel ℝ (Fin n → ℝ) :=
  sectionConditionKernel (independentMidpointLaw means variance)
    (bottomMidpointRegion n lower upper) (measurableSet_bottomMidpointRegion n lower upper)
    (fun _ => 0)

theorem orderedMidpointBottomKernel_apply {n : ℕ} (means : Fin n → ℝ) (variance : NNReal)
    {lower upper x : ℝ} (hx : x ∈ Ioo lower upper)
    (hmass : independentMidpointLaw means variance (orderedMidpointRegion x upper) ≠ 0) :
    orderedMidpointBottomKernel means variance lower upper x =
      orderedMidpointLaw means variance x upper := by
  have hR : Prod.mk x ⁻¹' bottomMidpointRegion n lower upper =
      orderedMidpointRegion x upper := by
    ext z
    exact and_iff_right hx
  rw [orderedMidpointBottomKernel, sectionConditionKernel_apply_of_ne_zero _ _
    (show independentMidpointLaw means variance (Prod.mk x ⁻¹' _) ≠ 0 by rwa [hR]), hR]
  rfl

/-- Exact bottom-first Gaussian midpoint resampling, used in Lemma 5.12. -/
theorem orderedMidpointLaw_bottom_disintegrate {n : ℕ}
    (means : Fin (n+1) → ℝ) (variance : NNReal) (lower upper : ℝ) :
    let joint := (orderedMidpointLaw means variance lower upper).map (bottomMidpointSplit n)
    joint = joint.fst ⊗ₘ orderedMidpointBottomKernel
      (fun j => means j.castSucc) variance lower upper := by
  dsimp
  rw [map_bottomMidpointSplit_orderedMidpointLaw, orderedMidpointBottomKernel]
  exact cond_prod_eq_sectionConditionKernel (measurableSet_bottomMidpointRegion _ _ _) _

private def variableLowerWallRegion (n : ℕ) (upper : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {p | p.1 < upper ∧ p.2 ∈ orderedMidpointRegion p.1 upper}

private theorem measurableSet_variableLowerWallRegion (n : ℕ) (upper : ℝ) :
    MeasurableSet (variableLowerWallRegion n upper) := by
  have hBounds : {p : ℝ × (Fin n → ℝ) | ∀ j, p.1 < p.2 j ∧ p.2 j < upper} =
      ⋂ j : Fin n, {p | p.1 < p.2 j ∧ p.2 j < upper} := by
    ext p
    simp
  have hMeasBounds : MeasurableSet {p : ℝ × (Fin n → ℝ) |
      ∀ j, p.1 < p.2 j ∧ p.2 j < upper} := by
    rw [hBounds]
    apply MeasurableSet.iInter
    intro j
    have hm : Measurable (fun p : ℝ × (Fin n → ℝ) => p.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    have hu : Measurable (fun _ : ℝ × (Fin n → ℝ) => upper) := measurable_const
    exact (measurableSet_lt measurable_fst hm).inter (measurableSet_lt hm hu)
  exact (measurableSet_lt measurable_fst measurable_const).inter
    ((measurable_snd isOpen_strictAnti_midpoints.measurableSet).inter hMeasBounds)

/-- The ordered vector as a measurable family indexed by its lower wall. -/
def variableLowerWallMidpointKernel {n : ℕ} (means : Fin n → ℝ) (variance : NNReal)
    (upper : ℝ) : Kernel ℝ (Fin n → ℝ) :=
  sectionConditionKernel (independentMidpointLaw means variance)
    (variableLowerWallRegion n upper) (measurableSet_variableLowerWallRegion n upper)
    (fun _ => 0)

instance variableLowerWallMidpointKernel_isMarkov {n : ℕ} (means : Fin n → ℝ)
    (variance : NNReal) (upper : ℝ) :
    IsMarkovKernel (variableLowerWallMidpointKernel means variance upper) := by
  unfold variableLowerWallMidpointKernel
  infer_instance

theorem variableLowerWallMidpointKernel_apply {n : ℕ} (means : Fin n → ℝ)
    {variance : NNReal} (hVariance : variance ≠ 0) {lower upper : ℝ}
    (hWalls : lower < upper) :
    variableLowerWallMidpointKernel means variance upper lower =
      orderedMidpointLaw means variance lower upper := by
  have hR : Prod.mk lower ⁻¹' variableLowerWallRegion n upper =
      orderedMidpointRegion lower upper := by
    ext z
    exact and_iff_right hWalls
  have hmass := independentMidpointLaw_orderedMidpointRegion_pos means hVariance hWalls
  rw [variableLowerWallMidpointKernel, sectionConditionKernel_apply_of_ne_zero _ _
    (show independentMidpointLaw means variance (Prod.mk lower ⁻¹' _) ≠ 0 by rw [hR]; exact hmass.ne'),
    hR]
  rfl

/-- The bottom height, before conditioning the remaining upper heights. -/
def variableLowerWallBottomHeightKernel {n : ℕ} (means : Fin (n+1) → ℝ)
    (variance : NNReal) (upper : ℝ) : Kernel ℝ ℝ :=
  (variableLowerWallMidpointKernel means variance upper).map (fun z => z (Fin.last n))

instance variableLowerWallBottomHeightKernel_isMarkov {n : ℕ} (means : Fin (n+1) → ℝ)
    (variance : NNReal) (upper : ℝ) :
    IsMarkovKernel (variableLowerWallBottomHeightKernel means variance upper) := by
  constructor
  intro a
  rw [variableLowerWallBottomHeightKernel, Kernel.map_apply _ (measurable_pi_apply _)]
  exact Measure.isProbabilityMeasure_map (measurable_pi_apply _).aemeasurable

theorem variableLowerWallBottomHeightKernel_apply {n : ℕ} (means : Fin (n+1) → ℝ)
    {variance : NNReal} (hVariance : variance ≠ 0) {lower upper : ℝ}
    (hWalls : lower < upper) :
    variableLowerWallBottomHeightKernel means variance upper lower =
      ((orderedMidpointLaw means variance lower upper).map (bottomMidpointSplit n)).fst := by
  rw [variableLowerWallBottomHeightKernel, Kernel.map_apply _ (measurable_pi_apply _),
    variableLowerWallMidpointKernel_apply means hVariance hWalls, Measure.fst,
    Measure.map_map measurable_fst (bottomMidpointSplit n).measurable]
  rfl

theorem ae_variableLowerWallBottomHeightKernel_mem {n : ℕ} (means : Fin (n+1) → ℝ)
    {variance : NNReal} (hVariance : variance ≠ 0) {lower upper : ℝ} (hWalls : lower < upper) :
    ∀ᵐ x ∂variableLowerWallBottomHeightKernel means variance upper lower, x ∈ Ioo lower upper := by
  rw [variableLowerWallBottomHeightKernel_apply means hVariance hWalls, Measure.fst,
    Measure.map_map measurable_fst (bottomMidpointSplit n).measurable]
  apply (ae_map_iff (measurable_fst.comp (bottomMidpointSplit n).measurable).aemeasurable
    measurableSet_Ioo).mpr
  filter_upwards [ae_orderedMidpointLaw_mem_orderedMidpointRegion means variance lower upper] with z hz
  exact hz.2 (Fin.last n)

end

end AggarwalHuang
