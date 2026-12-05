module

public import HalfSpaceKPZ.Probability.BrownianBridgeBlockResampling
public import HalfSpaceKPZ.Probability.BrownianBridgeSoftWeightContinuity
public import HalfSpaceKPZ.Probability.WeightedProductSections
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit

/-! # Top-block resampling in a finite soft Brownian bridge ensemble -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

/-- A single ordered-rank interaction, with the lower path in the
positive argument of the Hamiltonian. -/
@[expose] def brownianSoftBridgeInteraction (T : ℝ≥0) (H : C(ℝ,ℝ))
    (upper lower : C(ℝ≥0,ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (bridgeSoftWeight T H lower upper)

theorem measurable_brownianSoftBridgeInteraction (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Measurable (fun p : C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ) ↦ brownianSoftBridgeInteraction T H p.1 p.2) :=
  ((continuous_bridgeSoftWeight T H).comp (continuous_snd.prodMk continuous_fst)).measurable.ennreal_ofReal

theorem brownianSoftBridgeInteraction_pos (T : ℝ≥0) (H : C(ℝ,ℝ)) (a b : C(ℝ≥0,ℝ)) :
    0 < brownianSoftBridgeInteraction T H a b :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem brownianSoftBridgeInteraction_le_one (T : ℝ≥0) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (a b : C(ℝ≥0,ℝ)) : brownianSoftBridgeInteraction T H a b ≤ 1 := by
  unfold brownianSoftBridgeInteraction bridgeSoftWeight
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (integral_nonneg fun x ↦ hH _)))

/-- The full-window Toda weight before normalization. -/
@[expose] def brownianSoftBridgeChainWeight {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (w : BrownianBridgeFamily (n+1)) : ℝ≥0∞ :=
  consecutiveGridProduct (brownianSoftBridgeInteraction T H) w

theorem measurable_brownianSoftBridgeChainWeight {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Measurable (brownianSoftBridgeChainWeight (n := n) T H) := by
  unfold brownianSoftBridgeChainWeight consecutiveGridProduct
  refine Finset.measurable_prod _ fun j _ ↦ ?_
  have mEval : Measurable (fun w : BrownianBridgeFamily (n+1) ↦ (w j.castSucc,w j.succ)) :=
    (measurable_pi_apply j.castSucc).prodMk (measurable_pi_apply j.succ)
  exact (measurable_brownianSoftBridgeInteraction T H).comp mEval

private theorem brownianSoftBridgeChainWeight_pos {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (w : BrownianBridgeFamily (n+1)) : 0 < brownianSoftBridgeChainWeight T H w := by
  unfold brownianSoftBridgeChainWeight consecutiveGridProduct
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    (brownianSoftBridgeInteraction_pos T H _ _).ne')

private theorem brownianSoftBridgeChainWeight_le_one {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (w : BrownianBridgeFamily (n+1)) : brownianSoftBridgeChainWeight T H w ≤ 1 := by
  unfold brownianSoftBridgeChainWeight consecutiveGridProduct
  exact Finset.prod_le_one fun _ _ ↦ brownianSoftBridgeInteraction_le_one T H hH _ _

/-- The boundary term only uses the nearest lower path. -/
@[expose] def brownianSoftBridgeTopBlockWeight {m l : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianBridgeFamily (l+1) × BrownianBridgeFamily (m+1)) : ℝ≥0∞ :=
  brownianSoftBridgeChainWeight T H p.2 *
    brownianSoftBridgeInteraction T H (p.2 (Fin.last m)) (p.1 0)

theorem measurable_brownianSoftBridgeTopBlockWeight {m l : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) :
    Measurable (brownianSoftBridgeTopBlockWeight (m := m) (l := l) T H) := by
  let X := BrownianBridgeFamily (l+1) × BrownianBridgeFamily (m+1)
  have mF : Measurable (fun p : X ↦ p.2 (Fin.last m)) :=
    (measurable_pi_apply (Fin.last m)).comp measurable_snd
  have mG : Measurable (fun p : X ↦ p.1 0) := (measurable_pi_apply 0).comp measurable_fst
  exact ((measurable_brownianSoftBridgeChainWeight (n := m) T H).comp measurable_snd).mul
    ((measurable_brownianSoftBridgeInteraction T H).comp (mF.prodMk mG))

theorem brownianSoftBridgeTopBlockWeight_pos {m l : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (p : BrownianBridgeFamily (l+1) × BrownianBridgeFamily (m+1)) :
    0 < brownianSoftBridgeTopBlockWeight T H p :=
  ENNReal.mul_pos (brownianSoftBridgeChainWeight_pos T H p.2).ne'
    (brownianSoftBridgeInteraction_pos T H _ _).ne'

theorem brownianSoftBridgeTopBlockWeight_le_one {m l : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ)) (hH : ∀ x, 0 ≤ H x)
    (p : BrownianBridgeFamily (l+1) × BrownianBridgeFamily (m+1)) :
    brownianSoftBridgeTopBlockWeight T H p ≤ 1 :=
  mul_le_one' (brownianSoftBridgeChainWeight_le_one T H hH p.2)
    (brownianSoftBridgeInteraction_le_one T H hH _ _)

/-- An independent family of bridges tilted by its nearest-neighbor
soft interaction across the whole window. -/
@[expose] def brownianSoftBridgeWindowLaw {n : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (σ : ℝ) (a b : Fin (n+1) → ℝ) : Measure (BrownianBridgeFamily (n+1)) :=
  let ρ := (Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure σ T (a i) (b i))).withDensity
    (brownianSoftBridgeChainWeight T H)
  (ρ univ)⁻¹ • ρ

/-- Read the lower complement first, then the consecutive top block. -/
@[expose] def brownianSoftBridgeTopBlockCoordinates (m l : ℕ) :
    BrownianBridgeFamily ((m+1)+(l+1)) ≃ᵐ
      (BrownianBridgeFamily (l+1) × BrownianBridgeFamily (m+1)) :=
  let e : Fin (l+1) ⊕ Fin (m+1) ≃ Fin ((m+1)+(l+1)) :=
    (Equiv.sumComm _ _).trans finSumFinEquiv
  (MeasurableEquiv.piCongrLeft (fun _ ↦ C(ℝ≥0,ℝ)) e).symm.trans (MeasurableEquiv.sumPiEquivProdPi _)

theorem brownianSoftBridgeTopBlockCoordinates_apply (m l : ℕ)
    (p : BrownianBridgeFamily ((m+1)+(l+1))) :
    brownianSoftBridgeTopBlockCoordinates m l p =
      (fun j ↦ p (Fin.natAdd (m+1) j),fun j ↦ p (Fin.castAdd (l+1) j)) := rfl

theorem brownianSoftBridgeTopBlockCoordinates_symm_apply (m l : ℕ)
    (p : BrownianBridgeFamily (l+1) × BrownianBridgeFamily (m+1)) :
    (brownianSoftBridgeTopBlockCoordinates m l).symm p =
      Fin.append (m := m+1) (n := l+1) p.2 p.1 := by
  apply (brownianSoftBridgeTopBlockCoordinates m l).injective
  rw [MeasurableEquiv.apply_symm_apply,brownianSoftBridgeTopBlockCoordinates_apply]
  exact Prod.ext (funext fun _ ↦ (Fin.append_right _ _ _).symm) (funext fun _ ↦ (Fin.append_left _ _ _).symm)

/-- The top-block kernel for fixed endpoint vectors. -/
@[expose] def brownianSoftBridgeTopBlockKernel {m l : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (σ : ℝ) (a b : Fin ((m+1)+(l+1)) → ℝ) :
    Kernel (BrownianBridgeFamily (l+1)) (BrownianBridgeFamily (m+1)) :=
  normalizedWeightedSectionKernel (Measure.pi (fun j ↦ scaledBrownianBridgeReferenceMeasure σ T
    (a (Fin.castAdd (l+1) j)) (b (Fin.castAdd (l+1) j)))) (brownianSoftBridgeTopBlockWeight T H)

theorem isMarkovKernel_brownianSoftBridgeTopBlockKernel {m l : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) (σ : ℝ) (a b : Fin ((m+1)+(l+1)) → ℝ) :
    IsMarkovKernel (brownianSoftBridgeTopBlockKernel (m := m) (l := l) T H σ a b) :=
  isMarkovKernel_normalizedWeightedSectionKernel _
    (measurable_brownianSoftBridgeTopBlockWeight T H) (brownianSoftBridgeTopBlockWeight_pos T H)
    (brownianSoftBridgeTopBlockWeight_le_one T H hH)

/-- Conditional on the lower paths, the full soft bridge window resamples
its top block with only the internal interactions and its nearest lower wall. -/
theorem brownianSoftBridgeWindowLaw_topBlock_resampling {m l : ℕ} (T : ℝ≥0) (H : C(ℝ,ℝ))
    (hH : ∀ x, 0 ≤ H x) (σ : ℝ) (a b : Fin ((m+1)+(l+1)) → ℝ) :
    let ρ := (brownianSoftBridgeWindowLaw (n := (m+1)+l) T H σ a b).map
      (brownianSoftBridgeTopBlockCoordinates m l)
    ρ = ρ.fst ⊗ₘ brownianSoftBridgeTopBlockKernel (m := m) (l := l) T H σ a b := by
  let μ (i : Fin ((m+1)+(l+1))) := scaledBrownianBridgeReferenceMeasure σ T (a i) (b i)
  let μO := Measure.pi (fun j ↦ μ (Fin.natAdd (m+1) j))
  let μI := Measure.pi (fun j ↦ μ (Fin.castAdd (l+1) j))
  let W := brownianSoftBridgeChainWeight (n := (m+1)+l) T H
  let E := brownianSoftBridgeTopBlockCoordinates m l
  let f := brownianSoftBridgeChainWeight (n := l) T H
  let g := brownianSoftBridgeTopBlockWeight (m := m) (l := l) T H
  let K := normalizedWeightedSectionKernel μI g
  let ρ := (Measure.pi μ).withDensity W
  let ρ' := (μO.prod μI).withDensity (fun p ↦ f p.1*g p)
  have hMP : MeasurePreserving E (Measure.pi μ) (μO.prod μI) := by
    let e : Fin (l+1) ⊕ Fin (m+1) ≃ Fin ((m+1)+(l+1)) := (Equiv.sumComm _ _).trans finSumFinEquiv
    exact (measurePreserving_sumPiEquivProdPi (fun i ↦ μ (e i))).comp
      (measurePreserving_piCongrLeft μ e).symm
  have hW : W ∘ E.symm = (fun p ↦ f p.1*g p) := by
    funext p
    simp only [Function.comp_apply,E,brownianSoftBridgeTopBlockCoordinates_symm_apply,
      W,f,g,brownianSoftBridgeChainWeight,brownianSoftBridgeTopBlockWeight]
    rw [consecutiveGridProduct_append]
    ac_rfl
  have hMap : ρ.map E = ρ' := by
    unfold ρ ρ'
    rw [map_withDensity_eq_of_measurePreserving_equiv E _ _ hMP W
      (measurable_brownianSoftBridgeChainWeight T H),hW]
  have hMass : ρ univ = ρ' univ := by
    rw [← hMap,Measure.map_apply E.measurable MeasurableSet.univ,preimage_univ]
  change ((ρ univ)⁻¹ • ρ).map E = (((ρ univ)⁻¹ • ρ).map E).fst ⊗ₘ K
  rw [Measure.map_smul _ E.measurable.aemeasurable,hMap,hMass]
  exact normalized_weightedProduct_eq_fst_compProd μO μI f
    (measurable_brownianSoftBridgeChainWeight T H) (measurable_brownianSoftBridgeTopBlockWeight T H)
    (brownianSoftBridgeTopBlockWeight_pos T H) (brownianSoftBridgeTopBlockWeight_le_one T H hH)

end HalfSpaceKPZ
