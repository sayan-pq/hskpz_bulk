module

public import HalfSpaceKPZ.Polymer.BrownianBridgeGridAssociation
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # Ordered-endpoint comparison for two weighted scalar Brownian bridges -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private def gridDensity {n : ℕ} (T : ℝ≥0) (τ : Fin n → ℝ≥0) (a b : ℝ) (z : Fin n → ℝ) :=
  bridgeGridProductDensity T τ (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) (fun _ ↦ z)

private theorem ordered_augmentBridgeGrid {n : ℕ} {a A b B : ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (u v : Fin n → ℝ) :
    augmentBridgeGrid a b (u ⊓ v) = augmentBridgeGrid a b u ⊓ augmentBridgeGrid A B v ∧
    augmentBridgeGrid A B (u ⊔ v) = augmentBridgeGrid a b u ⊔ augmentBridgeGrid A B v := by
  constructor <;> funext j <;> refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [Pi.inf_apply,augmentBridgeGrid_zero,inf_eq_left.mpr ha]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last,Pi.inf_apply,inf_eq_left.mpr hb]
    · simp only [Pi.inf_apply,augmentBridgeGrid_interior]
  · simp only [Pi.sup_apply,augmentBridgeGrid_zero,sup_eq_right.mpr ha]
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [augmentBridgeGrid,Fin.cons_succ,Fin.snoc_last,Pi.sup_apply,sup_eq_right.mpr hb]
    · simp only [Pi.sup_apply,augmentBridgeGrid_interior]

private theorem gridDensity_mul_le_inf_sup {n : ℕ} (T : ℝ≥0) (τ : Fin n → ℝ≥0)
    {a A b B : ℝ} (ha : a ≤ A) (hb : b ≤ B) (u v : Fin n → ℝ) :
    gridDensity T τ a b u * gridDensity T τ A B v ≤
      gridDensity T τ a b (u ⊓ v) * gridDensity T τ A B (u ⊔ v) := by
  obtain ⟨hInf,hSup⟩ := ordered_augmentBridgeGrid ha hb u v
  simp only [gridDensity,bridgeGridProductDensity,independentHeatDensity,Fin.prod_univ_one,
    div_mul_div_comm,← Finset.prod_mul_distrib,hInf,hSup,Pi.inf_apply,Pi.sup_apply]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
  apply Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (heatKernel_nonneg _ _) (heatKernel_nonneg _ _))
  intro j _
  exact heatKernel_mul_le_sort _ _ _ _ _

private theorem scalarGrid_map_eq_withDensity {n : ℕ} {T : ℝ≥0} (hT : 0 < T) (τ : Fin n → ℝ≥0)
    (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T) (a b : ℝ) :
    brownianPathLaw.map (fun p i ↦ brownianBridgePath T a b p (τ i)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (gridDensity T τ a b z)) := by
  let P (p : C(ℝ≥0,ℝ)) (i : Fin n) := brownianBridgePath T a b p (τ i)
  let E (p : Fin 1 → C(ℝ≥0,ℝ)) := p 0
  let Q (z : Fin 1 → Fin n → ℝ) := z 0
  let R (p : Fin 1 → C(ℝ≥0,ℝ)) (i : Fin 1) (j : Fin n) := P (p i) j
  let W (z : Fin 1 → Fin n → ℝ) := ENNReal.ofReal (gridDensity T τ a b (Q z))
  let μ := Measure.pi (fun _ : Fin 1 ↦ brownianPathLaw)
  have mP : Measurable P := Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).comp
    (measurable_brownianBridgePath _ _ _)
  have mE : Measurable E := measurable_pi_apply _
  have mQ : Measurable Q := measurable_pi_apply _
  have mR : Measurable R := Measurable.of_eval fun _ ↦ mP.comp (measurable_pi_apply _)
  have hEmpty : Finset.univ.erase (0:Fin 1) = ∅ := by
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp
  have hE : μ.map E = brownianPathLaw := by
    unfold μ E
    rw [Measure.pi_map_eval,hEmpty,Finset.prod_empty,one_smul]
  have hVol : (volume : Measure (Fin 1 → Fin n → ℝ)).map Q = volume := by
    unfold Q
    rw [volume_pi,Measure.pi_map_eval,hEmpty,Finset.prod_empty,one_smul]
  have hLaw : μ.map R = volume.withDensity W := by
    have h := map_brownianBridgeFamily_interiorGrid_eq_withDensity hT τ hτ hBetween
      (fun _ : Fin 1 ↦ a) (fun _ ↦ b)
    rw [show W = _ from ?_]
    · exact h
    · funext z
      have hz : (fun _ : Fin 1 ↦ Q z) = z := by
        funext i
        rw [show i = 0 from Subsingleton.elim i 0]
      simp only [W,gridDensity,hz]
  have hMap : (μ.map R).map Q = (μ.map E).map P := by
    rw [Measure.map_map mQ mR,Measure.map_map mP mE]
    rfl
  have hD : Measurable (fun z ↦ ENNReal.ofReal (gridDensity T τ a b z)) :=
    ((continuous_bridgeGridProductDensity T τ (fun _ : Fin 1 ↦ a) (fun _ ↦ b)).measurable.comp
      (Measurable.of_eval fun _ ↦ measurable_id)).ennreal_ofReal
  rw [hE,hLaw,map_withDensity_comp_eq mQ hVol hD (fun _ ↦ rfl)] at hMap
  exact hMap.symm

/-- Finite-grid bridge comparison with ordered pinned endpoints and
compatible lower and upper weights. The test for the upper law may
also increase when the endpoints are changed. -/
theorem integral_orderedEndpoints_weightedBridgeGrid_compare {n : ℕ} {T : ℝ≥0}
    (hT : 0 < T) (τ : Fin n → ℝ≥0) (hτ : StrictMono τ) (hBetween : ∀ i, τ i ∈ Ioo 0 T)
    {a A b B : ℝ} (ha : a ≤ A) (hb : b ≤ B)
    (W₀ W₁ S₀ S₁ : (Fin n → ℝ) → ℝ)
    (mW₀ : Measurable W₀) (mW₁ : Measurable W₁) (mS₀ : Measurable S₀) (mS₁ : Measurable S₁)
    (hW₀ : ∀ z, W₀ z ∈ Icc 0 1) (hW₁ : ∀ z, W₁ z ∈ Icc 0 1)
    (hS₀ : ∀ z, S₀ z ∈ Icc 0 1) (hS₁ : ∀ z, S₁ z ∈ Icc 0 1)
    (hw : ∀ u v, W₀ u*W₁ v ≤ W₀ (u ⊓ v)*W₁ (u ⊔ v))
    (hs : ∀ u v, S₀ u ≤ S₁ (u ⊔ v)) :
    let P₀ (p : C(ℝ≥0,ℝ)) (j : Fin n) := brownianBridgePath T a b p (τ j)
    let P₁ (p : C(ℝ≥0,ℝ)) (j : Fin n) := brownianBridgePath T A B p (τ j)
    (∫ p, W₀ (P₀ p)*S₀ (P₀ p) ∂brownianPathLaw)*(∫ p, W₁ (P₁ p) ∂brownianPathLaw) ≤
      (∫ p, W₀ (P₀ p) ∂brownianPathLaw)*(∫ p, W₁ (P₁ p)*S₁ (P₁ p) ∂brownianPathLaw) := by
  intro P₀ P₁
  let D₀ := gridDensity T τ a b
  let D₁ := gridDensity T τ A B
  have mD (x y : ℝ) : Measurable (gridDensity T τ x y) :=
    (continuous_bridgeGridProductDensity T τ (fun _ : Fin 1 ↦ x) (fun _ ↦ y)).measurable.comp
      (Measurable.of_eval fun _ ↦ measurable_id)
  have hD (x y : ℝ) (z : Fin n → ℝ) : 0 ≤ gridDensity T τ x y z :=
    bridgeGridProductDensity_nonneg _ _ _ _ _
  have hInt (x y : ℝ) : Integrable (gridDensity T τ x y) := by
    refine ⟨(mD x y).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hD x y)),← Measure.restrict_univ (μ := volume),
      ← withDensity_apply _ MeasurableSet.univ,← scalarGrid_map_eq_withDensity hT τ hτ hBetween x y]
    exact measure_lt_top _ _
  obtain ⟨B₀,hB₀,hMax₀⟩ := exists_bridgeGridProductDensity_bound hT τ hτ hBetween
    (fun _ : Fin 1 ↦ a) (fun _ ↦ b)
  obtain ⟨B₁,hB₁,hMax₁⟩ := exists_bridgeGridProductDensity_bound hT τ hτ hBetween
    (fun _ : Fin 1 ↦ A) (fun _ ↦ B)
  let V : Fin 4 → (Fin n → ℝ) → ℝ := ![fun z ↦ D₀ z*(W₀ z*S₀ z),fun z ↦ D₁ z*W₁ z,
    fun z ↦ D₀ z*W₀ z,fun z ↦ D₁ z*(W₁ z*S₁ z)]
  have hProd {f g : (Fin n → ℝ) → ℝ} (hf : ∀ z, f z ∈ Icc 0 1) (hg : ∀ z, g z ∈ Icc 0 1) (z : Fin n → ℝ) :
      f z*g z ∈ Icc 0 1 :=
    ⟨mul_nonneg (hf z).1 (hg z).1,(mul_le_of_le_one_right (hf z).1 (hg z).2).trans (hf z).2⟩
  have hWint {x y : ℝ} (f : (Fin n → ℝ) → ℝ) (mf : Measurable f) (hf : ∀ z, f z ∈ Icc 0 1) :
      Integrable (fun z ↦ gridDensity T τ x y z*f z) :=
    (hInt x y).mono' ((mD x y).mul mf).aestronglyMeasurable (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hD x y z) (hf z).1)]
      exact mul_le_of_le_one_right (hD x y z) (hf z).2)
  have hWV {x y C : ℝ} (f : (Fin n → ℝ) → ℝ) (hf : ∀ z, f z ∈ Icc 0 1)
      (hMax : ∀ z, gridDensity T τ x y z ≤ C) (z : Fin n → ℝ) :
      gridDensity T τ x y z*f z ∈ Icc 0 C :=
    ⟨mul_nonneg (hD x y z) (hf z).1,(mul_le_of_le_one_right (hD x y z) (hf z).2).trans (hMax z)⟩
  have mV (i : Fin 4) : Measurable (V i) := by
    fin_cases i
    · exact (mD a b).mul (mW₀.mul mS₀)
    · exact (mD A B).mul mW₁
    · exact (mD a b).mul mW₀
    · exact (mD A B).mul (mW₁.mul mS₁)
  have iV (i : Fin 4) : Integrable (V i) := by
    fin_cases i
    · exact hWint (x := a) (y := b) (W₀* S₀) (mW₀.mul mS₀) (hProd hW₀ hS₀)
    · exact hWint W₁ mW₁ hW₁
    · exact hWint W₀ mW₀ hW₀
    · exact hWint (x := A) (y := B) (W₁* S₁) (mW₁.mul mS₁) (hProd hW₁ hS₁)
  have bV (i : Fin 4) (z : Fin n → ℝ) : V i z ∈ Icc 0 (max B₀ B₁) := by
    have H₀ : ∀ z, D₀ z ≤ max B₀ B₁ := fun z ↦ (hMax₀ _).trans (le_max_left _ _)
    have H₁ : ∀ z, D₁ z ≤ max B₀ B₁ := fun z ↦ (hMax₁ _).trans (le_max_right _ _)
    fin_cases i
    · exact hWV (W₀* S₀) (hProd hW₀ hS₀) H₀ z
    · exact hWV W₁ hW₁ H₁ z
    · exact hWV W₀ hW₀ H₀ z
    · exact hWV (W₁* S₁) (hProd hW₁ hS₁) H₁ z
  have hCross (u v : Fin n → ℝ) : V 0 u*V 1 v ≤ V 2 (u ⊓ v)*V 3 (u ⊔ v) := by
    change (D₀ u*(W₀ u*S₀ u))*(D₁ v*W₁ v) ≤ (D₀ (u ⊓ v)*W₀ (u ⊓ v))*(D₁ (u ⊔ v)*(W₁ (u ⊔ v)*S₁ (u ⊔ v)))
    rw [show (D₀ u*(W₀ u*S₀ u))*(D₁ v*W₁ v) = ((D₀ u*D₁ v)*(W₀ u*W₁ v))*S₀ u by ring,
      show (D₀ (u ⊓ v)*W₀ (u ⊓ v))*(D₁ (u ⊔ v)*(W₁ (u ⊔ v)*S₁ (u ⊔ v))) =
        ((D₀ (u ⊓ v)*D₁ (u ⊔ v))*(W₀ (u ⊓ v)*W₁ (u ⊔ v)))*S₁ (u ⊔ v) by ring]
    exact mul_le_mul (mul_le_mul (gridDensity_mul_le_inf_sup T τ ha hb u v) (hw u v)
      (mul_nonneg (hW₀ u).1 (hW₁ v).1) (mul_nonneg (hD a b _) (hD A B _))) (hs u v)
      (hS₀ u).1 (mul_nonneg (mul_nonneg (hD a b _) (hD A B _)) (mul_nonneg (hW₀ _).1 (hW₁ _).1))
  have h := integral_four_functions_volume_fin V (max B₀ B₁) mV iV bV hCross
  have hChange (x y : ℝ) (F : (Fin n → ℝ) → ℝ) (mF : Measurable F) :
      (∫ p, F (fun i ↦ brownianBridgePath T x y p (τ i)) ∂brownianPathLaw) =
        ∫ z, gridDensity T τ x y z * F z := by
    let P (p : C(ℝ≥0,ℝ)) (i : Fin n) := brownianBridgePath T x y p (τ i)
    have mP : Measurable P := Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).comp
      (measurable_brownianBridgePath _ _ _)
    change (∫ p, F (P p) ∂brownianPathLaw) = _
    rw [← integral_map mP.aemeasurable mF.aestronglyMeasurable,
      show brownianPathLaw.map P = _ from scalarGrid_map_eq_withDensity hT τ hτ hBetween x y,
      integral_withDensity_eq_integral_toReal_smul (mD x y).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hD x y _),smul_eq_mul]
  change (∫ p, (W₀*S₀) (P₀ p) ∂brownianPathLaw)*(∫ p, W₁ (P₁ p) ∂brownianPathLaw) ≤
    (∫ p, W₀ (P₀ p) ∂brownianPathLaw)*(∫ p, (W₁*S₁) (P₁ p) ∂brownianPathLaw)
  unfold P₀ P₁
  rw [hChange a b (W₀*S₀) (mW₀.mul mS₀),hChange A B W₁ mW₁,hChange a b W₀ mW₀,
    hChange A B (W₁*S₁) (mW₁.mul mS₁)]
  change ((∫ z, D₀ z*(W₀ z*S₀ z))*(∫ z, D₁ z*W₁ z) ≤
    (∫ z, D₀ z*W₀ z)*(∫ z, D₁ z*(W₁ z*S₁ z))) at h
  simpa only [D₀,D₁,Pi.mul_apply,mul_assoc] using h

end HalfSpaceKPZ.Polymer
