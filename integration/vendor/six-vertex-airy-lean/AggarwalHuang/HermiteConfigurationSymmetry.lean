import AggarwalHuang.HermiteGaussianMeasure
import AggarwalHuang.HermiteMultiSlicePositivity

/-!
# Symmetric labelling of the stationary Dyson configuration

Permuting the ranks independently in each observation slice leaves
the determinant invariant. The unrestricted labelled configuration
has the determinant density divided by the factorial for each slice.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory Matrix
open SixVertexJams.Brownian SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

private theorem lintegral_eq_factorial_pow_mul_chamberGaussian {m n : ℕ}
    (F : (Fin m → Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hSym : ∀ (σ : Fin m → Equiv.Perm (Fin n)) x, F (fun i => x i ∘ σ i) = F x)
    (hCollision : ∀ x, ¬ (∀ i, Function.Injective (x i)) → F x = 0) :
    (∫⁻ x, F x ∂Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      (n.factorial:ℝ≥0∞)^m * (∫⁻ x, F x ∂Measure.pi fun _ : Fin m => chamberGaussian n) := by
  classical
  let γ := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let Γ := Measure.pi fun _ : Fin m => γ
  let S := univ.pi (fun _ : Fin m => strictChamber n)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => (isOpen_strictChamber n).measurableSet
  let J (σ : Fin m → Equiv.Perm (Fin n)) (x : Fin m → Fin n → ℝ) := fun i => x i ∘ σ i
  let C (σ : Fin m → Equiv.Perm (Fin n)) := (J σ) ⁻¹' S
  have hMP (σ : Fin m → Equiv.Perm (Fin n)) : MeasurePreserving (J σ) Γ Γ := by
    refine measurePreserving_pi (fun _ : Fin m => γ) (fun _ : Fin m => γ)
      (f := fun i x => x ∘ σ i) ?_
    intro i
    exact (measurePreserving_piCongrLeft (fun _ : Fin n => gaussianReal 0 1) (σ i)).symm
  have hC (σ : Fin m → Equiv.Perm (Fin n)) : MeasurableSet (C σ) :=
    (hMP σ).measurable hS
  have hSplit (x : Fin m → Fin n → ℝ) :
      F x = ∑ σ : Fin m → Equiv.Perm (Fin n), (C σ).indicator F x := by
    by_cases hx : ∀ i, Function.Injective (x i)
    · let τ := fun i => Tuple.sort (x i)
      have hτ : x ∈ C τ := by
        intro i _
        exact (Tuple.monotone_sort (x i)).strictMono_of_injective
          ((hx i).comp (τ i).injective)
      refine (indicator_of_mem hτ F).symm.trans
        (Finset.sum_eq_single (s := Finset.univ) (f := fun σ => (C σ).indicator F x) τ ?_ ?_).symm
      · intro σ _ hne
        apply indicator_of_notMem
        intro hσ
        apply hne
        funext i
        apply Equiv.ext
        intro j
        apply hx i
        exact congrFun (Tuple.unique_monotone
          (show StrictMono ((x i) ∘ σ i) from hσ i (Set.mem_univ i)).monotone
          (show StrictMono ((x i) ∘ τ i) from hτ i (Set.mem_univ i)).monotone) j
      · simp
    · rw [hCollision x hx]
      symm
      apply Finset.sum_eq_zero
      intro σ _
      refine indicator_of_notMem (fun h => hx (fun i => ?_)) _
      intro a b hab
      apply (σ i).symm.injective
      exact (show StrictMono ((x i) ∘ σ i) from h i (Set.mem_univ i)).injective
        (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hab)
  have hInt (σ : Fin m → Equiv.Perm (Fin n)) :
      (∫⁻ x, (C σ).indicator F x ∂Γ) = ∫⁻ x, F x ∂Measure.pi (fun _ : Fin m => chamberGaussian n) := by
    have he : (C σ).indicator F = S.indicator F ∘ J σ := by
      funext x
      by_cases hx : x ∈ C σ
      · rw [indicator_of_mem hx,Function.comp_apply,indicator_of_mem (show J σ x ∈ S from hx)]
        exact (hSym σ x).symm
      · rw [indicator_of_notMem hx,Function.comp_apply,
          indicator_of_notMem (show J σ x ∉ S from hx)]
    rw [he]
    change (∫⁻ x, S.indicator F (J σ x) ∂Γ) = _
    rw [(hMP σ).lintegral_comp (hF.indicator hS),lintegral_indicator hS]
    exact congrArg (fun μ => ∫⁻ x, F x ∂μ)
      (Measure.restrict_pi_pi (fun _ : Fin m => γ) (fun _ => strictChamber n))
  change (∫⁻ x, F x ∂Γ) = _
  calc
    _ = ∫⁻ x, ∑ σ : Fin m → Equiv.Perm (Fin n), (C σ).indicator F x ∂Γ :=
      lintegral_congr_ae (ae_of_all _ hSplit)
    _ = ∑ σ : Fin m → Equiv.Perm (Fin n), ∫⁻ x, (C σ).indicator F x ∂Γ :=
      lintegral_finsetSum _ (fun σ _ => hF.indicator (hC σ))
    _ = _ := by simp [hInt,Fintype.card_perm,nsmul_eq_mul]

theorem orderedVector_apply_sort {n : ℕ} (x : Fin n → ℝ) :
    (orderedVector x).val = x ∘ Tuple.sort x := by
  symm
  apply finiteIncreasingEigenvalues_eq_of_prod_eq _ _ (Tuple.monotone_sort x)
  rw [hermitianOfCoordinates_diagonal,Matrix.charpoly_diagonal]
  exact Equiv.prod_comp (Tuple.sort x) (fun i => Polynomial.X - Polynomial.C (x i : ℂ))

def sortDysonConfiguration {m n : ℕ} (x : Fin m → Fin n → ℝ) : Fin m → Fin n → ℝ :=
  fun i => (orderedVector (x i)).val

theorem continuous_sortDysonConfiguration (m n : ℕ) :
    Continuous (sortDysonConfiguration (m := m) (n := n)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_orderedVector.comp (continuous_apply i))

private theorem sortDysonConfiguration_comp_perm {m n : ℕ}
    (σ : Fin m → Equiv.Perm (Fin n)) (x : Fin m → Fin n → ℝ) :
    sortDysonConfiguration (fun i => x i ∘ σ i) = sortDysonConfiguration x := by
  funext i
  simp only [sortDysonConfiguration,orderedVector_apply_sort]
  exact Tuple.comp_perm_comp_sort_eq_comp_sort

theorem multiSliceHermite_det_comp_perm {m n : ℕ} (t : Fin (m+1) → ℝ)
    (σ : Fin (m+1) → Equiv.Perm (Fin n)) (x : Fin (m+1) → Fin n → ℝ) :
    (multiSliceHermiteMatrix t (fun i => x i ∘ σ i)).det = (multiSliceHermiteMatrix t x).det := by
  let e : Equiv.Perm (Fin (m+1) × Fin n) := Equiv.prodCongrRight σ
  have h : multiSliceHermiteMatrix t (fun i => x i ∘ σ i) =
      (multiSliceHermiteMatrix t x).submatrix e e := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rfl
  rw [h,Matrix.det_submatrix_equiv_self]

theorem multiSliceHermite_det_eq_zero_of_collision {m n : ℕ} (t : Fin (m+1) → ℝ)
    (x : Fin (m+1) → Fin n → ℝ) (hx : ¬ (∀ i, Function.Injective (x i))) :
    (multiSliceHermiteMatrix t x).det = 0 := by
  simp only [Function.Injective] at hx
  push_neg at hx
  obtain ⟨i,a,b,he,hn⟩ := hx
  apply Matrix.det_zero_of_row_eq (i := (i,a)) (j := (i,b))
    (fun h => hn (congrArg Prod.snd h))
  funext j
  simp [multiSliceHermiteMatrix,he]

def labelledHermiteConfigurationMeasure {m : ℕ} (n : ℕ) (t : Fin (m+1) → ℝ) :
    Measure (Fin (m+1) → Fin n → ℝ) :=
  (Measure.pi fun _ : Fin (m+1) => Measure.pi fun _ : Fin n => gaussianReal 0 1).withDensity
    (fun x => ((n.factorial:ℝ≥0∞)^(m+1))⁻¹ *
      ENNReal.ofReal (multiSliceHermiteMatrix t x).det)

/-- Sorting the density on the labelled product space gives exactly
the law of the ordered Dyson configurations at the chosen times. -/
theorem map_labelledHermiteConfigurationMeasure_sort {m n : ℕ} {t : Fin (m+1) → ℝ}
    (ht : StrictMono t) :
    (labelledHermiteConfigurationMeasure n t).map sortDysonConfiguration =
      (hermitianBridgeFamilyMeasure n).map (observeStationaryDysonBridgeList t) := by
  rw [map_hermitianBridge_eq_extendedHermiteGaussian ht]
  ext A hA
  let F (x : Fin (m+1) → Fin n → ℝ) := ENNReal.ofReal (multiSliceHermiteMatrix t x).det
  let B := sortDysonConfiguration ⁻¹' A
  have hB : MeasurableSet B := (continuous_sortDysonConfiguration _ _).measurable hA
  let Γ := Measure.pi fun _ : Fin (m+1) => Measure.pi fun _ : Fin n => gaussianReal 0 1
  let μ := Measure.pi fun _ : Fin (m+1) => chamberGaussian n
  let c := (n.factorial:ℝ≥0∞)^(m+1)
  have hF : Measurable F := by
    apply ENNReal.measurable_ofReal.comp
    unfold multiSliceHermiteMatrix
    simp only [Matrix.det_apply',Matrix.of_apply]
    have h (i j : Fin (m+1) × Fin n) : Measurable (fun x : Fin (m+1) → Fin n → ℝ =>
        extendedHermiteKernel n (t i.1) (x i.1 i.2) (t j.1) (x j.1 j.2)) := by
      unfold extendedHermiteKernel hermiteTimeProjection gaussianHermite mehlerKernel heatDensity
      split <;> fun_prop
    fun_prop
  rw [Measure.map_apply (continuous_sortDysonConfiguration _ _).measurable hA]
  change (Γ.withDensity (fun x => c⁻¹*F x)) B = (μ.withDensity F) A
  rw [withDensity_apply _ hB,withDensity_apply _ hA,lintegral_const_mul _ hF,
    ← lintegral_indicator hB,← lintegral_indicator hA]
  have hSym (σ : Fin (m+1) → Equiv.Perm (Fin n)) (x : Fin (m+1) → Fin n → ℝ) :
      B.indicator F (fun i => x i ∘ σ i) = B.indicator F x := by
    have hE : (fun i => x i ∘ σ i) ∈ B ↔ x ∈ B := by
      simp only [B,Set.mem_preimage,sortDysonConfiguration_comp_perm]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx,indicator_of_mem (hE.mpr hx)]
      exact congrArg ENNReal.ofReal (multiSliceHermite_det_comp_perm t σ x)
    · rw [indicator_of_notMem hx,indicator_of_notMem (fun h => hx (hE.mp h))]
  have hZero (x : Fin (m+1) → Fin n → ℝ) (hx : ¬ (∀ i, Function.Injective (x i))) :
      B.indicator F x = 0 := by
    by_cases hxB : x ∈ B
    · rw [indicator_of_mem hxB]
      simp [F,multiSliceHermite_det_eq_zero_of_collision t x hx]
    · exact indicator_of_notMem hxB F
  rw [lintegral_eq_factorial_pow_mul_chamberGaussian _ (hF.indicator hB) hSym hZero,
    ← mul_assoc]
  have hc0 : c ≠ 0 := by unfold c; positivity
  have hcT : c ≠ ∞ := ENNReal.pow_ne_top (by simp)
  rw [ENNReal.inv_mul_cancel hc0 hcT,one_mul]
  apply lintegral_congr_ae
  have hSorted : ∀ᵐ x ∂μ, ∀ i, StrictMono (x i) := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin (m+1) => chamberGaussian n) i).tendsto_ae.eventually
      (ae_restrict_mem (isOpen_strictChamber n).measurableSet)
  filter_upwards [hSorted] with x hx
  have he : sortDysonConfiguration x = x := by
    funext i
    exact congrArg Subtype.val (orderedVector_eq_of_monotone _ (hx i).monotone)
  have hxB : x ∈ B ↔ x ∈ A := by simp only [B,Set.mem_preimage,he]
  by_cases h : x ∈ A
  · rw [indicator_of_mem h,indicator_of_mem (hxB.mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem (fun hm => h (hxB.mp hm))]

end

end AggarwalHuang
