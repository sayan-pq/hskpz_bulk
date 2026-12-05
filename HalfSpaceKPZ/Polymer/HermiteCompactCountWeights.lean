module

public import HalfSpaceKPZ.Polymer.CompactWeightedChainAndreief
public import HalfSpaceKPZ.Polymer.ProductObservationWeights
public import HalfSpaceKPZ.Polymer.HermiteOUCompactGaps

/-! # Compact weighted generating functions of the actual OU paths -/

noncomputable section
public section

open Filter Finset MeasureTheory Set Matrix
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A finite reference measure supported on a compact interval, retaining
a point with the supplied measurable weight at time `j`. -/
@[expose] def compactOUWeightedMeasure (C : Set ℝ) (w : ℕ → ℝ → ℝ) (j : ℕ) : Measure ℝ :=
  (volume.restrict C).withDensity (fun x ↦ ENNReal.ofReal (w j x))

private theorem compactOUWeightedMeasure_le (C : Set ℝ) (w : ℕ → ℝ → ℝ) (j : ℕ)
    (hw : ∀ x, w j x ≤ 1) : compactOUWeightedMeasure C w j ≤ volume.restrict C := by
  calc
    _ ≤ (volume.restrict C).withDensity 1 := withDensity_mono
      (Filter.Eventually.of_forall fun x ↦ by simpa using ENNReal.ofReal_le_ofReal (hw x))
    _ = _ := withDensity_one

/-- The weighted path functional on the compact window. Its weight is
zero if any observed configuration leaves the window. -/
@[expose] def compactOUCountWeight {n k : ℕ} (C : Set ℝ) (w : ℕ → ℝ → ℝ)
    (x : Fin (k+1) → Fin n → ℝ) : ℝ :=
  (configurationPathCut (fun _ ↦ C)).indicator (fun y ↦ ∏ j, ∏ i, w j.val (y j i)) x

/-- The actual finite OU compact-window generating functional equals
the determinant of the weighted scalar Hermite propagation pairing. -/
theorem integral_noncollidingOUChain_compactCountWeight (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1)
    {C : Set ℝ} (hC : IsCompact C) (w : ℕ → ℝ → ℝ) (mw : ∀ j, Measurable (w j))
    (hw₀ : ∀ j x, 0 ≤ w j x) (hw₁ : ∀ j x, w j x ≤ 1) :
    (∫ ω, compactOUCountWeight (k := k) C w (fun j ↦ ω j.val) ∂noncollidingOUChain n r) =
      (finiteMeasureChainPairing (compactOUWeightedMeasure C w) (ouMehlerPropagator r)
        (fun i : Fin n ↦ gaussianHermiteFunction i.val) k (fun i : Fin n ↦ gaussianHermiteFunction i.val)).det /
        ∏ j : Fin k, ∏ i : Fin n, (r j.val : ℝ)^i.val := by
  let X := Fin (k+1) → Fin n → ℝ
  let P (ω : ℕ → Fin n → ℝ) (j : Fin (k+1)) := ω j.val
  let A : Set X := configurationPathCut (fun _ ↦ C)
  let F : X → ℝ := compactOUCountWeight C w
  let W (j : Fin (k+1)) (x : Fin n → ℝ) := ∏ i, w j.val (x i)
  let W₀ (x : X) := ∏ j, W j (x j)
  let μ := noncollidingOUChain n r
  let ρ : Measure X := Measure.pi fun _ ↦ Measure.pi fun _ ↦ volume
  let Q (j : Fin (k+1)) : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ volume.restrict C
  let νj := compactOUWeightedMeasure C w
  let ν : Measure X := Measure.pi fun j : Fin (k+1) ↦ Measure.pi fun _ : Fin n ↦ νj j.val
  let D : X → ℝ := noncollidingOUPathDensity r
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict C) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
  let _ : ∀ j, IsFiniteMeasure (νj j) :=
    fun j ↦ isFiniteMeasure_of_le (volume.restrict C) (compactOUWeightedMeasure_le C w j (hw₁ j))
  let _ : ∀ j, IsFiniteMeasure (Q j) := fun _ ↦ inferInstance
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hAc : IsCompact A := isCompact_configurationPathCut (fun _ ↦ hC)
  have mA := hAc.measurableSet
  have mP : Measurable P := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mW (j : Fin (k+1)) : Measurable (W j) := Finset.measurable_fun_prod _ fun i _ ↦
    (mw j.val).comp (measurable_pi_apply i)
  have hW₀ (j : Fin (k+1)) (x : Fin n → ℝ) : 0 ≤ W j x := Finset.prod_nonneg fun _ _ ↦ hw₀ _ _
  have hW₁ (j : Fin (k+1)) (x : Fin n → ℝ) : W j x ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ hw₀ _ _) (fun _ _ ↦ hw₁ _ _)
  have mW₀ : Measurable W₀ := Finset.measurable_fun_prod _ fun j _ ↦ (mW j).comp (measurable_pi_apply j)
  have mF : Measurable F := mW₀.indicator mA
  have hF₀ (x : X) : 0 ≤ F x := indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hW₀ _ _) _
  have hF₁ (x : X) : F x ≤ 1 := by
    by_cases hx : x ∈ A
    · change A.indicator W₀ x ≤ 1
      rw [indicator_of_mem hx]
      exact Finset.prod_le_one₀ (fun _ _ ↦ hW₀ _ _) (fun _ _ ↦ hW₁ _ _)
    · change A.indicator W₀ x ≤ 1
      rw [indicator_of_notMem hx]
      exact zero_le_one
  have hν : ν = (ρ.restrict A).withDensity (fun x ↦ ENNReal.ofReal (W₀ x)) := by
    have hMap (j : Fin (k+1)) :
        (Measure.pi (fun _ : Fin n ↦ νj j.val)) =
          (Q j).withDensity (fun x ↦ ENNReal.ofReal (W j x)) :=
      pi_withDensity_bounded_observation (fun _ : Fin n ↦ volume.restrict C)
        (fun _ ↦ w j.val) (fun _ ↦ mw j.val) (fun _ ↦ hw₀ j.val) (fun _ ↦ hw₁ j.val)
    unfold ν
    simp_rw [hMap]
    rw [pi_withDensity_bounded_observation Q W mW hW₀ hW₁]
    have hρ : ρ.restrict A = Measure.pi Q := by
      unfold ρ A Q
      rw [← MeasureTheory.volume_pi,← MeasureTheory.volume_pi,volume_restrict_configurationPathCut]
    rw [hρ]
  have hMass := lintegral_noncollidingOUChain_prefix n k r (fun x ↦ ENNReal.ofReal (F x)) mF.ennreal_ofReal
  change (∫⁻ ω, ENNReal.ofReal (F (P ω)) ∂μ) =
    ∫⁻ x, ENNReal.ofReal (D x)*ENNReal.ofReal (F x) ∂ρ at hMass
  have hCut (x : X) : ENNReal.ofReal (D x)*ENNReal.ofReal (F x) =
      A.indicator (fun y ↦ ENNReal.ofReal (W₀ y)*ENNReal.ofReal (D y)) x := by
    change ENNReal.ofReal (D x)*ENNReal.ofReal (A.indicator W₀ x) = _
    by_cases hx : x ∈ A <;> simp [hx,mul_comm]
  have hDensity : (∫⁻ x in A, ENNReal.ofReal (W₀ x)*ENNReal.ofReal (D x) ∂ρ) =
      ∫⁻ x, ENNReal.ofReal (D x) ∂ν := by
    rw [hν]
    simpa only [Pi.mul_apply] using (lintegral_withDensity_eq_lintegral_mul (ρ.restrict A)
      mW₀.ennreal_ofReal
      (measurable_noncollidingOUPathDensity r).ennreal_ofReal).symm
  rw [show (fun x ↦ ENNReal.ofReal (D x)*ENNReal.ofReal (F x)) = _ from funext hCut,
    lintegral_indicator mA,hDensity] at hMass
  have hiF : Integrable (F ∘ P) μ := (integrable_const 1).mono'
    (mF.comp mP).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      change ‖F (P ω)‖ ≤ 1
      simpa [Real.norm_of_nonneg (hF₀ _)] using hF₁ (P ω))
  have hνj (j : ℕ) : ∀ᵐ x ∂νj j, x ∈ C :=
    (ae_mono (compactOUWeightedMeasure_le C w j (hw₁ j))) (ae_restrict_mem hC.measurableSet)
  have hiD : Integrable D ν := integrable_of_continuous_ae_compact hAc
    (ae_mem_configurationPathCut_of_ae_compact νj hνj) (continuous_noncollidingOUPathDensity r)
  change (∫⁻ ω, ENNReal.ofReal ((F ∘ P) ω) ∂μ) = ∫⁻ x, ENNReal.ofReal (D x) ∂ν at hMass
  rw [← ofReal_integral_eq_lintegral_ofReal hiF (Filter.Eventually.of_forall fun ω ↦ hF₀ (P ω)),
    ← ofReal_integral_eq_lintegral_ofReal hiD (Filter.Eventually.of_forall (noncollidingOUPathDensity_nonneg r))]
    at hMass
  have hInt := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω ↦ hF₀ (P ω))
    (integral_nonneg (noncollidingOUPathDensity_nonneg r))).mp hMass
  change (∫ ω, F (P ω) ∂μ) = _
  rw [hInt]
  unfold ν
  simp_rw [noncollidingOUPathDensity_eq_chainDeterminantProduct,integral_div]
  rw [integral_chainDeterminantProduct_compact_measures k νj hC hνj
    (fun i ↦ gaussianHermiteFunction i.val) (fun i ↦ gaussianHermiteFunction i.val) (ouMehlerPropagator r)
    (fun _ ↦ continuous_gaussianHermiteFunction _) (fun _ ↦ continuous_gaussianHermiteFunction _)
    (fun j ↦ continuous_symmetricMehlerKernel (-Real.log (r j)))]
  unfold ouTransitionNormalizer
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_assoc,← pow_succ',
    mul_div_mul_left _ _ (by positivity)]

/-- The weighted compact determinant sequence converges to the actual
finite path's generating function when the symmetric window exhausts
the real line. -/
theorem tendsto_hermiteCompactCountPairing_fullPath (n k : ℕ) (r : ℕ → Ioo (0:ℝ) 1)
    (w : ℕ → ℝ → ℝ) (mw : ∀ j, Measurable (w j))
    (hw₀ : ∀ j x, 0 ≤ w j x) (hw₁ : ∀ j x, w j x ≤ 1) :
    Tendsto (fun M : ℕ ↦
      (finiteMeasureChainPairing (compactOUWeightedMeasure (Icc (-(M:ℝ)) M) w)
        (ouMehlerPropagator r) (fun i : Fin n ↦ gaussianHermiteFunction i.val)
        k (fun i : Fin n ↦ gaussianHermiteFunction i.val)).det /
      ∏ j : Fin k, ∏ i : Fin n, (r j.val : ℝ)^i.val) atTop
      (𝓝 (∫ ω : ℕ → Fin n → ℝ, ∏ j : Fin (k+1), ∏ i : Fin n, w j.val (ω j.val i)
        ∂noncollidingOUChain n r)) := by
  let P (ω : ℕ → Fin n → ℝ) (j : Fin (k+1)) := ω j.val
  let F (M : ℕ) (ω : ℕ → Fin n → ℝ) := compactOUCountWeight (Icc (-(M:ℝ)) M) w (P ω)
  let G (x : Fin (k+1) → Fin n → ℝ) := ∏ j, ∏ i, w j.val (x j i)
  let μ := noncollidingOUChain n r
  have mP : Measurable P := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mG : Measurable G := Finset.measurable_fun_prod _ fun j _ ↦ Finset.measurable_fun_prod _ fun i _ ↦
    (mw j.val).comp ((measurable_pi_apply i).comp (measurable_pi_apply j))
  have hF : Tendsto (fun M ↦ ∫ ω, F M ω ∂μ) atTop (𝓝 (∫ ω, G (P ω) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1:ℝ))
    · refine Filter.Eventually.of_forall fun M ↦ ?_
      exact ((mG.indicator (isCompact_configurationPathCut (fun _ ↦ isCompact_Icc)).measurableSet).comp mP).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun M ↦ Filter.Eventually.of_forall fun ω ↦ ?_
      let A : Set (Fin (k+1) → Fin n → ℝ) := configurationPathCut (fun _ ↦ Icc (-(M:ℝ)) M)
      change ‖A.indicator G (P ω)‖ ≤ 1
      by_cases h : P ω ∈ A
      · rw [indicator_of_mem h,Real.norm_of_nonneg]
        · exact Finset.prod_le_one₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hw₀ _ _)
            (fun _ _ ↦ Finset.prod_le_one₀ (fun _ _ ↦ hw₀ _ _) (fun _ _ ↦ hw₁ _ _))
        · exact Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hw₀ _ _
      · rw [indicator_of_notMem h,norm_zero]; exact zero_le_one
    · exact integrable_const _
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      obtain ⟨L,hL⟩ := Finite.bddAbove_range (fun p : Fin (k+1) × Fin n ↦ |ω p.1.val p.2|)
      obtain ⟨M,hM⟩ := exists_nat_ge L
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with m hm
      have ho : P ω ∈ configurationPathCut (fun _ ↦ Icc (-(m:ℝ)) m) := by
        intro j _ i _
        exact abs_le.mp ((hL (mem_range_self (j,i))).trans (hM.trans (Nat.cast_le.mpr hm)))
      exact (indicator_of_mem ho G).symm
  refine hF.congr' (Filter.Eventually.of_forall fun M ↦ ?_)
  exact integral_noncollidingOUChain_compactCountWeight n k r isCompact_Icc w mw hw₀ hw₁

end HalfSpaceKPZ.Polymer
