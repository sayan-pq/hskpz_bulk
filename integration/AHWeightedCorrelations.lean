import AHReferenceLaws
import HalfSpaceKPZ.Polymer.AHWeightedPointExpansion
import SixVertexJams.AiryFredholmGap

/-! # Weighted factorial correlations for the six-vertex Airy law -/

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

open SixVertexJams.Airy
open SixVertexJams.LineEnsemble (Ensemble)

private def weightedTupleTest {T : Finset ℝ} (A : Set (T × ℝ)) (d : T × ℝ → ℝ)
    (n : ℕ) (z : Fin n → T × ℝ) : ℝ≥0∞ :=
  (Set.univ.pi (fun _ : Fin n ↦ A)).indicator (fun v ↦ ∏ i, ENNReal.ofReal (d (v i))) z

private theorem measurable_weightedTupleTest {T : Finset ℝ} {A : Set (T × ℝ)} {d : T × ℝ → ℝ}
    (hA : MeasurableSet A) (md : Measurable d) (n : ℕ) :
    Measurable (weightedTupleTest A d n) :=
  (Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp (md.comp
    (measurable_pi_apply i))).indicator (MeasurableSet.univ_pi fun _ ↦ hA)

private def weightedTupleMass {T : Finset ℝ} (A : Set (T × ℝ)) (d : T × ℝ → ℝ)
    (n : ℕ) (L : Ensemble) : ℝ≥0∞ :=
  sumDistinctPoints T n L (weightedTupleTest A d n)

private theorem weightedTupleMass_le {T : Finset ℝ} {A : Set (T × ℝ)} {d : T × ℝ → ℝ}
    (hd : ∀ p, d p ≤ 1) (n : ℕ) (L : Ensemble) :
    weightedTupleMass A d n L ≤ tupleMass T A n L := by
  classical
  unfold weightedTupleMass tupleMass sumDistinctPoints
  apply tsum_le_tsum
  intro z
  dsimp only
  split
  · unfold weightedTupleTest regionTupleTest
    by_cases h : (fun i ↦ ((z i).1,L (z i).2 (z i).1.val)) ∈ Set.univ.pi (fun _ : Fin n ↦ A)
    · rw [indicator_of_mem h,indicator_of_mem h]
      simpa only [prod_const_one] using Finset.prod_le_prod (s := univ)
        (fun i _ ↦ (ENNReal.ofReal_le_ofReal (hd _)).trans_eq ENNReal.ofReal_one)
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  · exact le_rfl

private theorem weightedTupleMass_toReal {T : Finset ℝ} {A : Set (T × ℝ)} {d : T × ℝ → ℝ}
    (hd : ∀ p, 0 ≤ d p) (n : ℕ) (L : Ensemble) (hL : (regionLabels T A L).Finite) :
    letI : Fintype (regionLabels T A L) := hL.fintype
    (weightedTupleMass A d n L).toReal =
      ∑ e : Fin n ↪ regionLabels T A L, ∏ i, d ((e i).val.1,L (e i).val.2 (e i).val.1.val) := by
  classical
  let S := regionLabels T A L
  let U : Set (Fin n → T × ℕ) := {z | Function.Injective z ∧ ∀ i, z i ∈ S}
  letI : Fintype S := hL.fintype
  let e : U ≃ (Fin n ↪ S) :=
    { toFun := fun f ↦ ⟨fun i ↦ ⟨f.val i,f.property.2 i⟩,
          fun _ _ h ↦ f.property.1 (congrArg Subtype.val h)⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).val,
          ⟨fun _ _ h ↦ f.injective (Subtype.ext h),fun i ↦ (f i).property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  letI : Fintype U := Fintype.ofEquiv _ e.symm
  let F (z : Fin n → T × ℕ) := ∏ i, ENNReal.ofReal (d ((z i).1,L (z i).2 (z i).1.val))
  have hMass : weightedTupleMass A d n L = ∑' z : U, F z.val := by
    rw [_root_.tsum_subtype U F,weightedTupleMass,sumDistinctPoints]
    apply tsum_congr
    intro z
    have he : z ∈ U ↔ Function.Injective z ∧
        (fun i ↦ ((z i).1,L (z i).2 (z i).1.val)) ∈ Set.univ.pi (fun _ : Fin n ↦ A) := by
      simp only [U,Set.mem_setOf_eq,Set.mem_univ_pi]
      rfl
    by_cases hz : Function.Injective z
    · rw [if_pos hz]
      change Set.indicator _ _ _ = _
      by_cases h : z ∈ U
      · rw [indicator_of_mem ((he.mp h).2),indicator_of_mem h]
      · rw [indicator_of_notMem (fun hv ↦ h (he.mpr ⟨hz,hv⟩)),indicator_of_notMem h]
    · rw [if_neg hz,indicator_of_notMem (fun h ↦ hz ((he.mp h).1))]
  change _ = ∑ e : Fin n ↪ S, _
  rw [hMass,← e.symm.tsum_eq,tsum_fintype]
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.prod_ne_top (fun _ _ ↦ ENNReal.ofReal_ne_top))]
  apply Finset.sum_congr rfl
  intro g _
  simp only [F,ENNReal.toReal_prod,ENNReal.toReal_ofReal (hd _)]
  rfl

private theorem integral_weightedTupleMass_eq_correlation {μ : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) {T : Finset ℝ} {A : Set (T × ℝ)} {d : T × ℝ → ℝ}
    (hA : MeasurableSet A) (md : Measurable d) (hd : ∀ p, 0 ≤ d p) (n : ℕ)
    (hfin : ∀ᵐ L ∂μ, weightedTupleMass A d n L < ∞) :
    (∫ L, (weightedTupleMass A d n L).toReal ∂μ) =
      ∫ z : Fin n → T × ℝ in Set.univ.pi (fun _ : Fin n ↦ A),
        (∏ i, d (z i)) * correlationDensity T n z ∂Measure.pi (fun _ : Fin n ↦ finiteTimeIntensity T) := by
  have hm : Measurable (weightedTupleMass A d n) :=
    measurable_sumDistinctPoints T n (measurable_weightedTupleTest hA md n)
  rw [integral_toReal hm.aemeasurable hfin]
  unfold weightedTupleMass
  rw [(hμ.2.2 T n).2 _ (measurable_weightedTupleTest hA md n)]
  let D := Set.univ.pi (fun _ : Fin n ↦ A)
  let ν := Measure.pi (fun _ : Fin n ↦ finiteTimeIntensity T)
  let f (z : Fin n → T × ℝ) := (∏ i, ENNReal.ofReal (d (z i))) *
    ENNReal.ofReal (correlationDensity T n z)
  have hF : Measurable f :=
    (Finset.measurable_prod _ fun i _ ↦ ENNReal.measurable_ofReal.comp (md.comp
      (measurable_pi_apply i))).mul (ENNReal.measurable_ofReal.comp (measurable_correlationDensity T n))
  have hInf (z : Fin n → T × ℝ) : f z < ∞ :=
    ENNReal.mul_lt_top (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  have hE (z : Fin n → T × ℝ) :
      weightedTupleTest A d n z * ENNReal.ofReal (correlationDensity T n z) = D.indicator f z := by
    by_cases hz : z ∈ D <;> simp [weightedTupleTest,D,f,hz]
  simp_rw [hE]
  rw [lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ hA),
    ← integral_toReal hF.aemeasurable (ae_of_all _ hInf)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := D) (hμ.2.2 T n).1] with z hz
  simp only [f,ENNReal.toReal_mul,ENNReal.toReal_prod,ENNReal.toReal_ofReal (hd _),ENNReal.toReal_ofReal hz]

private def weightedCorrelationTerm {T : Finset ℝ} (A : Set (T × ℝ)) (d : T × ℝ → ℝ)
    (n : ℕ) (L : Ensemble) : ℝ :=
  (-1 : ℝ)^n * ((weightedTupleMass A d n L).toReal/(n.factorial:ℝ))

private theorem tsum_weightedCorrelationTerm {T : Finset ℝ} {A : Set (T × ℝ)}
    {d : T × ℝ → ℝ} (hd : ∀ p, 0 ≤ d p) (L : Ensemble)
    (hL : (regionLabels T A L).Finite) :
    letI : Fintype (regionLabels T A L) := hL.fintype
    (∑' n, weightedCorrelationTerm A d n L) =
      ∏ p : regionLabels T A L, (1-d (p.val.1,L p.val.2 p.val.1.val)) := by
  classical
  let S := regionLabels T A L
  letI : Fintype S := hL.fintype
  change _ = ∏ p : S, _
  rw [prod_one_sub_eq_sum_weighted_embeddings,
    tsum_eq_sum (s := range (Fintype.card S+1))]
  · apply Finset.sum_congr rfl
    intro n _
    rw [weightedCorrelationTerm,weightedTupleMass_toReal hd n L hL]
    ring
  · intro n hn
    have hn' : Fintype.card S < n := by simp only [Finset.mem_range,not_lt] at hn; omega
    have hEmpty : IsEmpty (Fin n ↪ S) := ⟨fun e ↦ by
      have := Fintype.card_le_of_injective _ e.injective
      rw [Fintype.card_fin] at this
      exact (not_le_of_gt hn') this⟩
    rw [weightedCorrelationTerm,weightedTupleMass_toReal hd n L hL]
    simp

/-- The integral of a finite-region product over the Airy configuration
is the Fredholm series with the corresponding deletion weights. -/
theorem hasSum_weighted_airyCorrelation {μ : Measure Ensemble} (hμ : IsStationaryAiryLaw μ)
    {T : Finset ℝ} {A : Set (T × ℝ)} {d : T × ℝ → ℝ} (hA : MeasurableSet A)
    (md : Measurable d) (hd : ∀ p, d p ∈ Icc (0:ℝ) 1)
    (x₀ : ℝ) (hx₀ : ∀ p ∈ A, x₀ ≤ p.2) {F : Ensemble → ℝ}
    (hF : ∀ (L : Ensemble) (hL : (regionLabels T A L).Finite),
      letI : Fintype (regionLabels T A L) := hL.fintype
      F L = ∏ p : regionLabels T A L, (1-d (p.val.1,L p.val.2 p.val.1.val))) :
    HasSum (fun n : ℕ ↦ (-1:ℝ)^n * ((∫ z : Fin n → T × ℝ in Set.univ.pi (fun _ : Fin n ↦ A),
        (∏ i, d (z i)) * correlationDensity T n z ∂Measure.pi (fun _ : Fin n ↦ finiteTimeIntensity T)) /
        (n.factorial:ℝ))) (∫ L, F L ∂μ) := by
  obtain ⟨C,hC,hBd⟩ := integral_tupleMass_lt_top hμ T A hA x₀ hx₀
  have hm (n : ℕ) : Measurable (weightedTupleMass A d n) :=
    measurable_sumDistinctPoints T n (measurable_weightedTupleTest hA md n)
  have hLe (n : ℕ) := (lintegral_mono (weightedTupleMass_le (fun p ↦ (hd p).2) n)).trans (hBd n)
  have hlt (n : ℕ) : (∫⁻ L, weightedTupleMass A d n L ∂μ) < ∞ :=
    (hLe n).trans_lt ENNReal.ofReal_lt_top
  have hInt (n : ℕ) : Integrable (weightedCorrelationTerm A d n) μ :=
    ((integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable (hlt n).ne).div_const
      (n.factorial:ℝ)).const_mul ((-1:ℝ)^n)
  have hNorm (n : ℕ) (L : Ensemble) : ‖weightedCorrelationTerm A d n L‖ =
      (weightedTupleMass A d n L).toReal/(n.factorial:ℝ) := by
    rw [Real.norm_eq_abs,weightedCorrelationTerm,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (by positivity)]
  have hBound (n : ℕ) :
      (∫ L, ‖weightedCorrelationTerm A d n L‖ ∂μ) ≤ (Real.sqrt n * C)^n/(n.factorial:ℝ) := by
    simp_rw [hNorm]
    rw [integral_div,integral_toReal (hm n).aemeasurable (ae_lt_top (hm n) (hlt n).ne)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLe n)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h'
  have hSum : Summable (fun n : ℕ ↦ ∫ L, ‖weightedCorrelationTerm A d n L‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hBound
      (summable_fredholmMajorant hC)
  have h := hasSum_integral_of_summable_integral_norm hInt hSum
  have hEq : (∫ L, (∑' n, weightedCorrelationTerm A d n L) ∂μ) = ∫ L, F L ∂μ :=
    integral_congr_ae ((regionLabels_finite_ae hμ T A hA x₀ hx₀).mono fun L hL ↦
      (tsum_weightedCorrelationTerm (fun p ↦ (hd p).1) L hL).trans (hF L hL).symm)
  rw [hEq] at h
  convert h using 1
  funext n
  unfold weightedCorrelationTerm
  rw [integral_const_mul,integral_div,
    integral_weightedTupleMass_eq_correlation hμ hA md (fun p ↦ (hd p).1) n
      (ae_lt_top (hm n) (hlt n).ne)]

end HalfSpaceKPZ.Polymer
