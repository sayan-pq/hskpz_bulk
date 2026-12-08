import AggarwalHuang.HermiteTupleCutoff
import AggarwalHuang.HermiteEdgePathTightness

/-!
# Bounded continuous factorial tests of a weak edge limit
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian Dyson Airy LineEnsemble
open scoped ENNReal Topology BoundedContinuousFunction

noncomputable section

private theorem integral_rankTupleSum_eq_finiteCorrelation {T : Finset ℝ} {m n k : ℕ}
    (hn : 0 < n) (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    (g : (Fin k → T × ℝ) →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) :
    (∫ p, rankTupleSum n g (softEdgeEnsemble n p) ∂hermitianBridgeFamilyMeasure n) =
      ∫ z, g z*finiteHermiteCorrelationDensity T n k z
        ∂Measure.pi (fun _ : Fin k => finiteTimeIntensity T) := by
  have hM : Measurable (fun p => rankTupleSum n g (softEdgeEnsemble n p)) := by
    simpa only [Function.comp_def,rankTupleSumBCF_apply] using
      ((rankTupleSumBCF n g).continuous.measurable.comp (continuous_softEdgeEnsemble n).measurable)
  have hN (p : BridgeFamily n) : 0 ≤ rankTupleSum n g (softEdgeEnsemble n p) :=
    Finset.sum_nonneg fun _ _ => hg _
  let ν := Measure.pi (fun _ : Fin k => finiteTimeIntensity T)
  have hF (z : Fin k → T × ℝ) : 0 ≤ finiteHermiteCorrelationDensity T n k z :=
    finiteHermiteCorrelationDensity_nonneg hn e ht z
  have hInt := lintegral_softEdgeTupleMass_eq_correlation hn e ht
    (ENNReal.measurable_ofReal.comp g.continuous.measurable)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hN) hM.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all ν fun z => mul_nonneg (hg z) (hF z))
      (g.continuous.measurable.mul (measurable_finiteHermiteCorrelationDensity T n k)).aestronglyMeasurable]
  congr 1
  simp_rw [rankTupleSum_ofReal_eq_prelimit e hg]
  rw [hInt]
  apply lintegral_congr_ae (ae_of_all ν fun z => ?_)
  change ENNReal.ofReal (finiteHermiteCorrelationDensity T n k z)*ENNReal.ofReal (g z) =
    ENNReal.ofReal (g z*finiteHermiteCorrelationDensity T n k z)
  rw [mul_comm,ENNReal.ofReal_mul (hg z)]

private theorem integral_rankTupleSum_sub_le {T : Finset ℝ} {m n k r : ℕ}
    (hn : 0 < n) (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    (g : (Fin k → T × ℝ) →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) {a : ℝ}
    (hSupport : ∀ z, z ∉ Set.univ.pi (fun _ : Fin k => verticalRegionAbove T a) → g z = 0)
    (hkr : k < r) (hr : r ≤ n) :
    (∫ p, rankTupleSum n g (softEdgeEnsemble n p) ∂hermitianBridgeFamilyMeasure n) -
    (∫ p, rankTupleSum r g (softEdgeEnsemble n p) ∂hermitianBridgeFamilyMeasure n) ≤
      (‖g‖/((r:ℝ)-k))*finiteHermiteRegionIntegral T (verticalRegionAbove T a) n (k+1) := by
  let μ := hermitianBridgeFamilyMeasure n
  let A := verticalRegionAbove T a
  have hA : MeasurableSet A := measurableSet_le measurable_const measurable_snd
  have hF (d : ℕ) : Integrable (fun p => rankTupleSum d g (softEdgeEnsemble n p)) μ := by
    let f := (rankTupleSumBCF d g).compContinuous
      ⟨softEdgeEnsemble n,continuous_softEdgeEnsemble n⟩
    have h (p : BridgeFamily n) : f p = rankTupleSum d g (softEdgeEnsemble n p) := by
      simp [f]
    exact (f.integrable (μ := μ)).congr (ae_of_all _ h)
  let M (p : BridgeFamily n) := ((finiteRankRegionCount T n A (softEdgeEnsemble n p)).descFactorial (k+1):ℝ)
  have hM := integral_softEdgeTupleMass_region hn e ht hA (k+1)
  simp only [softEdgeTupleMass_region_eq_descFactorial,ENNReal.toReal_natCast,
    ← finiteRankRegionCount_eq_prelimit e] at hM
  change Integrable M μ ∧ (∫ p, M p ∂μ) = _ at hM
  rw [← hM.2,← integral_const_mul,← integral_sub (hF n) (hF r)]
  apply integral_mono_ae ((hF n).sub (hF r)) (hM.1.const_mul _)
  filter_upwards [ae_antitone_softEdgeEnsemble_prefix hn T] with p hp
  exact rankTupleSum_sub_le_descFactorial e (norm_nonneg _) hg
    (fun z => (le_abs_self _).trans (g.norm_coe_le_norm z)) hSupport hkr hr p hp

/-- Every weak edge limit has the Airy factorial integral on right-bounded continuous tests. -/
theorem lintegral_weakSoftEdge_eq_correlation_of_rightBounded {A : ProbabilityMeasure Ensemble}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hWeak : Tendsto (softEdgeEnsembleLaw ∘ φ) atTop (𝓝 A))
    {T : Finset ℝ} {m k : ℕ} (e : Fin (m+1) ≃ T) (ht : StrictMono (fun i => (e i).val))
    (g : (Fin k → T × ℝ) →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) {a : ℝ}
    (hSupport : ∀ z, z ∉ Set.univ.pi (fun _ : Fin k => verticalRegionAbove T a) → g z = 0) :
    (∫⁻ L, sumDistinctPoints T k L (ENNReal.ofReal ∘ g) ∂(A : Measure Ensemble)) =
      ∫⁻ z, ENNReal.ofReal (g z)*ENNReal.ofReal (correlationDensity T k z)
        ∂Measure.pi (fun _ : Fin k => finiteTimeIntensity T) := by
  let ν := Measure.pi (fun _ : Fin k => finiteTimeIntensity T)
  let D := verticalRegionAbove T a
  let I := ∫ z, g z*correlationDensity T k z ∂ν
  let J (r : ℕ) := ∫ L, rankTupleSum r g L ∂(A : Measure Ensemble)
  let C := regionCorrelationIntegral T D (k+1)
  let F (n r : ℕ) := ∫ p, rankTupleSum r g (softEdgeEnsemble n p) ∂hermitianBridgeFamilyMeasure n
  have hν := integrable_and_tendsto_weightedHermiteCorrelation g.continuous.measurable
    (norm_nonneg g) g.norm_coe_le_norm hSupport
  have hF : Tendsto (fun n => F n n) atTop (𝓝 I) := by
    apply hν.2.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (integral_rankTupleSum_eq_finiteCorrelation hn e ht g hg).symm
  have hJ (r : ℕ) : Tendsto (fun n => F (φ n) r) atTop (𝓝 (J r)) := by
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak (rankTupleSumBCF r g)
    have hEq (n : ℕ) : (∫ L, rankTupleSumBCF r g L ∂(softEdgeEnsembleLaw n : Measure Ensemble)) = F n r := by
      change (∫ L, rankTupleSumBCF r g L ∂(hermitianBridgeFamilyMeasure n).map (softEdgeEnsemble n)) = _
      rw [integral_map (continuous_softEdgeEnsemble n).measurable.aemeasurable
        (rankTupleSumBCF r g).continuous.aestronglyMeasurable]
      simp only [rankTupleSumBCF_apply,F]
    change Tendsto (fun i => ∫ L, rankTupleSumBCF r g L ∂(softEdgeEnsembleLaw (φ i) : Measure Ensemble))
      atTop (𝓝 (∫ L, rankTupleSumBCF r g L ∂(A : Measure Ensemble))) at h
    simp_rw [hEq] at h
    simpa only [rankTupleSumBCF_apply,J] using h
  have hMono (x : Ensemble) : Monotone (fun r => rankTupleSum r g x) := by
    intro i j hij
    apply Finset.sum_le_sum_of_subset_of_nonneg (rankTupleFinset_mono T k hij)
    exact fun _ _ _ => hg _
  have hJF (r : ℕ) : J r ≤ I := by
    apply le_of_tendsto_of_tendsto (hJ r) (hF.comp hφ.tendsto_atTop)
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop r] with n hn
    have h (d : ℕ) : Integrable (fun p => rankTupleSum d g (softEdgeEnsemble (φ n) p))
        (hermitianBridgeFamilyMeasure (φ n)) := by
      let f := (rankTupleSumBCF d g).compContinuous
        ⟨softEdgeEnsemble (φ n),continuous_softEdgeEnsemble (φ n)⟩
      exact (f.integrable (μ := hermitianBridgeFamilyMeasure (φ n))).congr
        (ae_of_all _ fun p => by simp [f])
    exact integral_mono (h r) (h (φ n)) (fun p => hMono _ hn)
  have hFC (r : ℕ) (hr : k < r) : I-J r ≤ (‖g‖/((r:ℝ)-k))*C := by
    have hD : MeasurableSet D := measurableSet_le measurable_const measurable_snd
    have hAbove : ∀ z ∈ D, a ≤ z.2 := fun _ hz => hz
    have hC := (tendsto_finiteHermiteRegionIntegral hD hAbove (k+1)).comp hφ.tendsto_atTop
    refine le_of_tendsto_of_tendsto ((hF.comp hφ.tendsto_atTop).sub (hJ r))
      (hC.const_mul _) ?_
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop r,
      hφ.tendsto_atTop.eventually_gt_atTop 0] with n hn hp
    exact integral_rankTupleSum_sub_le hp e ht g hg hSupport hr hn
  have hErr : Tendsto (fun r : ℕ => (‖g‖/((r:ℝ)-k))*C) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℕ => (r:ℝ)-(k:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ (-(k:ℝ)) tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (h.inv_tendsto_atTop.const_mul ‖g‖).mul_const C
  have hLim : Tendsto J atTop (𝓝 I) := by
    have hT : Tendsto (fun r => I-J r) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun r => sub_nonneg.mpr (hJF r))
        ((eventually_gt_atTop k).mono fun r hr => hFC r hr) hErr
    simpa only [sub_sub_cancel,sub_zero] using (tendsto_const_nhds (x := I)).sub hT
  have hJM : Monotone J := by
    intro r s hrs
    have h (d : ℕ) : Integrable (rankTupleSum d g) (A : Measure Ensemble) :=
      ((rankTupleSumBCF d g).integrable (μ := (A : Measure Ensemble))).congr
        (ae_of_all _ (rankTupleSumBCF_apply d g))
    exact integral_mono (h r) (h s) (fun L => hMono L hrs)
  have hN (r : ℕ) (L : Ensemble) : 0 ≤ rankTupleSum r g L :=
    Finset.sum_nonneg fun _ _ => hg _
  have hCov (r : ℕ) : (∫⁻ L, ENNReal.ofReal (rankTupleSum r g L) ∂(A : Measure Ensemble)) =
      ENNReal.ofReal (J r) := by
    have h : Integrable (rankTupleSum r g) (A : Measure Ensemble) :=
      ((rankTupleSumBCF r g).integrable (μ := (A : Measure Ensemble))).congr
        (ae_of_all _ (rankTupleSumBCF_apply r g))
    exact (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (hN r))).symm
  have hMeas (r : ℕ) : Measurable (fun L => ENNReal.ofReal (rankTupleSum r g L)) := by
    simpa only [Function.comp_def,rankTupleSumBCF_apply] using
      ENNReal.measurable_ofReal.comp (rankTupleSumBCF r g).continuous.measurable
  simp_rw [← rankTupleSum_ofReal_iSup hg]
  rw [lintegral_iSup hMeas (fun _ _ hij L => ENNReal.ofReal_le_ofReal (hMono L hij))]
  simp_rw [hCov]
  rw [iSup_eq_of_tendsto (fun _ _ hij => ENNReal.ofReal_le_ofReal (hJM hij))
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hLim)]
  have hP (z : Fin k → T × ℝ) : 0 ≤ correlationDensity T k z :=
    extendedAiryCorrelationDensity_nonneg e ht z
  rw [ofReal_integral_eq_lintegral_ofReal hν.1 (ae_of_all _ fun z => mul_nonneg (hg z) (hP z))]
  exact lintegral_congr_ae (ae_of_all _ fun z => ENNReal.ofReal_mul (hg z))

end

end AggarwalHuang
