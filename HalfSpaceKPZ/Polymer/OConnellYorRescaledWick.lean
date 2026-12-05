module

public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFirstChaosL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The full rescaled Wick mixture on the common white-noise grid -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

theorem continuous_oyDiffusiveNoisePullback {N : ℕ} (hN : 0 < N) :
    Continuous (oyDiffusiveNoisePullback N) := by
  apply Isometry.continuous
  apply isometry_iff_dist_eq.mpr
  intro f g
  have hSq : dist (oyDiffusiveNoisePullback N f) (oyDiffusiveNoisePullback N g)^2 = dist f g^2 := by
    simp only [dist_eq_norm,norm_sub_sq_real]
    rw [← real_inner_self_eq_norm_sq (oyDiffusiveNoisePullback N f),
      ← real_inner_self_eq_norm_sq (oyDiffusiveNoisePullback N g),
      inner_oyDiffusiveNoisePullback hN,inner_oyDiffusiveNoisePullback hN,
      inner_oyDiffusiveNoisePullback hN,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hSq

/-- Apply the common affine pullback simultaneously to every coordinate of
the canonical white noise. -/
@[expose] noncomputable def oyDiffusiveNoiseReindex (N : ℕ) (ω : NoiseTests → ℝ) : NoiseTests → ℝ :=
  fun f ↦ ω (oyDiffusiveNoisePullback N f)

theorem measurePreserving_oyDiffusiveNoiseReindex {N : ℕ} (hN : 0 < N) :
    MeasurePreserving (oyDiffusiveNoiseReindex N) whiteNoiseLaw whiteNoiseLaw :=
  ⟨Measurable.of_eval fun _ ↦ measurable_pi_apply _,map_whiteNoiseLaw_oyDiffusiveNoisePullback hN⟩

theorem compMeasurePreserving_oyDiffusiveWickExp {N : ℕ} (hN : 0 < N) (f : NoiseTests) :
    Lp.compMeasurePreserving (oyDiffusiveNoiseReindex N) (measurePreserving_oyDiffusiveNoiseReindex hN)
      (whiteNoiseWickExpL2 f) = whiteNoiseWickExpL2 (oyDiffusiveNoisePullback N f) := by
  let e := oyDiffusiveNoiseReindex N
  have he : MeasurePreserving e whiteNoiseLaw whiteNoiseLaw := measurePreserving_oyDiffusiveNoiseReindex hN
  have hNorm : ‖f‖^2 = ‖oyDiffusiveNoisePullback N f‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,inner_oyDiffusiveNoisePullback hN]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (whiteNoiseWickExpL2 f) he,
    he.quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseWickExpL2 f),
    coeFn_whiteNoiseWickExpL2 (oyDiffusiveNoisePullback N f),
    he.quasiMeasurePreserving.ae_eq_comp (coeFn_whiteNoiseIntegral f),
    coeFn_whiteNoiseIntegral (oyDiffusiveNoisePullback N f)] with ω hA hB hC hD hE
  rw [hA,hB,hC]
  change whiteNoiseIntegral f (e ω) = e ω f at hD
  change Real.exp (whiteNoiseIntegral f (e ω)-‖f‖^2/2) =
    Real.exp (whiteNoiseIntegral (oyDiffusiveNoisePullback N f) ω-‖oyDiffusiveNoisePullback N f‖^2/2)
  rw [hD,hE,hNorm]
  rfl

private theorem ae_oyJumpLaw_in_simplex (k : ℕ) (s t : ℝ) :
    ∀ᵐ u ∂oyJumpLaw k s t, u ∈ oyJumpSimplex k s t :=
  Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k s t).measurableSet) _

private theorem integrable_oyWickFamily (T : NoiseTests → NoiseTests) (hT : Continuous T)
    (hNorm : ∀ f, ‖T f‖^2 = ‖f‖^2) (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    Integrable (fun u ↦ whiteNoiseWickExpL2 (T (oyWickPathTest β base k (oyPathTimes s t u))))
      (oyJumpLaw k s t) := by
  have := isProbabilityMeasure_oyJumpLaw k hst
  have hc := hT.comp ((continuous_oyWickPathTest β base k).comp (continuous_oyPathTimes (k := k) s t))
  refine integrable_whiteNoiseWickExpL2_comp hc.stronglyMeasurable
    (C := √((t-s)*β^2)) ((ae_oyJumpLaw_in_simplex k s t).mono fun u hu ↦ ?_)
  have h := norm_sq_oyWickPathTest β base k (s := s) (t := t) hs (u := oyPathTimes s t u)
    (oyPathTimes_mem_lineEnsembleJumpTimes hst hu)
  rw [← h,← hNorm,Real.sqrt_sq (norm_nonneg _)]

/-- The normalized finite Brownian partition after the common white-noise
rescaling, keeping the underlying path simplex unchanged. -/
@[expose] noncomputable def oyRescaledWickPartitionL2 (N : ℕ) (β : ℝ) (base k : ℕ) (s t : ℝ) :
    Lp ℝ 2 whiteNoiseLaw :=
  ∫ u, whiteNoiseWickExpL2 (oyDiffusiveNoisePullback N
    (oyWickPathTest β base k (oyPathTimes s t u))) ∂oyJumpLaw k s t

private theorem integrable_oyRescaledWickFamily {N : ℕ} (hN : 0 < N) (β : ℝ) (base k : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    Integrable (fun u ↦ whiteNoiseWickExpL2 (oyDiffusiveNoisePullback N
      (oyWickPathTest β base k (oyPathTimes s t u)))) (oyJumpLaw k s t) :=
  integrable_oyWickFamily (oyDiffusiveNoisePullback N) (continuous_oyDiffusiveNoisePullback hN)
    (fun f ↦ by rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      inner_oyDiffusiveNoisePullback hN]) β base k hs hst

/-- This rescaling is exactly the reindexing of the original Wick partition. -/
theorem oyRescaledWickPartitionL2_eq_compMeasurePreserving {N : ℕ} (hN : 0 < N)
    (β : ℝ) (base k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    oyRescaledWickPartitionL2 N β base k s t =
      Lp.compMeasurePreserving (oyDiffusiveNoiseReindex N) (measurePreserving_oyDiffusiveNoiseReindex hN)
        (oyWickPartitionL2 β base k s t) := by
  let L : Lp ℝ 2 whiteNoiseLaw →L[ℝ] Lp ℝ 2 whiteNoiseLaw :=
    (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_oyDiffusiveNoiseReindex hN)).toContinuousLinearMap
  change _ = L (oyWickPartitionL2 β base k s t)
  unfold oyRescaledWickPartitionL2 oyWickPartitionL2
  have hI : Integrable (fun u ↦ whiteNoiseWickExpL2 (oyWickPathTest β base k (oyPathTimes s t u)))
      (oyJumpLaw k s t) := integrable_oyWickFamily id continuous_id (fun _ ↦ rfl) β base k hs hst
  rw [← L.integral_comp_comm hI]
  exact integral_congr_ae (ae_of_all _ fun u ↦ (compMeasurePreserving_oyDiffusiveWickExp hN _).symm)

/-- In the rescaled noise, the original Brownian partition divided by its
annealed mean agrees with the Wick mixture at every fixed endpoint pair. -/
theorem ae_oyRescaledWickPartitionL2_eq_normalized {N : ℕ} (hN : 0 < N)
    (β : ℝ) (base k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ⇑(oyRescaledWickPartitionL2 N β base k s t) =ᵐ[whiteNoiseLaw] fun ω ↦
      oyPartition β (oyBrownianLines (oyWhiteNoiseSample (oyDiffusiveNoiseReindex N ω))) base k s t /
        (Real.exp ((t-s)*β^2/2)*((t-s)^k/(k.factorial:ℝ))) := by
  let he := measurePreserving_oyDiffusiveNoiseReindex hN
  rw [oyRescaledWickPartitionL2_eq_compMeasurePreserving hN β base k hs hst]
  exact (Lp.coeFn_compMeasurePreserving _ he).trans
    (he.quasiMeasurePreserving.ae_eq_comp (ae_oyWickPartitionL2_eq_normalized β base k hs hst))

theorem orderedWienerCoefficient_oyRescaledWickPartitionL2 {N : ℕ} (hN : 0 < N)
    (β : ℝ) (base k r : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    orderedWienerCoefficient r (oyRescaledWickPartitionL2 N β base k s t) =
      ∫ u, orderedWickTest (oyDiffusiveNoisePullback N
        (oyWickPathTest β base k (oyPathTimes s t u))) r ∂oyJumpLaw k s t :=
  orderedWienerCoefficient_integral_whiteNoiseWickExpL2
    (integrable_oyRescaledWickFamily hN β base k hs hst) r

/-- The indicator of an occupied cell after the affine transformation,
including both the inverse temperature and the noise intensity. -/
@[expose] noncomputable def oyRescaledPathIndicator (N : ℕ) (β : ℝ) (base k : ℕ) (s t : ℝ)
    (u : Fin k → ℝ) (z : ℝ × ℝ) : ℝ :=
  oyDiffusiveTemperature N * oyWickPathIndicator β base k s t (u,oyDiffusivePoint N z)

theorem measurable_oyRescaledPathIndicator (N : ℕ) (β : ℝ) (base k : ℕ) (s t : ℝ) :
    Measurable (Function.uncurry (oyRescaledPathIndicator N β base k s t)) :=
  ((measurable_oyWickPathIndicator β base k s t).comp
    (measurable_fst.prodMk ((measurable_oyDiffusivePoint N).comp measurable_snd))).const_mul _

private theorem ae_oyRescaledPathTest_eq_indicator {N : ℕ} (hN : 0 < N)
    (β : ℝ) (base k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {u : Fin k → ℝ} (hu : u ∈ oyJumpSimplex k s t) :
    ⇑(oyDiffusiveNoisePullback N (oyWickPathTest β base k (oyPathTimes s t u))) =ᵐ[
      (volume : Measure (ℝ × ℝ))] oyRescaledPathIndicator N β base k s t u := by
  have hQP : QuasiMeasurePreserving (oyDiffusivePoint N) (volume : Measure (ℝ × ℝ)) volume :=
    ⟨(measurable_oyDiffusivePoint N).aemeasurable,
      by rw [map_volume_oyDiffusivePoint hN]; exact Measure.smul_absolutelyContinuous⟩
  filter_upwards [coeFn_oyDiffusiveNoisePullback N (oyWickPathTest β base k (oyPathTimes s t u)),
    hQP.ae_eq_comp (ae_oyWickPathTest_eq_indicator β base k hs hst hu)] with z h₀ h₁
  rw [h₀,Function.comp_apply,Function.comp_apply] at *
  exact congrArg (fun v : ℝ ↦ oyDiffusiveTemperature N*v) h₁

theorem measurable_orderedOccupationProduct {D : Type*} [MeasurableSpace D] (r : ℕ)
    {I : D × (ℝ × ℝ) → ℝ} (hI : Measurable I) :
    Measurable (fun q : D × (Fin r → ℝ × ℝ) ↦
      (orderedSimplex r).indicator (fun z ↦ ∏ j, I (q.1,z j)) q.2) := by
  have hm (j : Fin r) : Measurable (fun q : D × (Fin r → ℝ × ℝ) ↦ I (q.1,q.2 j)) := by
    exact hI.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hS : MeasurableSet (Prod.snd ⁻¹' orderedSimplex r : Set (D × (Fin r → ℝ × ℝ))) :=
    (measurableSet_orderedSimplex r).preimage measurable_snd
  have hP := (Finset.measurable_prod Finset.univ (fun j _ ↦ hm j)).indicator hS
  convert hP using 1
  funext q
  by_cases hq : q.2 ∈ orderedSimplex r
  · rw [indicator_of_mem hq,indicator_of_mem (show q ∈ _ from hq)]
  · rw [indicator_of_notMem hq,indicator_of_notMem (show q ∉ _ from hq)]

/-- At every fixed order the actual rescaled coefficient is the mean of the
occupation indicator products, with support on the ordered time simplex. -/
theorem ae_orderedWienerCoefficient_oyRescaledWickPartitionL2 {N : ℕ} (hN : 0 < N)
    (β : ℝ) (base k r : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ⇑(orderedWienerCoefficient r (oyRescaledWickPartitionL2 N β base k s t)).val =ᵐ[
      (volume : Measure (Fin r → ℝ × ℝ))] fun z ↦
      ∫ u, (orderedSimplex r).indicator
        (fun z' ↦ ∏ j, oyRescaledPathIndicator N β base k s t u (z' j)) z ∂oyJumpLaw k s t := by
  have := isProbabilityMeasure_oyJumpLaw k hst
  let P (u : Fin k → ℝ) := oyDiffusiveNoisePullback N (oyWickPathTest β base k (oyPathTimes s t u))
  let A (u : Fin k → ℝ) := orderedWickTest (P u) r
  let F (u : Fin k → ℝ) := (A u).val
  let H (q : (Fin k → ℝ) × (Fin r → ℝ × ℝ)) :=
    (orderedSimplex r).indicator (fun z ↦ ∏ j, oyRescaledPathIndicator N β base k s t q.1 (z j)) q.2
  have hF0 : Integrable A (oyJumpLaw k s t) := by
    refine (((orderedWienerCoefficient r).integrable_comp
      (integrable_oyRescaledWickFamily hN β base k hs hst))).congr ?_
    exact ae_of_all _ fun u ↦ orderedWienerCoefficient_whiteNoiseWickExpL2 r (P u)
  have hF : Integrable F (oyJumpLaw k s t) := (OrderedWienerTests r).subtypeL.integrable_comp hF0
  have hH : Measurable H := measurable_orderedOccupationProduct r
    (I := Function.uncurry (oyRescaledPathIndicator N β base k s t))
    (measurable_oyRescaledPathIndicator N β base k s t)
  have hFH (u : Fin k → ℝ) (hu : u ∈ oyJumpSimplex k s t) :
      ⇑(F u) =ᵐ[(volume : Measure (Fin r → ℝ × ℝ))] fun z ↦ H (u,z) := by
    refine (coeFn_orderedWickTest (P u) r).trans ?_
    have hPI := Measure.ae_eq_pi (μ := fun _ : Fin r ↦ (volume : Measure (ℝ × ℝ)))
      (fun _ ↦ ae_oyRescaledPathTest_eq_indicator hN β base k hs hst hu)
    filter_upwards [hPI] with z hz
    by_cases hm : z ∈ orderedSimplex r
    · simp only [H,indicator_of_mem hm]
      exact Finset.prod_congr rfl fun j _ ↦ congrFun hz j
    · simp [H,hm]
  have cP : Continuous P := (continuous_oyDiffusiveNoisePullback hN).comp
    ((continuous_oyWickPathTest β base k).comp (continuous_oyPathTimes s t))
  have cA : Continuous A := by
    have hEq : A = fun u ↦ orderedWienerCoefficient r (whiteNoiseWickExpL2 (P u)) :=
      funext fun _ ↦ (orderedWienerCoefficient_whiteNoiseWickExpL2 r _).symm
    rw [hEq]
    exact (orderedWienerCoefficient r).continuous.comp (continuous_whiteNoiseWickExpL2.comp cP)
  have cF : Continuous F := (OrderedWienerTests r).subtypeL.continuous.comp cA
  obtain ⟨G,hG,hGF⟩ := exists_measurable_version_of_stronglyMeasurable_L2 cF.stronglyMeasurable
  have hEq : ∀ᵐ z ∂(volume : Measure (Fin r → ℝ × ℝ)), ∀ᵐ u ∂oyJumpLaw k s t,
      G (u,z) = H (u,z) := by
    apply (Measure.ae_ae_comm (p := fun u z ↦ G (u,z) = H (u,z))
      (measurableSet_eq_fun hG hH)).mp
    exact (ae_oyJumpLaw_in_simplex k s t).mono fun u hu ↦ (hGF u).trans (hFH u hu)
  rw [orderedWienerCoefficient_oyRescaledWickPartitionL2 hN β base k r hs hst]
  change ⇑((OrderedWienerTests r).subtypeL (∫ u, A u ∂oyJumpLaw k s t)) =ᵐ[_] _
  rw [← (OrderedWienerTests r).subtypeL.integral_comp_comm hF0]
  exact (coeFn_integral_L2_eq_integral_pointwise hG hGF hF).trans
    (hEq.mono fun z hz ↦ integral_congr_ae hz)

end HalfSpaceKPZ.Polymer
