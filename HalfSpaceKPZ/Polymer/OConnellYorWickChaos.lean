module

public import HalfSpaceKPZ.Polymer.OConnellYorStripNoise
public import HalfSpaceKPZ.Probability.WickBridgeAverage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Wiener coefficients of the annealed-normalized Brownian polymer -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

/-- The uniform probability law of the ordered jump times. -/
@[expose] noncomputable def oyJumpLaw (k : ℕ) (s t : ℝ) : Measure (Fin k → ℝ) :=
  (volume (oyJumpSimplex k s t))⁻¹ • volume.restrict (oyJumpSimplex k s t)

theorem isProbabilityMeasure_oyJumpLaw (k : ℕ) {s t : ℝ} (hst : s < t) :
    IsProbabilityMeasure (oyJumpLaw k s t) := by
  have hV : 0 < (volume : Measure (Fin k → ℝ)).real (oyJumpSimplex k s t) := by
    rw [volumeReal_oyJumpSimplex k hst.le]
    positivity
  have ht : volume (oyJumpSimplex k s t) ≠ ∞ := by
    intro he
    simp [measureReal_def,he] at hV
  have h₀ : volume (oyJumpSimplex k s t) ≠ 0 := by
    intro he
    simp [measureReal_def,he] at hV
  refine ⟨?_⟩
  rw [oyJumpLaw,smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel h₀ ht]

private theorem ae_oyJumpLaw_mem (k : ℕ) (s t : ℝ) :
    ∀ᵐ u ∂oyJumpLaw k s t, u ∈ oyJumpSimplex k s t := by
  exact Measure.ae_smul_measure (ae_restrict_mem (isOpen_oyJumpSimplex k s t).measurableSet) _

/-- The spacetime test for the Gaussian weight of a path, using the
primitive difference on each of its occupied line strips. -/
@[expose] noncomputable def oyWickPathTest (β : ℝ) (base k : ℕ)
    (u : Fin (k+2) → ℝ) : NoiseTests :=
  β • ∑ j : Fin (k+1),
    (oyStripIncrementTest (base+(k-j.val)) 0 (u j.succ)-
      oyStripIncrementTest (base+(k-j.val)) 0 (u j.castSucc))

theorem continuous_oyWickPathTest (β : ℝ) (base k : ℕ) : Continuous (oyWickPathTest β base k) := by
  apply Continuous.const_smul _ β
  exact continuous_finsetSum _ fun j _ ↦
    ((continuous_oyStripPrimitive (base+(k-j.val))).comp (continuous_apply j.succ)).sub
      ((continuous_oyStripPrimitive (base+(k-j.val))).comp (continuous_apply j.castSucc))

theorem norm_sq_oyWickPathTest (β : ℝ) (base k : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    {u : Fin (k+2) → ℝ} (hu : u ∈ lineEnsembleJumpTimes k s t) :
    ‖oyWickPathTest β base k u‖ ^ 2 = (t-s)*β^2 := by
  let j₀ (j : Fin (k+1)) := base+(k-j.val)
  let T (j : Fin (k+1)) := oyStripIncrementTest (j₀ j) (u j.castSucc) (u j.succ)
  have hJ : Function.Injective j₀ := by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    dsimp only [j₀] at h
    omega
  have hOrder (j : Fin (k+1)) : u j.castSucc ≤ u j.succ := hu.1 j.castSucc_le_succ
  have hU (j : Fin (k+2)) : 0 ≤ u j := hs.trans (hu.2.1 ▸ hu.1 (Fin.zero_le _))
  have hT (j : Fin (k+1)) :
      oyStripIncrementTest (j₀ j) 0 (u j.succ)-oyStripIncrementTest (j₀ j) 0 (u j.castSucc) = T j :=
    oyStripIncrementTest_sub (j₀ j) (hU _) (hOrder j)
  have hNorm : ‖∑ j, T j‖ ^ 2 = ∑ j : Fin (k+1), (u j.succ-u j.castSucc) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum,Finset.sum_eq_single i]
    · dsimp only [T]
      rw [inner_oyStripIncrementTest_same,min_self,max_self,
        max_eq_right (sub_nonneg.mpr (hOrder i))]
    · exact fun j _ hij ↦ inner_oyStripIncrementTest_of_ne (hJ.ne hij.symm) _ _ _ _
    · simp
  have hTel : (∑ j : Fin (k+1), (u j.succ-u j.castSucc)) = t-s := by
    have h₁ := Fin.sum_univ_succ u
    have h₂ := Fin.sum_univ_castSucc u
    rw [hu.2.1] at h₁
    rw [hu.2.2] at h₂
    rw [Finset.sum_sub_distrib]
    linarith
  change ‖β • ∑ j, (oyStripIncrementTest (j₀ j) 0 (u j.succ)-
      oyStripIncrementTest (j₀ j) 0 (u j.castSucc))‖^2 = _
  simp_rw [hT]
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hNorm,hTel,mul_comm]

private theorem ae_whiteNoiseIntegral_oyWickPathTest (β : ℝ) (base k : ℕ)
    {s t : ℝ} (hs : 0 ≤ s) {u : Fin (k+2) → ℝ} (hu : u ∈ lineEnsembleJumpTimes k s t) :
    ⇑(whiteNoiseIntegral (oyWickPathTest β base k u)) =ᵐ[whiteNoiseLaw]
      fun ω ↦ β*lineEnsemblePathWeight (oyBrownianLines (oyWhiteNoiseSample ω)) base k u := by
  let j₀ (j : Fin (k+1)) := base+(k-j.val)
  let G (j : Fin (k+1)) := oyStripIncrementTest (j₀ j) 0 (u j.succ)-
    oyStripIncrementTest (j₀ j) 0 (u j.castSucc)
  have hU (j : Fin (k+2)) : 0 ≤ u j := hs.trans (hu.2.1 ▸ hu.1 (Fin.zero_le _))
  have hE (j : Fin (k+1)) : ⇑(whiteNoiseIntegral (G j)) =ᵐ[whiteNoiseLaw]
      fun ω ↦ oyBrownianLines (oyWhiteNoiseSample ω) (j₀ j) (u j.succ)-
        oyBrownianLines (oyWhiteNoiseSample ω) (j₀ j) (u j.castSucc) := by
    have hOrder : u j.castSucc ≤ u j.succ := hu.1 j.castSucc_le_succ
    have hEq : G j = oyStripIncrementTest (j₀ j) (u j.castSucc) (u j.succ) :=
      oyStripIncrementTest_sub (j₀ j) (hU _) hOrder
    rw [hEq]
    exact (ae_oyWhiteNoiseSample_increment (j₀ j) (hU _) hOrder).symm
  change ⇑(whiteNoiseIntegral (β • ∑ j, G j)) =ᵐ[whiteNoiseLaw] _
  rw [map_smul,map_sum]
  filter_upwards [Lp.coeFn_smul β (∑ j, whiteNoiseIntegral (G j)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ whiteNoiseIntegral (G j)),
    ae_all_iff.mpr hE] with ω hβ hsum hω
  rw [hβ,Pi.smul_apply,smul_eq_mul,hsum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hω j

/-- The normalized Brownian partition in the common white-noise `L²`. -/
@[expose] noncomputable def oyWickPartitionL2 (β : ℝ) (base k : ℕ) (s t : ℝ) : Lp ℝ 2 whiteNoiseLaw :=
  ∫ u, whiteNoiseWickExpL2 (oyWickPathTest β base k (oyPathTimes s t u)) ∂oyJumpLaw k s t

theorem integrable_oyWickMixture (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    Integrable (fun u ↦ whiteNoiseWickExpL2 (oyWickPathTest β base k (oyPathTimes s t u)))
      (oyJumpLaw k s t) := by
  have := isProbabilityMeasure_oyJumpLaw k hst
  have hC := (continuous_oyWickPathTest β base k).comp (continuous_oyPathTimes (k := k) s t)
  refine integrable_whiteNoiseWickExpL2_comp hC.stronglyMeasurable
    (C := √((t-s)*β^2)) ((ae_oyJumpLaw_mem k s t).mono fun u hu ↦ ?_)
  rw [← norm_sq_oyWickPathTest β base k (s := s) (t := t) hs (u := oyPathTimes s t u)
    (oyPathTimes_mem_lineEnsembleJumpTimes hst hu),Real.sqrt_sq (norm_nonneg _)]

/-- Every Wiener coefficient is the average of the ordered tensor test
of the Brownian polymer path. -/
theorem orderedWienerCoefficient_oyWickPartitionL2 (β : ℝ) (base k n : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    orderedWienerCoefficient n (oyWickPartitionL2 β base k s t) =
      ∫ u, orderedWickTest (oyWickPathTest β base k (oyPathTimes s t u)) n ∂oyJumpLaw k s t :=
  orderedWienerCoefficient_integral_whiteNoiseWickExpL2 (integrable_oyWickMixture β base k hs hst) n

/-- The first chaos coefficient in the original spacetime test space is the
mean Brownian path test under the uniform jump law. -/
theorem firstWienerCoefficient_oyWickPartitionL2 (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    whiteNoiseIntegral.toContinuousLinearMap.adjoint (oyWickPartitionL2 β base k s t) =
      ∫ u, oyWickPathTest β base k (oyPathTimes s t u) ∂oyJumpLaw k s t := by
  have hF (f : NoiseTests) :
      whiteNoiseIntegral.toContinuousLinearMap.adjoint (whiteNoiseWickExpL2 f) = f := by
    apply ext_inner_right ℝ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪whiteNoiseWickExpL2 f,whiteNoiseIntegral g⟫_ℝ = _
    calc
      _ = ∫ ω, whiteNoiseWickExp f ω * whiteNoiseIntegral g ω ∂whiteNoiseLaw := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [coeFn_whiteNoiseWickExpL2 f] with ω hω
        simp [hω,mul_comm]
      _ = ∫ ω, whiteNoiseIntegral g ω ∂whiteNoiseWickTilt f :=
        (integral_whiteNoiseWickTilt f _).symm
      _ = _ := by rw [(hasLaw_whiteNoiseIntegral_whiteNoiseWickTilt f g).integral_eq,
        integral_id_gaussianReal]
  unfold oyWickPartitionL2
  rw [← whiteNoiseIntegral.toContinuousLinearMap.adjoint.integral_comp_comm
    (integrable_oyWickMixture β base k hs hst)]
  exact integral_congr_ae (ae_of_all _ fun u ↦ hF _)

private theorem measurable_oyWhiteNoisePathWeight (base k : ℕ) (s t : ℝ) :
    Measurable (fun p : (Fin k → ℝ) × (NoiseTests → ℝ) ↦
      lineEnsemblePathWeight (oyBrownianLines (oyWhiteNoiseSample p.2)) base k (oyPathTimes s t p.1)) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun u ω ↦ lineEnsemblePathWeight (oyBrownianLines (oyWhiteNoiseSample ω)) base k (oyPathTimes s t u))
    ?_ ?_
  · intro ω
    have h : Continuous (fun u : Fin k → ℝ ↦
        (oyBrownianLines (oyWhiteNoiseSample ω),oyPathTimes s t u)) :=
      continuous_const.prodMk (continuous_oyPathTimes s t)
    exact (continuous_lineEnsemblePathWeight base k).comp h
  · intro u
    let A (j : Fin (k+1)) (ω : NoiseTests → ℝ) :=
      oyBrownianLines (oyWhiteNoiseSample ω) (base+(k-j.val)) (oyPathTimes s t u j.succ) -
        oyBrownianLines (oyWhiteNoiseSample ω) (base+(k-j.val)) (oyPathTimes s t u j.castSucc)
    have hA (j : Fin (k+1)) : Measurable (A j) := by
      have h := measurable_twoSidedBrownianPath.comp
        ((measurable_pi_apply (base+(k-j.val))).comp measurable_oyWhiteNoiseSample)
      exact ((ContinuousMap.measurable_eval _).comp h).sub
        ((ContinuousMap.measurable_eval _).comp h)
    change Measurable (fun ω ↦ ∑ j, A j ω)
    exact Finset.measurable_sum Finset.univ fun j _ ↦ hA j

/-- On the same white-noise realization, the Wick mixture agrees almost
surely with the O'Connell–Yor partition divided by its exact first moment. -/
theorem ae_oyWickPartitionL2_eq_normalized (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    ⇑(oyWickPartitionL2 β base k s t) =ᵐ[whiteNoiseLaw] fun ω ↦
      oyPartition β (oyBrownianLines (oyWhiteNoiseSample ω)) base k s t /
        (Real.exp ((t-s)*β^2/2)*((t-s)^k/(k.factorial:ℝ))) := by
  have := isProbabilityMeasure_oyJumpLaw k hst
  let P := oyWickPathTest β base k ∘ oyPathTimes (k := k) s t
  let F (u : Fin k → ℝ) := whiteNoiseWickExpL2 (P u)
  let H (p : (Fin k → ℝ) × (NoiseTests → ℝ)) :=
    Real.exp (β*lineEnsemblePathWeight (oyBrownianLines (oyWhiteNoiseSample p.2)) base k
      (oyPathTimes s t p.1) - (t-s)*β^2/2)
  have hF : StronglyMeasurable F := (continuous_whiteNoiseWickExpL2.comp
    ((continuous_oyWickPathTest β base k).comp (continuous_oyPathTimes s t))).stronglyMeasurable
  have hH : Measurable H := (((measurable_oyWhiteNoisePathWeight base k s t).const_mul β).sub_const _).exp
  obtain ⟨G,hG,hGF⟩ := exists_measurable_version_of_stronglyMeasurable_L2 hF
  have hEq (u : Fin k → ℝ) (hu : u ∈ oyJumpSimplex k s t) :
      (fun ω ↦ G (u,ω)) =ᵐ[whiteNoiseLaw] fun ω ↦ H (u,ω) := by
    have hTimes := oyPathTimes_mem_lineEnsembleJumpTimes hst hu
    refine ((hGF u).trans (coeFn_whiteNoiseWickExpL2 (P u))).trans ?_
    filter_upwards [ae_whiteNoiseIntegral_oyWickPathTest β base k (s := s) (t := t) hs
      (u := oyPathTimes s t u) hTimes] with ω hω
    change Real.exp (whiteNoiseIntegral (P u) ω-‖P u‖^2/2) = H (u,ω)
    rw [show whiteNoiseIntegral (P u) ω = _ from hω,
      show ‖P u‖^2 = _ from norm_sq_oyWickPathTest β base k (s := s) (t := t) hs
        (u := oyPathTimes s t u) hTimes]
  have hEq' : ∀ᵐ ω ∂whiteNoiseLaw, ∀ᵐ u ∂oyJumpLaw k s t, G (u,ω) = H (u,ω) :=
    (Measure.ae_ae_comm (p := fun u ω ↦ G (u,ω) = H (u,ω)) (measurableSet_eq_fun hG hH)).mp
      ((ae_oyJumpLaw_mem k s t).mono fun u hu ↦ hEq u hu)
  refine (coeFn_integral_L2_eq_integral_pointwise hG hGF
    (integrable_oyWickMixture β base k hs hst)).trans ?_
  filter_upwards [hEq'] with ω hω
  change (∫ u, G (u,ω) ∂oyJumpLaw k s t) = _
  rw [integral_congr_ae hω,oyJumpLaw,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change (volume.real (oyJumpSimplex k s t))⁻¹ * (∫ u in oyJumpSimplex k s t,
    Real.exp (β*lineEnsemblePathWeight (oyBrownianLines (oyWhiteNoiseSample ω)) base k
      (oyPathTimes s t u) - (t-s)*β^2/2)) = _
  simp_rw [Real.exp_sub,div_eq_mul_inv]
  rw [integral_mul_const,volumeReal_oyJumpSimplex k hst.le,oyPartition,mul_inv]
  ring

/-- The exact Wiener chaos expansion of the normalized finite Brownian
partition on its common white-noise realization. -/
theorem tsum_orderedWienerIntegral_oyWickPartitionL2 (β : ℝ) (base k : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) :
    (∑' n, orderedWienerIntegral n
      (∫ u, orderedWickTest (oyWickPathTest β base k (oyPathTimes s t u)) n ∂oyJumpLaw k s t)) =
      oyWickPartitionL2 β base k s t := by
  have := isProbabilityMeasure_oyJumpLaw k hst
  have hC := (continuous_oyWickPathTest β base k).comp (continuous_oyPathTimes (k := k) s t)
  refine tsum_orderedWienerIntegral_integral_orderedWickTest hC.stronglyMeasurable
    (C := √((t-s)*β^2)) ((ae_oyJumpLaw_mem k s t).mono fun u hu ↦ ?_)
  rw [← norm_sq_oyWickPathTest β base k (s := s) (t := t) hs (u := oyPathTimes s t u)
    (oyPathTimes_mem_lineEnsembleJumpTimes hst hu),Real.sqrt_sq (norm_nonneg _)]

end HalfSpaceKPZ.Polymer
