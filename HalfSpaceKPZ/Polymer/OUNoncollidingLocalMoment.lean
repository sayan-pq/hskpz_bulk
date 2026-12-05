module

public import HalfSpaceKPZ.Polymer.OUNoncollidingPairBound

/-! # The uniform leading coefficient of the local absolute moment -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem lintegral_initial_normalizedAbsJump_le {n : ℕ} (F : OUCoordinateObservable n)
    {q : ℕ} (hq : q ≠ 0) {d : ℝ} (hd : 0 < d) (hD : d ≤ 1)
    (r : ℕ → Ioo (0:ℝ) 1) (hr : (r 0 : ℝ) = ouIncrementCorrelation d) :
    (∫⁻ ω, ENNReal.ofReal (|(F.observe (ω 0)-F.observe (ω 1)) /
        ouIncrementScale d|^q) ∂noncollidingOUChain (n+1) r) ≤
      ENNReal.ofReal ((∫ p, ouGaussianWeightedObservableAbsJumpPower F q d p
        ∂((ouStandardGaussianConfig (n+1)).prod (ouStandardGaussianConfig (n+1)))) /
        (ouStationaryNormalizer (n+1) * ∏ i : Fin (n+1), (r 0:ℝ)^i.val)) := by
  let X := Fin (n+1) → ℝ
  let γ := ouStandardGaussianConfig (n+1)
  let v := ouIncrementScale d
  let f (p : X × X) := ENNReal.ofReal (|(F.observe p.1-F.observe p.2)/v|^q)
  have mf : Measurable f :=
    ((((F.measurable.comp measurable_fst).sub
      (F.measurable.comp measurable_snd)).div_const v).norm.pow_const q).ennreal_ofReal
  have hv₂ : (r 0:ℝ)^2+v^2=1 := hr ▸ ouIncrementCorrelation_sq_add_scale_sq d
  have hF (x y : X) (σ : Equiv.Perm (Fin (n+1))) : f (x,y ∘ σ) = f (x,y) := by
    simp only [f,F.permutation]
  have h := lintegral_noncollidingOUChain_initialPair_le_gaussian r v (ouIncrementScale_pos hd) hv₂ f mf hF
  have he (x z : X) :
      f (x,fun i ↦ (r 0:ℝ)*x i+v*z i) *
          ENNReal.ofReal |ouVandermondeDet x*ouVandermondeDet (fun i ↦ (r 0:ℝ)*x i+v*z i)| =
        ENNReal.ofReal (ouGaussianWeightedObservableAbsJumpPower F q d (x,z)) := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ |(F.observe x -
          F.observe (fun i ↦ (r 0:ℝ)*x i+v*z i))/v|^q by positivity)]
    have hf : (fun i ↦ (r 0:ℝ)*x i+v*z i) = ouIncrementConfiguration d x z := by
      funext i
      rw [hr]
      exact ouIncrement_affine_eq d x z i
    rw [hf,ouGaussianWeightedObservableAbsJumpPower,ouNormalizedObservableIncrement]
    congr 1
    rw [abs_div,abs_div,abs_sub_comm (F.observe x),mul_comm]
  simp_rw [he] at h
  have hI := integrable_ouGaussianWeightedObservableAbsJumpPower F hq hd hD
  have hA : 0 ≤ᵐ[γ.prod γ] ouGaussianWeightedObservableAbsJumpPower F q d :=
    Eventually.of_forall fun p ↦ by unfold ouGaussianWeightedObservableAbsJumpPower; positivity
  have hProd := lintegral_prod (fun p ↦ ENNReal.ofReal (ouGaussianWeightedObservableAbsJumpPower F q d p))
    hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [← hProd, ← ofReal_integral_eq_lintegral_ofReal hI hA] at h
  have hDen : 0 ≤ (ouStationaryNormalizer (n+1) * ∏ i : Fin (n+1), (r 0:ℝ)^i.val)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (ouStationaryNormalizer_pos _).le
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (r 0).2.1.le _))
  rw [← ENNReal.ofReal_mul hDen, ← div_eq_inv_mul] at h
  exact h

/-- The infinitesimal OU observable increment has an eventual bound independent
of rank. The admissible small-step neighborhood may depend on the rank. -/
theorem eventually_noncollidingOUChain_observable_local_absMoment {n : ℕ}
    (F : OUCoordinateObservable n) {q : ℕ} (hq : q ≠ 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ),
      ∀ r : ℕ → Ioo (0:ℝ) 1, (r 0:ℝ) = ouIncrementCorrelation d →
      Integrable (fun ω ↦ |F.observe (ω 0)-F.observe (ω 1)|^q)
        (noncollidingOUChain (n+1) r) ∧
      (∫ ω, |F.observe (ω 0)-F.observe (ω 1)|^q
        ∂noncollidingOUChain (n+1) r) ≤
        ((∫ z : ℝ, |z|^q ∂gaussianReal 0 1)+1)*(ouIncrementScale d)^q := by
  let Γ := ouStandardGaussianConfig (n+1)
  let Z := ouStationaryNormalizer (n+1)
  let R (d : ℝ) := ∏ i : Fin (n+1), (ouIncrementCorrelation d)^i.val
  let C := ∫ z : ℝ, |z|^q ∂gaussianReal 0 1
  let A (d : ℝ) := ∫ p, ouGaussianWeightedObservableAbsJumpPower F q d p ∂(Γ.prod Γ)
  have hZ : 0 < Z := ouStationaryNormalizer_pos _
  have hC : 0 ≤ C := integral_nonneg (fun _ ↦ by positivity)
  have hR : Tendsto R (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have he : Continuous ouIncrementCorrelation := by
      unfold ouIncrementCorrelation
      exact (continuous_const.sub (continuous_id.pow 2)).div
        (continuous_const.add (continuous_id.pow 2)) (fun x ↦ by positivity)
    have h : Continuous R := continuous_finsetProd _ fun i _ ↦ he.pow _
    simpa [R,ouIncrementCorrelation] using
      h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 (Z*C)) := by
    rw [show Z = ∫ x, (ouVandermondeDet x)^2 ∂Γ from ouStationaryNormalizer_eq_integral_vandermonde _]
    exact tendsto_integral_ouGaussianWeightedObservableAbsJumpPower F hq
  have hAR : Tendsto (fun d ↦ A d/(Z*R d)) (𝓝[>] (0:ℝ)) (𝓝 C) := by
    have he : Z*C/(Z*1) = C := by field_simp
    rw [← he]
    exact hA.div (tendsto_const_nhds.mul hR) (by simpa using hZ.ne')
  have hp : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  have hD : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ 1 := by
    have he : ∀ᶠ d in 𝓝 (0:ℝ), d < 1 := Iio_mem_nhds (by norm_num)
    exact (he.filter_mono nhdsWithin_le_nhds).mono fun d hd ↦ hd.le
  filter_upwards [hp,hD,hAR.eventually_lt_const (lt_add_one C)] with d hd hd₁ hB r hr
  let v := ouIncrementScale d
  let Δ (ω : ℕ → Fin (n+1) → ℝ) := F.observe (ω 0)-F.observe (ω 1)
  have mΔ : Measurable Δ :=
    (F.measurable.comp (measurable_pi_apply 0)).sub
      (F.measurable.comp (measurable_pi_apply 1))
  let P := noncollidingOUChain (n+1) r
  have hBound := lintegral_initial_normalizedAbsJump_le F hq hd hd₁ r hr
  simp_rw [hr] at hBound
  have hQ : (∫⁻ ω, ENNReal.ofReal (|Δ ω/v|^q) ∂P) ≤ ENNReal.ofReal (C+1) :=
    hBound.trans (ENNReal.ofReal_le_ofReal hB.le)
  have hInt : Integrable (fun ω ↦ |Δ ω/v|^q) P := by
    refine ⟨((mΔ.div_const v).norm.pow_const q).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω ↦ by positivity)).2 ?_⟩
    exact hQ.trans_lt ENNReal.ofReal_lt_top
  have hIl : (∫ ω, |Δ ω/v|^q ∂P) ≤ C+1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun ω ↦ by positivity)] at hQ
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hQ
  have hv : 0 < v := ouIncrementScale_pos hd
  have he (ω) : |Δ ω|^q = v^q*|Δ ω/v|^q := by
    rw [abs_div,abs_of_pos hv,← mul_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ hv.ne']
  change Integrable (fun ω ↦ |Δ ω|^q) P ∧ (∫ ω, |Δ ω|^q ∂P) ≤ (C+1)*v^q
  simp_rw [he]
  rw [integral_const_mul,mul_comm (C+1)]
  exact ⟨hInt.const_mul _,mul_le_mul_of_nonneg_left hIl (by positivity)⟩

end HalfSpaceKPZ.Polymer
