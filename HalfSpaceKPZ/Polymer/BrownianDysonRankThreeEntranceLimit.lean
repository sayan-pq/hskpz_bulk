module

public import HalfSpaceKPZ.Polymer.BrownianDysonRankThreeEntranceBound
public import HalfSpaceKPZ.Polymer.PoissonDysonWeakLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Weak convergence to the normalized rank-three Brownian entrance -/

noncomputable section
public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

/-- The zero-row entrance density is Borel. -/
theorem measurable_brownianDysonRankThreeEntranceDensity (T : ℝ≥0) :
    Measurable (brownianDysonRankThreeEntranceDensity T) := by
  have hSet : MeasurableSet {y : Fin 3 → ℝ | StrictMono y} := by
    have he : {y : Fin 3 → ℝ | StrictMono y} = ⋂ i : Fin 2, {y | y i.castSucc < y i.succ} := by
      ext y
      simp only [mem_ofPred_eq,mem_iInter,Fin.strictMono_iff_lt_succ]
    rw [he]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  unfold brownianDysonRankThreeEntranceDensity
  apply Measurable.ite hSet _ measurable_const
  simp_rw [det_vandermonde_three]
  apply Measurable.ennreal_ofReal
  apply Measurable.mul
  · exact (((((measurable_pi_apply (1:Fin 3)).sub (measurable_pi_apply 0)).mul
        ((measurable_pi_apply (2:Fin 3)).sub (measurable_pi_apply 0))).mul
        ((measurable_pi_apply (2:Fin 3)).sub (measurable_pi_apply 1))).pow_const 2).div_const _
  · exact Finset.measurable_prod _ fun i _ ↦ (continuous_heatKernel T).measurable.comp (measurable_pi_apply i)

private theorem measurable_brownianDysonDensity_rankThreeStart (T : ℝ≥0) (ε : ℝ) :
    Measurable (brownianDysonDensity T (brownianDysonRankThreeStart ε)) :=
  (measurable_brownianDysonDensity T).comp (measurable_const.prodMk measurable_id)

/-- The zero-row density has mass one by domination of the strict-start law. -/
theorem lintegral_brownianDysonRankThreeEntranceDensity {T : ℝ≥0} (hT : 0 < T) :
    (∫⁻ y, brownianDysonRankThreeEntranceDensity T y) = 1 := by
  have hnonneg : 0 ≤ᵐ[volume] brownianDysonRankThreeEntranceEnvelope T :=
    ae_of_all _ fun y ↦ by unfold brownianDysonRankThreeEntranceEnvelope; positivity
  have hfin : (∫⁻ y, ENNReal.ofReal (brownianDysonRankThreeEntranceEnvelope T y)) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal hnonneg).mp
      (integrable_brownianDysonRankThreeEntranceEnvelope hT).hasFiniteIntegral).ne
  have hεB : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT (by norm_num)
  have hεP : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h := tendsto_lintegral_filter_of_dominated_convergence
    (μ := (volume : Measure (Fin 3 → ℝ))) (f := brownianDysonRankThreeEntranceDensity T)
    (F := fun ε : ℝ ↦ brownianDysonDensity T (brownianDysonRankThreeStart ε))
    (fun y ↦ ENNReal.ofReal (brownianDysonRankThreeEntranceEnvelope T y))
    (Eventually.of_forall (measurable_brownianDysonDensity_rankThreeStart T))
    (hεB.mono fun _ hε ↦ ae_of_all _ fun y ↦
      brownianDysonDensity_rankThreeStart_le_envelope hT hε.1 hε.2 y)
    hfin (ae_of_all _ (tendsto_brownianDysonDensity_rankThreeStart hT))
  exact (tendsto_nhds_unique (h.congr' (hεP.mono fun _ hε ↦
    lintegral_brownianDysonDensity hT (strictMono_brownianDysonRankThreeStart hε))) tendsto_const_nhds)

/-- Normalized increasing rank-three entrance law from the collapsed row. -/
@[expose] def brownianDysonRankThreeEntranceLaw {T : ℝ≥0} (hT : 0 < T) : ProbabilityMeasure (Fin 3 → ℝ) :=
  ⟨volume.withDensity (brownianDysonRankThreeEntranceDensity T),⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_brownianDysonRankThreeEntranceDensity hT]⟩⟩

private theorem brownianDysonRankThreeEntranceDensity_ne_top (T : ℝ≥0) (y : Fin 3 → ℝ) :
    brownianDysonRankThreeEntranceDensity T y ≠ ∞ := by
  unfold brownianDysonRankThreeEntranceDensity
  split_ifs <;> simp

/-- Strict-start Dyson integrals converge even for bounded measurable
tests, so the entrance limit can be used in backward grid expectations. -/
theorem tendsto_integral_brownianDysonEndpointLaw_rankThreeStart {T : ℝ≥0} (hT : 0 < T)
    (F : (Fin 3 → ℝ) → ℝ) (mF : Measurable F) (B : ℝ) (hF : ∀ y, ‖F y‖ ≤ B) :
    Tendsto (fun ε : ℝ ↦ ∫ y, F y ∂(brownianDysonEndpointLaw hT (brownianDysonRankThreeStart ε) : Measure _))
      (𝓝[>] 0) (𝓝 (∫ y, F y ∂(brownianDysonRankThreeEntranceLaw hT : Measure _))) := by
  let d (ε : ℝ) := brownianDysonDensity T (brownianDysonRankThreeStart ε)
  let d₀ := brownianDysonRankThreeEntranceDensity T
  have md (ε : ℝ) : Measurable (d ε) := measurable_brownianDysonDensity_rankThreeStart T ε
  have md₀ : Measurable d₀ := measurable_brownianDysonRankThreeEntranceDensity T
  have hNd (ε : ℝ) (y : Fin 3 → ℝ) : d ε y ≠ ∞ := by unfold d brownianDysonDensity; split_ifs <;> simp
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (∫ y, F y ∂(brownianDysonEndpointLaw hT (brownianDysonRankThreeStart ε) : Measure _)) =
        ∫ y, (d ε y).toReal * F y := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [coe_brownianDysonEndpointLaw,brownianDysonKernel_apply_of_strictMono _
      (strictMono_brownianDysonRankThreeStart hε),
      integral_withDensity_eq_integral_toReal_smul (md ε) (ae_of_all _ fun y ↦ (hNd ε y).lt_top)]
    rfl
  have he₀ : (∫ y, F y ∂(brownianDysonRankThreeEntranceLaw hT : Measure _)) =
      ∫ y, (d₀ y).toReal * F y := by
    change (∫ y, F y ∂volume.withDensity d₀) = _
    exact integral_withDensity_eq_integral_toReal_smul md₀
      (ae_of_all _ fun y ↦ (brownianDysonRankThreeEntranceDensity_ne_top T y).lt_top) (fun y ↦ F y)
  rw [he₀]
  apply (tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Fin 3 → ℝ)))
      (f := fun y ↦ (d₀ y).toReal*F y) (F := fun ε y ↦ (d ε y).toReal*F y)
      (fun y ↦ brownianDysonRankThreeEntranceEnvelope T y * B) ?_ ?_
      ((integrable_brownianDysonRankThreeEntranceEnvelope hT).mul_const _) ?_).congr'
        (Filter.EventuallyEq.symm he)
  · exact Eventually.of_forall fun ε ↦ ((md ε).ennreal_toReal.mul mF).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
    apply ae_of_all
    intro y
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg ?_ ?_ ENNReal.toReal_nonneg (le_trans (norm_nonneg _) (hF y))
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (brownianDysonDensity_rankThreeStart_le_envelope hT hε.1 hε.2 y)).trans_eq
        (ENNReal.toReal_ofReal (by unfold brownianDysonRankThreeEntranceEnvelope; positivity))
    · simpa only [Real.norm_eq_abs] using hF y
  · apply ae_of_all
    intro y
    exact ((ENNReal.continuousAt_toReal (brownianDysonRankThreeEntranceDensity_ne_top T y)).tendsto.comp
      (tendsto_brownianDysonDensity_rankThreeStart hT y)).mul_const _

end HalfSpaceKPZ.Polymer
