module

public import HalfSpaceKPZ.Polymer.GammaRowShape
public import HalfSpaceKPZ.Polymer.IndependentWalkBrownian
import HalfSpaceKPZ.Polymer.ArrayApproximation
import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-! # Brownian walk limits for gamma rows at the spatial mesh -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A gamma row of shape `sqrt N + c`. The lower bound defines all finite
rows and is inactive for all sufficiently large `N`. -/
@[expose] noncomputable def gammaRowLaw (c : ℝ) (N : ℕ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gammaMeasure (max 1 (sqrt (N : ℝ)+c)) 1)

instance (c : ℝ) (N : ℕ) : IsProbabilityMeasure (gammaRowLaw c N) := by
  unfold gammaRowLaw
  let _ : IsProbabilityMeasure (gammaMeasure (max 1 (sqrt (N : ℝ)+c)) 1) :=
    isProbabilityMeasure_gammaMeasure (zero_lt_one.trans_le (le_max_left _ _)) zero_lt_one
  infer_instance

/-- Log-weight sum with the unit centering at the diffusive spatial mesh. -/
@[expose] noncomputable def gammaRowWalk (N : ℕ) (x : ℝ≥0) (ω : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range ⌊(x : ℝ)*sqrt (N : ℝ)⌋₊, (log (ω j) - log (sqrt (N : ℝ)))

theorem measurable_gammaRowWalk (N : ℕ) (x : ℝ≥0) : Measurable (gammaRowWalk N x) := by
  unfold gammaRowWalk
  exact Finset.measurable_fun_sum _ (fun j _ ↦ (measurable_pi_apply j).log.sub_const _)

theorem measurable_gammaRowWalk_vector {J : Type*} [Fintype J] (x : J → ℝ≥0) (N : ℕ) :
    Measurable (fun ω ↦ WithLp.toLp 2 (fun j ↦ gammaRowWalk N (x j) ω)) :=
  (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.comp
    (Measurable.of_eval fun j ↦ measurable_gammaRowWalk N (x j))

/-- Joint finite-dimensional invariance at mesh `1/sqrt N` for the
actual gamma law, with drift `c-1/2`. -/
theorem tendstoInDistribution_gammaRowWalk {J : Type*} [Fintype J] (c : ℝ) (x : J → ℝ≥0) :
    TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (fun j ↦ gammaRowWalk N (x j) ω)) atTop
      (fun B : C(ℝ≥0,ℝ) ↦ WithLp.toLp 2 (fun j ↦ B (x j)+(c-1/2)*(x j : ℝ)))
      (gammaRowLaw c) brownianPathLaw := by
  let s (N : ℕ) := sqrt (N : ℝ)
  have hs : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let m (N : ℕ) (j : J) := ⌊(x j : ℝ)*s N⌋₊
  have hm (j : J) : Tendsto (fun N ↦ (m N j : ℝ) / s N) atTop (𝓝 (x j : ℝ)) :=
    (tendsto_nat_floor_mul_div_atTop (x j).property).comp hs
  have hoff : Tendsto (fun N ↦ s N+c) atTop atTop := tendsto_atTop_add_const_right _ _ hs
  have ho := (eventually_atTop.1 eventually_standardizedGammaRelativeLog_moments)
  obtain ⟨A,hA⟩ := ho
  let a (N : ℕ) := max (max A 8) (s N+c)
  have a₀ (N : ℕ) : 0 < a N := by
    exact (show (0 : ℝ) < 8 by norm_num).trans_le ((le_max_right A 8).trans (le_max_left _ _))
  have hlarge (N : ℕ) : A ≤ a N := (le_max_left A 8).trans (le_max_left _ _)
  have ha_eq : a =ᶠ[atTop] (fun N ↦ s N+c) :=
    (hoff.eventually_ge_atTop (max A 8)).mono fun _ h ↦ max_eq_right h
  have ha : Tendsto a atTop atTop := hoff.congr' ha_eq.symm
  let ν (N : ℕ) := gammaMeasure (a N) 1
  let μ (N : ℕ) : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν N)
  let instν (N : ℕ) : IsProbabilityMeasure (ν N) := isProbabilityMeasure_gammaMeasure (a₀ N) zero_lt_one
  let instμ (N : ℕ) : IsProbabilityMeasure (μ N) := by unfold μ; infer_instance
  let f (N : ℕ) (z : ℝ) := log (z/a N)
  let V (N : ℕ) := variance (f N) (ν N)
  let X (N i : ℕ) (u : ℕ → ℝ) := standardizedGammaRelativeLog (a N) (u i)
  let w (N : ℕ) := sqrt (V N)
  have hX₀ (N : ℕ) : Measurable (standardizedGammaRelativeLog (a N)) := by
    unfold standardizedGammaRelativeLog
    exact ((measurable_id.div_const _).log.sub_const _).div_const _
  have hX (N i : ℕ) : Measurable (X N i) := (hX₀ N).comp (measurable_pi_apply i)
  have hXi (N : ℕ) : iIndepFun (X N) (μ N) :=
    iIndepFun_infinitePi (fun _ ↦ hX₀ N)
  have hXm (N i : ℕ) :
      Integrable (fun ω ↦ X N i ω^4) (μ N) ∧ (∫ ω, X N i ω^4 ∂μ N) ≤ 6500 ∧
        (∫ ω, X N i ω ∂μ N) = 0 ∧ (∫ ω, X N i ω^2 ∂μ N) = 1 := by
    let e (u : ℕ → ℝ) := u i
    have he : MeasurePreserving e (μ N) (ν N) := measurePreserving_eval_infinitePi _ i
    have hIntegral (g : ℝ → ℝ) (hg : Measurable g) :
        (∫ ω, g (e ω) ∂μ N) = ∫ z, g z ∂ν N := by
      rw [← he.map_eq]
      exact (integral_map he.measurable.aemeasurable hg.aestronglyMeasurable).symm
    have h := hA (a N) (hlarge N)
    refine ⟨?_,?_,?_,?_⟩
    · exact he.integrable_comp_of_integrable h.1
    · exact (hIntegral _ ((hX₀ N).pow_const 4)).le.trans h.2.1
    · exact (hIntegral _ (hX₀ N)).trans h.2.2.1
    · exact (hIntegral _ ((hX₀ N).pow_const 2)).trans h.2.2.2
  have hVs : Tendsto (fun N ↦ a N*V N) atTop (𝓝 1) := tendsto_gamma_log_relative_variance.comp ha
  have hV : Tendsto V atTop (𝓝 0) := by
    have h := hVs.mul (tendsto_inv_atTop_zero.comp ha)
    simp only [one_mul] at h
    refine h.congr' ?_
    exact Eventually.of_forall fun N ↦ by dsimp; field_simp [(a₀ N).ne']
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [Function.comp_def,sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hV
  have hr : Tendsto (fun N ↦ s N/a N) atTop (𝓝 1) :=
    ((tendsto_pos_div_offset_atTop c).comp hs).congr'
      (ha_eq.mono fun N h ↦ show s N / (s N+c) = s N / a N by rw [h])
  have htm (j : J) : Tendsto (fun N ↦ w N ^2 * (m N j : ℝ)) atTop (𝓝 (x j : ℝ)) := by
    have h := (hVs.mul hr).mul (hm j)
    simp only [one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hs₀ : 0 < s N := sqrt_pos.2 (by exact_mod_cast hN)
    have hv₀ : 0 ≤ V N := variance_nonneg _ _
    change (a N*V N)*(s N/a N)*((m N j : ℝ)/s N) = (sqrt (V N))^2 * (m N j : ℝ)
    rw [sq_sqrt hv₀]
    field_simp [(a₀ N).ne',hs₀.ne']
  have hcenter := tendstoInDistribution_independentWalk_brownian X m w x hXi hX
    (fun N i ↦ (hXm N i).1) (fun N i ↦ (hXm N i).2.2.1)
    (fun N i ↦ (hXm N i).2.2.2) (by norm_num)
    (Eventually.of_forall fun N i ↦ (hXm N i).2.1) hw htm
  let d (N : ℕ) := (∫ z, log z ∂ν N) - log (s N)
  have hd : Tendsto (fun N ↦ s N*d N) atTop (𝓝 (c-1/2)) := by
    refine ((tendsto_gamma_log_shifted_shape_mean c).comp hs).congr' ?_
    exact ha_eq.mono fun N h ↦ by dsimp [d,ν]; rw [h]
  let D (N : ℕ) := WithLp.toLp 2 (fun j ↦ (m N j : ℝ)*d N)
  have hD : Tendsto D atTop (𝓝 (WithLp.toLp 2 (fun j ↦ (c-1/2)*(x j : ℝ)))) := by
    apply (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).continuousAt.tendsto.comp
    rw [tendsto_pi_nhds]
    intro j
    have h := (hm j).mul hd
    have he : ∀ᶠ N : ℕ in atTop, (m N j : ℝ)/s N * (s N*d N) = (m N j : ℝ)*d N := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hs₀ : 0 < s N := sqrt_pos.2 (by exact_mod_cast hN)
      field_simp [hs₀.ne']
    simpa only [mul_comm (x j : ℝ)] using h.congr' he
  have hshift := tendstoInDistribution_add_deterministic (μ := μ) hcenter hD
  have hactual : TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (fun j ↦ gammaRowWalk N (x j) ω)) atTop
      (fun B : C(ℝ≥0,ℝ) ↦ WithLp.toLp 2 (fun j ↦ B (x j)+(c-1/2)*(x j : ℝ))) μ brownianPathLaw := by
    refine ⟨(fun N ↦ (measurable_gammaRowWalk_vector x N).aemeasurable), hshift.aemeasurable_limit,?_⟩
    have heq : ∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂μ N,
        WithLp.toLp 2 (fun j ↦ w N * ∑ i ∈ Finset.range (m N j), X N i ω) + D N =
          WithLp.toLp 2 (fun j ↦ gammaRowWalk N (x j) ω) := by
      filter_upwards [hVs.eventually_const_lt (show (0:ℝ) < 1 by norm_num)] with N hN
      change 0 < a N * V N at hN
      have hVpos : 0 < V N := pos_of_mul_pos_right hN (a₀ N).le
      have hw₀ : w N ≠ 0 := (sqrt_pos.2 hVpos).ne'
      have hp : ∀ᵐ ω ∂μ N, ∀ i, 0 < ω i := by
        rw [ae_all_iff]
        intro i
        exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν N) i).quasiMeasurePreserving.ae
          (gammaMeasure_ae_pos (a N))
      have hE : (∫ z, f N z ∂ν N) = (∫ z, log z ∂ν N) - log (a N) := by
        have hpos : 2 < a N := (show (2:ℝ) < 8 by norm_num).trans_le
          ((le_max_right A 8).trans (le_max_left _ _))
        have hi := (memLp_gamma_log_relative hpos).integrable (by norm_num)
        have he : log =ᵐ[ν N] fun z ↦ f N z + log (a N) := by
          filter_upwards [gammaMeasure_ae_pos (a N)] with z hz
          change log z = log (z/a N)+log (a N)
          rw [log_div hz.ne' (a₀ N).ne',sub_add_cancel]
        rw [integral_congr_ae he,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,
          add_sub_cancel_right]
      filter_upwards [hp] with ω hω
      apply WithLp.ofLp_injective
      funext j
      change w N * (∑ i ∈ Finset.range (m N j), X N i ω) + (m N j : ℝ)*d N =
        ∑ i ∈ Finset.range (m N j), (log (ω i)-log (s N))
      have hconst : (m N j : ℝ) * d N = ∑ _ ∈ Finset.range (m N j), d N := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [Finset.mul_sum,hconst,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hXf : w N * X N i ω = f N (ω i) - ∫ z, f N z ∂ν N := by
        change w N * ((f N (ω i) - ∫ z, f N z ∂ν N) / w N) = _
        field_simp [hw₀]
      rw [hXf,hE]
      dsimp [d,f]
      rw [log_div (hω i).ne' (a₀ N).ne']
      ring
    refine hshift.tendsto.congr' ?_
    exact heq.mono fun N hN ↦ Measure.toProbabilityMeasure_inj _ _ |>.mpr (Measure.map_congr hN)
  refine ⟨(fun N ↦ (measurable_gammaRowWalk_vector x N).aemeasurable),hactual.aemeasurable_limit,?_⟩
  refine hactual.tendsto.congr' ?_
  filter_upwards [ha_eq,hoff.eventually_ge_atTop 1] with N hN h₁
  exact (Measure.toProbabilityMeasure_inj _ _).mpr (by unfold μ ν gammaRowLaw; rw [hN,max_eq_right h₁])

end HalfSpaceKPZ.Polymer
