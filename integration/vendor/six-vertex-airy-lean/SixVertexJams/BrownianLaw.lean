import SixVertexJams.BrownianContinuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gaussian laws of the continuous Brownian sample

The interpolated laws converge by dominated convergence of characteristic
functions. Their covariance matrices converge to the matrix with entries
`min(s,t)`, giving all finite-dimensional Gaussian laws.
-/

namespace SixVertexJams.Brownian
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

noncomputable section

private theorem charFun_map_tendsto_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, AEMeasurable (X n) μ) (hZ : AEMeasurable Z μ)
    (hLim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) (t : ℝ) :
    Tendsto (fun n => charFun (μ.map (X n)) t) atTop (𝓝 (charFun (μ.map Z) t)) := by
  let E : ℝ → ℂ := fun x => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have hE : Continuous E := by unfold E; fun_prop
  have hchar (V : Ω → ℝ) (hV : AEMeasurable V μ) :
      charFun (μ.map V) t = ∫ ω, E (V ω) ∂μ := by
    rw [charFun_apply_real, integral_map hV hE.measurable.aestronglyMeasurable]
  simp_rw [hchar _ (hX _), hchar _ hZ]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hE.measurable.comp_aemeasurable (hX n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ω => ?_) ?_
  · unfold E
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  · filter_upwards [hLim] with ω hω
    exact hE.continuousAt.tendsto.comp hω

private theorem gaussianReal_law_of_ae_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} {v : ℕ → ℝ} {w : ℝ}
    (hX : ∀ n, AEMeasurable (X n) μ) (hZ : AEMeasurable Z μ)
    (hLim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hVar : Tendsto v atTop (𝓝 w))
    (hGaussian : ∀ n, μ.map (X n) = gaussianReal 0 (v n).toNNReal) :
    μ.map Z = gaussianReal 0 w.toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  let E : ℝ → ℂ := fun x => charFun (gaussianReal 0 x.toNNReal) t
  have hE : Continuous E := by
    have he : E = fun x => Complex.exp (-((max x 0 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
      funext x
      simp only [E, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, Real.coe_toNNReal']
      congr 1
      ring
    rw [he]
    exact Complex.continuous_exp.comp
      ((((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).neg).mul
        continuous_const).div_const _)
  have ht := charFun_map_tendsto_of_ae hX hZ hLim t
  have he : (fun n => charFun (μ.map (X n)) t) = fun n => E (v n) := by
    funext n
    rw [hGaussian n]
  rw [he] at ht
  exact tendsto_nhds_unique ht (hE.continuousAt.tendsto.comp hVar)

theorem combo_variance_expand {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : ℝ) (a : ι → ℝ) (u : κ → ι → ℝ) :
    d * (∑ k, (∑ i, a i * u k i) ^ 2) =
      ∑ i, ∑ j, (a i * a j) * (d * ∑ k, u k i * u k j) := by
  classical
  calc
    _ = ∑ k, ∑ i, ∑ j, d * ((a i * u k i) * (a j * u k j)) := by
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, ∑ k, d * ((a i * u k i) * (a j * u k j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

private theorem combo_approx_map {ι : Type*} [Fintype ι]
    (n : ℕ) (t : ι → UnitTime) (a : ι → ℝ) :
    normalProduct.map (fun ω => ∑ i, a i * brownianApprox n ω (t i)) =
      gaussianReal 0 (∑ i, ∑ j, (a i * a j) * brownianApproxCov n (t i) (t j)).toNNReal := by
  have hEq : (fun ω => ∑ i, a i * brownianApprox n ω (t i)) =
      incrementCombination n (fun k => ∑ i, a i * interpolationWeight n k (t i)) := by
    funext ω
    simp only [brownianApprox_apply, incrementCombination, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hEq, incrementCombination_gaussian,
    combo_variance_expand (dyadicVariance n) a (fun k i => interpolationWeight n k (t i))]
  rfl

/-- The finite covariance matrices of the unit Brownian path are nonnegative. -/
theorem brownianCovariance_nonneg {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (a i * a j) * min (t i : ℝ) (t j : ℝ) := by
  have h : Tendsto (fun n => ∑ i, ∑ j, (a i * a j) * brownianApproxCov n (t i) (t j))
      atTop (𝓝 (∑ i, ∑ j, (a i * a j) * min (t i : ℝ) (t j : ℝ))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_brownianApproxCov (t i) (t j)).const_mul _
  apply ge_of_tendsto h
  filter_upwards with n
  unfold brownianApproxCov
  rw [← combo_variance_expand (dyadicVariance n) a (fun k i => interpolationWeight n k (t i))]
  exact mul_nonneg (dyadicVariance_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Every finite linear combination of evaluations of the constructed
Brownian path is centered Gaussian with the covariance `min(s,t)`. -/
theorem brownianUnitMeasure_linearCombination_gaussian {ι : Type*} [Fintype ι]
    (t : ι → UnitTime) (a : ι → ℝ) :
    brownianUnitMeasure.map (fun p => ∑ i, a i * p (t i)) =
      gaussianReal 0 (∑ i, ∑ j, (a i * a j) * min (t i : ℝ) (t j : ℝ)).toNNReal := by
  let H : UnitPath → ℝ := fun p => ∑ i, a i * p (t i)
  let X (n : ℕ) := H ∘ brownianApprox n
  let Z := H ∘ brownianUnitSample
  let v (n : ℕ) := ∑ i, ∑ j, (a i * a j) * brownianApproxCov n (t i) (t j)
  let w := ∑ i, ∑ j, (a i * a j) * min (t i : ℝ) (t j : ℝ)
  have hC : Continuous H :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eval_const (x := t i))
  have hX (n : ℕ) : AEMeasurable (X n) normalProduct :=
    (hC.measurable.comp (measurable_brownianApprox n)).aemeasurable
  have hZ : AEMeasurable Z normalProduct := hC.measurable.comp_aemeasurable aemeasurable_brownianUnitSample
  have hLim : ∀ᵐ ω ∂normalProduct, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [ae_tendsto_brownianUnitSample] with ω hω
    exact hC.continuousAt.tendsto.comp hω
  have hvw : Tendsto v atTop (𝓝 w) := by
    apply tendsto_finsetSum _ fun i _ => ?_
    apply tendsto_finsetSum _ fun j _ => ?_
    exact (tendsto_brownianApproxCov (t i) (t j)).const_mul _
  change brownianUnitMeasure.map H = _
  rw [brownianUnitMeasure, AEMeasurable.map_map_of_aemeasurable hC.measurable.aemeasurable aemeasurable_brownianUnitSample]
  exact gaussianReal_law_of_ae_limit hX hZ hLim hvw (fun n => combo_approx_map n t a)

end

end SixVertexJams.Brownian
