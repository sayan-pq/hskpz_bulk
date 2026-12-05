module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsSoftMesh
public import HalfSpaceKPZ.Probability.BrownianBridgeSoftWeightContinuity
public import HalfSpaceKPZ.Probability.CompactUniformDensityLimit
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # The weak limit of a staggered exponential Gibbs weight -/

public section

open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction NNReal Topology

namespace HalfSpaceKPZ.Polymer

abbrev GibbsCurvePair := C(ℝ≥0,ℝ) × C(ℝ≥0,ℝ)

@[expose] noncomputable def staggeredExponentialIntegrand (p : GibbsCurvePair) : C(ℝ × ℝ,ℝ) :=
  ⟨fun q ↦ exp (p.1 q.1.toNNReal-p.2 q.2.toNNReal),by fun_prop⟩

private theorem continuous_staggeredExponentialIntegrand : Continuous staggeredExponentialIntegrand := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  unfold Function.uncurry staggeredExponentialIntegrand
  dsimp only [ContinuousMap.coe_mk]
  fun_prop

/-- The two-curve weight at a finite staggered mesh, with the lower
neighbor as the first path and the resampled top curve as the second. -/
@[expose] noncomputable def staggeredExponentialWeight (p : ℕ → ℝ) (n : ℕ) (c : ℝ) (q : GibbsCurvePair) : ℝ :=
  exp (-(c*staggeredInteractionSum (staggeredExponentialIntegrand q) p n))

theorem continuous_staggeredExponentialWeight (p : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    Continuous (staggeredExponentialWeight p n c) := by
  unfold staggeredExponentialWeight staggeredInteractionSum
  apply continuous_exp.comp
  apply Continuous.neg
  apply Continuous.const_mul
  exact continuous_finsetSum _ fun j _ ↦ by
    have h (x : ℝ × ℝ) : Continuous (fun q ↦ staggeredExponentialIntegrand q x) :=
      (continuous_eval_const x).comp continuous_staggeredExponentialIntegrand
    exact ((h _).add (h _)).div_const _ |>.const_mul _

theorem staggeredExponentialWeight_mem (p : ℕ → ℝ) (hp : Monotone p) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (q : GibbsCurvePair) : staggeredExponentialWeight p n c q ∈ Ioc 0 1 := by
  unfold staggeredExponentialWeight staggeredInteractionSum
  refine ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc (Finset.sum_nonneg fun j _ ↦ ?_)))⟩
  exact mul_nonneg (sub_nonneg.mpr (hp (Nat.le_succ _))) (div_nonneg
    (add_nonneg (exp_nonneg _) (exp_nonneg _)) (by norm_num))

/-- The discrete exponential weight converges uniformly on each compact
family of curve pairs. Both the mesh and the lattice prefactor may vary. -/
theorem tendstoLocallyUniformly_staggeredExponentialWeight (T : ℝ≥0)
    (p : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (c : ℕ → ℝ) (hp : ∀ n, Monotone (p n))
    (ha : ∀ n, p n 0 = 0) (hb : ∀ n, p n (m n) = (T:ℝ))
    (hMesh : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j < m n, p n (j+1)-p n j < ε)
    (hC : Tendsto c atTop (𝓝 1)) :
    TendstoLocallyUniformly (fun n ↦ staggeredExponentialWeight (p n) (m n) (c n))
      (fun q : GibbsCurvePair ↦ bridgeSoftWeight T ⟨exp,continuous_exp⟩ q.1 q.2) atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro q
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 q
  let H := staggeredExponentialIntegrand q
  let K (r : ℕ × GibbsCurvePair) := staggeredExponentialIntegrand r.2
  have hK : Tendsto K l (𝓝 H) := continuous_staggeredExponentialIntegrand.continuousAt.tendsto.comp tendsto_snd
  have hUniform : TendstoUniformlyOn (fun r x ↦ K r x) H l (Icc (0:ℝ) (T:ℝ) ×ˢ Icc (0:ℝ) (T:ℝ)) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hK _ (isCompact_Icc.prod isCompact_Icc)
  have hIntegral : (∫ x in (0:ℝ)..(T:ℝ), H (x,x)) = ∫ x in Icc (0:ℝ) (T:ℝ), H (x,x) :=
    (intervalIntegral.integral_of_le (f := fun x ↦ H (x,x)) T.property).trans integral_Icc_eq_integral_Ioc.symm
  have hSum : Tendsto (fun r : ℕ × GibbsCurvePair ↦ staggeredInteractionSum (K r) (p r.1) (m r.1)) l
      (𝓝 (∫ x in Icc (0:ℝ) (T:ℝ), H (x,x))) := by
    rw [← hIntegral]
    exact tendsto_staggeredInteractionSum T.property H.continuous.continuousOn hUniform
      (p ∘ Prod.fst) (m ∘ Prod.fst) (fun r ↦ hp r.1) (fun r ↦ ha r.1) (fun r ↦ hb r.1)
      (fun ε hε ↦ tendsto_fst.eventually (hMesh ε hε))
  have hScale : Tendsto (fun r : ℕ × GibbsCurvePair ↦ c r.1) l (𝓝 1) := hC.comp tendsto_fst
  have hWeight : Tendsto (fun r : ℕ × GibbsCurvePair ↦ staggeredExponentialWeight (p r.1) (m r.1) (c r.1) r.2)
      l (𝓝 (bridgeSoftWeight T ⟨exp,continuous_exp⟩ q.1 q.2)) := by
    simpa only [one_mul,Function.comp_def,staggeredExponentialWeight,bridgeSoftWeight,H,K,
      staggeredExponentialIntegrand,ContinuousMap.coe_mk] using
      continuous_exp.continuousAt.tendsto.comp ((hScale.mul hSum).neg)
  have hCont := (continuous_bridgeSoftWeight T ⟨exp,continuous_exp⟩).continuousAt.tendsto.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 q))
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa only [dist_self,Function.comp_def] using hCont.dist hWeight

@[expose] noncomputable def boundedStaggeredExponentialWeight (p : ℕ → ℝ) (hp : Monotone p) (n : ℕ)
    (c : ℝ) (hc : 0 ≤ c) : GibbsCurvePair →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨staggeredExponentialWeight p n c,continuous_staggeredExponentialWeight p n c⟩ 1
    fun x y ↦ by
      have hx := staggeredExponentialWeight_mem p hp n hc x
      have hy := staggeredExponentialWeight_mem p hp n hc y
      change dist (staggeredExponentialWeight p n c x) (staggeredExponentialWeight p n c y) ≤ _
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

/-- Weak convergence of the reference two-curve laws is preserved by
the exact staggered soft weights and their normalization. -/
theorem tendsto_probabilityTilt_staggeredExponentialWeight {μ : ProbabilityMeasure GibbsCurvePair}
    {μs : ℕ → ProbabilityMeasure GibbsCurvePair} (hμ : Tendsto μs atTop (𝓝 μ)) (T : ℝ≥0)
    (p : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (c : ℕ → ℝ) (hp : ∀ n, Monotone (p n))
    (ha : ∀ n, p n 0 = 0) (hb : ∀ n, p n (m n) = (T:ℝ))
    (hMesh : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j < m n, p n (j+1)-p n j < ε)
    (hc : ∀ n, 0 ≤ c n) (hC : Tendsto c atTop (𝓝 1)) :
    let w n := boundedStaggeredExponentialWeight (p n) (hp n) (m n) (c n) (hc n)
    let W := boundedBridgeSoftWeight T ⟨exp,continuous_exp⟩ exp_nonneg
    let hw n (q : GibbsCurvePair) : 0 < w n q := exp_pos _
    let hW (q : GibbsCurvePair) : 0 < W q := exp_pos _
    Tendsto (fun n ↦ probabilityTilt (μs n) (w n) (hw n)) atTop (𝓝 (probabilityTilt μ W hW)) := by
  intro w W hw hW
  apply tendsto_probabilityTilt_of_compactUniform hμ w W hw hW (M := 1) zero_lt_one
  · intro n q
    rw [Real.norm_eq_abs,abs_le]
    have h₁ : w n q ∈ Ioc 0 1 := staggeredExponentialWeight_mem (p n) (hp n) (m n) (hc n) q
    have h₂ : W q ∈ Ioc 0 1 := by
      change bridgeSoftWeight T ⟨exp,continuous_exp⟩ q.1 q.2 ∈ Ioc 0 1
      unfold bridgeSoftWeight
      exact ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ exp_nonneg _))⟩
    exact ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
  · intro A hA
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).mp
      ((tendstoLocallyUniformly_staggeredExponentialWeight T p m c hp ha hb hMesh hC).tendstoLocallyUniformlyOn)

end HalfSpaceKPZ.Polymer
