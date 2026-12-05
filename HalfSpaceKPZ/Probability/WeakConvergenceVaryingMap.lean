module

public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Weak convergence under maps continuous along the limiting parameters -/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

namespace HalfSpaceKPZ

/-- A varying map preserves weak convergence if it converges to the
limiting map jointly with its argument at almost every limiting sample.
In particular, values assigned at boundary data of limiting measure zero
have no effect on the push-forward limit. -/
theorem tendsto_probabilityMeasure_map_of_ae_varying_continuous
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    (F : ℕ → X → Y) (f : X → Y) (mF : ∀ n, Measurable (F n)) (mf : Measurable f)
    (hF : ∀ᵐ x ∂μ.toMeasure, Tendsto (fun p : ℕ × X ↦ F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto (fun n ↦ (μs n).map (F n)) atTop (𝓝 (μ.map f)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro K hK
  let A (m : ℕ) := closure (⋃ n : {n : ℕ // m ≤ n}, F n ⁻¹' K)
  have hA (m : ℕ) : IsClosed (A m) := isClosed_closure
  have hAnti : Antitone A := by
    intro m n hmn
    apply closure_mono
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨j.val,hmn.trans j.prop⟩,hj⟩
  have hVary (m : ℕ) : (atTop.limsup fun n ↦ ((μs n).map (F n)).toMeasure K) ≤ μ.toMeasure (A m) := by
    refine (limsup_le_limsup ?_).trans (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ (hA m))
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply (mF n) hK.measurableSet]
    exact measure_mono fun x hx ↦ subset_closure (mem_iUnion.mpr ⟨⟨n,hn⟩,hx⟩)
  have hSub : ∀ᵐ x ∂μ.toMeasure, x ∈ ⋂ m, A m → x ∈ f ⁻¹' K := by
    filter_upwards [hF] with x hx hmem
    by_contra hNot
    have hOut : ∀ᶠ p in atTop ×ˢ 𝓝 x, F p.1 p.2 ∈ Kᶜ :=
      hx (hK.isOpen_compl.mem_nhds hNot)
    obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hOut
    obtain ⟨m,hm⟩ := eventually_atTop.mp hP
    have hN : {y | Q y} ∈ 𝓝 x := hQ
    obtain ⟨y,hyQ,hy⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp hmem m) _ hN
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact hPQ (hm j.val j.prop) hyQ hj
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply mf hK.measurableSet]
  refine (le_iInf hVary).trans ?_
  rw [← hAnti.measure_iInter (fun m ↦ (hA m).measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩]
  exact measure_mono_ae hSub

/-- Uniformly bounded measurable tests can vary along a weakly convergent
sequence when their joint limits hold at almost every limiting sample. -/
theorem tendsto_integral_of_ae_varying_continuous
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    (F : ℕ → X → ℝ) (f : X → ℝ) (mF : ∀ n, Measurable (F n)) (mf : Measurable f)
    (hF : ∀ᵐ x ∂μ.toMeasure, Tendsto (fun p : ℕ × X ↦ F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)))
    {B : ℝ} (hB : 0 ≤ B) (hBound : ∀ n x, ‖F n x‖ ≤ B) (hBound₀ : ∀ x, ‖f x‖ ≤ B) :
    Tendsto (fun n ↦ ∫ x, F n x ∂(μs n).toMeasure) atTop (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  let G (x : ℝ) := max (-B) (min B x)
  have hG₀ (x : ℝ) : -B ≤ G x := le_max_left _ _
  have hG₁ (x : ℝ) : G x ≤ B := max_le (by linarith) (min_le_left _ _)
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨G,continuous_const.max (continuous_const.min continuous_id)⟩ (2*B) fun x y ↦ by
      change dist (G x) (G y) ≤ 2*B
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hG₀ x,hG₁ y],by linarith [hG₁ x,hG₀ y]⟩
  have hClip (u : ℝ) (hu : ‖u‖ ≤ B) : g u = u := by
    change G u = u
    have hu' := abs_le.mp (by simpa only [Real.norm_eq_abs] using hu)
    unfold G
    rw [min_eq_right hu'.2,max_eq_right hu'.1]
  have hMap := tendsto_probabilityMeasure_map_of_ae_varying_continuous hμ F f mF mf hF
  have h := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt.tendsto.comp hMap
  have mg : Measurable (fun z : ℝ ↦ g z) := g.measurable
  have hEq (n : ℕ) : (∫ z, g z ∂((μs n).map (F n)).toMeasure) = ∫ x, F n x ∂(μs n).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map (mF n).aemeasurable mg.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ hClip (F n x) (hBound n x))
  have hEq₀ : (∫ z, g z ∂(μ.map f).toMeasure) = ∫ x, f x ∂μ.toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map mf.aemeasurable mg.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ hClip (f x) (hBound₀ x))
  rw [← hEq₀]
  exact h.congr hEq

/-- The resampling identity for an interior test and an exterior test
passes to a weak limit when the probability-valued resampling maps have
the joint limit at almost every limiting configuration. -/
theorem integral_resampling_eq_of_ae_varying_continuous
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X} (hμ : Tendsto μs atTop (𝓝 μ))
    {I : X → Y} (hI : Continuous I) (g : X →ᵇ ℝ) (φ : Y →ᵇ ℝ)
    (K : ℕ → X → ProbabilityMeasure Y) (K₀ : X → ProbabilityMeasure Y)
    (mK : ∀ n, Measurable (fun x ↦ ∫ y, φ y ∂(K n x).toMeasure))
    (mK₀ : Measurable (fun x ↦ ∫ y, φ y ∂(K₀ x).toMeasure))
    (hK : ∀ᵐ x ∂μ.toMeasure, Tendsto (fun p : ℕ × X ↦ K p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (K₀ x)))
    (hResample : ∀ᶠ n in atTop, (∫ x, g x*φ (I x) ∂(μs n).toMeasure) =
      ∫ x, g x*(∫ y, φ y ∂(K n x).toMeasure) ∂(μs n).toMeasure) :
    (∫ x, g x*φ (I x) ∂μ.toMeasure) = ∫ x, g x*(∫ y, φ y ∂(K₀ x).toMeasure) ∂μ.toMeasure := by
  let F (n : ℕ) (x : X) := g x*(∫ y, φ y ∂(K n x).toMeasure)
  let f (x : X) := g x*(∫ y, φ y ∂(K₀ x).toMeasure)
  have hφ (ν : ProbabilityMeasure Y) : ‖∫ y, φ y ∂ν.toMeasure‖ ≤ ‖φ‖ := by
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := ν.toMeasure) (ae_of_all _ φ.norm_coe_le_norm)
  have hBound (x : X) (ν : ProbabilityMeasure Y) : ‖g x*(∫ y, φ y ∂ν.toMeasure)‖ ≤ ‖g‖*‖φ‖ := by
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm x) (hφ ν) (norm_nonneg _) (norm_nonneg _)
  have hF : ∀ᵐ x ∂μ.toMeasure, Tendsto (fun p : ℕ × X ↦ F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
    filter_upwards [hK] with x hx
    exact ((g.continuous.continuousAt.tendsto.comp tendsto_snd).mul
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).continuousAt.tendsto.comp hx))
  have hR := tendsto_integral_of_ae_varying_continuous hμ F f (fun n ↦ g.measurable.mul (mK n))
    (g.measurable.mul mK₀) hF (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun n x ↦ hBound x (K n x)) (fun x ↦ hBound x (K₀ x))
  let q : X →ᵇ ℝ := g * φ.compContinuous ⟨I,hI⟩
  have hL : Tendsto (fun n ↦ ∫ x, g x*φ (I x) ∂(μs n).toMeasure) atTop
      (𝓝 (∫ x, g x*φ (I x) ∂μ.toMeasure)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) q
  exact tendsto_nhds_unique (hL.congr' hResample) hR

end HalfSpaceKPZ
