module

public import HalfSpaceKPZ.Polymer.SpatialWindowApproximation
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.Prod

/-! # Spatial limits with independent initial profiles -/

public section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Combining independent probability spaces preserves the product of the limiting laws. -/
theorem tendstoInDistribution_prod_sources {Ω Ω' Ξ Ξ' E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ξ] [MeasurableSpace Ξ']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [PseudoMetrizableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F] [SecondCountableTopology F]
    [PseudoMetrizableSpace F]
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : ℕ → Measure Ξ} [∀ n, IsProbabilityMeasure (ν n)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ν' : Measure Ξ'} [IsProbabilityMeasure ν']
    {X : ℕ → Ω → E} {U : Ω' → E} {Y : ℕ → Ξ → F} {V : Ξ' → F}
    (hX : TendstoInDistribution X atTop U μ μ') (hY : TendstoInDistribution Y atTop V ν ν')
    (mX : ∀ n, Measurable (X n)) (mU : Measurable U)
    (mY : ∀ n, Measurable (Y n)) (mV : Measurable V) :
    TendstoInDistribution (fun n z ↦ (X n z.1,Y n z.2)) atTop (fun z ↦ (U z.1,V z.2))
      (fun n ↦ (μ n).prod (ν n)) (μ'.prod ν') := by
  have hm n : Measurable (fun z : Ω × Ξ ↦ (X n z.1,Y n z.2)) :=
    ((mX n).comp measurable_fst).prodMk ((mY n).comp measurable_snd)
  have hμ : Measurable (fun z : Ω' × Ξ' ↦ (U z.1,V z.2)) :=
    (mU.comp measurable_fst).prodMk (mV.comp measurable_snd)
  refine ⟨fun n ↦ (hm n).aemeasurable,hμ.aemeasurable,?_⟩
  have hmap n :
      (((μ n).prod (ν n)).map (fun z ↦ (X n z.1,Y n z.2))).toProbabilityMeasure =
        ((μ n).map (X n)).toProbabilityMeasure.prod ((ν n).map (Y n)).toProbabilityMeasure := by
    apply Subtype.ext
    exact (Measure.map_prod_map (μ n) (ν n) (mX n) (mY n)).symm
  have hlimit : ((μ'.prod ν').map (fun z ↦ (U z.1,V z.2))).toProbabilityMeasure =
      (μ'.map U).toProbabilityMeasure.prod (ν'.map V).toProbabilityMeasure := by
    apply Subtype.ext
    exact (Measure.map_prod_map μ' ν' mU mV).symm
  simp_rw [hmap,hlimit]
  exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hX.tendsto.prodMk_nhds hY.tendsto)

private theorem measurable_lp_vector {I M E : Type*} [Fintype I] [MeasurableSpace M]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : I → M → E) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)) :=
  (PiLp.continuous_toLp 2 (fun _ : I ↦ E)).measurable.comp (Measurable.of_eval hf)

universe u

/-- A finite-window limit for a product of fields on independent probability
spaces. Only their finite-dimensional limits and second-moment bounds on the
window are required for the initial-profile and kernel factors. -/
theorem tendstoInDistribution_independent_spatial_integral {X : Type u} [MeasurableSpace X] [MetricSpace X]
    [SecondCountableTopology X] [BorelSpace X] [Nonempty X] (ρ : Measure X) [IsFiniteMeasure ρ]
    {Ω Ω' Ξ Ξ' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ξ] [MeasurableSpace Ξ']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : ℕ → Measure Ξ} [∀ n, IsProbabilityMeasure (ν n)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {ν' : Measure Ξ'} [IsProbabilityMeasure ν']
    {A : ℕ → X → Ω → ℝ} {A' : X → Ω' → ℝ} {B : ℕ → X → Ξ → E} {B' : X → Ξ' → E}
    (mA : ∀ n, Measurable (Function.uncurry (A n))) (mA' : Measurable (Function.uncurry A'))
    (mB : ∀ n, Measurable (Function.uncurry (B n))) (mB' : Measurable (Function.uncurry B'))
    (cA : ∀ᵐ ω ∂μ', Continuous (fun x ↦ A' x ω))
    (cB : ∀ᵐ ω ∂ν', Continuous (fun x ↦ B' x ω))
    (hA : ∀ (I : Type u) [Fintype I] (x : I → X),
      TendstoInDistribution (fun n ω ↦ WithLp.toLp 2 (fun i ↦ A n (x i) ω)) atTop
        (fun ω ↦ WithLp.toLp 2 (fun i ↦ A' (x i) ω)) μ μ')
    (hB : ∀ (I : Type u) [Fintype I] (x : I → X),
      TendstoInDistribution (fun n ω ↦ WithLp.toLp 2 (fun i ↦ B n (x i) ω)) atTop
        (fun ω ↦ WithLp.toLp 2 (fun i ↦ B' (x i) ω)) ν ν')
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (sA : ∀ᶠ n in atTop, ∀ x, Integrable (fun ω ↦ ‖A n x ω‖ ^ 2) (μ n) ∧
      (∫ ω, ‖A n x ω‖ ^ 2 ∂(μ n)) ≤ C)
    (sA' : ∀ x, Integrable (fun ω ↦ ‖A' x ω‖ ^ 2) μ' ∧ (∫ ω, ‖A' x ω‖ ^ 2 ∂μ') ≤ C)
    (sB : ∀ᶠ n in atTop, ∀ x, Integrable (fun ω ↦ ‖B n x ω‖ ^ 2) (ν n) ∧
      (∫ ω, ‖B n x ω‖ ^ 2 ∂(ν n)) ≤ D)
    (sB' : ∀ x, Integrable (fun ω ↦ ‖B' x ω‖ ^ 2) ν' ∧ (∫ ω, ‖B' x ω‖ ^ 2 ∂ν') ≤ D) :
    TendstoInDistribution (fun n z ↦ ∫ x, A n x z.1 • B n x z.2 ∂ρ) atTop
      (fun z ↦ ∫ x, A' x z.1 • B' x z.2 ∂ρ) (fun n ↦ (μ n).prod (ν n)) (μ'.prod ν') := by
  have mA₁ n x : Measurable (A n x) := (mA n).comp measurable_prodMk_left
  have mB₁ n x : Measurable (B n x) := (mB n).comp measurable_prodMk_left
  have mA₂ x : Measurable (A' x) := mA'.comp measurable_prodMk_left
  have mB₂ x : Measurable (B' x) := mB'.comp measurable_prodMk_left
  refine tendstoInDistribution_spatial_integral ρ
    (U := fun n x (z : Ω × Ξ) ↦ A n x z.1 • B n x z.2)
    (V := fun x (z : Ω' × Ξ') ↦ A' x z.1 • B' x z.2)
    ?_ ?_ ?_ ?_ (mul_nonneg hC hD) ?_ ?_
  · intro n
    exact ((mA n).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).smul
      ((mB n).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  · exact (mA'.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).smul
      (mB'.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae cA, Measure.quasiMeasurePreserving_snd.ae cB]
      with z hz hz'
    exact hz.smul hz'
  · intro I _ x
    let G := PiLp 2 (fun _ : I ↦ ℝ)
    let H := PiLp 2 (fun _ : I ↦ E)
    let mult (z : G × H) := WithLp.toLp 2 (fun i ↦ z.1 i • z.2 i)
    have hmult : Continuous mult := (PiLp.continuous_toLp 2 (fun _ : I ↦ E)).comp
      (continuous_pi fun i ↦ ((PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).comp continuous_fst).smul
        ((PiLp.continuous_apply 2 (fun _ : I ↦ E) i).comp continuous_snd))
    have hd := tendstoInDistribution_prod_sources (hA I x) (hB I x)
      (fun n ↦ measurable_lp_vector (fun i ↦ A n (x i)) (fun i ↦ mA₁ n (x i)))
      (measurable_lp_vector (fun i ↦ A' (x i)) (fun i ↦ mA₂ (x i)))
      (fun n ↦ measurable_lp_vector (fun i ↦ B n (x i)) (fun i ↦ mB₁ n (x i)))
      (measurable_lp_vector (fun i ↦ B' (x i)) (fun i ↦ mB₂ (x i)))
    have hh := hd.continuous_comp hmult
    exact hh
  · filter_upwards [sA,sB] with n hn hn'
    intro x
    simp only [norm_smul,mul_pow]
    refine ⟨(hn x).1.mul_prod (hn' x).1,?_⟩
    rw [integral_prod_mul (fun ω ↦ ‖A n x ω‖ ^ 2) (fun ω ↦ ‖B n x ω‖ ^ 2)]
    exact mul_le_mul (hn x).2 (hn' x).2 (integral_nonneg fun _ ↦ sq_nonneg _) hC
  · intro x
    simp only [norm_smul,mul_pow]
    refine ⟨(sA' x).1.mul_prod (sB' x).1,?_⟩
    rw [integral_prod_mul (fun ω ↦ ‖A' x ω‖ ^ 2) (fun ω ↦ ‖B' x ω‖ ^ 2)]
    exact mul_le_mul (sA' x).2 (sB' x).2 (integral_nonneg fun _ ↦ sq_nonneg _) hC

end HalfSpaceKPZ.Polymer
