module

public import HalfSpaceKPZ.Polymer.PolymerWindowMoments
public import HalfSpaceKPZ.Polymer.PolymerOrder
public import HalfSpaceKPZ.Polymer.SpatialWindowApproximation
public import HalfSpaceKPZ.Probability.SHEContinuousComposition
import HalfSpaceKPZ.Probability.L2Tensor
import Mathlib.MeasureTheory.Function.Floor

/-! # Intermediate disorder for integrated spatial windows -/

public section

open Filter MeasureTheory Set Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Spatial points in the continuum model, including the Dirichlet wall. -/
@[expose] def polymerWindowDomain (kind : WalkKind) : Set ℝ := {x | walkSpatialDomain kind x}

theorem nonempty_polymerWindowKernel (kind : WalkKind) (α : ℝ) :
    Nonempty (ContinuousSHEVersion (walkModelKernelBound kind α) (polymerWindowDomain kind)) := by
  cases kind
  · change Nonempty (ContinuousSHEVersion fullSHEKernelBound (polymerWindowDomain .full))
    simpa [polymerWindowDomain, walkSpatialDomain] using nonempty_continuousSHEVersion_full
  · change Nonempty (ContinuousSHEVersion dirichletSHEKernelBound (polymerWindowDomain .killed))
    simpa [polymerWindowDomain, walkSpatialDomain, Ici] using nonempty_continuousSHEVersion_dirichlet
  · change Nonempty (ContinuousSHEVersion (robinSHEKernelBound α) (polymerWindowDomain .reflected))
    simpa [polymerWindowDomain, walkSpatialDomain, Ici] using nonempty_continuousSHEVersion_robin α

private theorem measurable_approximateEvenSite (N : ℕ) :
    @Measurable (ℝ × ℝ) EvenSite _ ⊤ (approximateEvenSite N) := by
  let : MeasurableSpace EvenSite := ⊤
  let a (z : ℝ × ℝ) : ℤ × ℤ := (⌊z.2 * (N : ℝ) / 2⌋, ⌊z.1 * sqrt (N : ℝ) / 2⌋)
  let b (q : ℤ × ℤ) : EvenSite := ⟨(q.1 + q.2, q.1 - q.2), ⟨q.2, by unfold position; ring⟩⟩
  have ha : Measurable a :=
    (Int.measurable_floor.comp (by fun_prop)).prodMk (Int.measurable_floor.comp (by fun_prop))
  exact (measurable_of_countable b).comp ha

theorem measurable_rounded_partition_of {X : Type*} [MeasurableSpace X] (N : ℕ)
    (s t : ℝ) {f : EvenSite → EvenSite → Environment → ℝ} (hf : ∀ p q, Measurable (f p q))
    {x y : X → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z : X × Environment ↦ f
      (approximateEvenSite N (x z.1,s)) (approximateEvenSite N (y z.1,t)) z.2) := by
  let : MeasurableSpace EvenSite := ⊤
  let : MeasurableSingletonClass EvenSite := ⟨fun _ ↦ trivial⟩
  let F (p : EvenSite × EvenSite) (ω : Environment) := f p.1 p.2 ω
  have hF : Measurable (Function.uncurry F) :=
    measurable_from_prod_countable_right fun p ↦ hf p.1 p.2
  have hp : Measurable (fun z ↦ approximateEvenSite N (x z,s)) :=
    (measurable_approximateEvenSite N).comp (hx.prodMk measurable_const)
  have hq : Measurable (fun z ↦ approximateEvenSite N (y z,t)) :=
    (measurable_approximateEvenSite N).comp (hy.prodMk measurable_const)
  let v (z : X × Environment) : (EvenSite × EvenSite) × Environment :=
    ((approximateEvenSite N (x z.1,s),approximateEvenSite N (y z.1,t)),z.2)
  have hv₁ : Measurable (fun z : X × Environment ↦ (v z).1) :=
    ((hp.prodMk hq).comp measurable_fst : _)
  have hv : Measurable v := hv₁.prodMk measurable_snd
  change Measurable ((Function.uncurry F) ∘ v)
  exact hF.comp hv

theorem measurable_rounded_partition {X : Type*} [MeasurableSpace X] (N : ℕ)
    (kind : WalkKind) (α s t : ℝ) {x y : X → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z : X × Environment ↦ normalizedLogGammaPartition N kind α
      (approximateEvenSite N (x z.1,s)) (approximateEvenSite N (y z.1,t)) z.2) :=
  measurable_rounded_partition_of N s t (measurable_normalizedLogGammaPartition N kind α) hx hy

/-- Rounding preserves the closed spatial domain for each of the three models. -/
theorem walkSpatialDomain_approximateEvenSite (kind : WalkKind) (N : ℕ) (x s : ℝ)
    (hx : walkSpatialDomain kind x) : walkSpatialDomain kind (position (approximateEvenSite N (x,s))) :=
  hx.imp_right (position_approximateEvenSite_nonneg N)

/-- All rounded endpoint pairs with fixed directed times have a common
positive rescaled duration window, independently of their spatial coordinates. -/
theorem eventually_rounded_duration_window {s t : ℝ} (hst : s < t) :
    ∀ᶠ N : ℕ in atTop, ∀ x y : ℝ,
      let p := approximateEvenSite N (x,s)
      let q := approximateEvenSite N (y,t)
      time p ≤ time q ∧ (t-s)/2 * N ≤ (stepCount p q : ℝ) ∧ (stepCount p q : ℝ) ≤ (t-s+1) * N := by
  have hw := eventually_stepCount_diffusive hst
    ((continuous_snd.tendsto (0,s)).comp (tendsto_scaled_approximateEvenSite (0,s)))
    ((continuous_snd.tendsto (0,t)).comp (tendsto_scaled_approximateEvenSite (0,t)))
  filter_upwards [hw] with N hN
  intro x y p q
  have hp : time p = time (approximateEvenSite N (0,s)) := by
    change time (approximateEvenSite N (x,s)) = time (approximateEvenSite N (0,s))
    rw [time_approximateEvenSite,time_approximateEvenSite]
  have hq : time q = time (approximateEvenSite N (0,t)) := by
    change time (approximateEvenSite N (y,t)) = time (approximateEvenSite N (0,t))
    rw [time_approximateEvenSite,time_approximateEvenSite]
  simpa only [stepCount,hp,hq] using hN

universe u

/-- A parity-mesh interpolation of the normalized lattice partitions converges
after integration against any finite deterministic spatial measure. Both endpoint
locations may vary over the window, with common initial and final times. -/
theorem exists_tendstoInDistribution_logGamma_spatial_integral {X : Type u}
    [MeasurableSpace X] [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] [Nonempty X]
    (ρ : Measure X) [IsFiniteMeasure ρ] (kind : WalkKind) (α : ℝ) {s t : ℝ} (hst : s < t)
    (x y : X → polymerWindowDomain kind) (hx : Continuous x) (hy : Continuous y) :
    ∃ R : ContinuousSHEVersion (walkModelKernelBound kind α) (polymerWindowDomain kind),
      Measurable (Function.uncurry R.kernel) ∧
      TendstoInDistribution
        (fun N ω ↦ ∫ z, normalizedLogGammaPartition N kind α
          (approximateEvenSite N ((x z).val,s)) (approximateEvenSite N ((y z).val,t)) ω ∂ρ)
        atTop (fun ω ↦ ∫ z, R.kernel ⟨(((x z).val,s),((y z).val,t)),
          (x z).property,(y z).property,hst⟩ ω ∂ρ)
        (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
  obtain ⟨R₀⟩ := nonempty_polymerWindowKernel kind α
  obtain ⟨R,hR,hRc,_⟩ := R₀.exists_jointlyMeasurable
  let a (z : X) := ((x z).val,s)
  let b (z : X) := ((y z).val,t)
  let p (z : X) N := approximateEvenSite N (a z)
  let q (z : X) N := approximateEvenSite N (b z)
  let e (z : X) : SHEEndpointDomain (polymerWindowDomain kind) :=
    ⟨(a z,b z),(x z).property,(y z).property,hst⟩
  have he : Continuous e :=
    ((continuous_subtypeVal.comp hx).prodMk continuous_const |>.prodMk
      ((continuous_subtypeVal.comp hy).prodMk continuous_const)).subtype_mk _
  let U N z := normalizedLogGammaPartition N kind α (p z N) (q z N)
  let V z := R.kernel (e z)
  refine ⟨R,hR,?_⟩
  have hU (N : ℕ) : Measurable (Function.uncurry (U N)) := by
    have hx' : Measurable (fun z ↦ (x z).val) := (continuous_subtypeVal.comp hx).measurable
    have hy' : Measurable (fun z ↦ (y z).val) := (continuous_subtypeVal.comp hy).measurable
    change Measurable (fun z : X × Environment ↦ normalizedLogGammaPartition N kind α
      (approximateEvenSite N ((x z.1).val,s)) (approximateEvenSite N ((y z.1).val,t)) z.2)
    exact measurable_rounded_partition N kind α s t (x := fun z ↦ (x z).val)
      (y := fun z ↦ (y z).val) hx' hy'
  have hV : Measurable (Function.uncurry V) := by
    change Measurable ((Function.uncurry R.kernel) ∘ fun z : X × (NoiseTests → ℝ) ↦ (e z.1,z.2))
    exact hR.comp ((he.measurable.comp measurable_fst).prodMk measurable_snd)
  have hlat (z : X) (N : ℕ) : walkSpatialDomain kind (position (p z N)) ∧
      walkSpatialDomain kind (position (q z N)) :=
    ⟨walkSpatialDomain_approximateEvenSite kind N _ _ (x z).property,
      walkSpatialDomain_approximateEvenSite kind N _ _ (y z).property⟩
  let d (z : X) : WalkLimitInput :=
    ⟨kind,α,p z,q z,a z,b z,hst,tendsto_scaled_approximateEvenSite (a z),
      tendsto_scaled_approximateEvenSite (b z),(x z).property,(y z).property,
      Eventually.of_forall (hlat z)⟩
  have hfd (I : Type u) [Fintype I] (z : I → X) :
      TendstoInDistribution (fun N ω ↦ WithLp.toLp 2 (fun i ↦ U N (z i) ω)) atTop
        (fun ω ↦ WithLp.toLp 2 (fun i ↦ V (z i) ω))
        (fun N ↦ environmentLaw (latticeTheta N)) whiteNoiseLaw := by
    have h := tendstoInDistribution_jointLogGammaPolymer (d ∘ z)
    refine h.congr (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) ?_
    filter_upwards [eventually_all.mpr (fun i : I ↦ R.ae_eq (e (z i)))] with ω hω
    exact congrArg (WithLp.toLp 2) (funext hω)
  obtain ⟨A,hA,hArow⟩ := normalizedLogGammaPartition_moments_uniform α
    (show 0 < (t-s)/2 by linarith) (show 0 < t-s+1 by linarith)
  let B := sheKernelEnvelope (walkModelKernelBound kind α (t-s)).constant (t-s) *
    heatKernel (t-s).toNNReal 0
  have hEnv := sheKernelEnvelope_nonneg (walkModelKernelBound kind α (t-s)).constant_nonneg (t-s)
  have hsV (z : X) : Integrable (fun ω ↦ ‖V z ω‖ ^ 2) whiteNoiseLaw ∧
      (∫ ω, ‖V z ω‖ ^ 2 ∂whiteNoiseLaw) ≤ B ^ 2 := by
    have hlp : ‖(d z).she‖ ≤ B := by
      refine (norm_sheChaosKernel_le _ hst).trans ?_
      exact mul_le_mul_of_nonneg_left (heatKernel_le_at_zero _ _) hEnv
    have hEq : (fun ω ↦ ((d z).she ω) ^ 2) =ᵐ[whiteNoiseLaw] fun ω ↦ ‖V z ω‖ ^ 2 :=
      (R.ae_eq (e z)).mono fun ω hw ↦ by
        change (d z).she ω = V z ω at hw
        change ((d z).she ω) ^ 2 = ‖V z ω‖ ^ 2
        rw [Real.norm_eq_abs, sq_abs, hw]
    refine ⟨(Lp.memLp ((d z).she)).integrable_sq.congr hEq, ?_⟩
    rw [← integral_congr_ae hEq, ← norm_sq_L2_eq_integral_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hlp 2
  refine tendstoInDistribution_spatial_integral ρ hU hV
    (Eventually.of_forall fun ω ↦ (hRc ω).comp he) hfd (show 0 ≤ max A (B^2) by positivity) ?_
    (fun z ↦ (hsV z).imp_right (fun hz ↦ hz.trans (le_max_right _ _)))
  filter_upwards [hArow,eventually_rounded_duration_window hst] with N hAN hTN
  intro z
  obtain ⟨htime,hlow,hhigh⟩ := hTN (x z).val (y z).val
  exact (hAN kind (p z N) (q z N) htime hlow hhigh
    (fun hk ↦ by simpa [hk,walkSpatialDomain] using hlat z N)).imp_right
      (fun hz ↦ hz.trans (le_max_left _ _))

end HalfSpaceKPZ.Polymer
