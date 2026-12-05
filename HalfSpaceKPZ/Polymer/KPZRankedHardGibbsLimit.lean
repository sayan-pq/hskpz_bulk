module

public import HalfSpaceKPZ.Polymer.OConnellYorContinuumSoftGibbs
public import HalfSpaceKPZ.Probability.BrownianSoftBridgeHardLimit
import Mathlib.Topology.Metrizable.ContinuousMap

/-! # Hard Gibbs resampling in any ordered weak limit of scaled soft laws -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (OYSpatialOutsideTime a T) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace

/-- The physically scaled KPZ soft kernel has reference variance two and
Hamiltonian `2 c² exp(c x)` at inverse temperature `c`. -/
def kpzScaledSoftPrefixKernel (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) :
    Kernel (OYSpatialTopBlockPrefixExterior m k a T) (Fin (m+1) → C(Iic T,ℝ)) :=
  (brownianSoftNearestLowerCompactKernel m (√2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 c)).comap
    (oySpatialPrefixParameters m k a T) (continuous_oySpatialPrefixParameters m k a T).measurable

theorem kpzScaledSoftPrefixKernel_apply (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0)
    (p : OYSpatialTopBlockPrefixExterior m k a T) : kpzScaledSoftPrefixKernel m k a hT c p =
      brownianSoftNearestLowerCompactKernel m (√2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 c)
        (oySpatialPrefixParameters m k a T p) := by
  rw [kpzScaledSoftPrefixKernel,Kernel.comap_apply]

instance (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (c : ℝ≥0) :
    IsMarkovKernel (kpzScaledSoftPrefixKernel m k a hT c) := by
  let _ := isMarkovKernel_brownianSoftNearestLowerCompactKernel m (√2) hT
    (scaledPrefactorExponentialBridgeHamiltonian 2 c) (scaledPrefactorExponentialBridgeHamiltonian_nonneg (by norm_num) _)
  unfold kpzScaledSoftPrefixKernel
  infer_instance

/-- The variance-two avoiding kernel with the same endpoint and lower-wall data. -/
def kpzHardPrefixKernel (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (OYSpatialTopBlockPrefixExterior m k a T) (Fin (m+1) → C(Iic T,ℝ)) :=
  (brownianHardNearestLowerCompactKernel m (√2) hT).comap
    (oySpatialPrefixParameters m k a T) (continuous_oySpatialPrefixParameters m k a T).measurable

theorem kpzHardPrefixKernel_apply (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : OYSpatialTopBlockPrefixExterior m k a T) : kpzHardPrefixKernel m k a hT p =
      brownianHardNearestLowerCompactKernel m (√2) hT (oySpatialPrefixParameters m k a T p) := by
  rw [kpzHardPrefixKernel,Kernel.comap_apply]

instance (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (kpzHardPrefixKernel m k a hT) := by
  unfold kpzHardPrefixKernel
  infer_instance

/-- The full hard kernel reads its parameters from the nearest-lower prefix. -/
def kpzHardKernel (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) :
    Kernel (OYSpatialTopBlockExterior m a T) (Fin (m+1) → C(Iic T,ℝ)) :=
  (kpzHardPrefixKernel m 0 a hT).comap (prefixProductProjection 1) (measurable_prefixProductProjection 1)

instance (m : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T) : IsMarkovKernel (kpzHardKernel m a hT) := by
  unfold kpzHardKernel
  infer_instance

theorem kpzHardKernel_apply_eq_prefix (m k : ℕ) (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (p : OYSpatialTopBlockExterior m a T) :
    kpzHardKernel m a hT p = kpzHardPrefixKernel m k a hT (prefixProductProjection (k+1) p) := by
  rw [kpzHardKernel,Kernel.comap_apply,kpzHardPrefixKernel,kpzHardPrefixKernel,Kernel.comap_apply,Kernel.comap_apply]
  rfl

/-- An ordered subsequential limit of the scaled KPZ soft Gibbs laws has
the hard top-block Gibbs property with the whole exterior. Strict order is
only needed almost surely at each deterministic endpoint of resampling. -/
theorem kpzHardGibbs_of_tendsto_scaledSoftGibbs
    {μ : ProbabilityMeasure (ℕ → C(ℝ,ℝ))} {μs : ℕ → ProbabilityMeasure (ℕ → C(ℝ,ℝ))}
    (hμ : Tendsto μs atTop (𝓝 μ)) {c : ℕ → ℝ≥0} (hc : Tendsto (fun n ↦ (c n:ℝ)) atTop atTop)
    (hOrdered : ∀ x : ℝ, ∀ᵐ f ∂μ.toMeasure, StrictAnti (fun i : ℕ ↦ f i x))
    (hResample : ∀ (m k : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockPrefixExterior m k a T
      let I := oySpatialTopBlockWindow m a T
      ∀ᶠ n in atTop, (μs n).toMeasure.map (fun f ↦ (E f,I f)) =
        ((μs n).toMeasure.map E).compProd (kpzScaledSoftPrefixKernel m k a hT (c n))) :
    ∀ (m : ℕ) (a : ℝ) (T : ℝ≥0) (hT : 0 < T),
      let E := oySpatialTopBlockExterior m a T
      μ.toMeasure.map (fun f ↦ (E f,oySpatialTopBlockWindow m a T f)) =
        (μ.toMeasure.map E).compProd (kpzHardKernel m a hT) := by
  intro m a T hT
  apply oySpatialTopBlockLaw_of_prefix μ.toMeasure m a T (kpzHardKernel m a hT)
    (fun k ↦ kpzHardPrefixKernel m k a hT) (fun k ↦ kpzHardKernel_apply_eq_prefix m k a hT)
  intro k
  let E := oySpatialTopBlockPrefixExterior m k a T
  let P := oySpatialPrefixParameters m k a T ∘ E
  let I := oySpatialTopBlockWindow m a T
  let K (n : ℕ) := kpzScaledSoftPrefixKernel m k a hT (c n)
  let K₀ := kpzHardPrefixKernel m k a hT
  apply map_eq_compProd_of_ae_varying_kernel hμ (continuous_oySpatialTopBlockPrefixExterior m k a T)
    (continuous_oySpatialTopBlockWindow m a T) K K₀ ?_ (hResample m k a T hT)
  filter_upwards [hOrdered a,hOrdered (a+(T:ℝ))] with f h₀ h₁
  have hP₀ : StrictAnti (P f).1.1 := fun i j hij ↦ h₀ (by exact_mod_cast hij)
  have hP₁ : StrictAnti (P f).1.2 := fun i j hij ↦ h₁ (by exact_mod_cast hij)
  have hL₀ : (P f).2 ⟨0,by change (0:ℝ) ≤ (T:ℝ); exact T.property⟩ < (P f).1.1 (Fin.last m) := by
    change f (m+1+0) (a+((0:ℝ≥0):ℝ)) < f m a
    simp only [add_zero,NNReal.coe_zero]
    exact h₀ (Nat.lt_succ_self _)
  have hL₁ : (P f).2 ⟨T,le_rfl⟩ < (P f).1.2 (Fin.last m) := by
    change f (m+1+0) (a+(T:ℝ)) < f m (a+(T:ℝ))
    exact h₁ (Nat.lt_succ_self _)
  have hC : Continuous P := (continuous_oySpatialPrefixParameters m k a T).comp
    (continuous_oySpatialTopBlockPrefixExterior m k a T)
  have hData : Tendsto (fun p : ℕ × (ℕ → C(ℝ,ℝ)) ↦ (p.1,P p.2))
      (atTop ×ˢ 𝓝 f) (atTop ×ˢ 𝓝 (P f)) := tendsto_prod_iff'.mpr
    ⟨tendsto_fst,hC.continuousAt.tendsto.comp tendsto_snd⟩
  have hLimit := (tendsto_brownianSoftNearestLowerCompactKernel_hard_atTop_prod_nhds
    (m := m) (σ := √2) (κ := 2) (by positivity) (by norm_num) hT hc (P f) hP₀ hP₁ hL₀ hL₁).comp hData
  have hEnd : brownianHardNearestLowerCompactProbability m (√2) hT (P f) =
      (K₀ (E f)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    change (brownianHardNearestLowerCompactProbability m (√2) hT (P f)).toMeasure = kpzHardPrefixKernel m k a hT (E f)
    rw [brownianHardNearestLowerCompactProbability_toMeasure,kpzHardPrefixKernel,Kernel.comap_apply]
    rfl
  rw [hEnd] at hLimit
  apply hLimit.congr
  intro p
  apply ProbabilityMeasure.toMeasure_injective
  change brownianSoftNearestLowerCompactKernel m (√2) hT (scaledPrefactorExponentialBridgeHamiltonian 2 (c p.1))
      (P p.2) = kpzScaledSoftPrefixKernel m k a hT (c p.1) (E p.2)
  rw [kpzScaledSoftPrefixKernel,Kernel.comap_apply]
  rfl

end HalfSpaceKPZ.Polymer
