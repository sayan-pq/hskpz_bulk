module

public import HalfSpaceKPZ.Polymer.HermiteEdgeAvoidingBridgeIic

/-! # Measurable hard-bridge kernels for finite Hermite edge blocks -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace HalfSpaceKPZ.Polymer

private def hermiteEdgeFreeBridgeReferenceMap {k l u : ℕ} (a : ℝ) (T : ℝ≥0) (n : ℕ)
    (z : BrownianBridgeBandParameters k l u × BrownianBridgeFamily k) : CompactBridgeFamily k T :=
  ouEdgeParabolicBridgeBundle a T (hermiteSoftEdgeTimeMesh (n+1)) z.1.1 z.1.2.1 z.2

private theorem continuous_hermiteEdgeFreeBridgeReferenceMap {k l u : ℕ} (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (n : ℕ) : Continuous (hermiteEdgeFreeBridgeReferenceMap (k := k) (l := l) (u := u) a T n) := by
  let P := BrownianBridgeBandParameters k l u × BrownianBridgeFamily k
  let m (z : P) : (ℝ × (Fin k → ℝ) × (Fin k → ℝ)) × BrownianBridgeFamily k :=
    ((hermiteSoftEdgeTimeMesh (n+1),z.1.1,z.1.2.1),z.2)
  have hm : Continuous m := by unfold P m; fun_prop
  exact (continuous_ouEdgeParabolicBridgeBundle a hT).comp hm

private def hermiteEdgeFreeBridgeReferenceKernel {k l u : ℕ} (a : ℝ) (T : ℝ≥0) (n : ℕ) :
    Kernel (BrownianBridgeBandParameters k l u) (CompactBridgeFamily k T) :=
  (Kernel.id.prod (Kernel.const _ (brownianBridgeDriverLaw k))).map (hermiteEdgeFreeBridgeReferenceMap a T n)

private theorem hermiteEdgeFreeBridgeReferenceKernel_apply {k l u : ℕ} (a : ℝ) {T : ℝ≥0}
    (hT : 0 < T) (n : ℕ) (p : BrownianBridgeBandParameters k l u) :
    hermiteEdgeFreeBridgeReferenceKernel a T n p =
      (hermiteEdgeFreeParabolicBridgeBundleLaw a T n p.1 p.2.1 : Measure _) := by
  have hm := (continuous_hermiteEdgeFreeBridgeReferenceMap (k := k) (l := l) (u := u) a hT n).measurable
  rw [hermiteEdgeFreeBridgeReferenceKernel,Kernel.map_apply _ hm,Kernel.prod_apply,Kernel.id_apply,
    Kernel.const_apply,Measure.dirac_prod,Measure.map_map hm measurable_prodMk_left,
    hermiteEdgeFreeParabolicBridgeBundleLaw_eq_map_common a hT n]
  rfl

/-- The compact hard-conditioned Hermite bridge law is measurable in its
endpoint and barrier paths. -/
theorem measurable_hermiteEdgeAvoidingBridgeLaw {k l u : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    Measurable (fun p : BrownianBridgeBandParameters k l u ↦
      (hermiteEdgeAvoidingBridgeLaw a T n p : Measure (CompactBridgeFamily k T))) := by
  let P := BrownianBridgeBandParameters k l u
  let Y := CompactBridgeFamily k T
  let K : Kernel P Y := hermiteEdgeFreeBridgeReferenceKernel a T n
  have hMark : IsMarkovKernel K := by
    constructor
    intro p
    rw [show K p = (hermiteEdgeFreeParabolicBridgeBundleLaw a T n p.1 p.2.1 : Measure Y) from
      hermiteEdgeFreeBridgeReferenceKernel_apply a hT n p]
    infer_instance
  let E : Set (P × Y) := {q | q.2 ∈ compactBridgeBandEvent T q.1.2.2.1 q.1.2.2.2}
  have mE : MeasurableSet E := (isOpen_jointCompactBridgeBand T).measurableSet
  let A (p : P) : Set Y := Prod.mk p ⁻¹' E
  let z (p : P) := K p (A p)
  have mA (p : P) : MeasurableSet (A p) := mE.preimage measurable_prodMk_left
  have mz : Measurable z := Kernel.measurable_kernel_prodMk_left mE
  apply Measure.measurable_measure.mpr
  intro S mS
  have mNum : Measurable (fun p : P ↦ K p (A p ∩ S)) :=
    Kernel.measurable_kernel_prodMk_left (mE.inter (measurable_snd mS))
  let fallback := ((0 : FiniteMeasure Y).normalize : Measure Y)
  have hEval (p : P) : (hermiteEdgeAvoidingBridgeLaw a T n p : Measure Y) S =
      if z p = 0 then fallback S else (z p)⁻¹ * K p (A p ∩ S) := by
    let Q := (hermiteEdgeFreeParabolicBridgeBundleLaw a T n p.1 p.2.1).toFiniteMeasure.restrict (A p)
    have hQ : (Q : Measure Y) = (K p).restrict (A p) := by
      change (hermiteEdgeFreeParabolicBridgeBundleLaw a T n p.1 p.2.1 : Measure Y).restrict (A p) = _
      rw [hermiteEdgeFreeBridgeReferenceKernel_apply a hT n p]
    have hMass : (Q.mass : ℝ≥0∞) = z p := by
      rw [FiniteMeasure.ennreal_mass,hQ,Measure.restrict_apply_univ]
    change (Q.normalize : Measure Y) S = _
    by_cases hz : z p = 0
    · have h0 : Q.mass = 0 := ENNReal.coe_eq_zero.mp (hMass.trans hz)
      have hQ0 : Q = 0 := (FiniteMeasure.mass_zero_iff Q).mp h0
      rw [hQ0,ite_eq_left hz]
    · have h0 : Q.mass ≠ 0 := ENNReal.coe_ne_zero.mp (hMass ▸ hz)
      rw [ite_eq_right hz,FiniteMeasure.toMeasure_normalize_eq_of_ne_zero Q
        (fun h ↦ h0 (by simp [h])),smul_apply,Measure.nnreal_smul_coe_apply,
        ENNReal.coe_inv h0,hMass,hQ,Measure.restrict_apply mS,inter_comm]
  simp_rw [hEval]
  exact Measurable.ite (mz (measurableSet_singleton (0:ℝ≥0∞))) measurable_const (mz.inv.mul mNum)

/-- Markov kernel for the exact finite hard-avoiding Hermite block. -/
def hermiteEdgeAvoidingBridgeKernel {k l u : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    Kernel (BrownianBridgeBandParameters k l u) (CompactBridgeFamily k T) :=
  ⟨fun p ↦ (hermiteEdgeAvoidingBridgeLaw a T n p : Measure _),measurable_hermiteEdgeAvoidingBridgeLaw a hT n⟩

instance {k l u : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T) (n : ℕ) :
    IsMarkovKernel (hermiteEdgeAvoidingBridgeKernel (k := k) (l := l) (u := u) a hT n) := by
  constructor
  intro p
  change IsProbabilityMeasure (hermiteEdgeAvoidingBridgeLaw a T n p : Measure (CompactBridgeFamily k T))
  infer_instance

/-- The same kernel in the nonnegative interval coordinates of the Gibbs readout. -/
def hermiteEdgeAvoidingBridgeIicKernel {k l u : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    [LocallyCompactSpace (Iic T : Set ℝ≥0)] (n : ℕ) :
    Kernel (BrownianBridgeBandParameters k l u) (Fin k → C(Iic T,ℝ)) :=
  (hermiteEdgeAvoidingBridgeKernel a hT n).map (compactBridgeFamilyToIic T)

instance {k l u : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    [LocallyCompactSpace (Iic T : Set ℝ≥0)] (n : ℕ) :
    IsMarkovKernel (hermiteEdgeAvoidingBridgeIicKernel (k := k) (l := l) (u := u) a hT n) :=
  Kernel.IsMarkovKernel.map _ (continuous_compactBridgeFamilyToIic T).measurable

theorem hermiteEdgeAvoidingBridgeIicKernel_apply {k l u : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    [LocallyCompactSpace (Iic T : Set ℝ≥0)] (n : ℕ)
    (p : BrownianBridgeBandParameters k l u) :
    hermiteEdgeAvoidingBridgeIicKernel a hT n p = (hermiteEdgeAvoidingBridgeIicLaw a T n p : Measure _) := by
  unfold hermiteEdgeAvoidingBridgeIicKernel
  rw [Kernel.map_apply _ (continuous_compactBridgeFamilyToIic T).measurable]
  rfl

/-- The finite hard resampling kernels have the asserted joint limit as
probability measures, allowing the entire exterior input to vary. -/
theorem tendsto_hermiteEdgeAvoidingBridgeIicKernel_atTop_prod_nhds {k l u : ℕ} (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T) [LocallyCompactSpace (Iic T : Set ℝ≥0)]
    (p₀ : BrownianBridgeBandParameters k l u)
    (hAccept : 0 < brownianBridgeFamilyReferenceKernel (√2) hT p₀
      (brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2))
    (hReg : ∀ᵐ f ∂brownianBridgeFamilyReferenceKernel (√2) hT p₀,
      f ∈ brownianBridgeWeakBandEvent T p₀.2.2.1 p₀.2.2.2 →
        f ∈ brownianBridgeBandEvent T p₀.2.2.1 p₀.2.2.2) :
    Tendsto (fun p : ℕ × BrownianBridgeBandParameters k l u ↦
      (hermiteEdgeAvoidingBridgeIicKernel a hT p.1 p.2).toProbabilityMeasure)
      (atTop ×ˢ 𝓝 p₀) (𝓝 (((brownianAvoidingBridgeFamilyKernel (√2) hT p₀).toProbabilityMeasure).map
        (fun f i ↦ (f i).restrict (Iic T)))) := by
  have he (n : ℕ) (p : BrownianBridgeBandParameters k l u) :
      (hermiteEdgeAvoidingBridgeIicKernel a hT n p).toProbabilityMeasure =
        hermiteEdgeAvoidingBridgeIicLaw a T n p := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [Measure.coe_toProbabilityMeasure,hermiteEdgeAvoidingBridgeIicKernel_apply]
  simpa only [he] using tendsto_hermiteEdgeAvoidingBridgeIicLaw_atTop_prod_nhds a hT p₀ hAccept hReg

end HalfSpaceKPZ.Polymer
