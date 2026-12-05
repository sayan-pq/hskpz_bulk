module

public import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # Independent clock and height scaling of finite soft bridge blocks -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace HalfSpaceKPZ

/-- Read the old time at `u²*y` and divide heights by `c`. -/
@[expose] def diffusiveAffineBridgePath (u c : ℝ≥0) (d e : ℝ) (f : C(ℝ≥0,ℝ)) : C(ℝ≥0,ℝ) :=
  ⟨fun y ↦ (c:ℝ)⁻¹*f (u^2*y)+d+e*(y:ℝ),by fun_prop⟩

theorem measurable_diffusiveAffineBridgePath (u c : ℝ≥0) (d e : ℝ) :
    Measurable (diffusiveAffineBridgePath u c d e) :=
  ContinuousMap.measurable_iff_eval.mpr fun y ↦
    (((ContinuousMap.measurable_eval (u^2*y)).const_mul _).add_const _).add_const _

@[expose] def diffusiveAffineBridgeFamily (n : ℕ) (u c : ℝ≥0) (d e : ℝ)
    (f : BrownianBridgeFamily n) : BrownianBridgeFamily n := fun i ↦ diffusiveAffineBridgePath u c d e (f i)

theorem measurable_diffusiveAffineBridgeFamily (n : ℕ) (u c : ℝ≥0) (d e : ℝ) :
    Measurable (diffusiveAffineBridgeFamily n u c d e) := Measurable.of_eval fun i ↦
  (measurable_diffusiveAffineBridgePath u c d e).comp (measurable_pi_apply i)

theorem diffusiveAffineBridgePath_brownianBridgePath {u c T : ℝ≥0} (hu : 0 < u) (hc : 0 < c) (hT : 0 < T)
    (a b d e : ℝ) (p : C(ℝ≥0,ℝ)) :
    diffusiveAffineBridgePath u c d e (brownianBridgePath (u^2*T) a b p) =
      scaledBrownianBridgePath ((u:ℝ)/(c:ℝ)) T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ)) (scaledBrownianPath u p) := by
  ext y
  change (c:ℝ)⁻¹*bridge (u^2*T) a b (fun x (p : C(ℝ≥0,ℝ)) ↦ p x) (u^2*y) p+d+e*(y:ℝ) =
    ((u:ℝ)/(c:ℝ))*bridge T ((a/(c:ℝ)+d)/((u:ℝ)/(c:ℝ)))
      ((b/(c:ℝ)+d+e*(T:ℝ))/((u:ℝ)/(c:ℝ))) (fun x (p : C(ℝ≥0,ℝ)) ↦ p x) y (scaledBrownianPath u p)
  simp only [bridge,centeredBridge,scaledBrownianPath,ContinuousMap.coe_mk,NNReal.coe_mul,NNReal.coe_pow]
  have hu' : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hT' : (T:ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  ring

theorem map_diffusiveAffineBridgePath_brownianBridgeReference {u c T : ℝ≥0}
    (hu : 0 < u) (hc : 0 < c) (hT : 0 < T) (a b d e : ℝ) :
    (scaledBrownianBridgeReferenceMeasure 1 (u^2*T) a b).map (diffusiveAffineBridgePath u c d e) =
      scaledBrownianBridgeReferenceMeasure ((u:ℝ)/(c:ℝ)) T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ)) := by
  have hRef (s : ℝ≥0) (x y : ℝ) : scaledBrownianBridgePath 1 s x y = brownianBridgePath s x y := by
    funext p
    simp [scaledBrownianBridgePath]
  simp only [scaledBrownianBridgeReferenceMeasure,hRef]
  rw [Measure.map_map (measurable_diffusiveAffineBridgePath u c d e) (measurable_brownianBridgePath _ _ _)]
  rw [show diffusiveAffineBridgePath u c d e ∘ brownianBridgePath (u^2*T) a b =
    scaledBrownianBridgePath ((u:ℝ)/(c:ℝ)) T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ)) ∘ scaledBrownianPath u from
    funext (diffusiveAffineBridgePath_brownianBridgePath hu hc hT a b d e)]
  have hm : Measurable (scaledBrownianBridgePath ((u:ℝ)/(c:ℝ)) T (a/(c:ℝ)+d) (b/(c:ℝ)+d+e*(T:ℝ))) :=
    (measurable_brownianBridgePath T ((a/(c:ℝ)+d)/((u:ℝ)/(c:ℝ)))
      ((b/(c:ℝ)+d+e*(T:ℝ))/((u:ℝ)/(c:ℝ)))).const_smul ((u:ℝ)/(c:ℝ))
  rw [← Measure.map_map hm (measurable_scaledBrownianPath _),(hasLaw_scaledBrownianPath hu).map_eq]

theorem bridgeSoftWeight_diffusiveAffine {u c : ℝ≥0} {κ : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hClock : (u:ℝ)^2 = κ*(c:ℝ)^2) (T : ℝ≥0) (d e : ℝ) (lower f : C(ℝ≥0,ℝ)) :
    bridgeSoftWeight T (scaledPrefactorExponentialBridgeHamiltonian κ c)
      (diffusiveAffineBridgePath u c d e lower) (diffusiveAffineBridgePath u c d e f) =
        bridgeSoftWeight (u^2*T) exponentialBridgeHamiltonian lower f := by
  rw [exponentialBridgeHamiltonian,← bridgeSoftWeight_scaledAffine hu T 0 0 lower f]
  unfold bridgeSoftWeight
  congr 2
  apply integral_congr_ae
  apply ae_of_all
  intro y
  change κ*((c:ℝ)^2*exp ((c:ℝ)*(((c:ℝ)⁻¹*lower (u^2*y.toNNReal)+d+e*(y.toNNReal:ℝ))-
      ((c:ℝ)⁻¹*f (u^2*y.toNNReal)+d+e*(y.toNNReal:ℝ))))) =
    (u:ℝ)^2*exp ((u:ℝ)*(((u:ℝ)⁻¹*lower (u^2*y.toNNReal)+0+0*(y.toNNReal:ℝ))-
      ((u:ℝ)⁻¹*f (u^2*y.toNNReal)+0+0*(y.toNNReal:ℝ))))
  rw [hClock,← mul_assoc]
  congr 2
  have hu' : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp
  ring

theorem brownianSoftBridgeTopBlockWeight_diffusiveAffine {m l : ℕ} {u c : ℝ≥0} {κ : ℝ}
    (hu : 0 < u) (hc : 0 < c) (hClock : (u:ℝ)^2 = κ*(c:ℝ)^2) (T : ℝ≥0) (d e : ℝ)
    (lower : BrownianBridgeFamily (l+1)) (f : BrownianBridgeFamily (m+1)) :
    brownianSoftBridgeTopBlockWeight T (scaledPrefactorExponentialBridgeHamiltonian κ c)
      (diffusiveAffineBridgeFamily (l+1) u c d e lower,diffusiveAffineBridgeFamily (m+1) u c d e f) =
      brownianSoftBridgeTopBlockWeight (u^2*T) exponentialBridgeHamiltonian (lower,f) := by
  have hChain : brownianSoftBridgeChainWeight T (scaledPrefactorExponentialBridgeHamiltonian κ c)
      (diffusiveAffineBridgeFamily (m+1) u c d e f) = brownianSoftBridgeChainWeight (u^2*T) exponentialBridgeHamiltonian f := by
    unfold brownianSoftBridgeChainWeight consecutiveGridProduct
    exact Finset.prod_congr rfl fun j _ ↦ congrArg ENNReal.ofReal
      (bridgeSoftWeight_diffusiveAffine hu hc hClock T d e (f j.succ) (f j.castSucc))
  unfold brownianSoftBridgeTopBlockWeight
  rw [hChain]
  exact congrArg (fun w ↦ brownianSoftBridgeChainWeight (u^2*T) exponentialBridgeHamiltonian f * ENNReal.ofReal w)
    (bridgeSoftWeight_diffusiveAffine hu hc hClock T d e (lower 0) (f (Fin.last m)))

/-- The exact top-block Gibbs resampling after the clock is accelerated by
`u²` and the heights divided by `c`. The free bridge standard deviation
becomes `u/c` and the interaction is `(u²/c²)c² exp(c ·)`. -/
theorem map_diffusiveAffineBridgeFamily_brownianSoftBridgeTopBlockKernel
    {m l : ℕ} {T u c : ℝ≥0} {κ : ℝ} (hu : 0 < u) (hc : 0 < c) (hT : 0 < T)
    (hClock : (u:ℝ)^2 = κ*(c:ℝ)^2)
    (a b : Fin ((m+1)+(l+1)) → ℝ) (d e : ℝ) (lower : BrownianBridgeFamily (l+1)) :
    (brownianSoftBridgeTopBlockKernel (m := m) (l := l) (u^2*T) exponentialBridgeHamiltonian 1 a b lower).map
      (diffusiveAffineBridgeFamily (m+1) u c d e) =
    brownianSoftBridgeTopBlockKernel (m := m) (l := l) T (scaledPrefactorExponentialBridgeHamiltonian κ c)
      ((u:ℝ)/(c:ℝ)) (fun i ↦ a i/(c:ℝ)+d) (fun i ↦ b i/(c:ℝ)+d+e*(T:ℝ))
      (diffusiveAffineBridgeFamily (l+1) u c d e lower) := by
  let A := diffusiveAffineBridgeFamily (m+1) u c d e
  let L := diffusiveAffineBridgeFamily (l+1) u c d e lower
  let p (i : Fin (m+1)) := a (Fin.castAdd (l+1) i)
  let q (i : Fin (m+1)) := b (Fin.castAdd (l+1) i)
  let μ := Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure 1 (u^2*T) (p i) (q i))
  let ν := Measure.pi (fun i ↦ scaledBrownianBridgeReferenceMeasure ((u:ℝ)/(c:ℝ)) T
    (p i/(c:ℝ)+d) (q i/(c:ℝ)+d+e*(T:ℝ)))
  let W (f : BrownianBridgeFamily (m+1)) := brownianSoftBridgeTopBlockWeight T
    (scaledPrefactorExponentialBridgeHamiltonian κ c) (L,f)
  let W₀ (f : BrownianBridgeFamily (m+1)) := brownianSoftBridgeTopBlockWeight (u^2*T) exponentialBridgeHamiltonian (lower,f)
  have hA : Measurable A := measurable_diffusiveAffineBridgeFamily _ _ _ _ _
  have hW : Measurable W := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp (measurable_const.prodMk measurable_id)
  have hW₀ : Measurable W₀ := (measurable_brownianSoftBridgeTopBlockWeight _ _).comp (measurable_const.prodMk measurable_id)
  have hRef : μ.map A = ν := by
    unfold μ ν A diffusiveAffineBridgeFamily
    rw [Measure.pi_map_pi (fun i ↦ (measurable_diffusiveAffineBridgePath u c d e).aemeasurable)]
    congr 1
    funext i
    exact map_diffusiveAffineBridgePath_brownianBridgeReference hu hc hT (p i) (q i) d e
  have hD : (μ.withDensity W₀).map A = ν.withDensity W := map_withDensity_comp_eq hA hRef hW
    (brownianSoftBridgeTopBlockWeight_diffusiveAffine hu hc hClock T d e lower)
  have hMass : (∫⁻ f, W₀ f ∂μ) = ∫⁻ f, W f ∂ν := by
    have h := congrArg (fun Q : Measure (BrownianBridgeFamily (m+1)) ↦ Q univ) hD
    simpa only [Measure.map_apply hA MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using h
  unfold brownianSoftBridgeTopBlockKernel
  rw [normalizedWeightedSectionKernel_apply _ (measurable_brownianSoftBridgeTopBlockWeight _ _),
    normalizedWeightedSectionKernel_apply _ (measurable_brownianSoftBridgeTopBlockWeight _ _)]
  change (μ.withDensity ((∫⁻ u, W₀ u ∂μ)⁻¹ • W₀)).map A =
    ν.withDensity ((∫⁻ u, W u ∂ν)⁻¹ • W)
  rw [withDensity_smul _ hW₀,withDensity_smul _ hW,Measure.map_smul _ hA.aemeasurable,hD,hMass]

end HalfSpaceKPZ
