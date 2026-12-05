module

public import HalfSpaceKPZ.Polymer.DyadicPathTightness
public import HalfSpaceKPZ.Polymer.QuenchedConfinement

/-! # Dyadic increments of the actual continuum quenched bridge -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Center the spatial path at its initial endpoint, use spatial scale
`σ`, and map the time interval affinely onto `[0,1]`. -/
@[expose] noncomputable def rescaledUnitBridge {a b : SpaceTime} (hab : a.2 < b.2) (σ : ℝ)
    (f : C(Icc a.2 b.2,ℝ)) : UnitIntervalRealPath :=
  σ⁻¹ • ((f-ContinuousMap.const _ a.1).comp (iccHomeoI a.2 b.2 hab).symm.toContinuousMap)

private theorem measurable_rescaledUnitBridge {a b : SpaceTime} (hab : a.2 < b.2) (σ : ℝ) :
    Measurable (rescaledUnitBridge hab σ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun f : C(Icc a.2 b.2,ℝ) ↦ σ⁻¹ * (f ((iccHomeoI a.2 b.2 hab).symm t)-a.1))
  exact ((ContinuousMap.measurable_eval _).sub_const _).const_mul _

private theorem norm_rescaledUnitBridge {a b : SpaceTime} (hab : a.2 < b.2) {σ : ℝ} (hσ : 0 < σ)
    (f : C(Icc a.2 b.2,ℝ)) : ‖rescaledUnitBridge hab σ f‖ = bridgeSupDisplacement a b a.1 σ f := by
  let g := f-ContinuousMap.const _ a.1
  let e := (iccHomeoI a.2 b.2 hab).symm
  have hn : ‖g.comp e.toContinuousMap‖ = ‖g‖ := by
    apply le_antisymm
    · exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ContinuousMap.norm_coe_le_norm g (e t)
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro t
      obtain ⟨x,rfl⟩ := e.surjective t
      exact ContinuousMap.norm_coe_le_norm (g.comp e.toContinuousMap) x
  unfold rescaledUnitBridge bridgeSupDisplacement
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hσ.le),hn,div_eq_mul_inv,mul_comm]

private theorem ae_quenchedBridge_start (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {a b : SpaceTime} (hab : a.2 < b.2)
    (P : Kernel (NoiseTests → ℝ) C(Icc a.2 b.2,ℝ))
    (hP : (bridgeWeightedNoise F a b).bind P = heatBridgeSpaceTimeKernel a b • brownianClosedBridgeLaw a b) :
    ∀ᵐ f ∂whiteNoiseLaw.bind P, f ⟨a.2, le_rfl, hab.le⟩ = a.1 := by
  let t : Icc a.2 b.2 := ⟨a.2,le_rfl,hab.le⟩
  have hm : MeasurableSet {f : C(Icc a.2 b.2,ℝ) | f t = a.1} :=
    measurableSet_eq_fun (ContinuousMap.measurable_eval _) measurable_const
  have hb : ∀ᵐ f ∂brownianClosedBridgeLaw a b, f t = a.1 := by
    rw [brownianClosedBridgeLaw,ae_map_iff (measurable_brownianClosedBridge a b).aemeasurable hm]
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp
    change brownianBridgePath (b.2-a.2).toNNReal a.1 b.1 p (a.2-a.2).toNNReal = a.1
    simpa [brownianBridgePath,bridge,centeredBridge] using hp
  have hw : ∀ᵐ f ∂(bridgeWeightedNoise F a b).bind P, f t = a.1 := by
    rw [hP]
    exact Measure.ae_smul_measure hb _
  have ha : ∀ᵐ ω ∂whiteNoiseLaw, ∀ᵐ f ∂P ω, f t = a.1 :=
    (ae_bridgeWeightedNoise_iff F mF hab _).mp (Measure.ae_ae_of_ae_bind P.aemeasurable hw)
  rw [ae_iff]
  change (whiteNoiseLaw.bind P) {f | f t = a.1}ᶜ = 0
  rw [Measure.bind_apply hm.compl P.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact ha.mono fun ω hω ↦ ae_iff.mp hω

/-- For the actual continuum bridge, summable annealed increment-tail
bounds on the rescaled dyadic grid imply tightness of its scaled supremum. -/
theorem isTightMeasureSet_bridgeSupDisplacement_of_dyadic {ι : Type*}
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (a b : ι → SpaceTime)
    (hab : ∀ i, (a i).2 < (b i).2) (σ : ι → ℝ) (hσ : ∀ i, 0 < σ i)
    (P : ∀ i, Kernel (NoiseTests → ℝ) C(Icc (a i).2 (b i).2,ℝ))
    (hP : ∀ i, (bridgeWeightedNoise F (a i) (b i)).bind (P i) =
      heatBridgeSpaceTimeKernel (a i) (b i) • brownianClosedBridgeLaw (a i) (b i))
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (B : ℝ → ℕ → ℝ≥0∞)
    (hB : Tendsto (fun M ↦ ∑' n : ℕ, (2:ℝ≥0∞)^n * B M n) atTop (𝓝 0))
    (hIncrement : ∀ i (M : ℝ), 0 ≤ M → ∀ n k,
      (whiteNoiseLaw.bind (P i)) {f | M*q^n < ‖dyadicPathIncrement n k (rescaledUnitBridge (hab i) (σ i) f)‖} ≤ B M n) :
    IsTightMeasureSet (range fun i ↦ (whiteNoiseLaw.bind (P i)).map
      (bridgeSupDisplacement (a i) (b i) (a i).1 (σ i))) := by
  let μ (i : ι) := (whiteNoiseLaw.bind (P i)).map (rescaledUnitBridge (hab i) (σ i))
  have hm (i : ι) := measurable_rescaledUnitBridge (hab i) (σ i)
  have h₀ (i : ι) : ∀ᵐ g ∂μ i, g ⟨0,by simp⟩ = 0 := by
    let u : Icc (0:ℝ) 1 := ⟨0, by simp⟩
    have he : (iccHomeoI (a i).2 (b i).2 (hab i)).symm u = ⟨(a i).2,le_rfl,(hab i).le⟩ := by
      apply Subtype.ext
      simp [u]
    rw [show μ i = _ from rfl,ae_map_iff (hm i).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval u) measurable_const)]
    filter_upwards [ae_quenchedBridge_start F mF (hab i) (P i) (hP i)] with f hf
    change (σ i)⁻¹ * (f ((iccHomeoI (a i).2 (b i).2 (hab i)).symm u)-(a i).1) = 0
    rw [he,hf,sub_self,mul_zero]
  have ht : IsTightMeasureSet (range fun i ↦ (μ i).map (fun f ↦ ‖f‖)) := by
    apply isTightMeasureSet_pathNorm_of_dyadic μ h₀ hq hq₁ B hB
    intro i M hM n k
    have mInc : Measurable (dyadicPathIncrement n k) :=
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    rw [show μ i = _ from rfl,Measure.map_apply (hm i) (measurableSet_lt measurable_const mInc.norm)]
    exact hIncrement i M hM n k
  convert ht using 2
  funext i
  rw [show μ i = _ from rfl,Measure.map_map continuous_norm.measurable (hm i)]
  congr 1
  exact funext fun f ↦ (norm_rescaledUnitBridge (hab i) (hσ i) f).symm

end HalfSpaceKPZ.Polymer
