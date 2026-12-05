module

public import HalfSpaceKPZ.Polymer.BulkRescaledEndpoints
public import HalfSpaceKPZ.Probability.PathLaws
public import HalfSpaceKPZ.Probability.SHEContinuousSymmetry

/-! # Continuous random fields in the bulk scaling -/

public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem exists_measurable_continuousField {X Ω : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → X → ℝ) (mf : ∀ x, Measurable (fun ω ↦ f ω x))
    (hC : ∀ᵐ ω ∂μ, Continuous (f ω)) :
    ∃ F : Ω → C(X,ℝ), Measurable F ∧ ∀ᵐ ω ∂μ, ∀ x, F ω x = f ω x := by
  classical
  obtain ⟨N,hN,mN,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hC)
  have hc (ω : Ω) (hω : ω ∉ N) : Continuous (f ω) := by
    by_contra hn
    exact hω (hN hn)
  let F (ω : Ω) : C(X,ℝ) := if hω : ω ∉ N then ⟨f ω,hc ω hω⟩ else 0
  refine ⟨F,ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_,?_⟩
  · have he : (fun ω ↦ F ω x) = fun ω ↦ if ω ∉ N then f ω x else 0 := by
      funext ω
      by_cases hω : ω ∈ N <;> simp [F,hω]
    rw [he]
    exact (mf x).ite mN.compl measurable_const
  · have hae : ∀ᵐ ω ∂μ, ω ∉ N := ae_iff.mpr (by simpa using hzero)
    filter_upwards [hae] with ω hω
    simp [F,hω]

theorem isOpen_fullEndpointDomain : IsOpen (SHEEndpointDomain (univ : Set ℝ)) := by
  unfold SHEEndpointDomain
  simp only [mem_univ,true_and]
  exact isOpen_lt continuous_fst.snd continuous_snd.snd

private noncomputable def bulkCenteredHeight (T : ℝ) (e : SHEEndpointDomain univ) (h : ℝ) : ℝ :=
  2^(1/3:ℝ)/T^(1/3:ℝ)*(h+T*(e.val.2.2-e.val.1.2)/24)

private theorem continuous_bulkCenteredHeight (T : ℝ) {f : SHEEndpointDomain univ → ℝ}
    (hf : Continuous f) : Continuous (fun e ↦ bulkCenteredHeight T e (f e)) := by
  unfold bulkCenteredHeight
  fun_prop

/-- The continuously clipped Robin sheet defines a measurable random
variable in the compact-open path space of all directed endpoints. -/
theorem exists_measurable_bulkRobinField {T α : ℝ} (hT : 0 < T) (β : ℝ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) :
    ∃ X : (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ), Measurable X ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
        X ω e = 2^(1/3:ℝ)/T^(1/3:ℝ)*
          (log (R.kernel (bulkClippedEndpoints hT β e) ω)+T*(e.val.2.2-e.val.1.2)/24) := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  let f (ω : NoiseTests → ℝ) (e : SHEEndpointDomain univ) :=
    bulkCenteredHeight T e (log (R.kernel (bulkClippedEndpoints hT β e) ω))
  have mf (e : SHEEndpointDomain univ) : Measurable (fun ω ↦ f ω e) := by
    have hm : Measurable (R.kernel (bulkClippedEndpoints hT β e)) := mR.comp (measurable_const.prodMk measurable_id)
    unfold f bulkCenteredHeight
    fun_prop
  refine exists_measurable_continuousField f mf ?_
  filter_upwards [R.ae_continuous_and_holder,R.ae_pos_robin α] with ω hC hp
  exact continuous_bulkCenteredHeight T
    ((hC.1.comp (continuous_bulkClippedEndpoints hT β)).log fun e ↦ (hp (bulkClippedEndpoints hT β e)).ne')

/-- The full-space comparison sheet in the manuscript's scaling is a
measurable compact-open random field. -/
theorem exists_measurable_bulkFullField {T : ℝ} (hT : 0 < T) (β : ℝ)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) :
    ∃ X : (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ), Measurable X ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
        X ω e = 2^(1/3:ℝ)/T^(1/3:ℝ)*
          (log (F.kernel (bulkRescaledEndpoints hT β e) ω)+T*(e.val.2.2-e.val.1.2)/24) := by
  let : LocallyCompactSpace (SHEEndpointDomain univ) := isOpen_fullEndpointDomain.locallyCompactSpace
  let f (ω : NoiseTests → ℝ) (e : SHEEndpointDomain univ) :=
    bulkCenteredHeight T e (log (F.kernel (bulkRescaledEndpoints hT β e) ω))
  have mf (e : SHEEndpointDomain univ) : Measurable (fun ω ↦ f ω e) := by
    have hm : Measurable (F.kernel (bulkRescaledEndpoints hT β e)) := mF.comp (measurable_const.prodMk measurable_id)
    unfold f bulkCenteredHeight
    fun_prop
  refine exists_measurable_continuousField f mf ?_
  filter_upwards [F.ae_continuous_and_holder,F.ae_pos_full] with ω hC hp
  exact continuous_bulkCenteredHeight T
    ((hC.1.comp (continuous_bulkRescaledEndpoints hT β)).log fun e ↦ (hp (bulkRescaledEndpoints hT β e)).ne')

/-- Translating the bulk window to the origin preserves the law of the
entire rescaled full-space field, as a compact-open random variable. -/
theorem map_bulkFullField_eq_untranslated {T : ℝ} (hT : 0 < T) (β : ℝ)
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (X Y : (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (mX : Measurable X)
    (hX : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
        X ω e = 2^(1/3:ℝ)/T^(1/3:ℝ)*
          (log (F.kernel (bulkRescaledEndpoints hT β e) ω)+T*(e.val.2.2-e.val.1.2)/24))
    (hY : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e,
        Y ω e = 2^(1/3:ℝ)/T^(1/3:ℝ)*
          (log (F.kernel (bulkRescaledEndpoints hT 0 e) ω)+T*(e.val.2.2-e.val.1.2)/24)) :
    whiteNoiseLaw.map X = whiteNoiseLaw.map Y := by
  let s := T^(2/3:ℝ)*β
  let hmp := measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) 0 s
  let η := reindexWhiteNoise hmp
  have hp : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise hmp
  have he (e : SHEEndpointDomain univ) : spatialAffineSHEEndpoint 1 0 s (bulkRescaledEndpoints hT 0 e) =
      bulkRescaledEndpoints hT β e := by
    apply Subtype.ext
    simp [spatialAffineSHEEndpoint,spatialAffineOnTime,bulkRescaledEndpoints,bulkRescaledPosition,s,mul_add,add_comm]
  have h := F.ae_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) 0 s
  have heq : X ∘ η =ᵐ[whiteNoiseLaw] Y := by
    filter_upwards [h,hp.quasiMeasurePreserving.ae hX,hY] with ω hω hx hy
    ext e
    rw [Function.comp_apply,hx,hy]
    have hk := hω (bulkRescaledEndpoints hT 0 e)
    rw [he] at hk
    have hk' : F.kernel (bulkRescaledEndpoints hT β e) (η ω) = F.kernel (bulkRescaledEndpoints hT 0 e) ω := by
      simpa [η,hmp] using hk
    rw [hk']
  calc
    _ = whiteNoiseLaw.map (X ∘ η) := by rw [← Measure.map_map mX hp.measurable,hp.map_eq]
    _ = _ := Measure.map_congr heq

end HalfSpaceKPZ.Polymer
