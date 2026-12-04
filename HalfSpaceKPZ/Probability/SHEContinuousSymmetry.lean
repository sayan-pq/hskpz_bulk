module

public import HalfSpaceKPZ.Probability.SHEContinuousVersions
public import HalfSpaceKPZ.Probability.SHESpatialSymmetry
public import HalfSpaceKPZ.Probability.SHETimeTranslation
import Mathlib.Tactic.FunProp

/-! # Transformation laws on a common event for continuous SHE kernels -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ

/-- Transport an identity of chaos kernels to the continuous versions at
every endpoint on one event. -/
theorem ContinuousSHEVersion.ae_transport
    {p p' : ℝ → ℝ → ℝ → ℝ} {H : ∀ d, GaussianKernelBound p d} {H' : ∀ d, GaussianKernelBound p' d}
    {S S' : Set ℝ} (Z : ContinuousSHEVersion H S) (Z' : ContinuousSHEVersion H' S')
    {η : (NoiseTests → ℝ) → (NoiseTests → ℝ)} (hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw)
    (E : SHEEndpointDomain S → SHEEndpointDomain S') (hE : Continuous E)
    (c : SHEEndpointDomain S → ℝ) (hc : Continuous c)
    (h : ∀ x : SHEEndpointDomain S,
      Lp.compMeasurePreserving η hη
        (sheChaosKernel (H' ((E x).val.2.2-(E x).val.1.2)) (E x).property.2.2) =
      c x • sheChaosKernel (H (x.val.2.2-x.val.1.2)) x.property.2.2) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ x, Z'.kernel (E x) (η ω) = c x * Z.kernel x ω := by
  apply ae_forall_eq_of_ae_continuous
  · exact (hη.quasiMeasurePreserving.ae Z'.ae_continuous_and_holder).mono
      fun ω hω ↦ hω.1.comp hE
  · exact Z.ae_continuous_and_holder.mono fun ω hω ↦ hc.mul hω.1
  · intro x
    let U := sheChaosKernel (H' ((E x).val.2.2-(E x).val.1.2)) (E x).property.2.2
    let V := sheChaosKernel (H (x.val.2.2-x.val.1.2)) x.property.2.2
    exact (hη.quasiMeasurePreserving.ae_eq_comp (Z'.ae_eq (E x))).symm.trans
      ((Lp.coeFn_compMeasurePreserving U hη).symm.trans
        ((h x ▸ Lp.coeFn_smul (c x) V).trans ((Z.ae_eq x).const_smul (c x))))

/-- Translate both endpoint times by the same amount. -/
@[expose] def shiftSHEEndpointTime {S : Set ℝ} (δ : ℝ) (x : SHEEndpointDomain S) : SHEEndpointDomain S :=
  ⟨(shiftTime δ x.val.1,shiftTime δ x.val.2),x.property.1,x.property.2.1,snd_shiftTime_lt δ x.property.2.2⟩

theorem continuous_shiftSHEEndpointTime {S : Set ℝ} (δ : ℝ) :
    Continuous (shiftSHEEndpointTime (S := S) δ) := by
  apply Continuous.subtype_mk
  change Continuous (fun x : SHEEndpointDomain S ↦ (shiftTime δ x.val.1,shiftTime δ x.val.2))
  unfold shiftTime
  fun_prop

/-- A time translation acts on a continuous version at every endpoint. -/
theorem ContinuousSHEVersion.ae_shiftTime
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ d, GaussianKernelBound p d} {S : Set ℝ}
    (Z : ContinuousSHEVersion H S) (δ : ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ x,
      Z.kernel (shiftSHEEndpointTime δ x) (reindexWhiteNoise (measurePreserving_shiftTime δ) ω) =
        Z.kernel x ω := by
  have h := Z.ae_transport Z (measurePreserving_reindexWhiteNoise (measurePreserving_shiftTime δ))
    (shiftSHEEndpointTime δ) (continuous_shiftSHEEndpointTime δ) (fun _ ↦ 1) continuous_const (fun x ↦ by
      simpa only [one_smul, shiftSHEEndpointTime] using sheChaosKernel_shiftTime H δ x.val.1 x.val.2 x.property.2.2)
  simpa only [one_mul] using h

/-- Reverse the order of the endpoints and negate their times. -/
@[expose] def reverseSHEEndpointTime {S : Set ℝ} (x : SHEEndpointDomain S) : SHEEndpointDomain S :=
  ⟨(reflectTime x.val.2,reflectTime x.val.1),x.property.2.1,x.property.1,reflectTime_snd_lt x.property.2.2⟩

theorem continuous_reverseSHEEndpointTime {S : Set ℝ} :
    Continuous (reverseSHEEndpointTime (S := S)) := by
  apply Continuous.subtype_mk
  change Continuous (fun x : SHEEndpointDomain S ↦ (reflectTime x.val.2,reflectTime x.val.1))
  unfold reflectTime
  fun_prop

/-- Time reversal for any continuous version with a symmetric deterministic kernel. -/
theorem ContinuousSHEVersion.ae_reverseTime
    {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ d, GaussianKernelBound p d} {S : Set ℝ}
    (Z : ContinuousSHEVersion H S) (hp : ∀ d x y, p d x y = p d y x) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ x,
      Z.kernel (reverseSHEEndpointTime x) (reindexWhiteNoise measurePreserving_reflectTime ω) =
        Z.kernel x ω := by
  have h := Z.ae_transport Z (measurePreserving_reindexWhiteNoise measurePreserving_reflectTime)
    reverseSHEEndpointTime continuous_reverseSHEEndpointTime (fun _ ↦ 1) continuous_const (fun x ↦ by
      simpa only [one_smul, reverseSHEEndpointTime] using sheChaosKernel_reflectTime H hp x.val.1 x.val.2 x.property.2.2)
  simpa only [one_mul] using h

/-- The full-space endpoint map for translations, reflections and shears. -/
@[expose] def spatialAffineSHEEndpoint (ε v r : ℝ) (x : SHEEndpointDomain univ) : SHEEndpointDomain univ :=
  ⟨(spatialAffineOnTime ε v r x.val.1,spatialAffineOnTime ε v r x.val.2),
    mem_univ _,mem_univ _,x.property.2.2⟩

theorem continuous_spatialAffineSHEEndpoint (ε v r : ℝ) :
    Continuous (spatialAffineSHEEndpoint ε v r) := by
  apply Continuous.subtype_mk
  change Continuous (fun x : SHEEndpointDomain univ ↦
    (spatialAffineOnTime ε v r x.val.1,spatialAffineOnTime ε v r x.val.2))
  unfold spatialAffineOnTime
  fun_prop

/-- The simultaneous full-space spatial symmetry and shear law, including
the deterministic parabolic factor. -/
theorem ContinuousSHEVersion.ae_spatialAffineOnTime
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    {ε : ℝ} (hε : ε^2 = 1) (v r : ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ x,
      Z.kernel (spatialAffineSHEEndpoint ε v r x)
        (reindexWhiteNoise (measurePreserving_spatialAffineOnTime hε v r) ω) =
      Real.exp (-ε*v*(x.val.2.1-x.val.1.1)-v^2*(x.val.2.2-x.val.1.2)/2) * Z.kernel x ω := by
  apply Z.ae_transport Z (measurePreserving_reindexWhiteNoise (measurePreserving_spatialAffineOnTime hε v r))
    (spatialAffineSHEEndpoint ε v r) (continuous_spatialAffineSHEEndpoint ε v r) _ (by fun_prop)
  intro x
  exact fullSHEKernel_spatialAffineOnTime hε v r x.val.1.2 x.val.1.1 x.val.2.2 x.val.2.1 x.property.2.2

end HalfSpaceKPZ
