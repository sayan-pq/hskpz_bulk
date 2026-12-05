module

public import HalfSpaceKPZ.Probability.SHEContinuousSymmetry
public import HalfSpaceKPZ.Probability.BrownianStationaryIncrements
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # The parabolic shear of a Brownian initial-data integral -/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

/-- A full-space initial-data integral over the specified set of sources. -/
@[expose] noncomputable def fullSHEInitialMass {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (S : Set ℝ) (y : ℝ)
    (B : ℝ → ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  ∫ u in S, exp (B u) * F.kernel ⟨((u,0),(y,t)),mem_univ _,mem_univ _,ht⟩ ω

/-- The full-space shear and change of variables in (3.22) act on a single
noise event, for every initial function. The transformed initial function
is recentered at the maximizer `a = b * t - x`. -/
theorem ae_boundPhaseShear {t : ℝ} (ht : 0 < t)
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (b x : ℝ) :
    let a := b*t-x
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ B : ℝ → ℝ,
      fullSHEInitialMass ht F (Ioi 0) (-x) (fun u ↦ B u+b*u)
          (reindexWhiteNoise (measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-b) a) ω) =
        exp (b^2*t/2-b*x+B a) *
          fullSHEInitialMass ht F (Ioi (-a)) 0 (fun u ↦ B (a+u)-B a) ω := by
  intro a
  filter_upwards [F.ae_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-b) a] with ω hω
  intro B
  let η := reindexWhiteNoise (measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) (-b) a)
  let f (u : ℝ) := exp (B u+b*u) * F.kernel ⟨((u,0),(-x,t)),mem_univ _,mem_univ _,ht⟩ (η ω)
  have hpre : (fun u : ℝ ↦ u+a) ⁻¹' Ioi (0:ℝ) = Ioi (-a) := by
    ext u
    simp only [mem_preimage,mem_Ioi]
    constructor <;> intro h <;> linarith
  have hTrans : (∫ u in Ioi (0:ℝ), f u) = ∫ u in Ioi (-a), f (u+a) := by
    have he : MeasurableEmbedding (fun u : ℝ ↦ u+a) := (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
    exact ((measurePreserving_add_right (volume : Measure ℝ) a).setIntegral_preimage_emb he f (Ioi 0)).symm.trans
      (by rw [hpre])
  change (∫ u in Ioi (0:ℝ), f u) = _
  rw [hTrans,fullSHEInitialMass,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  let e : SHEEndpointDomain univ := ⟨((u,0),(0,t)),mem_univ _,mem_univ _,ht⟩
  have he : spatialAffineSHEEndpoint 1 (-b) a e =
      ⟨((u+a,0),(-x,t)),mem_univ _,mem_univ _,ht⟩ := by
    apply Subtype.ext
    have ha : -(b*t)+a = -x := by unfold a; ring
    simp [spatialAffineSHEEndpoint,spatialAffineOnTime,e,ha]
  have h := hω e
  rw [he] at h
  change F.kernel _ (η ω) = exp (-1*(-b)*(0-u)-(-b)^2*(t-0)/2) * F.kernel e ω at h
  unfold f
  rw [h,← mul_assoc,← exp_add,← mul_assoc,← exp_add,add_comm u a]
  congr 2
  unfold a
  ring

end HalfSpaceKPZ.Polymer
