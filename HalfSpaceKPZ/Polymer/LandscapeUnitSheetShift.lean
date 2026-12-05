module

public import HalfSpaceKPZ.Polymer.AirySheetLastPassage
public import HalfSpaceKPZ.Polymer.LandscapeSHEComposition
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import HalfSpaceKPZ.Probability.SHEContinuousSymmetry

/-! # Diagonal spatial stationarity of the actual full-space sheet -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The full-space unit-time field has the required diagonal spatial
stationarity already at every finite scaling parameter. -/
theorem map_airySheetDiagonalShift_unitSHE
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (Y : (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : Measurable Y)
    (hY : ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y ω w =
      landscapeSHEHeight Z hT ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (a : ℝ) :
    (whiteNoiseLaw.map Y).map (airySheetDiagonalShift a) = whiteNoiseLaw.map Y := by
  let scale := landscapeSHESpatialScale T
  let r := scale*a
  let hε := (show (1:ℝ)^2=1 by norm_num)
  let h := measurePreserving_spatialAffineOnTime hε 0 r
  let η := reindexWhiteNoise h
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise h
  let E (w : ℝ × ℝ) : SHEEndpointDomain univ := ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩
  have hE (w : ℝ × ℝ) :
      bulkRescaledEndpoints hT 0 (E (a+w.1,a+w.2)) =
        spatialAffineSHEEndpoint 1 0 r (bulkRescaledEndpoints hT 0 (E w)) := by
    apply Subtype.ext
    simp only [E,bulkRescaledEndpoints,bulkRescaledPosition,spatialAffineSHEEndpoint,spatialAffineOnTime,
      landscapeSHESpatialScale,scale,r,mul_zero,zero_add,add_zero,one_mul]
    apply Prod.ext <;> apply Prod.ext <;> ring
  have hS : (airySheetDiagonalShift a) ∘ Y ∘ η =ᵐ[whiteNoiseLaw] Y := by
    filter_upwards [hη.quasiMeasurePreserving.ae hY,hY,Z.ae_spatialAffineOnTime hε 0 r] with ω h₁ h₂ hZ
    apply ContinuousMap.ext
    intro w
    change Y (η ω) (a+w.1,a+w.2) = Y ω w
    rw [h₁,h₂,landscapeSHEHeight,landscapeSHEHeight]
    change (Real.log (Z.kernel (bulkRescaledEndpoints hT 0 (E (a+w.1,a+w.2))) (η ω))+
        T*(1-0)/24)/landscapeSHEInverseTemperature T =
      (Real.log (Z.kernel (bulkRescaledEndpoints hT 0 (E w)) ω)+T*(1-0)/24)/landscapeSHEInverseTemperature T
    rw [hE]
    have hK := hZ (bulkRescaledEndpoints hT 0 (E w))
    change Z.kernel (spatialAffineSHEEndpoint 1 0 r (bulkRescaledEndpoints hT 0 (E w))) (η ω) = _ at hK
    simp only [mul_zero,zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_div,sub_zero,Real.exp_zero,one_mul] at hK
    rw [hK]
  have mS := (continuous_airySheetDiagonalShift a).measurable.comp mY
  rw [Measure.map_map (continuous_airySheetDiagonalShift a).measurable mY]
  calc
    _ = (whiteNoiseLaw.map η).map (airySheetDiagonalShift a ∘ Y) :=
      congrArg (fun μ : Measure (NoiseTests → ℝ) ↦ μ.map (airySheetDiagonalShift a ∘ Y)) hη.map_eq.symm
    _ = _ := by
      rw [Measure.map_map mS hη.measurable]
      exact Measure.map_congr hS

/-- Diagonal spatial stationarity passes to every compact-open
subsequential limit of the actual full-space sheet. -/
theorem map_airySheetDiagonalShift_of_unitSHE_tendsto
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight Z (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (h : TendstoInDistribution Y atTop id (fun _ ↦ whiteNoiseLaw) σ.toMeasure) (a : ℝ) :
    σ.toMeasure.map (airySheetDiagonalShift a) = σ.toMeasure := by
  let F := airySheetDiagonalShift a
  have hYlaw : ∀ n : ℕ, (whiteNoiseLaw.map (F ∘ Y n)) = whiteNoiseLaw.map (Y n) := by
    intro n
    rw [← Measure.map_map (continuous_airySheetDiagonalShift a).measurable (mY n)]
    exact map_airySheetDiagonalShift_unitSHE Z (hT n) (Y n) (mY n) (hY n) a
  have h₁ := (h.continuous_comp (continuous_airySheetDiagonalShift a)).tendsto
  have h₂ := h.tendsto
  simp only [Function.comp_id,Measure.map_id] at h₁ h₂
  change Tendsto (fun n ↦ (whiteNoiseLaw.map (F ∘ Y n)).toProbabilityMeasure) atTop
    (𝓝 (σ.map F)) at h₁
  have h₃ : Tendsto (fun n ↦ (whiteNoiseLaw.map (Y n)).toProbabilityMeasure) atTop (𝓝 (σ.map F)) :=
    h₁.congr fun n ↦ by
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [Measure.coe_toProbabilityMeasure] using hYlaw n
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h₃ h₂)

end HalfSpaceKPZ.Polymer
