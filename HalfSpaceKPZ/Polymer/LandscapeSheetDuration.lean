module

public import HalfSpaceKPZ.Polymer.LandscapeSheetIndependence
public import HalfSpaceKPZ.Probability.SHEContinuousSymmetry
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # The duration normalization of the two-endpoint sheet -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Rescale a unit-time sheet to duration `d` in the (1:2:3) convention. -/
@[expose] def landscapeSheetDurationRescale (d : ℝ) (F : C(ℝ × ℝ,ℝ)) : C(ℝ × ℝ,ℝ) :=
  d^(1/3:ℝ) • F.comp ⟨(fun w => (w.1/d^(2/3:ℝ),w.2/d^(2/3:ℝ))), by fun_prop⟩

theorem continuous_landscapeSheetDurationRescale (d : ℝ) :
    Continuous (landscapeSheetDurationRescale d) := by
  let e : C(ℝ × ℝ,ℝ × ℝ) := ⟨(fun w => (w.1/d^(2/3:ℝ),w.2/d^(2/3:ℝ))), by fun_prop⟩
  change Continuous (d^(1/3:ℝ) • (fun F : C(ℝ × ℝ,ℝ) => F.comp e))
  exact (ContinuousMap.continuous_precomp e).const_smul _

/-- Time translation and the spatial scaling give an exact pointwise identity with a
unit-slab height at temperature scale `T*(t-s)`. -/
theorem ae_landscapeSHEHeight_eq_durationRescale (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    {T s t : ℝ} (hT : 0 < T) (hst : s < t) :
    let d := t-s
    let hTd : 0 < T*d := mul_pos hT (sub_pos.mpr hst)
    let η := reindexWhiteNoise (measurePreserving_shiftTime (T*s))
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ x y : ℝ,
      landscapeSHEHeight Z hT ⟨((x,s),(y,t)),mem_univ _,mem_univ _,hst⟩ (η ω) =
        d^(1/3:ℝ) * landscapeSHEHeight Z hTd
          ⟨((x/d^(2/3:ℝ),0),(y/d^(2/3:ℝ),1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω := by
  intro d hTd η
  have hd : 0 < d := sub_pos.mpr hst
  have hdpos (a : ℝ) : 0 < d^a := Real.rpow_pos_of_pos hd _
  have hx (x : ℝ) : bulkRescaledPosition (T*d) 0 (x/d^(2/3:ℝ)) = bulkRescaledPosition T 0 x := by
    unfold bulkRescaledPosition
    rw [Real.mul_rpow hT.le hd.le]
    field_simp [(hdpos (2/3:ℝ)).ne']
    ring
  have hβ : landscapeSHEInverseTemperature (T*d) = d^(1/3:ℝ)*landscapeSHEInverseTemperature T := by
    simp only [landscapeSHEInverseTemperature,Real.mul_rpow hT.le hd.le]
    ring
  filter_upwards [Z.ae_shiftTime (T*s)] with ω hω
  intro x y
  let e : SHEEndpointDomain univ := ⟨((x,s),(y,t)),mem_univ _,mem_univ _,hst⟩
  let e' : SHEEndpointDomain univ := ⟨((x/d^(2/3:ℝ),0),(y/d^(2/3:ℝ),1)),
    mem_univ _,mem_univ _,zero_lt_one⟩
  have he : shiftSHEEndpointTime (T*s) (bulkRescaledEndpoints hTd 0 e') = bulkRescaledEndpoints hT 0 e := by
    apply Subtype.ext
    simp only [shiftSHEEndpointTime,shiftTime,bulkRescaledEndpoints,e,e',hx,mul_zero,mul_one]
    congr 2
    all_goals simp [d]
    ring
  have hK := hω (bulkRescaledEndpoints hTd 0 e')
  rw [he] at hK
  change landscapeSHEHeight Z hT e (η ω) = d^(1/3:ℝ) * landscapeSHEHeight Z hTd e' ω
  unfold landscapeSHEHeight
  rw [hK,hβ]
  change (Real.log (Z.kernel (bulkRescaledEndpoints hTd 0 e') ω) + T*d/24) /
      landscapeSHEInverseTemperature T =
    d^(1/3:ℝ)*((Real.log (Z.kernel (bulkRescaledEndpoints hTd 0 e') ω)+T*d*(1-0)/24) /
      (d^(1/3:ℝ)*landscapeSHEInverseTemperature T))
  field_simp [(hdpos (1/3:ℝ)).ne',(landscapeSHEInverseTemperature_pos hT).ne']
  ring

/-- Equality of the finite-scale sheet laws after duration rescaling. -/
theorem map_landscapeTimeSheet_eq_durationRescale
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {T s t : ℝ} (hT : 0 < T) (hst : s < t)
    (X : (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (Y : (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ))
    (mX : AEMeasurable X whiteNoiseLaw)
    (hX : ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X ω e = landscapeSHEHeight Z hT e ω)
    (hY : ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y ω w =
      landscapeSHEHeight Z (mul_pos hT (sub_pos.mpr hst))
        ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) :
    whiteNoiseLaw.map (landscapeTimeSheet hst ∘ X) =
      whiteNoiseLaw.map (landscapeSheetDurationRescale (t-s) ∘ Y) := by
  let η := reindexWhiteNoise (measurePreserving_shiftTime (T*s))
  have hη : MeasurePreserving η whiteNoiseLaw whiteNoiseLaw :=
    measurePreserving_reindexWhiteNoise (measurePreserving_shiftTime (T*s))
  let A := landscapeTimeSheet hst ∘ X
  let B := landscapeSheetDurationRescale (t-s) ∘ Y
  have mA : AEMeasurable A whiteNoiseLaw := (continuous_landscapeTimeSheet hst).measurable.comp_aemeasurable mX
  have hAe : A ∘ η =ᵐ[whiteNoiseLaw] B := by
    filter_upwards [hη.quasiMeasurePreserving.ae hX,hY,ae_landscapeSHEHeight_eq_durationRescale Z hT hst]
      with ω hx hy hω
    ext w
    rcases w with ⟨x,y⟩
    change X (η ω) ⟨((x,s),(y,t)),mem_univ _,mem_univ _,hst⟩ =
      (t-s)^(1/3:ℝ)*Y ω (x/(t-s)^(2/3:ℝ),y/(t-s)^(2/3:ℝ))
    rw [hx,hy]
    exact hω x y
  change whiteNoiseLaw.map A = whiteNoiseLaw.map B
  have mA' : AEMeasurable A (whiteNoiseLaw.map η) := by rwa [hη.map_eq]
  calc
    _ = (whiteNoiseLaw.map η).map A := by rw [hη.map_eq]
    _ = whiteNoiseLaw.map (A ∘ η) := AEMeasurable.map_map_of_aemeasurable mA' hη.measurable.aemeasurable
    _ = _ := Measure.map_congr hAe

/-- A unit-slab SHEET limit identifies the law of each interval in a compact-open
subsequential limit with the exact duration scaling. -/
theorem map_landscapeTimeSheet_limit_eq_durationRescale
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {ν : Measure Ω} {ν' : Measure Ω'}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) {s t : ℝ} (hst : s < t)
    (T : ℕ → ℝ) (hT : ∀ N, 0 < T N)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ))
    (hX : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X N ω e = landscapeSHEHeight Z (hT N) e ω)
    (hY : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y N ω w =
      landscapeSHEHeight Z (mul_pos (hT N) (sub_pos.mpr hst))
        ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ)) (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν)
    (S : Ω' → C(ℝ × ℝ,ℝ)) (hS : TendstoInDistribution Y atTop S (fun _ => whiteNoiseLaw) ν') :
    ν.map (landscapeTimeSheet hst ∘ L) = ν'.map (landscapeSheetDurationRescale (t-s) ∘ S) := by
  let : MetricSpace C(ℝ × ℝ,ℝ) := UniformSpace.metricSpace _
  let A (N : ℕ) := landscapeTimeSheet hst ∘ X N
  let B (N : ℕ) := landscapeSheetDurationRescale (t-s) ∘ Y N
  have hA := hL.continuous_comp (continuous_landscapeTimeSheet hst)
  have hB := hS.continuous_comp (continuous_landscapeSheetDurationRescale (t-s))
  have he (N : ℕ) : whiteNoiseLaw.map (A N) = whiteNoiseLaw.map (B N) :=
    map_landscapeTimeSheet_eq_durationRescale Z (hT N) hst (X N) (Y N)
      (hL.forall_aemeasurable N) (hX N) (hY N)
  have hB' : TendstoInDistribution A atTop (landscapeSheetDurationRescale (t-s) ∘ S)
      (fun _ => whiteNoiseLaw) ν' := by
    refine ⟨hA.forall_aemeasurable,hB.aemeasurable_limit,?_⟩
    apply hB.tendsto.congr'
    exact Eventually.of_forall fun N => Subtype.ext (he N).symm
  have heq := tendsto_nhds_unique hA.tendsto hB'.tendsto
  exact congrArg (fun μ : ProbabilityMeasure C(ℝ × ℝ,ℝ) => (μ : Measure C(ℝ × ℝ,ℝ))) heq

end HalfSpaceKPZ.Polymer
