module

public import HalfSpaceKPZ.Polymer.OConnellYorGaussianRankedPaths
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetTightness
public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetOnePoint
public import HalfSpaceKPZ.Polymer.ACQBackwardFredholmEquality
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedStationarity
import HalfSpaceKPZ.Probability.LocalHolderVersions

/-! # Rescaled continuum ranked curves and their exact top curve -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- Apply the physical (1:2:3) scale and the common linear-time centering
to every rank at a fixed positive duration. -/
@[expose] def oyLargeDurationRankedPaths {t : ℝ} {ht : 0 < t} (G : OYGaussianRankedPathVersion t ht)
    (ω : NoiseTests → ℝ) (m : ℕ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ (G.paths ω m (landscapeSHESpatialScale t*x)+t/24)/landscapeSHEInverseTemperature t,by fun_prop⟩

theorem measurable_oyLargeDurationRankedPaths {t : ℝ} {ht : 0 < t} (G : OYGaussianRankedPathVersion t ht) :
    Measurable (oyLargeDurationRankedPaths G) := Measurable.of_eval fun m ↦
  ContinuousMap.measurable_iff_eval.mpr fun x ↦
    (((ContinuousMap.measurable_eval (landscapeSHESpatialScale t*x)).comp
      ((measurable_pi_apply m).comp G.measurable_paths)).add_const _).div_const _

/-- Restore the physical parabola of every ranked path and then translate
by the same amount in the common spatial parameter. -/
@[expose] def oyRestoredRankedPaths {t : ℝ} {ht : 0 < t} (G : OYGaussianRankedPathVersion t ht)
    (a : ℝ) (ω : NoiseTests → ℝ) (m : ℕ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ G.paths ω m (x+a)+(x+a)^2/(2*t),by fun_prop⟩

theorem measurable_oyRestoredRankedPaths {t : ℝ} {ht : 0 < t} (G : OYGaussianRankedPathVersion t ht)
    (a : ℝ) : Measurable (oyRestoredRankedPaths G a) := Measurable.of_eval fun m ↦
  ContinuousMap.measurable_iff_eval.mpr fun x ↦
    ((ContinuousMap.measurable_eval (x+a)).comp ((measurable_pi_apply m).comp G.measurable_paths)).add_const _

/-- The common shear acts simultaneously at every rank and spatial point
on the continuous parabolically restored version. -/
theorem map_oyRestoredRankedPaths_spatial_shift {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (a : ℝ) :
    whiteNoiseLaw.map (oyRestoredRankedPaths G a) = whiteNoiseLaw.map (oyRestoredRankedPaths G 0) := by
  let v := -a/t
  let Q := measurePreserving_oyCoalescingSpaceShear v
  let R := reindexWhiteNoise Q
  have hR : MeasurePreserving R whiteNoiseLaw whiteNoiseLaw := measurePreserving_reindexWhiteNoise Q
  have hV : v*t = -a := div_mul_cancel₀ _ ht.ne'
  have hEq (m : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ x,
      oyRestoredRankedPaths G a ω m x = oyRestoredRankedPaths G 0 (R ω) m x := by
    apply ae_forall_eq_of_ae_continuous
      (ae_of_all _ fun ω ↦ (oyRestoredRankedPaths G a ω m).continuous)
      (ae_of_all _ fun ω ↦ (oyRestoredRankedPaths G 0 (R ω) m).continuous)
    intro x
    have h := ae_oyParabolicGaussianCoalescingRankedLog_shear m ht v (-x)
    rw [hV,← neg_add] at h
    filter_upwards [h,G.ae_eq m (x+a),hR.quasiMeasurePreserving.ae (G.ae_eq m x)] with ω hw hx hx'
    change G.paths ω m (x+a)+(x+a)^2/(2*t) = G.paths (R ω) m (x+0)+(x+0)^2/(2*t)
    simp only [oyParabolicGaussianCoalescingRankedLog,Function.comp_apply,neg_sq] at hw
    rw [add_zero,← hx,← hx']
    exact hw
  have hPaths : oyRestoredRankedPaths G a =ᵐ[whiteNoiseLaw] (oyRestoredRankedPaths G 0) ∘ R := by
    filter_upwards [ae_all_iff.mpr hEq] with ω hω
    exact funext fun m ↦ ContinuousMap.ext (hω m)
  rw [Measure.map_congr hPaths,← Measure.map_map (measurable_oyRestoredRankedPaths G 0) hR.measurable,hR.map_eq]

/-- The exact spatial and height scales transform variance one into
variance two. -/
theorem landscapeSHESpatialScale_eq_two_inverseTemperature_sq {t : ℝ} (ht : 0 < t) :
    landscapeSHESpatialScale t = 2*(landscapeSHEInverseTemperature t)^2 := by
  have hPow (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^2 = x^(2/3:ℝ) := by
    rw [← rpow_mul_natCast hx]
    norm_num
  have hTwo : (2:ℝ)/2^(2/3:ℝ) = (2:ℝ)^(1/3:ℝ) := by
    calc
      _ = (2:ℝ)^(1:ℝ)/2^(2/3:ℝ) := by rw [rpow_one]
      _ = _ := by rw [← rpow_sub two_pos]; norm_num
  rw [landscapeSHESpatialScale,landscapeSHEInverseTemperature,div_pow,hPow t ht.le,hPow 2 two_pos.le,
    ← mul_div_assoc,mul_comm 2, mul_div_assoc,hTwo,mul_comm]

private theorem landscapeSHEInverseTemperature_cube {t : ℝ} (ht : 0 < t) :
    (landscapeSHEInverseTemperature t)^3 = t/2 := by
  have hPow (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
    rw [← rpow_mul_natCast hx]
    norm_num
  rw [landscapeSHEInverseTemperature,div_pow,hPow t ht.le,hPow 2 two_pos.le]

/-- The parabola of the large-duration line law has exact coefficient one. -/
theorem landscapeSHESpatialScale_sq_div {t : ℝ} (ht : 0 < t) :
    (landscapeSHESpatialScale t)^2/(2*t) = landscapeSHEInverseTemperature t := by
  apply (div_eq_iff (mul_ne_zero two_ne_zero ht.ne')).mpr
  rw [landscapeSHESpatialScale_eq_two_inverseTemperature_sq ht]
  let b := landscapeSHEInverseTemperature t
  change (2*b^2)^2 = b*(2*t)
  have h := congrArg (fun u : ℝ ↦ 4*b*u) (landscapeSHEInverseTemperature_cube ht)
  change 4*b*b^3 = 4*b*(t/2) at h
  nlinarith only [h]

/-- Restore the unit parabola to every (1:2:3)-scaled ranked curve. -/
@[expose] def oyLargeDurationRestoredRankedPaths {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (a : ℝ) (ω : NoiseTests → ℝ) (m : ℕ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ oyLargeDurationRankedPaths G ω m (x+a)+(x+a)^2,by fun_prop⟩

/-- The entire scaled ranked law is spatially stationary after adding the
unit parabola, at each physical duration. -/
theorem map_oyLargeDurationRestoredRankedPaths_spatial_shift {t : ℝ} {ht : 0 < t}
    (G : OYGaussianRankedPathVersion t ht) (a : ℝ) :
    whiteNoiseLaw.map (oyLargeDurationRestoredRankedPaths G a) =
      whiteNoiseLaw.map (oyLargeDurationRestoredRankedPaths G 0) := by
  let s := landscapeSHESpatialScale t
  let β := landscapeSHEInverseTemperature t
  have hβ : β ≠ 0 := (landscapeSHEInverseTemperature_pos ht).ne'
  let F (p : ℕ → C(ℝ,ℝ)) (m : ℕ) : C(ℝ,ℝ) :=
    ⟨fun x ↦ (p m (s*x)+t/24)/β,by fun_prop⟩
  have mF : Measurable F := Measurable.of_eval fun m ↦ ContinuousMap.measurable_iff_eval.mpr fun x ↦
    (((ContinuousMap.measurable_eval (s*x)).comp (measurable_pi_apply m)).add_const _).div_const _
  have hPath (c : ℝ) : oyLargeDurationRestoredRankedPaths G c = F ∘ oyRestoredRankedPaths G (s*c) := by
    funext ω m
    apply ContinuousMap.ext
    intro x
    change (G.paths ω m (s*(x+c))+t/24)/β+(x+c)^2 =
      (G.paths ω m (s*x+s*c)+(s*x+s*c)^2/(2*t)+t/24)/β
    rw [← mul_add]
    have hPar : (s*(x+c))^2/(2*t) = β*(x+c)^2 := by
      rw [mul_pow,mul_comm (s^2),mul_div_assoc,landscapeSHESpatialScale_sq_div ht,mul_comm]
    rw [hPar]
    field_simp [hβ]
    ring
  rw [hPath a,hPath 0,mul_zero,← Measure.map_map mF (measurable_oyRestoredRankedPaths G (s*a)),
    ← Measure.map_map mF (measurable_oyRestoredRankedPaths G 0),map_oyRestoredRankedPaths_spatial_shift]

private def unitNarrowWedgeEndpoint : C(ℝ,SHEEndpointDomain univ) :=
  ⟨fun x ↦ ⟨((0,0),(x,1)),mem_univ _,mem_univ _,zero_lt_one⟩,by fun_prop⟩

/-- The top curve after scaling is exactly the narrow-wedge spatial
section of the actual full-space scaled height, on the same noise. -/
theorem ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight
    {t : ℝ} {ht : 0 < t} (G : OYGaussianRankedPathVersion t ht)
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ x : ℝ,
      oyLargeDurationRankedPaths G ω 0 x = landscapeSHEHeight Z ht
        ⟨((0,0),(x,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω := by
  filter_upwards [G.ae_top_eq_log_fullSHE Z] with ω hω x
  change (G.paths ω 0 (landscapeSHESpatialScale t*x)+t/24)/landscapeSHEInverseTemperature t = _
  rw [hω,landscapeSHEHeight]
  have hEndpoint : bulkRescaledEndpoints ht 0 (unitNarrowWedgeEndpoint x) =
      ⟨((0,0),(landscapeSHESpatialScale t*x,t)),mem_univ _,mem_univ _,ht⟩ := by
    apply Subtype.ext
    simp only [bulkRescaledEndpoints,unitNarrowWedgeEndpoint,ContinuousMap.coe_mk,bulkRescaledPosition,
      landscapeSHESpatialScale,mul_zero,add_zero,zero_add,mul_one]
    rw [mul_comm ((2:ℝ)^(1/3:ℝ)) (t^(2/3:ℝ)),mul_assoc]
  change _ = (log (Z.kernel (bulkRescaledEndpoints ht 0 (unitNarrowWedgeEndpoint x)) ω)+t*(1-0)/24)/_
  rw [hEndpoint,sub_zero,mul_one]

/-- Tightness of the exact scaled top profile requires only the already
verified scalar crossover and the full-space spatial modulus. -/
theorem isTightMeasureSet_oyLargeDurationRankedPaths_top
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (G : ∀ N, OYGaussianRankedPathVersion (T N) (hT N)) :
    IsTightMeasureSet (range fun N ↦ whiteNoiseLaw.map (fun ω ↦ oyLargeDurationRankedPaths (G N) ω 0)) := by
  choose X mX hX using fun N ↦ exists_measurable_landscapeSHEHeight Z mZ (hT N)
  let E (f : C(SHEEndpointDomain univ,ℝ)) := f.comp unitNarrowWedgeEndpoint
  have hE : Continuous E := ContinuousMap.continuous_precomp unitNarrowWedgeEndpoint
  have hLaw := (isTightMeasureSet_landscapeSHEHeight_of_crossoverLaw Z mZ
    (fullSHEAiryCrossoverLaw Z) T hT hScale X mX hX).map hE
  apply hLaw.subset
  rintro _ ⟨N,rfl⟩
  refine ⟨whiteNoiseLaw.map (X N),mem_range_self N,?_⟩
  rw [Measure.map_map hE.measurable (mX N)]
  apply Measure.map_congr
  filter_upwards [hX N,ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight (G N) Z] with ω h h'
  ext x
  exact (h (unitNarrowWedgeEndpoint x)).trans (h' x).symm

/-- Each deterministic coordinate of the scaled top profile has the exact
Tracy–Widom limit with the parabolic shift. -/
theorem tendstoInDistribution_oyLargeDurationRankedPaths_top_onePoint
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (G : ∀ N, OYGaussianRankedPathVersion (T N) (hT N)) (x : ℝ) :
    TendstoInDistribution (fun N ω ↦ oyLargeDurationRankedPaths (G N) ω 0 x) atTop
      (fun v : ℝ ↦ v-x^2) (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  have h := tendstoInDistribution_landscapeUnitSheet_onePoint_of_crossoverLaw Z mZ
    (fullSHEAiryCrossoverLaw Z) T hT hScale 0 x
  simp only [sub_zero] at h
  exact h.congr (fun N ↦ (ae_oyLargeDurationRankedPaths_top_eq_landscapeSHEHeight (G N) Z).mono
    (fun ω hω ↦ (hω x).symm)) EventuallyEq.rfl

end HalfSpaceKPZ.Polymer
