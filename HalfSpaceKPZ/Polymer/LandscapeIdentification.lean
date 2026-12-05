module

public import HalfSpaceKPZ.Polymer.LandscapeGridIdentification
public import HalfSpaceKPZ.Polymer.LandscapeSheetDuration

/-! # Identification of a subsequential law from the unit-time sheet limit -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The scaled full-space height admits a measurable continuous-field version. -/
theorem exists_measurable_landscapeSHEHeight (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) {T : ℝ} (hT : 0 < T) :
    ∃ X : (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ), Measurable X ∧
      ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X ω e = landscapeSHEHeight Z hT e ω := by
  obtain ⟨X,mX,hX⟩ := exists_measurable_bulkFullField hT 0 Z mZ
  refine ⟨X,mX,?_⟩
  filter_upwards [hX] with ω hω
  intro e
  rw [hω e,landscapeSHEHeight,landscapeSHEInverseTemperature]
  field_simp [(Real.rpow_pos_of_pos hT (1/3:ℝ)).ne',(Real.rpow_pos_of_pos two_pos (1/3:ℝ)).ne']

/-- The unit-time SHEET convergence and the law of a canonical landscape
identify every given compact-open subsequential limit of the full-space heights. -/
theorem map_landscapeLimit_eq_of_unitSheetLimit
    {Ω Ω' ΩS : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace ΩS]
    {ν : Measure Ω} {μ : Measure Ω'} {νS : Measure ΩS}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] [IsProbabilityMeasure νS]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z)
    (A : ΩS → C(ℝ × ℝ,ℝ))
    (hUnit : ∀ (S : ℕ → ℝ) (hS : ∀ N, 0 < S N), Tendsto S atTop atTop →
      ∀ (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ)),
        (∀ N, Measurable (Y N)) →
        (∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y N ω w =
          landscapeSHEHeight Z (hS N) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) →
        TendstoInDistribution Y atTop A (fun _ => whiteNoiseLaw) νS)
    (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ N, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X N ω e = landscapeSHEHeight Z (hT N) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ)) (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν)
    (R : Ω' → C(SHEEndpointDomain univ,ℝ)) (mR : AEMeasurable R μ)
    (hRC : ∀ u : SHECutDomain univ, ∀ᵐ ω ∂μ, BddAbove (range (landscapeCutSlice (R ω) u)) ∧
      R ω (SHECutDomain.endpoints u) = sSup (range (landscapeCutSlice (R ω) u)))
    (hRI : ∀ {n : ℕ} (τ : Fin (n+1) → ℝ) (hτ : StrictMono τ),
      iIndepFun (fun i : Fin n => landscapeTimeSheet (hτ (Fin.castSucc_lt_succ (i := i))) ∘ R) μ)
    (hRMarg : ∀ (s t : ℝ) (hst : s < t),
      μ.map (landscapeTimeSheet hst ∘ R) = νS.map (landscapeSheetDurationRescale (t-s) ∘ A)) :
    ν.map L = μ.map R := by
  apply map_landscapeLimit_eq_of_canonicalSheetLaws Z mZ hLaw T hT hScale X hX L hL R mR hRC hRI
  intro s t hst
  let S (N : ℕ) := T N*(t-s)
  have hS (N : ℕ) : 0 < S N := mul_pos (hT N) (sub_pos.mpr hst)
  have hSgrow : Tendsto S atTop atTop := hScale.atTop_mul_const (sub_pos.mpr hst)
  choose Y mY hY using fun N => exists_measurable_landscapeSHEHeight Z mZ (hS N)
  let Y₀ (N : ℕ) := landscapeTimeSheet (zero_lt_one : (0:ℝ) < 1) ∘ Y N
  have mY₀ (N : ℕ) : Measurable (Y₀ N) := (continuous_landscapeTimeSheet zero_lt_one).measurable.comp (mY N)
  have hY₀ (N : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y₀ N ω w =
      landscapeSHEHeight Z (hS N) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω :=
    (hY N).mono fun _ h w => h _
  have he := map_landscapeTimeSheet_limit_eq_durationRescale Z hst T hT X Y₀ hX hY₀ L hL A
    (hUnit S hS hSgrow Y₀ mY₀ hY₀)
  exact he.trans (hRMarg s t hst).symm

end HalfSpaceKPZ.Polymer
