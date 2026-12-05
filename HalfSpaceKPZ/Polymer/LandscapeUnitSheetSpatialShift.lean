module

public import HalfSpaceKPZ.Polymer.LandscapeUnitSheetTightness
public import HalfSpaceKPZ.Polymer.LandscapeParabolicShear

/-! # Independent shifts of the two coordinates of a corrected unit sheet -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The unit-sheet height with its deterministic quadratic cost restored. -/
@[expose] def correctedLandscapeUnitSheet (L : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  L + ⟨fun z ↦ (z.2 - z.1)^2, (continuous_snd.sub continuous_fst).pow 2⟩

theorem continuous_correctedLandscapeUnitSheet : Continuous correctedLandscapeUnitSheet :=
  continuous_id.add continuous_const

/-- Shift the source and target coordinates by independently specified amounts. -/
@[expose] def shiftedLandscapeUnitSheet (a b : ℝ) (L : C(ℝ × ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  L.comp ⟨fun z ↦ (a + z.1, b + z.2),
    (continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd)⟩

theorem continuous_shiftedLandscapeUnitSheet (a b : ℝ) :
    Continuous (shiftedLandscapeUnitSheet a b) := ContinuousMap.continuous_precomp _

/-- The actual positive-temperature unit sheet is invariant in law after
restoring the parabola and translating the two coordinates. -/
theorem map_correctedLandscapeUnitSheet_shift_eq
    (F : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (Y : (NoiseTests → ℝ) → C(ℝ × ℝ, ℝ)) (mY : Measurable Y)
    (hY : ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y ω w =
      landscapeSHEHeight F hT ⟨((w.1, 0), (w.2, 1)), mem_univ _, mem_univ _, zero_lt_one⟩ ω)
    (a b : ℝ) :
    whiteNoiseLaw.map (shiftedLandscapeUnitSheet a b ∘ correctedLandscapeUnitSheet ∘ Y) =
      whiteNoiseLaw.map (correctedLandscapeUnitSheet ∘ Y) := by
  let B := shiftedLandscapeUnitSheet a b ∘ correctedLandscapeUnitSheet ∘ Y
  have mB : Measurable B := (continuous_shiftedLandscapeUnitSheet a b).measurable.comp
    (continuous_correctedLandscapeUnitSheet.measurable.comp mY)
  obtain ⟨η, hη, hShear⟩ := exists_measurePreserving_landscapeParabolicSHEHeight_shear F hT (b-a) a
  have hEq : B ∘ η =ᵐ[whiteNoiseLaw] correctedLandscapeUnitSheet ∘ Y := by
    filter_upwards [hShear, hY, hη.quasiMeasurePreserving.ae hY] with ω hS h h'
    ext z
    let e : SHEEndpointDomain univ := ⟨((z.1, 0), (z.2, 1)), mem_univ _, mem_univ _, zero_lt_one⟩
    have hE : spatialAffineSHEEndpoint 1 (b-a) a e =
        ⟨((a + z.1, 0), (b + z.2, 1)), mem_univ _, mem_univ _, zero_lt_one⟩ := by
      apply Subtype.ext
      simp [e, spatialAffineSHEEndpoint, spatialAffineOnTime]
      constructor <;> ring
    change Y (η ω) (a + z.1, b + z.2) + ((b + z.2) - (a + z.1))^2 =
      Y ω z + (z.2 - z.1)^2
    rw [h', h]
    simpa only [landscapeParabolicSHEHeight, hE, landscapeParabolicCost, e, sub_zero, div_one] using hS e
  rw [← Measure.map_congr hEq, ← Measure.map_map mB hη.measurable, hη.map_eq]

/-- Every compact-open unit-sheet cluster preserves these two translation symmetries. -/
theorem map_correctedLandscapeUnitSheet_shift_eq_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (F : ContinuousSHEVersion fullSHEKernelBound univ) (T : ℕ → ℝ) (hT : ∀ n, 0 < T n)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ, ℝ)) (mY : ∀ n, Measurable (Y n))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight F (hT n) ⟨((w.1, 0), (w.2, 1)), mem_univ _, mem_univ _, zero_lt_one⟩ ω)
    (L : Ω → C(ℝ × ℝ, ℝ)) (hL : TendstoInDistribution Y atTop L (fun _ ↦ whiteNoiseLaw) ν)
    (a b : ℝ) :
    ν.map (shiftedLandscapeUnitSheet a b ∘ correctedLandscapeUnitSheet ∘ L) =
      ν.map (correctedLandscapeUnitSheet ∘ L) := by
  let A (n : ℕ) := correctedLandscapeUnitSheet ∘ Y n
  let B (n : ℕ) := shiftedLandscapeUnitSheet a b ∘ A n
  have hA := hL.continuous_comp continuous_correctedLandscapeUnitSheet
  have hB := hA.continuous_comp (continuous_shiftedLandscapeUnitSheet a b)
  have hBA : TendstoInDistribution B atTop (correctedLandscapeUnitSheet ∘ L)
      (fun _ ↦ whiteNoiseLaw) ν := by
    refine ⟨hB.forall_aemeasurable, hA.aemeasurable_limit, ?_⟩
    exact hA.tendsto.congr' (Eventually.of_forall fun n ↦
      Subtype.ext (map_correctedLandscapeUnitSheet_shift_eq F (hT n) (Y n) (mY n) (hY n) a b).symm)
  exact tendstoInDistribution_unique B hB hBA

end HalfSpaceKPZ.Polymer
