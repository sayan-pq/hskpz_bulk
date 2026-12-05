module

public import HalfSpaceKPZ.Polymer.LandscapeCompactOpenTightness
public import HalfSpaceKPZ.Polymer.LandscapeIdentification

/-! # Tightness of the unit-time full-space SHE sheet -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The actual unit-duration two-endpoint sheet laws are tight in the
compact-open topology conditional only on the scalar crossover identity. -/
theorem isTightMeasureSet_landscapeUnitSheet_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight Z (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) :
    IsTightMeasureSet (range fun n => whiteNoiseLaw.map (Y n)) := by
  choose X mX hX using fun n => exists_measurable_landscapeSHEHeight Z mZ (hT n)
  let E := landscapeTimeSheet (zero_lt_one : (0:ℝ)<1)
  have hE : Continuous E := continuous_landscapeTimeSheet _
  have hL (n : ℕ) : whiteNoiseLaw.map (Y n) = (whiteNoiseLaw.map (X n)).map E := by
    rw [Measure.map_map hE.measurable (mX n)]
    apply Measure.map_congr
    filter_upwards [hY n,hX n] with ω hYω hXω
    ext w
    exact (hYω w).trans (hXω _).symm
  have h := (isTightMeasureSet_landscapeSHEHeight_of_crossoverLaw Z mZ hLaw T hT hScale X mX hX).map hE
  apply h.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨whiteNoiseLaw.map (X n),mem_range_self n,(hL n).symm⟩

end HalfSpaceKPZ.Polymer
