module

public import HalfSpaceKPZ.Polymer.LandscapeLimitParabolicTails
public import HalfSpaceKPZ.Polymer.LandscapeEndpointCharts

/-! # Parabolic tails on arbitrary compact sets -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- A finite chart cover yields an exponential tail for the corrected
height supremum over any compact subset of the endpoint domain. -/
theorem exists_landscapeParabolicField_compact_exp_tail_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (X : ℕ → (NoiseTests → ℝ) → C(SHEEndpointDomain univ,ℝ))
    (hX : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ e, X n ω e = landscapeSHEHeight Z (hT n) e ω)
    (L : Ω → C(SHEEndpointDomain univ,ℝ))
    (hL : TendstoInDistribution X atTop L (fun _ => whiteNoiseLaw) ν)
    (K : Set (SHEEndpointDomain univ)) (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ᶠ n : ℕ in atTop,
      ν {ω | ∃ e ∈ K, B*((n:ℝ)+1) < |landscapeParabolicField (L ω) e|} ≤ C*(1/2:ℝ≥0∞)^n := by
  classical
  let U (b : LandscapeEndpointChart) := interior (range b.point)
  have hU : K ⊆ ⋃ b, U b := by
    intro e _
    obtain ⟨b,hb⟩ := exists_landscapeEndpointChart_mem_nhds e
    exact mem_iUnion.mpr ⟨b,mem_interior_iff_mem_nhds.mpr hb⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U (fun _ => isOpen_interior) hU
  choose B hB C hC hTail using fun b : s =>
    exists_landscapeParabolicField_box_exp_tail_of_tendstoInDistribution Z mZ hLaw T hT hScale X hX L hL
      b.val.lower b.val.width (fun i => ⟨(b.val.width_pos i).le,b.val.width_le i⟩) b.val.time_separated
  let B₀ := 1+∑ j : s, B j
  let C₀ := ∑ j : s, C j
  have hsum : 0 ≤ ∑ j : s, B j := Finset.sum_nonneg (fun j _ => (hB j).le)
  have hB₀ : 0 < B₀ := by
    change 0 < 1 + ∑ j : s, B j
    linarith
  refine ⟨B₀,hB₀,C₀,?_ ,?_⟩
  · exact ENNReal.sum_ne_top.mpr fun j _ => hC j
  · have hTails : ∀ᶠ n : ℕ in atTop, ∀ b : s, ν {ω | ∃ u : UnitCube (Fin 4), B b*((n:ℝ)+1) <
        |landscapeParabolicField (L ω) (b.val.point u)|} ≤ C b*(1/2:ℝ≥0∞)^n :=
      Filter.eventually_all.mpr hTail
    filter_upwards [hTails] with n hn
    let E (b : s) := {ω | ∃ u : UnitCube (Fin 4), B b*((n:ℝ)+1) <
      |landscapeParabolicField (L ω) (b.val.point u)|}
    have hInc : {ω | ∃ e ∈ K, B₀*((n:ℝ)+1) < |landscapeParabolicField (L ω) e|}
        ⊆ ⋃ b : s, E b := by
      rintro ω ⟨e,he,hbad⟩
      obtain ⟨b,hsb,hb⟩ := mem_iUnion₂.mp (hs he)
      obtain ⟨u,rfl⟩ := interior_subset hb
      let b' : s := ⟨b,hsb⟩
      refine mem_iUnion.mpr ⟨b',u,?_⟩
      have hB' : B b' ≤ B₀ := (Finset.single_le_sum
        (fun j _ => (hB j).le) (Finset.mem_univ b')).trans (by
          change (∑ j : s, B j) ≤ 1 + ∑ j : s, B j
          linarith)
      exact (mul_le_mul_of_nonneg_right hB' (by positivity)).trans_lt hbad
    calc
      _ ≤ ν (⋃ b : s, E b) := measure_mono hInc
      _ ≤ ∑' b : s, ν (E b) := measure_iUnion_le E
      _ ≤ ∑' b : s, C b*(1/2:ℝ≥0∞)^n := tsum_le_tsum hn
      _ = _ := by rw [tsum_fintype,Finset.sum_mul]

end HalfSpaceKPZ.Polymer
