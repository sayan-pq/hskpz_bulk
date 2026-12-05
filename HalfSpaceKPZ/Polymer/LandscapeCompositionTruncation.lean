module

public import HalfSpaceKPZ.Polymer.LandscapeCompactComposition
public import HalfSpaceKPZ.Polymer.LandscapeCutTightness

/-! # Removing the finite spatial cutoff in the composition error -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Conditional on the scalar crossover law, compact soft composition approximates the
full scaled height in probability at a fixed cut, in the limit of large windows
and then large times. The interval is fixed on the macroscopic scale for each radius. -/
theorem eventually_measure_landscapeSHE_compactComposition_error_lt
    (Z : ContinuousSHEVersion fullSHEKernelBound univ) (mZ : Measurable (Function.uncurry Z.kernel))
    (hLaw : FullSHEAiryCrossoverLaw Z) (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (a b : SpaceTime) (r : ℝ) (har : a.2 < r) (hrb : r < b.2)
    {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    let d := a.1+(b.1-a.1)/(b.2-a.2)*(r-a.2)
    let q := (b.2-a.2)^(2/3:ℝ)/2^(1/3:ℝ)
    let e : SHEEndpointDomain univ := ⟨(a,b),mem_univ _,mem_univ _,har.trans hrb⟩
    let f (N : ℕ) (ω : NoiseTests → ℝ) (z : ℝ) :=
      landscapeSHEHeight Z (hT N) ⟨(a,(z,r)),mem_univ _,mem_univ _,har⟩ ω +
      landscapeSHEHeight Z (hT N) ⟨((z,r),b),mem_univ _,mem_univ _,hrb⟩ ω
    ∀ᶠ M : ℝ in atTop, 0 < M ∧ ∀ᶠ N in atTop,
      whiteNoiseLaw {ω |
        ε < |landscapeSHEHeight Z (hT N) e ω -
          (compactLaplaceValue (landscapeSHEInverseTemperature (T N)) (d-M*q) (d+M*q) (f N ω) +
            Real.log (landscapeSHESpatialScale (T N))/landscapeSHEInverseTemperature (T N))|} < η := by
  intro d q e f
  let σ (N : ℕ) := landscapeSHESpatialScale (T N)
  let β (N : ℕ) := landscapeSHEInverseTemperature (T N)
  let x (N : ℕ) := σ N*a.1
  let y (N : ℕ) := σ N*b.1
  let s (N : ℕ) := T N*a.2
  let t (N : ℕ) := T N*b.2
  let zt (N : ℕ) := T N*r
  have hsr (N : ℕ) : s N < zt N := mul_lt_mul_of_pos_left har (hT N)
  have hrt (N : ℕ) : zt N < t N := mul_lt_mul_of_pos_left hrb (hT N)
  have hΔ : 0 < b.2-a.2 := sub_pos.mpr (har.trans hrb)
  have hΔeq (N : ℕ) : t N-s N = T N*(b.2-a.2) := by unfold t s; ring
  have hD : Tendsto (fun N => t N-s N) atTop atTop := by
    simpa only [hΔeq] using hScale.atTop_mul_const hΔ
  have htail := tendsto_sup_measure_fullSHECutMassRatio_lt_half_chord_of_crossoverLaw
    Z mZ hLaw x y s t zt hsr hrt hD
  have hW (N : ℕ) (M : ℝ) :
      σ N*(M*q) = M*(t N-s N)^(2/3:ℝ) := by
    rw [hΔeq,Real.mul_rpow (hT N).le hΔ.le]
    unfold σ landscapeSHESpatialScale q
    field_simp [(Real.rpow_pos_of_pos two_pos (1/3:ℝ)).ne']
  have hcenter (N : ℕ) :
      x N+(y N-x N)/(t N-s N)*(zt N-s N) = σ N*d := by
    rw [hΔeq]
    unfold x y zt s d
    field_simp [(hT N).ne',hΔ.ne']
  have hβ : Tendsto β atTop atTop := tendsto_landscapeSHEInverseTemperature.comp hScale
  filter_upwards [eventually_gt_atTop (0:ℝ),htail.eventually_lt_const hη] with M hM hMtail
  refine ⟨hM,?_⟩
  filter_upwards [(hβ.const_div_atTop (Real.log 2)).eventually_lt_const hε] with N hεN
  have hwindow : Icc (σ N*(d-M*q)) (σ N*(d+M*q)) =
      Icc (x N+(y N-x N)/(t N-s N)*(zt N-s N)-M*(t N-s N)^(2/3:ℝ))
        (x N+(y N-x N)/(t N-s N)*(zt N-s N)+M*(t N-s N)^(2/3:ℝ)) := by
    simp only [hcenter, mul_sub (σ N) d (M*q), mul_add (σ N) d (M*q), hW]
  refine (measure_mono_ae (t := {ω |
    fullSHECutMassRatio Z (x N,s N) (y N,t N) (zt N) (hsr N) (hrt N)
      (Icc (σ N*(d-M*q)) (σ N*(d+M*q))) ω < 1/2}) ?_).trans_lt ?_
  · filter_upwards [ae_landscapeSHE_compactComposition_error Z] with ω hω hbad
    by_contra! hmass
    have h := hω (T N) (hT N) a b r (d-M*q) (d+M*q) har hrb hmass
    have hn := h.1
    have hupper := h.2
    change ε < |landscapeSHEHeight Z (hT N) e ω -
      (compactLaplaceValue (β N) (d-M*q) (d+M*q) (f N ω)+Real.log (σ N)/β N)| at hbad
    change 0 ≤ landscapeSHEHeight Z (hT N) e ω -
      (compactLaplaceValue (β N) (d-M*q) (d+M*q) (f N ω)+Real.log (σ N)/β N) at hn
    rw [abs_of_nonneg hn] at hbad
    exact (not_lt_of_ge (hupper.trans hεN.le)) hbad
  · rw [hwindow]
    exact (le_iSup_of_le N le_rfl).trans_lt hMtail

end HalfSpaceKPZ.Polymer
