module

public import HalfSpaceKPZ.Polymer.LandscapeIdentification
public import HalfSpaceKPZ.Polymer.LandscapeCompactOpenTightness
public import HalfSpaceKPZ.Polymer.LandscapeParabolicShear

/-! # Uniform early-time truncation of tilted narrow-wedge heights -/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The narrow-wedge endpoint pair starting at time `δ` on the straight line
to the target `(y,1)`. -/
@[expose] def narrowWedgeStartCutEndpoint (δ y : ℝ) (hδ : δ < 1) :
    SHEEndpointDomain univ :=
  ⟨((δ*y,δ),(y,1)),mem_univ _,mem_univ _,hδ⟩

/-- The parabolically restored narrow-wedge height with its early time
segment omitted along the straight line to the endpoint. -/
@[expose] noncomputable def fullSHEParabolicHeightAfterCut
    (F : ContinuousSHEVersion fullSHEKernelBound univ) {T : ℝ} (hT : 0 < T)
    (δ y : ℝ) (hδ : δ < 1) : (NoiseTests → ℝ) → ℝ :=
  landscapeParabolicSHEHeight F hT (narrowWedgeStartCutEndpoint δ y hδ)

theorem measurable_fullSHEParabolicHeightAfterCut
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {T : ℝ} (hT : 0 < T)
    (δ y : ℝ) (hδ : δ < 1) :
    Measurable (fullSHEParabolicHeightAfterCut F hT δ y hδ) := by
  let e := narrowWedgeStartCutEndpoint δ y hδ
  have m : Measurable (F.kernel (bulkRescaledEndpoints hT 0 e)) :=
    mF.comp (measurable_const.prodMk measurable_id)
  exact (((measurable_log.comp m).add_const _).div_const _).add_const _

private theorem startCutEndpoint_shear (δ y : ℝ) (hδ : δ < 1) :
    spatialAffineSHEEndpoint 1 y 0 (narrowWedgeStartCutEndpoint δ 0 hδ) =
      narrowWedgeStartCutEndpoint δ y hδ := by
  apply Subtype.ext
  simp [spatialAffineSHEEndpoint,spatialAffineOnTime,narrowWedgeStartCutEndpoint,mul_comm]

/-- Uniform over every target, including moving targets, dropping a short
initial time fraction changes the restored height by a quantity that
becomes small in probability. The uniformity follows from exact shear
and tightness on a compact neighborhood of the zero-slope endpoint. -/
theorem eventually_measure_fullSHEParabolicHeight_startCut_le_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (T : ℕ → ℝ) (hT : ∀ N, 0 < T N) (hScale : Tendsto T atTop atTop)
    (δ : ℕ → ℝ) (hδ : ∀ j, δ j < 1) (hδ₀ : Tendsto δ atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ N y, whiteNoiseLaw {ω |
      r ≤ dist (fullSHEParabolicHeightAfterCut F (hT N) (δ j) y (hδ j) ω)
        (fullSHEParabolicHeightAfterCut F (hT N) 0 y zero_lt_one ω)} ≤ ε := by
  let XDomain := SHEEndpointDomain (univ : Set ℝ)
  let e (j : ℕ) : XDomain := narrowWedgeStartCutEndpoint (δ j) 0 (hδ j)
  let e₀ : XDomain := narrowWedgeStartCutEndpoint 0 0 zero_lt_one
  have he : Tendsto e atTop (𝓝 e₀) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun j ↦ (((δ j*0,δ j),(0,1)) : (ℝ × ℝ) × (ℝ × ℝ))) atTop
      (𝓝 (((0*0,0),(0,1)) : (ℝ × ℝ) × (ℝ × ℝ)))
    simpa only [mul_zero] using (tendsto_const_nhds (x := (0:ℝ)).prodMk_nhds hδ₀).prodMk_nhds
      (tendsto_const_nhds (x := ((0:ℝ),(1:ℝ))))
  let : LocallyCompactSpace XDomain := isOpen_fullEndpointDomain.locallyCompactSpace
  choose X mX hX using fun N ↦ exists_measurable_landscapeSHEHeight F mF (hT N)
  have hTight := isTightMeasureSet_landscapeSHEHeight_of_crossoverLaw F mF hLaw T hT hScale X mX hX
  obtain ⟨K,hK,hKp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight ε hε
  let U : Set (C(XDomain,ℝ) × XDomain) := {p | dist (p.1 p.2) (p.1 e₀) < r}
  have hU : IsOpen U := isOpen_lt
    (continuous_eval.dist ((continuous_eval_const e₀).comp continuous_fst)) continuous_const
  have hprod : K ×ˢ {e₀} ⊆ U := by
    rintro ⟨f,z⟩ ⟨_,hz⟩
    have hz' : z = e₀ := hz
    change dist (f z) (f e₀) < r
    simpa [hz'] using hr
  obtain ⟨V,W,_,hW,hKV,heW,hVW⟩ := generalized_tube_lemma hK isCompact_singleton hU hprod
  have hW₀ : W ∈ 𝓝 e₀ := hW.mem_nhds (heW rfl)
  filter_upwards [he.eventually hW₀] with j hj N y
  let A (z : ℝ) : Set (NoiseTests → ℝ) := {ω |
    r ≤ dist (fullSHEParabolicHeightAfterCut F (hT N) (δ j) z (hδ j) ω)
      (fullSHEParabolicHeightAfterCut F (hT N) 0 z zero_lt_one ω)}
  have mA z : MeasurableSet (A z) := measurableSet_le measurable_const
    ((measurable_fullSHEParabolicHeightAfterCut F mF (hT N) (δ j) z (hδ j)).dist
      (measurable_fullSHEParabolicHeightAfterCut F mF (hT N) 0 z zero_lt_one))
  change whiteNoiseLaw (A y) ≤ ε
  obtain ⟨η,hη,hηEq⟩ := exists_measurePreserving_landscapeParabolicSHEHeight_shear F (hT N) y 0
  have hTransport : η ⁻¹' A y =ᵐ[whiteNoiseLaw] A 0 := by
    filter_upwards [hηEq] with ω hω
    have h₁ := hω (e j)
    have h₀ := hω e₀
    change _ ∈ A y ↔ _ ∈ A 0
    change (r ≤ dist (landscapeParabolicSHEHeight F (hT N)
      (narrowWedgeStartCutEndpoint (δ j) y (hδ j)) (η ω))
      (landscapeParabolicSHEHeight F (hT N) (narrowWedgeStartCutEndpoint 0 y zero_lt_one) (η ω))) ↔ _
    rw [show landscapeParabolicSHEHeight F (hT N)
        (narrowWedgeStartCutEndpoint (δ j) y (hδ j)) (η ω) = _ from
        (congrArg (fun q ↦ landscapeParabolicSHEHeight F (hT N) q (η ω))
          (startCutEndpoint_shear (δ j) y (hδ j)).symm).trans h₁,
      show landscapeParabolicSHEHeight F (hT N)
        (narrowWedgeStartCutEndpoint 0 y zero_lt_one) (η ω) = _ from
        (congrArg (fun q ↦ landscapeParabolicSHEHeight F (hT N) q (η ω))
          (startCutEndpoint_shear 0 y zero_lt_one).symm).trans h₀]
    rfl
  rw [← hη.measure_preimage (mA y).nullMeasurableSet, measure_congr hTransport]
  have hSub : A 0 ≤ᵐ[whiteNoiseLaw] X N ⁻¹' Kᶜ := by
    filter_upwards [hX N] with ω hω hA
    change X N ω ∉ K
    intro hωK
    have hNear : dist (X N ω (e j)) (X N ω e₀) < r :=
      hVW (show (X N ω, e j) ∈ V ×ˢ W from ⟨hKV hωK, hj⟩)
    have hrewrite : ∀ j', fullSHEParabolicHeightAfterCut F (hT N) (δ j') 0 (hδ j') ω =
        X N ω (e j') := by
      intro j'
      rw [hω]
      simp [fullSHEParabolicHeightAfterCut,landscapeParabolicSHEHeight,landscapeParabolicCost,
        narrowWedgeStartCutEndpoint,e]
    have hrewrite₀ : fullSHEParabolicHeightAfterCut F (hT N) 0 0 zero_lt_one ω = X N ω e₀ := by
      rw [hω]
      simp [fullSHEParabolicHeightAfterCut,landscapeParabolicSHEHeight,landscapeParabolicCost,
        narrowWedgeStartCutEndpoint,e₀]
    apply not_lt_of_ge ?_ hNear
    simpa only [A, mem_ofPred_eq, hrewrite, hrewrite₀] using hA
  refine (measure_mono_ae hSub).trans ?_
  rw [← Measure.map_apply (mX N) hK.measurableSet.compl]
  exact hKp _ (mem_range_self N)

end HalfSpaceKPZ.Polymer
