module

public import HalfSpaceKPZ.Polymer.DirichletMovingSlabApproximation
public import HalfSpaceKPZ.Polymer.LandscapeSHEComposition

/-! # One-point full and killed laws on moving time slabs -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The centered log kernel for equal spatial endpoints on an arbitrary
moving time slab has the one-point Tracy–Widom limit at its duration scale. -/
theorem tendstoInDistribution_fullSHE_diagonal_slab_of_crossoverLaw
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) (hLaw : FullSHEAiryCrossoverLaw F)
    (x s t : ℕ → ℝ) (hst : ∀ N, s N < t N)
    (hT : Tendsto (fun N ↦ t N - s N) atTop atTop)
    (η : ℕ → (NoiseTests → ℝ) → (NoiseTests → ℝ))
    (hη : ∀ N, MeasurePreserving (η N) whiteNoiseLaw whiteNoiseLaw) :
    TendstoInDistribution (fun N ω ↦
      (log (F.kernel ⟨((x N,s N),(x N,t N)),mem_univ _,mem_univ _,hst N⟩ (η N ω)) +
        (t N - s N)/24) / landscapeSHEInverseTemperature (t N - s N))
      atTop id (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  let u (N : ℕ) := t N - s N
  let hu (N : ℕ) : 0 < u N := sub_pos.mpr (hst N)
  let e₀ (N : ℕ) : SHEEndpointDomain univ :=
    ⟨((0,0),(0,u N)),mem_univ _,mem_univ _,hu N⟩
  let e (N : ℕ) : SHEEndpointDomain univ :=
    ⟨((x N,s N),(x N,t N)),mem_univ _,mem_univ _,hst N⟩
  let g (N : ℕ) (z : ℝ) :=
    (log z + u N/24) / landscapeSHEInverseTemperature (u N)
  have mg N : Measurable (g N) := (measurable_log.add_const _).div_const _
  have m (e' : SHEEndpointDomain univ) : Measurable (F.kernel e') :=
    mF.comp (measurable_const.prodMk measurable_id)
  have hFull := tendstoInDistribution_fullSHE_origin_of_crossoverLaw F mF hLaw u hu hT
  have hOrigin : TendstoInDistribution (fun N ↦ g N ∘ F.kernel (e₀ N)) atTop id
      (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
    let γ := (2:ℝ)^(1/3:ℝ)
    have h := tendstoInDistribution_affine_deterministic hFull (tendsto_const_nhds (x := γ))
      (tendsto_const_nhds (x := (0:ℝ)))
    refine h.congr (fun N ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · simp only [g, landscapeSHEInverseTemperature, Function.comp_apply, div_div_eq_mul_div,
        add_zero, mul_div_assoc, γ, e₀]
      ring
    · simp [id, γ]
  refine ⟨fun N ↦ ((mg N).comp ((m (e N)).comp (hη N).measurable)).aemeasurable,
    measurable_id.aemeasurable, hOrigin.tendsto.congr' (Eventually.of_forall fun N ↦ ?_)⟩
  apply Subtype.ext
  change whiteNoiseLaw.map (g N ∘ F.kernel (e₀ N)) =
    whiteNoiseLaw.map ((g N ∘ F.kernel (e N)) ∘ η N)
  rw [← Measure.map_map ((mg N).comp (m (e N))) (hη N).measurable, (hη N).map_eq,
    ← Measure.map_map (mg N) (m (e N)), ← Measure.map_map (mg N) (m (e₀ N)),
    map_full_diagonal_eq_origin_duration F mF (x N) (hst N)]

/-- The centered log killed kernel inherits the moving-slab one-point law
when the wall recedes faster than the bridge fluctuation scale. -/
theorem tendstoInDistribution_dirichlet_diagonal_slab_of_crossoverLaw
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mD : Measurable (Function.uncurry D.kernel)) (mF : Measurable (Function.uncurry F.kernel))
    (hLaw : FullSHEAiryCrossoverLaw F) (x s t : ℕ → ℝ)
    (hx : ∀ N, 0 < x N) (hst : ∀ N, s N < t N)
    (hT : Tendsto (fun N ↦ t N - s N) atTop atTop)
    (hRatio : Tendsto (fun N ↦ x N / (t N - s N)^(2/3:ℝ)) atTop atTop)
    (η : ℕ → (NoiseTests → ℝ) → (NoiseTests → ℝ))
    (hη : ∀ N, MeasurePreserving (η N) whiteNoiseLaw whiteNoiseLaw) :
    TendstoInDistribution (fun N ω ↦
      (log (D.kernel ⟨((x N,s N),(x N,t N)),(hx N).le,(hx N).le,hst N⟩ (η N ω)) +
        (t N - s N)/24) / landscapeSHEInverseTemperature (t N - s N))
      atTop id (fun _ ↦ whiteNoiseLaw) gueTracyWidomMeasure := by
  let β (N : ℕ) := landscapeSHEInverseTemperature (t N - s N)
  have hβ : Tendsto β atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp hT).atTop_div_const
      (rpow_pos_of_pos two_pos _)
  have hDiff := tendstoInMeasure_log_dirichlet_sub_full_of_crossoverLaw D F mD mF hLaw
    x s t β hx hst hT hβ hRatio η hη
  have hFull := tendstoInDistribution_fullSHE_diagonal_slab_of_crossoverLaw F mF hLaw x s t
    hst hT η hη
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hFull ?_ (fun N ↦ ?_)
  · apply TendstoInMeasure.congr_left ?_ hDiff
    intro N
    filter_upwards with ω
    simp only [Pi.sub_apply, ← sub_div, add_sub_add_right_eq_sub, β]
  · have hm : Measurable (D.kernel ⟨((x N,s N),(x N,t N)),(hx N).le,(hx N).le,hst N⟩) :=
      mD.comp (measurable_const.prodMk measurable_id)
    exact (((measurable_log.comp (hm.comp (hη N).measurable)).add_const _).div_const _).aemeasurable

end HalfSpaceKPZ.Polymer
