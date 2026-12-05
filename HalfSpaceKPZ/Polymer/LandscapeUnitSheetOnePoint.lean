module

public import HalfSpaceKPZ.Polymer.LandscapeSheetIdentification
public import HalfSpaceKPZ.Polymer.LandscapeParabolicShear

/-! # Exact one-point laws for unit-time SHE sheet limits -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private def unitSheetEndpoint (x y : ℝ) : SHEEndpointDomain univ :=
  ⟨((x,0),(y,1)),mem_univ _,mem_univ _,zero_lt_one⟩

/-- At every fixed spatial pair, the actual unit-time sheet height converges
in distribution to GUE Tracy–Widom shifted by the landscape parabola. -/
theorem tendstoInDistribution_landscapeUnitSheet_onePoint_of_crossoverLaw
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (T : ι → ℝ)
    (hT : ∀ n, 0 < T n) (hScale : Tendsto T l atTop) (x y : ℝ) :
    TendstoInDistribution (fun n ω => landscapeSHEHeight Z (hT n)
      ⟨((x,0),(y,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω) l
      (fun v : ℝ => v-(y-x)^2) (fun _ => whiteNoiseLaw) gueTracyWidomMeasure := by
  let e := unitSheetEndpoint x y
  let e₀ := unitSheetEndpoint 0 0
  let X (n : ι) := landscapeSHEHeight Z (hT n) e
  let Y (n : ι) := landscapeSHEHeight Z (hT n) e₀
  let γ := (2:ℝ)^(1/3:ℝ)
  let C (u : ℝ) := γ*u-(y-x)^2
  let W (n : ι) (ω : NoiseTests → ℝ) :=
    (log (Z.kernel ⟨((0,0),(0,T n)),mem_univ _,mem_univ _,hT n⟩ ω)+T n/24)/(T n)^(1/3:ℝ)
  have hC : Continuous C := by dsimp [C]; fun_prop
  have hγ : γ ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hY (n : ι) (ω : NoiseTests → ℝ) : Y n ω = γ*(W n ω) := by
    have hE : bulkRescaledEndpoints (hT n) 0 e₀ =
        ⟨((0,0),(0,T n)),mem_univ _,mem_univ _,hT n⟩ := by
      apply Subtype.ext
      simp [bulkRescaledEndpoints,bulkRescaledPosition,e₀,unitSheetEndpoint]
    unfold Y landscapeSHEHeight
    rw [hE]
    simp only [e₀,unitSheetEndpoint,sub_zero,mul_one,landscapeSHEInverseTemperature,div_div_eq_mul_div]
    unfold W γ
    ring
  have mX (n : ι) : Measurable (X n) := (((mZ.comp (measurable_const.prodMk measurable_id)).log).add_const _).div_const _
  have hE : spatialAffineSHEEndpoint 1 (y-x) x e₀ = e := by
    apply Subtype.ext
    simp [e,e₀,unitSheetEndpoint,spatialAffineSHEEndpoint,spatialAffineOnTime,sub_add_cancel]
  have hc₀ : landscapeParabolicCost e₀ = 0 := by simp [landscapeParabolicCost,e₀,unitSheetEndpoint]
  have hc₁ : landscapeParabolicCost e = (y-x)^2 := by simp [landscapeParabolicCost,e,unitSheetEndpoint]
  have hEq (n : ι) : whiteNoiseLaw.map (C ∘ W n) = whiteNoiseLaw.map (X n) := by
    obtain ⟨η,hη,hηE⟩ := exists_measurePreserving_landscapeParabolicSHEHeight_shear Z (hT n) (y-x) x
    have hAE : C ∘ W n =ᵐ[whiteNoiseLaw] X n ∘ η := by
      filter_upwards [hηE] with ω hω
      have h := hω e₀
      rw [hE] at h
      change X n (η ω) + landscapeParabolicCost e = Y n ω + landscapeParabolicCost e₀ at h
      rw [hc₀,hc₁,hY] at h
      change γ*(W n ω)-(y-x)^2 = X n (η ω)
      linarith
    rw [Measure.map_congr hAE,← Measure.map_map (mX n) hη.measurable,hη.map_eq]
  have hWt := tendstoInDistribution_fullSHE_origin_of_crossoverLaw Z mZ hLaw T hT hScale
  have hLim := hWt.continuous_comp hC
  refine ⟨fun n => (mX n).aemeasurable,by fun_prop,?_⟩
  have hlimit : C ∘ (fun v : ℝ => v/γ) = fun v => v-(y-x)^2 := by
    funext v
    change γ*(v/γ)-(y-x)^2 = v-(y-x)^2
    rw [mul_comm γ _,div_mul_cancel₀ _ hγ]
  rw [hlimit] at hLim
  exact hLim.tendsto.congr (fun n => Subtype.ext (hEq n))

/-- Every compact-open subsequential limit of the unit-duration actual
sheet has the correctly parabolically shifted Tracy–Widom marginal at
each spatial pair. -/
theorem map_landscapeUnitSheet_onePoint_eq_of_tendstoInDistribution
    (Z : ContinuousSHEVersion fullSHEKernelBound univ)
    (mZ : Measurable (Function.uncurry Z.kernel)) (hLaw : FullSHEAiryCrossoverLaw Z)
    (T : ℕ → ℝ) (hT : ∀ n, 0 < T n) (hScale : Tendsto T atTop atTop)
    (Y : ℕ → (NoiseTests → ℝ) → C(ℝ × ℝ,ℝ))
    (hY : ∀ n, ∀ᵐ ω ∂whiteNoiseLaw, ∀ w : ℝ × ℝ, Y n ω w =
      landscapeSHEHeight Z (hT n) ⟨((w.1,0),(w.2,1)),mem_univ _,mem_univ _,zero_lt_one⟩ ω)
    (σ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hS : TendstoInDistribution Y atTop id (fun _ => whiteNoiseLaw) (σ : Measure C(ℝ × ℝ,ℝ)))
    (x y : ℝ) : (σ : Measure C(ℝ × ℝ,ℝ)).map (fun f => f (x,y)) =
      gueTracyWidomMeasure.map (fun v => v-(y-x)^2) := by
  let E (f : C(ℝ × ℝ,ℝ)) := f (x,y)
  have hC : Continuous E := continuous_eval_const _
  have h₁ := hS.continuous_comp hC
  have h₂ := tendstoInDistribution_landscapeUnitSheet_onePoint_of_crossoverLaw Z mZ hLaw T hT hScale x y
  have h₂' : TendstoInDistribution (fun n => E ∘ Y n) atTop (fun v : ℝ => v-(y-x)^2)
      (fun _ => whiteNoiseLaw) gueTracyWidomMeasure := by
    apply h₂.congr (fun n => ?_) EventuallyEq.rfl
    filter_upwards [hY n] with ω hω
    exact (hω (x,y)).symm
  exact tendstoInDistribution_unique (fun n => E ∘ Y n) h₁ h₂'

end HalfSpaceKPZ.Polymer
