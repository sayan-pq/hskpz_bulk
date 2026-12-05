module

public import HalfSpaceKPZ.Polymer.TouchingPhaseScale
public import HalfSpaceKPZ.Polymer.PolymerShiftProcess

/-! # The Gaussian limit for the touching contribution -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The diagonal touching mass and wall-start Robin mass for the same
continuous versions have equal laws under the anchored tower premise. -/
theorem map_touching_eq_wall_of_fullTower (α : ℝ) {u : ℝ} (hu : 0 < u)
    (d : ℝ≥0) (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (htower : ∀ᶠ n : ℕ in atTop, FullTowerAnchoredJoint
      (shiftTimeIndex n 0) (shiftTimeSpan n 0 u) (latticeTheta n) (fun _ : Unit ↦ shiftSpaceIndex n (d : ℝ))) :
    let e : SHEEndpointDomain (Ici 0) := ⟨(((d : ℝ),0),((d : ℝ),u)),d.property,d.property,hu⟩
    whiteNoiseLaw.map (fun ω ↦ R.kernel e ω-D.kernel e ω) =
      whiteNoiseLaw.map (stationaryRobinSHEKernel hu R 0 (2*d)) := by
  intro e
  let w : SHEEndpointDomain (Ici 0) :=
    ⟨((0,0),(((2*d : ℝ≥0) : ℝ),u)),le_rfl,(2*d).property,hu⟩
  have h := map_robin_sub_dirichlet_shift_point_of_fullTower α hu ⟨d,d.property⟩ htower
  have hD : (fun ω ↦ dirichletSHEKernel 0 u d d hu ω) =ᵐ[whiteNoiseLaw] D.kernel e := D.ae_eq e
  have hR : (fun ω ↦ robinSHEKernel α 0 u d d hu ω) =ᵐ[whiteNoiseLaw] R.kernel e := R.ae_eq e
  have hW : (fun ω ↦ robinSHEKernel α 0 u 0 (2*d) hu ω) =ᵐ[whiteNoiseLaw] stationaryRobinSHEKernel hu R 0 (2*d) := R.ae_eq w
  change whiteNoiseLaw.map (R.kernel e-D.kernel e) = _
  rw [← Measure.map_congr (hR.sub hD),← Measure.map_congr hW]
  exact h

/-- The exact touching-height Gaussian limit (5.18) follows from the
anchored tower law, the integrated wall law, and half-Brownian tightness. -/
theorem tendstoInDistribution_touching_of_fullTower_and_wallLaw
    (T β t : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hT₀ : ∀ N, 0 < T N) (hT : Tendsto T atTop atTop)
    (hβ₀ : ∀ N, 0 < β N) (hβ : Tendsto β atTop atTop)
    (ht₀ : ∀ N, 0 < t N) (ht : ∀ᶠ N in atTop, 3 ≤ c*t N)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (mD : Measurable (Function.uncurry D.kernel))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) :
    let r (N : ℕ) := (T N)^(1/3:ℝ)
    let b (N : ℕ) := c*β N/r N
    let u (N : ℕ) := T N*t N
    let d (N : ℕ) : ℝ≥0 := (β N*(r N)^2).toNNReal
    let hu (N : ℕ) : 0 < u N := mul_pos (hT₀ N) (ht₀ N)
    ∀ (R : ∀ N, ContinuousSHEVersion (robinSHEKernelBound (-b N)) (Ici 0)),
      (∀ N, Measurable (Function.uncurry (R N).kernel)) →
      (∀ᶠ N in atTop, ∀ y ≥ 0, IntegratedRobinWallLaw (hu N) (R N) F y) →
      IsTightMeasureSet (range fun N ↦ brownianNoiseLaw.map (halfBrownianHeightScale (hu N) F)) →
      (∀ᶠ N in atTop, ∀ᶠ n : ℕ in atTop, FullTowerAnchoredJoint
        (shiftTimeIndex n 0) (shiftTimeSpan n 0 (u N)) (latticeTheta n)
        (fun _ : Unit ↦ shiftSpaceIndex n (d N : ℝ))) →
      TendstoInDistribution
        (fun N ω ↦ let e : SHEEndpointDomain (Ici 0) :=
                     ⟨(((d N : ℝ),0),((d N : ℝ),u N)),(d N).property,(d N).property,hu N⟩
                   let H := log ((R N).kernel e ω-D.kernel e ω)
                   ((H+u N/24)/r N-c/2*(c*t N-4)*(β N)^2)/sqrt ((c*t N-2)*β N))
        atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1) := by
  intro r b u d hu R mR hIntegrated hCQ hTower
  let x (N : ℕ) : ℝ≥0 := 2*d N
  have hd N : (d N : ℝ) = β N*(r N)^2 :=
    Real.coe_toNNReal _ (mul_nonneg (hβ₀ N).le (sq_nonneg _))
  have hx N : (x N : ℝ) = 2*β N*(r N)^2 := by
    rw [show x N = 2*d N from rfl,NNReal.coe_mul,NNReal.coe_ofNat,hd N,mul_assoc]
  have hxx N : x N = (2*β N*(r N)^2).toNNReal := by
    apply NNReal.eq
    rw [hx]
    exact (Real.coe_toNNReal _ (mul_nonneg (mul_nonneg two_pos.le (hβ₀ N).le) (sq_nonneg _))).symm
  obtain ⟨_,huInf,hxInf,hb,hbu,hgap⟩ := touchingPhase_boundPhase_hypotheses T β t hc hT₀ hT hβ₀ hβ ht₀ ht
  have hxInf' : Tendsto x atTop atTop := by rw [funext hxx]; exact hxInf
  have hgap' : ∀ᶠ N in atTop, (1/3:ℝ)*(b N*u N) ≤ b N*u N-(x N : ℝ) := by
    simpa only [hxx] using hgap
  have hPoint := tendstoInDistribution_boundPhase_of_wallLaw_and_tightness b u x hu huInf hxInf'
    (Eventually.of_forall hb) hbu (show 0 < (1/3:ℝ) by norm_num) hgap' R mR
    (fun N ↦ (R N).ae_continuous_and_holder.mono fun _ h ↦ h.1) (fun _ ↦ F) (fun _ ↦ mF) hIntegrated hCQ
  let e (N : ℕ) : SHEEndpointDomain (Ici 0) :=
    ⟨(((d N : ℝ),0),((d N : ℝ),u N)),(d N).property,(d N).property,hu N⟩
  let M (N : ℕ) (ω : NoiseTests → ℝ) := (R N).kernel (e N) ω-D.kernel (e N) ω
  let W (N : ℕ) := stationaryRobinSHEKernel (hu N) (R N) 0 (x N)
  let g (N : ℕ) (q : ℝ) := ((log q+u N/24)/r N-c/2*(c*t N-4)*(β N)^2)/sqrt ((c*t N-2)*β N)
  let f (N : ℕ) (q : ℝ) := boundPhaseNormalize (b N) (u N) (x N) (log q)
  have mM N : Measurable (M N) :=
    ((mR N).comp (measurable_const.prodMk measurable_id)).sub
      (mD.comp (measurable_const.prodMk measurable_id))
  have mW N : Measurable (W N) := (mR N).comp (measurable_const.prodMk measurable_id)
  have mg N : Measurable (g N) := by unfold g; fun_prop
  have mf N : Measurable (f N) := by unfold f boundPhaseNormalize; fun_prop
  change TendstoInDistribution (fun N ↦ g N ∘ M N) atTop id (fun _ ↦ whiteNoiseLaw) (gaussianReal 0 1)
  refine ⟨fun N ↦ ((mg N).comp (mM N)).aemeasurable,aemeasurable_id,hPoint.tendsto.congr' ?_⟩
  filter_upwards [ht,hTower] with N htN htower
  have hMap : whiteNoiseLaw.map (M N) = whiteNoiseLaw.map (W N) :=
    map_touching_eq_wall_of_fullTower (-b N) (hu N) (d N) D (R N) htower
  have hfg : f N = g N := by
    funext v
    unfold f g
    rw [hx]
    exact boundPhaseNormalize_eq_touching (hT₀ N) (hβ₀ N) (by linarith : 2 < c*t N) (log v)
  apply Subtype.ext
  change whiteNoiseLaw.map (f N ∘ W N) = whiteNoiseLaw.map (g N ∘ M N)
  rw [hfg,← Measure.map_map (mg N) (mW N),← Measure.map_map (mg N) (mM N),hMap]

end HalfSpaceKPZ.Polymer
