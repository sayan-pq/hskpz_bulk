module

public import HalfSpaceKPZ.Polymer.PolymerOrder
public import HalfSpaceKPZ.Probability.SHEContinuousSymmetry
public import HalfSpaceKPZ.Probability.SHEContinuousPositivity

/-! # Moving a fixed-duration stationary observation away from the wall -/

noncomputable section

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem robinHeatKernel_sub_dirichlet_le_sum (α : ℝ) {t : ℝ≥0}
    (ht : t ≠ 0) (x y : ℝ≥0) :
    robinHeatKernel α t x y-dirichletHeatKernel t x y ≤
      (2+2*|α-1/2| *exp ((α-1/2)^2*(t:ℝ))*√(Real.pi*(t:ℝ)))*
        heatKernel t ((x:ℝ)+y) := by
  let a := α-1/2
  let S : ℝ≥0 := x+y
  let J := ∫ w in Ioi (0:ℝ), exp (-a*w)*heatKernel t ((x:ℝ)+y+w)
  have hJ : 0 ≤ J := integral_nonneg fun _ => mul_nonneg (exp_nonneg _) (heatKernel_nonneg _ _)
  have hBound := robin_correction_le ht a 0 S
  simp only [NNReal.coe_zero,zero_add,sub_zero,NNReal.coe_add,S] at hBound
  change J ≤ exp (a^2*(t:ℝ))*√(Real.pi*(t:ℝ))*heatKernel t ((x:ℝ)+y) at hBound
  unfold robinHeatKernel neumannHeatKernel dirichletHeatKernel
  rw [show (y:ℝ)+(x:ℝ) = (x:ℝ)+(y:ℝ) from add_comm _ _]
  change (heatKernel t ((y:ℝ)-x)+heatKernel t ((x:ℝ)+y)-2*a*J) -
      (heatKernel t ((y:ℝ)-x)-heatKernel t ((x:ℝ)+y)) ≤ _
  have h := mul_le_mul_of_nonneg_right (neg_le_abs a) (show 0 ≤ 2*J by positivity)
  have h' := mul_le_mul_of_nonneg_left hBound (show 0 ≤ 2*|a| by positivity)
  change _ ≤ (2+2*|a| *exp (a^2*(t:ℝ))*√(Real.pi*(t:ℝ)))*heatKernel t ((x:ℝ)+y)
  nlinarith only [h,h']

/-- The mean absolute difference of the Robin and full-space kernels in the
same noise is bounded by the reflected Gaussian. This estimate uses positivity
of both differences from the Dirichlet kernel. -/
theorem integral_abs_robin_sub_full_le_reflected_heat
    (α : ℝ) (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (e : SHEEndpointDomain (Ici (0:ℝ))) :
    let t := e.val.2.2-e.val.1.2
    (∫ ω, |R.kernel e ω-F.kernel (fullSHEEndpointOfHalfLine e) ω| ∂whiteNoiseLaw) ≤
      (3+2*|α-1/2| *exp ((α-1/2)^2*t)*√(Real.pi*t))*
        heatKernel t.toNNReal (e.val.1.1+e.val.2.1) := by
  intro t
  let eF := fullSHEEndpointOfHalfLine e
  have ht : 0 < t := sub_pos.mpr e.property.2.2
  let x : ℝ≥0 := ⟨e.val.1.1,e.property.1⟩
  let y : ℝ≥0 := ⟨e.val.2.1,e.property.2.1⟩
  have hI {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ T, GaussianKernelBound p T} {S : Set ℝ}
      (Z : ContinuousSHEVersion H S) (v : SHEEndpointDomain S) : Integrable (Z.kernel v) whiteNoiseLaw :=
    ((Lp.memLp (sheChaosKernel (H (v.val.2.2-v.val.1.2)) v.property.2.2)).integrable (by norm_num)).congr (Z.ae_eq v)
  have hE {p : ℝ → ℝ → ℝ → ℝ} {H : ∀ T, GaussianKernelBound p T} {S : Set ℝ}
      (Z : ContinuousSHEVersion H S) (v : SHEEndpointDomain S) :
      (∫ ω, Z.kernel v ω ∂whiteNoiseLaw) = p (v.val.2.2-v.val.1.2) v.val.1.1 v.val.2.1 := by
    rw [integral_congr_ae (Z.ae_eq v).symm,integral_sheChaosKernel]
  have hF : (∫ ω, F.kernel eF ω ∂whiteNoiseLaw) = heatKernel t.toNNReal ((y:ℝ)-x) := hE F eF
  have hD : (∫ ω, D.kernel e ω ∂whiteNoiseLaw) = dirichletHeatKernel t.toNNReal x y := by
    rw [hE,halfLineChainKernel,ite_eq_left ⟨e.property.1,e.property.2.1⟩]
    change dirichletHeatKernel t.toNNReal e.val.1.1.toNNReal e.val.2.1.toNNReal = _
    have hx : e.val.1.1.toNNReal = x := NNReal.eq (Real.coe_toNNReal _ e.property.1)
    have hy : e.val.2.1.toNNReal = y := NNReal.eq (Real.coe_toNNReal _ e.property.2.1)
    rw [hx,hy]
  have hR : (∫ ω, R.kernel e ω ∂whiteNoiseLaw) = robinHeatKernel α t.toNNReal x y := by
    rw [hE,halfLineChainKernel,ite_eq_left ⟨e.property.1,e.property.2.1⟩]
    change robinHeatKernel α t.toNNReal e.val.1.1.toNNReal e.val.2.1.toNNReal = _
    have hx : e.val.1.1.toNNReal = x := NNReal.eq (Real.coe_toNNReal _ e.property.1)
    have hy : e.val.2.1.toNNReal = y := NNReal.eq (Real.coe_toNNReal _ e.property.2.1)
    rw [hx,hy]
  have hPoint : ∀ᵐ ω ∂whiteNoiseLaw, |R.kernel e ω-F.kernel eF ω| ≤
      (R.kernel e ω-D.kernel e ω)+(F.kernel eF ω-D.kernel e ω) := by
    filter_upwards [ae_continuousSHEVersion_order (le_refl α) D F R R] with ω hω
    obtain ⟨_,hdF,hdR,_⟩ := hω e
    apply abs_le.mpr
    dsimp only [eF]
    exact ⟨by linarith,by linarith⟩
  calc
    _ ≤ ∫ ω, (R.kernel e ω-D.kernel e ω)+(F.kernel eF ω-D.kernel e ω) ∂whiteNoiseLaw :=
      integral_mono_ae ((hI R e).sub (hI F eF)).abs
        (((hI R e).sub (hI D e)).add ((hI F eF).sub (hI D e))) hPoint
    _ = (robinHeatKernel α t.toNNReal x y-dirichletHeatKernel t.toNNReal x y)+
        heatKernel t.toNNReal ((x:ℝ)+y) := by
      have h₁ : Integrable (fun ω => R.kernel e ω-D.kernel e ω) whiteNoiseLaw := (hI R e).sub (hI D e)
      have h₂ : Integrable (fun ω => F.kernel eF ω-D.kernel e ω) whiteNoiseLaw := (hI F eF).sub (hI D e)
      rw [integral_add h₁ h₂,
        integral_sub (hI R e) (hI D e),integral_sub (hI F eF) (hI D e),hR,hF,hD]
      unfold dirichletHeatKernel
      rw [show (y:ℝ)+(x:ℝ) = (x:ℝ)+(y:ℝ) from add_comm _ _]
      ring
    _ ≤ _ := by
      have h := robinHeatKernel_sub_dirichlet_le_sum α (Real.toNNReal_pos.mpr ht).ne' x y
      rw [Real.coe_toNNReal _ ht.le] at h
      change _ ≤ (3+2*|α-1/2| *exp ((α-1/2)^2*t)*√(Real.pi*t))*heatKernel t.toNNReal ((x:ℝ)+y)
      nlinarith only [h]

/-- The fixed-time heat kernel vanishes as its displacement diverges. -/
theorem tendsto_heatKernel_atTop_zero (t : ℝ≥0) : Tendsto (heatKernel t) atTop (𝓝 0) := by
  have hfun : heatKernel t = fun x => (√(2*Real.pi*(t:ℝ)))⁻¹ *
      exp (-(x^2/(2*(t:ℝ)))) := by
    funext x
    rw [heatKernel_apply,neg_div]
  rw [hfun]
  by_cases h : t = 0
  · subst t
    simpa only [NNReal.coe_zero,mul_zero,Real.sqrt_zero,inv_zero,zero_mul] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℝ)))
  · have ht : 0 < (t:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h)
    have he := (tendsto_pow_atTop (n := 2) (by decide : 2 ≠ 0)).atTop_div_const
      (mul_pos (by norm_num : (0:ℝ)<2) ht)
    simpa only [Function.comp_apply,mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp he).const_mul (√(2*Real.pi*(t:ℝ)))⁻¹

/-- The full-space white noise translated by the interior observation position. -/
@[expose] def stationaryShiftedNoise (u : ℝ) :=
  reindexWhiteNoise (measurePreserving_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) 0 u)

theorem measurePreserving_stationaryShiftedNoise (u : ℝ) :
    MeasurePreserving (stationaryShiftedNoise u) whiteNoiseLaw whiteNoiseLaw :=
  measurePreserving_reindexWhiteNoise _

/-- The Robin kernel from the interior observation point in the translated
noise coordinates, extended by zero outside the translated half-line. -/
@[expose] def stationaryShiftedRobinKernel {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (u x y : ℝ) (ω : NoiseTests → ℝ) : ℝ :=
  if h : 0 ≤ u+x ∧ 0 ≤ u+y then
    R.kernel ⟨((u+x,0),(u+y,t)),h.1,h.2,ht⟩ (stationaryShiftedNoise u ω)
  else 0

theorem measurable_stationaryShiftedRobinKernel {α t : ℝ} (ht : 0 < t)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mR : Measurable (Function.uncurry R.kernel)) (u y : ℝ) :
    Measurable (fun q : ℝ × (NoiseTests → ℝ) => stationaryShiftedRobinKernel ht R u q.1 y q.2) := by
  let e (x : ℝ) : SHEEndpointDomain (Ici (0:ℝ)) :=
    ⟨((max 0 (u+x),0),(max 0 (u+y),t)),le_max_left _ _,le_max_left _ _,ht⟩
  have he : Measurable e := by
    refine Continuous.measurable (Continuous.subtype_mk ?_ _)
    exact ((continuous_const.max (continuous_const.add continuous_id)).prodMk continuous_const).prodMk
      continuous_const
  let V : Set (ℝ × (NoiseTests → ℝ)) := {q | 0 ≤ u+q.1 ∧ 0 ≤ u+y}
  have hV : MeasurableSet V := by
    change MeasurableSet ({q : ℝ × (NoiseTests → ℝ) | 0 ≤ u+q.1} ∩ {q | 0 ≤ u+y})
    exact (measurableSet_le (f := fun _ => (0:ℝ)) (g := fun q : ℝ × (NoiseTests → ℝ) => u+q.1)
      measurable_const (by fun_prop)).inter (measurableSet_le measurable_const measurable_const)
  have hEq : (fun q : ℝ × (NoiseTests → ℝ) => stationaryShiftedRobinKernel ht R u q.1 y q.2) =
      V.indicator (fun q => R.kernel (e q.1) (stationaryShiftedNoise u q.2)) := by
    funext q
    by_cases h : q ∈ V
    · have h' : 0 ≤ u+q.1 ∧ 0 ≤ u+y := h
      simp [V,stationaryShiftedRobinKernel,e,h']
    · have h' : ¬(0 ≤ u+q.1 ∧ 0 ≤ u+y) := h
      simp [V,stationaryShiftedRobinKernel,h']
  rw [hEq]
  exact (mR.comp ((he.comp measurable_fst).prodMk
    ((measurePreserving_stationaryShiftedNoise u).measurable.comp measurable_snd))).indicator hV

/-- Once both translated endpoints are interior, the common-noise error in
the kernel has the reflected Gaussian envelope. -/
theorem integral_abs_stationaryShiftedRobinKernel_sub_full_le {α t : ℝ} (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mF : Measurable (Function.uncurry F.kernel)) (mR : Measurable (Function.uncurry R.kernel))
    (u x y : ℝ) (hx : 0 ≤ u+x) (hy : 0 ≤ u+y) :
    let e₀ : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
    (∫ ω, |stationaryShiftedRobinKernel ht R u x y ω-F.kernel e₀ ω| ∂whiteNoiseLaw) ≤
      (3+2*|α-1/2| * exp ((α-1/2)^2*t)*√(Real.pi*t))*heatKernel t.toNNReal (u+x+(u+y)) := by
  intro e₀
  let e : SHEEndpointDomain (Ici (0:ℝ)) := ⟨((u+x,0),(u+y,t)),hx,hy,ht⟩
  let eF := fullSHEEndpointOfHalfLine e
  let J (ω : NoiseTests → ℝ) := |R.kernel e ω-F.kernel eF ω|
  let φ := stationaryShiftedNoise u
  have hφ := measurePreserving_stationaryShiftedNoise u
  have hA : spatialAffineSHEEndpoint 1 0 u e₀ = eF := by
    apply Subtype.ext
    simp [spatialAffineSHEEndpoint,spatialAffineOnTime,e₀,eF,fullSHEEndpointOfHalfLine,e,add_comm]
  have hEq : (fun ω => |stationaryShiftedRobinKernel ht R u x y ω-F.kernel e₀ ω|) =ᵐ[whiteNoiseLaw] J ∘ φ := by
    filter_upwards [F.ae_spatialAffineOnTime (show (1:ℝ)^2 = 1 by norm_num) 0 u] with ω hω
    have h : F.kernel eF (φ ω) = F.kernel e₀ ω := by
      simpa [φ,stationaryShiftedNoise,hA] using hω e₀
    simp [J,stationaryShiftedRobinKernel,hx,hy,φ,Function.comp_apply,e,h]
  have mj : Measurable J := by
    have m₁ : Measurable (R.kernel e) := mR.comp (measurable_const.prodMk measurable_id)
    have m₂ : Measurable (F.kernel eF) := mF.comp (measurable_const.prodMk measurable_id)
    exact continuous_abs.measurable.comp (m₁.sub m₂)
  have hI : (∫ ω, J ω ∂whiteNoiseLaw.map φ) = ∫ ω, J (φ ω) ∂whiteNoiseLaw :=
    integral_map hφ.measurable.aemeasurable mj.stronglyMeasurable.aestronglyMeasurable
  rw [hφ.map_eq] at hI
  rw [integral_congr_ae hEq]
  change (∫ ω, J (φ ω) ∂whiteNoiseLaw) ≤ _
  rw [← hI]
  simpa only [J,eF,e,sub_zero] using integral_abs_robin_sub_full_le_reflected_heat α D F R e

/-- At fixed physical duration and fixed translated endpoints, moving the wall
to minus infinity gives mean-absolute convergence to the actual full kernel. -/
theorem tendsto_integral_abs_stationaryShiftedRobinKernel_sub_full_zero {α t : ℝ} (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mF : Measurable (Function.uncurry F.kernel)) (mR : Measurable (Function.uncurry R.kernel))
    (x y : ℝ) :
    let e₀ : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
    Tendsto (fun u => ∫ ω, |stationaryShiftedRobinKernel ht R u x y ω-F.kernel e₀ ω| ∂whiteNoiseLaw)
      atTop (𝓝 0) := by
  intro e₀
  have hGrow : Tendsto (fun u : ℝ => u+x+(u+y)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop x tendsto_id).atTop_add_atTop
      (tendsto_atTop_add_const_right atTop y tendsto_id)
  have hLim := ((tendsto_heatKernel_atTop_zero t.toNNReal).comp hGrow).const_mul
    (3+2*|α-1/2| * exp ((α-1/2)^2*t)*√(Real.pi*t))
  rw [mul_zero] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (-x),eventually_ge_atTop (-y)] with u hu₁ hu₂
  exact integral_abs_stationaryShiftedRobinKernel_sub_full_le ht D F R mF mR u x y
    (by linarith) (by linarith)

/-- The shifted comparison also has a uniform mean-absolute envelope in
the displacement. The zero extension obeys the same bound. -/
theorem integral_abs_stationaryShiftedRobinKernel_sub_full_le_gaussian {α t : ℝ} (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mF : Measurable (Function.uncurry F.kernel)) (mR : Measurable (Function.uncurry R.kernel))
    (u x y : ℝ) :
    let e₀ : SHEEndpointDomain univ := ⟨((x,0),(y,t)),mem_univ _,mem_univ _,ht⟩
    (∫ ω, |stationaryShiftedRobinKernel ht R u x y ω-F.kernel e₀ ω| ∂whiteNoiseLaw) ≤
      (3+2*|α-1/2| * exp ((α-1/2)^2*t)*√(Real.pi*t))*heatKernel t.toNNReal (y-x) := by
  intro e₀
  let C := 3+2*|α-1/2| * exp ((α-1/2)^2*t)*√(Real.pi*t)
  have hC : 1 ≤ C := by
    have h : 0 ≤ 2*|α-1/2| * exp ((α-1/2)^2*t)*√(Real.pi*t) := by positivity
    unfold C
    linarith
  by_cases h : 0 ≤ u+x ∧ 0 ≤ u+y
  · refine (integral_abs_stationaryShiftedRobinKernel_sub_full_le ht D F R mF mR u x y h.1 h.2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
    rw [heatKernel_apply,heatKernel_apply,Real.coe_toNNReal _ ht.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have hp := mul_nonneg h.1 h.2
    have hsq : (y-x)^2 ≤ (u+x+(u+y))^2 := by nlinarith only [hp]
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  · have hEq : (fun ω => |stationaryShiftedRobinKernel ht R u x y ω-F.kernel e₀ ω|) =ᵐ[whiteNoiseLaw]
        F.kernel e₀ := by
      filter_upwards [F.ae_pos_full] with ω hp
      simp [stationaryShiftedRobinKernel,h,abs_of_nonneg (hp e₀).le]
    rw [integral_congr_ae hEq,integral_congr_ae (F.ae_eq e₀).symm,integral_sheChaosKernel]
    change heatKernel (t-0).toNNReal (y-x) ≤ C*heatKernel t.toNNReal (y-x)
    rw [sub_zero]
    exact le_mul_of_one_le_left (heatKernel_nonneg _ _) hC

end HalfSpaceKPZ.Polymer
