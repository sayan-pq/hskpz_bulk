import AggarwalHuang.HeightCurveEndpoint

/-! # Exact transport of normalized curve velocities to height endpoints -/

namespace AggarwalHuang

open Set Filter
open scoped Topology

theorem tendsto_positive_real_of_subtype_zero {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} {z : X}
    (h : Tendsto (fun q : Ioi (0:ℝ) => f q.val)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 z)) :
    Tendsto f (𝓝[>] 0) (𝓝 z) := by
  have hMapped : Tendsto f (map (Subtype.val : Ioi (0:ℝ) → ℝ)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0))) (𝓝 z) := by
    rw [tendsto_map'_iff]
    exact h
  simpa only [Filter.map_comap_setCoe_val,nhdsWithin] using hMapped

theorem tendsto_positiveHeightCurveVelocity_saddle (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) (V : ℝ → ℂ) (τ : ℂ)
    (hVelocity : Tendsto (fun q => V q/((V q).im:ℂ)) (𝓝[>] 0) (𝓝 τ)) :
    Tendsto (positiveHeightCurveVelocity W hStrict hEnd hTop V) (𝓝[>] v) (𝓝 τ) := by
  have hParam : Tendsto (positiveHeightInverseParameter W hStrict hEnd hTop) (𝓝[>] v) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_positiveHeightInverseParameter_saddle W hStrict hEnd hTop,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact positiveHeightInverseParameter_pos W hStrict hEnd hTop hy
  exact hVelocity.comp hParam

theorem tendsto_positiveHeightCurveVelocity_atTop (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) (V : ℝ → ℂ) (τ : ℂ)
    (hVelocity : Tendsto (fun q => V q/((V q).im:ℂ)) atTop (𝓝 τ)) :
    Tendsto (positiveHeightCurveVelocity W hStrict hEnd hTop V) atTop (𝓝 τ) :=
  hVelocity.comp (tendsto_positiveHeightInverseParameter_atTop W hStrict hEnd hTop)

theorem tendsto_lowerHeightCurveVelocity_saddle (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) (V : ℝ → ℂ) (τ : ℂ)
    (hVelocity : Tendsto (fun q => V q/((V q).im:ℂ)) (𝓝[>] 0) (𝓝 τ)) :
    Tendsto (lowerHeightCurveVelocity W hStrict hEnd hTop V) (𝓝[<] v) (𝓝 τ) := by
  have hv : 0 < v := by
    have h := lowerHeight_mem_Ioo_of_strictAnti W hStrict hEnd hTop ⟨1,by norm_num⟩
    exact h.1.trans h.2
  have hParam : Tendsto (lowerHeightInverseParameter W hStrict hEnd hTop) (𝓝[<] v) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_lowerHeightInverseParameter_saddle W hStrict hEnd hTop,?_⟩
    filter_upwards [Ioo_mem_nhdsLT hv] with y hy
    exact lowerHeightInverseParameter_pos W hStrict hEnd hTop hy
  exact hVelocity.comp hParam

theorem tendsto_lowerHeightCurveVelocity_zero (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) (V : ℝ → ℂ) (τ : ℂ)
    (hVelocity : Tendsto (fun q => V q/((V q).im:ℂ)) atTop (𝓝 τ)) :
    Tendsto (lowerHeightCurveVelocity W hStrict hEnd hTop V) (𝓝[>] 0) (𝓝 τ) :=
  hVelocity.comp (tendsto_lowerHeightInverseParameter_zero W hStrict hEnd hTop)

end AggarwalHuang
