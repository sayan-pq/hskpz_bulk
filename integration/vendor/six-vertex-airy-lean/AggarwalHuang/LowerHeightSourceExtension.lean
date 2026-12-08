import AggarwalHuang.HeightCurveEndpoint

/-!
# The genuine lower height curve with its source endpoint

The inverse height path extends to its limiting source at height zero.
A true limiting normalized velocity gives the right endpoint derivative.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

section
variable (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0))

def lowerHeightSourceExtension (s a : ℂ) (y : ℝ) : ℂ :=
  if y ≤ 0 then a else lowerHeightCurvePath W hStrict hEnd hTop s y

@[simp] theorem lowerHeightSourceExtension_zero (s a : ℂ) :
    lowerHeightSourceExtension W hStrict hEnd hTop s a 0=a := by
  simp only [lowerHeightSourceExtension,le_refl,ite_true]

theorem lowerHeightSourceExtension_of_pos (s a : ℂ) {y : ℝ} (hy : 0 < y) :
    lowerHeightSourceExtension W hStrict hEnd hTop s a y=
      lowerHeightCurvePath W hStrict hEnd hTop s y := if_neg (not_le_of_gt hy)

@[simp] theorem lowerHeightSourceExtension_saddle (s a : ℂ) (hv : 0 < v) :
    lowerHeightSourceExtension W hStrict hEnd hTop s a v=s := by
  rw [lowerHeightSourceExtension_of_pos W hStrict hEnd hTop s a hv]
  unfold lowerHeightCurvePath lowerHeightInverseParameter
  rw [dif_neg (by simp)]
  exact positiveCurveExtension_of_nonpos W s (by rfl)

theorem tendsto_lowerHeightSourceExtension_zero (s a : ℂ)
    (hNode : Tendsto W atTop (𝓝 a)) :
    Tendsto (lowerHeightSourceExtension W hStrict hEnd hTop s a) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  apply (tendsto_lowerHeightCurvePath_zero W hStrict hEnd hTop s a hNode).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (lowerHeightSourceExtension_of_pos W hStrict hEnd hTop s a hy).symm

theorem hasDerivAt_lowerHeightSourceExtension (s a : ℂ) (V : ℝ → ℂ)
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    HasDerivAt (lowerHeightSourceExtension W hStrict hEnd hTop s a)
      (lowerHeightCurveVelocity W hStrict hEnd hTop V y) y := by
  apply (hasDerivAt_lowerHeightCurvePath W hStrict hEnd hTop s V hDeriv hVIm hy).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy.1] with z hz
  exact lowerHeightSourceExtension_of_pos W hStrict hEnd hTop s a hz

theorem tendsto_lowerHeightSourceVelocity_zero (V : ℝ → ℂ) (L : ℂ)
    (hVelocity : Tendsto (fun q : Ioi (0:ℝ) => V q.val/((V q.val).im:ℂ)) atTop (𝓝 L)) :
    Tendsto (lowerHeightCurveVelocity W hStrict hEnd hTop V) (𝓝[>] (0:ℝ)) (𝓝 L) := by
  have hReal : Tendsto (fun q : ℝ => V q/((V q).im:ℂ)) atTop (𝓝 L) := by
    rw [←map_val_Ioi_atTop (a := (0:ℝ)),tendsto_map'_iff]
    exact hVelocity
  exact hReal.comp (tendsto_lowerHeightInverseParameter_zero W hStrict hEnd hTop)

theorem hasDerivWithinAt_lowerHeightSourceExtension_zero (s a : ℂ) (V : ℝ → ℂ) (L : ℂ)
    (hv : 0 < v) (hNode : Tendsto W atTop (𝓝 a))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0)
    (hVelocity : Tendsto (fun q : Ioi (0:ℝ) => V q.val/((V q.val).im:ℂ)) atTop (𝓝 L)) :
    HasDerivWithinAt (lowerHeightSourceExtension W hStrict hEnd hTop s a) L (Ioi 0) 0 := by
  apply hasDerivWithinAt_right_of_continuous_derivative_limit
    (lowerHeightSourceExtension W hStrict hEnd hTop s a)
    (lowerHeightCurveVelocity W hStrict hEnd hTop V) 0 L (Ioo 0 v) (Ioo_mem_nhdsGT hv)
  · change Tendsto _ (𝓝[Ioo 0 v] 0) (𝓝 _)
    rw [lowerHeightSourceExtension_zero]
    exact (tendsto_lowerHeightSourceExtension_zero W hStrict hEnd hTop s a hNode).mono_left
      (nhdsWithin_mono 0 Ioo_subset_Ioi_self)
  · intro y hy
    exact hasDerivAt_lowerHeightSourceExtension W hStrict hEnd hTop s a V hDeriv hVIm hy
  · exact tendsto_lowerHeightSourceVelocity_zero W hStrict hEnd hTop V L hVelocity

theorem lowerHeightSourceExtension_im (s a : ℂ) (hv : 0 < v)
    (ha : a.im=0) (hs : s.im=v) {y : ℝ} (hy : y ∈ Icc (0:ℝ) v) :
    (lowerHeightSourceExtension W hStrict hEnd hTop s a y).im=y := by
  rcases hy.1.eq_or_lt with he|hPos
  · subst y
    rw [lowerHeightSourceExtension_zero,ha]
  rcases hy.2.eq_or_lt with he|hBelow
  · subst y
    rw [lowerHeightSourceExtension_saddle W hStrict hEnd hTop s a hv,hs]
  rw [lowerHeightSourceExtension_of_pos W hStrict hEnd hTop s a hPos]
  exact lowerHeightCurvePath_im W hStrict hEnd hTop s ⟨hPos,hBelow⟩

theorem continuousOn_lowerHeightSourceExtension (s a : ℂ) (hv : 0 < v)
    (hNode : Tendsto W atTop (𝓝 a))
    (hSaddle : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s)) :
    ContinuousOn (lowerHeightSourceExtension W hStrict hEnd hTop s a) (Icc (0:ℝ) v) := by
  let f := lowerHeightSourceExtension W hStrict hEnd hTop s a
  have hZero : f 0=a := lowerHeightSourceExtension_zero W hStrict hEnd hTop s a
  have hAtV : f v=s := lowerHeightSourceExtension_saddle W hStrict hEnd hTop s a hv
  have hRight : ContinuousWithinAt f (Ioi 0) 0 := by
    change Tendsto f (𝓝[>] 0) (𝓝 (f 0))
    rw [hZero]
    exact tendsto_lowerHeightSourceExtension_zero W hStrict hEnd hTop s a hNode
  have hLeft : ContinuousWithinAt f (Iio v) v := by
    change Tendsto f (𝓝[<] v) (𝓝 (f v))
    rw [hAtV]
    apply (tendsto_lowerHeightCurvePath_saddle W hStrict hEnd hTop s hSaddle).congr'
    filter_upwards [Ioo_mem_nhdsLT hv] with y hy
    exact (lowerHeightSourceExtension_of_pos W hStrict hEnd hTop s a hy.1).symm
  intro y hy
  rcases hy.1.eq_or_lt with he|hPos
  · subst y
    apply hRight.insert.mono
    intro z hz
    rcases hz.1.eq_or_lt with he|hLt
    · exact Or.inl he.symm
    · exact Or.inr hLt
  rcases hy.2.eq_or_lt with he|hBelow
  · subst y
    apply hLeft.insert.mono
    intro z hz
    rcases hz.2.eq_or_lt with he|hLt
    · exact Or.inl he
    · exact Or.inr hLt
  have hOld := (continuousOn_lowerHeightCurvePath W hStrict hEnd hTop s).continuousAt
    (isOpen_Ioo.mem_nhds ⟨hPos,hBelow⟩)
  have hEq : f =ᶠ[𝓝 y] lowerHeightCurvePath W hStrict hEnd hTop s := by
    filter_upwards [Ioi_mem_nhds hPos] with z hz
    exact lowerHeightSourceExtension_of_pos W hStrict hEnd hTop s a hz
  exact (hOld.congr_of_eventuallyEq hEq).continuousWithinAt

end
end
end AggarwalHuang
