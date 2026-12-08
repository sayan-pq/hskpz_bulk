import AggarwalHuang.LowerHeightCurveReparam
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Endpoints of genuine height reparametrizations

The inverse height coordinate has the limits forced by strict
monotonicity and the actual endpoint heights. Continuous curve limits
therefore transfer to the corresponding height endpoints.
-/
namespace AggarwalHuang
open Set Filter Complex
open scoped Topology
noncomputable section

section Lower
variable (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0))

lemma lowerHeightInverseParameter_gt_of_lt_height {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v)
    (q : Ioi (0:ℝ)) (hq : y < (W q).im) :
    q.val < lowerHeightInverseParameter W hStrict hEnd hTop y := by
  let H := lowerHeightOrderIso W hStrict hEnd hTop
  have h := H.symm.strictMono (show (⟨y,hy⟩:Ioo (0:ℝ) v) < H q from hq)
  have hEq : H.symm (H q) = q := H.symm_apply_apply q
  rw [lowerHeightInverseParameter_of_mem W hStrict hEnd hTop hy]
  exact h.trans_eq hEq

lemma lowerHeightInverseParameter_lt_of_height_lt {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v)
    (q : Ioi (0:ℝ)) (hq : (W q).im < y) :
    lowerHeightInverseParameter W hStrict hEnd hTop y < q.val := by
  let H := lowerHeightOrderIso W hStrict hEnd hTop
  have h := H.symm.strictMono (show H q < (⟨y,hy⟩:Ioo (0:ℝ) v) from hq)
  have hEq : H.symm (H q) = q := H.symm_apply_apply q
  rw [lowerHeightInverseParameter_of_mem W hStrict hEnd hTop hy]
  exact hEq.symm.trans_lt h

theorem tendsto_lowerHeightInverseParameter_zero :
    Tendsto (lowerHeightInverseParameter W hStrict hEnd hTop) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro R
  let q : Ioi (0:ℝ) := ⟨max (R+1) 1,show 0 < max (R+1) 1 from lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
  have hHeight := lowerHeight_mem_Ioo_of_strictAnti W hStrict hEnd hTop q
  filter_upwards [Ioo_mem_nhdsGT hHeight.1] with y hy
  have hyv : y ∈ Ioo (0:ℝ) v := ⟨hy.1,hy.2.trans hHeight.2⟩
  have hq := lowerHeightInverseParameter_gt_of_lt_height W hStrict hEnd hTop hyv q hy.2
  have hR : R < q.val := by dsimp [q];linarith [le_max_left (R+1) (1:ℝ)]
  exact (hR.trans hq).le

theorem tendsto_lowerHeightInverseParameter_saddle :
    Tendsto (lowerHeightInverseParameter W hStrict hEnd hTop) (𝓝[<] v) (𝓝 (0:ℝ)) := by
  have hv : 0 < v := by
    have h := lowerHeight_mem_Ioo_of_strictAnti W hStrict hEnd hTop ⟨1,by norm_num⟩
    exact h.1.trans h.2
  apply tendsto_order.2
  constructor
  · intro R hR
    filter_upwards [Ioo_mem_nhdsLT hv] with y hy
    exact hR.trans (lowerHeightInverseParameter_pos W hStrict hEnd hTop hy)
  · intro R hR
    let q : Ioi (0:ℝ) := ⟨R,hR⟩
    have hHeight := lowerHeight_mem_Ioo_of_strictAnti W hStrict hEnd hTop q
    filter_upwards [Ioo_mem_nhdsLT hHeight.2] with y hy
    have hyv : y ∈ Ioo (0:ℝ) v := ⟨hHeight.1.trans hy.1,hy.2⟩
    exact lowerHeightInverseParameter_lt_of_height_lt W hStrict hEnd hTop hyv q hy.1

end Lower

section Upper
variable (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop)

lemma positiveHeightInverseParameter_lt_of_lt_height {y : ℝ} (hy : v < y)
    (q : Ioi (0:ℝ)) (hq : y < (W q).im) :
    positiveHeightInverseParameter W hStrict hEnd hTop y < q.val := by
  let H := positiveHeightOrderIso W hStrict hEnd hTop
  have h := H.symm.strictMono (show (⟨y,hy⟩:Ioi v) < H q from hq)
  simp only [OrderIso.symm_apply_apply] at h
  rw [positiveHeightInverseParameter_of_gt W hStrict hEnd hTop hy]
  exact h

lemma positiveHeightInverseParameter_gt_of_height_lt {y : ℝ} (hy : v < y)
    (q : Ioi (0:ℝ)) (hq : (W q).im < y) :
    q.val < positiveHeightInverseParameter W hStrict hEnd hTop y := by
  let H := positiveHeightOrderIso W hStrict hEnd hTop
  have h := H.symm.strictMono (show H q < (⟨y,hy⟩:Ioi v) from hq)
  simp only [OrderIso.symm_apply_apply] at h
  rw [positiveHeightInverseParameter_of_gt W hStrict hEnd hTop hy]
  exact h

theorem tendsto_positiveHeightInverseParameter_saddle :
    Tendsto (positiveHeightInverseParameter W hStrict hEnd hTop) (𝓝[>] v) (𝓝 (0:ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro R hR
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hR.trans (positiveHeightInverseParameter_pos W hStrict hEnd hTop hy)
  · intro R hR
    let q : Ioi (0:ℝ) := ⟨R,hR⟩
    have hHeight := endpointHeight_lt_of_strictMono W hStrict hEnd q
    filter_upwards [Ioo_mem_nhdsGT hHeight] with y hy
    exact positiveHeightInverseParameter_lt_of_lt_height W hStrict hEnd hTop hy.1 q hy.2

theorem tendsto_positiveHeightInverseParameter_atTop :
    Tendsto (positiveHeightInverseParameter W hStrict hEnd hTop) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  let q : Ioi (0:ℝ) := ⟨max (R+1) 1,show 0 < max (R+1) 1 from lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
  have hHeight := endpointHeight_lt_of_strictMono W hStrict hEnd q
  filter_upwards [eventually_gt_atTop (W q).im] with y hy
  have hq := positiveHeightInverseParameter_gt_of_height_lt W hStrict hEnd hTop (hHeight.trans hy) q hy
  have hR : R < q.val := by dsimp [q];linarith [le_max_left (R+1) (1:ℝ)]
  exact (hR.trans hq).le

end Upper

theorem tendsto_positiveCurveExtension_atTop {X : Type*} [TopologicalSpace X]
    (W : C(Ioi (0:ℝ),X)) (s l : X) (hLimit : Tendsto W atTop (𝓝 l)) :
    Tendsto (positiveCurveExtension W s) atTop (𝓝 l) := by
  have hRestricted : Tendsto (fun q : Ioi (0:ℝ) => positiveCurveExtension W s q.val)
      atTop (𝓝 l) := by
    simpa only [positiveCurveExtension_of_pos W s (show 0 < _ from Subtype.property _)] using hLimit
  have hMapped : Tendsto (positiveCurveExtension W s)
      (map (Subtype.val : Ioi (0:ℝ) → ℝ) atTop) (𝓝 l) := by
    rw [tendsto_map'_iff]
    exact hRestricted
  simpa only [map_val_Ioi_atTop] using hMapped

section CurveLimits
variable (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}

theorem tendsto_lowerHeightCurvePath_zero
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0))
    (s l : ℂ) (hLimit : Tendsto W atTop (𝓝 l)) :
    Tendsto (lowerHeightCurvePath W hStrict hEnd hTop s) (𝓝[>] (0:ℝ)) (𝓝 l) :=
  (tendsto_positiveCurveExtension_atTop W s l hLimit).comp
    (tendsto_lowerHeightInverseParameter_zero W hStrict hEnd hTop)

theorem tendsto_lowerHeightCurvePath_saddle
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0))
    (s : ℂ) (hLimit : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s)) :
    Tendsto (lowerHeightCurvePath W hStrict hEnd hTop s) (𝓝[<] v) (𝓝 s) := by
  have hv : 0 < v := by
    have h := lowerHeight_mem_Ioo_of_strictAnti W hStrict hEnd hTop ⟨1,by norm_num⟩
    exact h.1.trans h.2
  apply (tendsto_positiveCurveExtension_nhdsGT W s hLimit).comp
  apply tendsto_nhdsWithin_iff.2
  refine ⟨tendsto_lowerHeightInverseParameter_saddle W hStrict hEnd hTop,?_⟩
  filter_upwards [Ioo_mem_nhdsLT hv] with y hy
  exact lowerHeightInverseParameter_pos W hStrict hEnd hTop hy

theorem tendsto_positiveHeightCurvePath_saddle
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop)
    (s : ℂ) (hLimit : Tendsto W (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 s)) :
    Tendsto (positiveHeightCurvePath W hStrict hEnd hTop s) (𝓝[>] v) (𝓝 s) := by
  apply (tendsto_positiveCurveExtension_nhdsGT W s hLimit).comp
  apply tendsto_nhdsWithin_iff.2
  refine ⟨tendsto_positiveHeightInverseParameter_saddle W hStrict hEnd hTop,?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact positiveHeightInverseParameter_pos W hStrict hEnd hTop hy

theorem tendsto_positiveHeightCurvePath_atTop
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im) (comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop)
    (s l : ℂ) (hLimit : Tendsto W atTop (𝓝 l)) :
    Tendsto (positiveHeightCurvePath W hStrict hEnd hTop s) atTop (𝓝 l) :=
  (tendsto_positiveCurveExtension_atTop W s l hLimit).comp
    (tendsto_positiveHeightInverseParameter_atTop W hStrict hEnd hTop)
end CurveLimits

section DerivativeGluing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Genuine right derivatives on a right neighborhood and their actual
limit give the endpoint derivative of a continuous extension. -/
theorem hasDerivWithinAt_right_of_continuous_derivative_limit
    (f V : ℝ → X) (a : ℝ) (L : X) (S : Set ℝ)
    (hS : S ∈ 𝓝[>] a) (hCont : ContinuousWithinAt f S a)
    (hDeriv : ∀ x ∈ S,HasDerivAt f (V x) x)
    (hLimit : Tendsto V (𝓝[>] a) (𝓝 L)) :
    HasDerivWithinAt f L (Ioi a) a := by
  have hEq : deriv f =ᶠ[𝓝[>] a] V := by
    filter_upwards [hS] with x hx
    exact (hDeriv x hx).deriv
  have hD := hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt)
    hCont hS (hLimit.congr' hEq.symm)
  exact hD.mono Ioi_subset_Ici_self

theorem hasDerivWithinAt_left_of_continuous_derivative_limit
    (f V : ℝ → X) (a : ℝ) (L : X) (S : Set ℝ)
    (hS : S ∈ 𝓝[<] a) (hCont : ContinuousWithinAt f S a)
    (hDeriv : ∀ x ∈ S,HasDerivAt f (V x) x)
    (hLimit : Tendsto V (𝓝[<] a) (𝓝 L)) :
    HasDerivWithinAt f L (Iio a) a := by
  have hEq : deriv f =ᶠ[𝓝[<] a] V := by
    filter_upwards [hS] with x hx
    exact (hDeriv x hx).deriv
  have hD := hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt)
    hCont hS (hLimit.congr' hEq.symm)
  exact hD.mono Iio_subset_Iic_self
end DerivativeGluing

end
end AggarwalHuang
