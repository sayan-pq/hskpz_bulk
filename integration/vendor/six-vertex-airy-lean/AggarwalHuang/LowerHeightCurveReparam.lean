import AggarwalHuang.PositiveHeightCurveReparam

/-!
# A decreasing positive height as a contour parameter

The finite height interval is obtained from the actual endpoint limits.
The inverse height coordinate reverses the original parameter order.
-/
namespace AggarwalHuang
open Set Filter Complex MeasureTheory
open scoped Topology
noncomputable section

theorem lowerHeight_mem_Ioo_of_strictAnti (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) :
    ∀ q,(W q).im ∈ Ioo (0:ℝ) v := by
  letI := positive_zero_comap_neBot
  intro q
  let r : Ioi (0:ℝ) := ⟨q.val+1,show 0 < q.val+1 from add_pos q.property zero_lt_one⟩
  have hqr : q < r := by change q.val < q.val+1;linarith
  have hBound : ∀ᶠ z : Ioi (0:ℝ) in atTop,(W z).im ≤ (W r).im :=
    (eventually_ge_atTop r).mono (fun _ hz => hStrict.antitone hz)
  have hLower : 0 ≤ (W r).im := le_of_tendsto_of_tendsto hTop tendsto_const_nhds hBound
  refine ⟨hLower.trans_lt (hStrict hqr),?_⟩
  let p : Ioi (0:ℝ) := ⟨q.val/2,show 0 < q.val/2 from half_pos q.property⟩
  have hpq : p < q := by
    have hq : 0 < q.val := q.property
    change q.val/2 < q.val
    linarith
  have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 0) := tendsto_comap
  have hUpper : ∀ᶠ z in Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0),(W p).im ≤ (W z).im :=
    (hVal.eventually (Iio_mem_nhds p.property)).mono (fun _ hz => hStrict.antitone hz.le)
  have hPv : (W p).im ≤ v := le_of_tendsto_of_tendsto tendsto_const_nhds hEnd hUpper
  exact (hStrict hpq).trans_le hPv

def lowerHeightMap (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) :
    (Ioi (0:ℝ))ᵒᵈ → Ioo (0:ℝ) v :=
  fun q => ⟨(W q).im,lowerHeight_mem_Ioo_of_strictAnti W hStrict hEnd hTop q⟩

theorem lowerHeightMap_surjective (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) :
    Function.Surjective (lowerHeightMap W hStrict hEnd hTop) := by
  letI := positive_zero_comap_neBot
  letI : PreconnectedSpace (Ioi (0:ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioi (0:ℝ)).isPreconnected
  have hCont : Continuous (fun q => (W q).im) := Complex.continuous_im.comp W.continuous
  have hRange : Ioo (0:ℝ) v ⊆ (fun q => (W q).im) '' (univ : Set (Ioi (0:ℝ))) :=
    isPreconnected_univ.intermediate_value_Ioo (by simp) (by simp) hCont.continuousOn hTop hEnd
  intro y
  obtain ⟨q,-,hq⟩ := hRange y.property
  exact ⟨q,Subtype.ext hq⟩

noncomputable def lowerHeightOrderIso (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) :
    (Ioi (0:ℝ))ᵒᵈ ≃o Ioo (0:ℝ) v :=
  StrictMono.orderIsoOfSurjective (lowerHeightMap W hStrict hEnd hTop)
    (fun _ _ h => hStrict h) (lowerHeightMap_surjective W hStrict hEnd hTop)

@[simp] theorem lowerHeightOrderIso_apply (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) (q : Ioi (0:ℝ)) :
    (lowerHeightOrderIso W hStrict hEnd hTop q).val=(W q).im := rfl

noncomputable def lowerHeightCurve (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) : C(Ioo (0:ℝ) v,ℂ) :=
  ⟨fun y => W ((lowerHeightOrderIso W hStrict hEnd hTop).symm y),
    W.continuous.comp (lowerHeightOrderIso W hStrict hEnd hTop).symm.continuous⟩

@[simp] theorem lowerHeightCurve_im (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0)) (y : Ioo (0:ℝ) v) :
    (lowerHeightCurve W hStrict hEnd hTop y).im=y.val := by
  exact congrArg Subtype.val ((lowerHeightOrderIso W hStrict hEnd hTop).apply_symm_apply y)

section InverseHeight

variable (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictAnti (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop (𝓝 0))

local notation "H" => lowerHeightOrderIso W hStrict hEnd hTop

noncomputable def lowerHeightHomeomorph : (Ioi (0:ℝ))ᵒᵈ ≃ₜ Ioo (0:ℝ) v := (H).toHomeomorph

def lowerHeightInverseParameter (y : ℝ) : ℝ :=
  if hy : y ∈ Ioo (0:ℝ) v then ((H).symm ⟨y,hy⟩).val else 0

@[simp] theorem lowerHeightInverseParameter_of_mem {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    lowerHeightInverseParameter W hStrict hEnd hTop y=((H).symm ⟨y,hy⟩).val := by
  simp only [lowerHeightInverseParameter,dif_pos hy]

theorem lowerHeightInverseParameter_pos {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    0 < lowerHeightInverseParameter W hStrict hEnd hTop y := by
  rw [lowerHeightInverseParameter_of_mem W hStrict hEnd hTop hy]
  exact ((H).symm ⟨y,hy⟩).property

theorem continuousOn_lowerHeightInverseParameter :
    ContinuousOn (lowerHeightInverseParameter W hStrict hEnd hTop) (Ioo (0:ℝ) v) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun y : Ioo (0:ℝ) v => lowerHeightInverseParameter W hStrict hEnd hTop y.val)
  have hEq : (fun y : Ioo (0 : ℝ) v => lowerHeightInverseParameter W hStrict hEnd hTop y.val) =
      (Subtype.val ∘ (H).symm) := funext fun y =>
    lowerHeightInverseParameter_of_mem W hStrict hEnd hTop y.property
  rw [hEq]
  exact continuous_subtype_val.comp (H).symm.continuous

def lowerHeightCurvePath (s : ℂ) (y : ℝ) : ℂ :=
  positiveCurveExtension W s (lowerHeightInverseParameter W hStrict hEnd hTop y)

@[simp] theorem lowerHeightCurvePath_of_mem (s : ℂ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    lowerHeightCurvePath W hStrict hEnd hTop s y=W ((H).symm ⟨y,hy⟩) := by
  unfold lowerHeightCurvePath
  rw [lowerHeightInverseParameter_of_mem W hStrict hEnd hTop hy,
    positiveCurveExtension_of_pos W s ((H).symm ⟨y,hy⟩).property]
  congr 1

theorem lowerHeightCurvePath_im (s : ℂ) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    (lowerHeightCurvePath W hStrict hEnd hTop s y).im=y := by
  rw [lowerHeightCurvePath_of_mem W hStrict hEnd hTop s hy]
  exact lowerHeightCurve_im W hStrict hEnd hTop ⟨y,hy⟩

theorem continuousOn_lowerHeightCurvePath (s : ℂ) :
    ContinuousOn (lowerHeightCurvePath W hStrict hEnd hTop s) (Ioo (0:ℝ) v) :=
  (continuousOn_positiveCurveExtension_Ioi W s).comp
    (continuousOn_lowerHeightInverseParameter W hStrict hEnd hTop)
    (fun _ hy => lowerHeightInverseParameter_pos W hStrict hEnd hTop hy)

theorem hasDerivAt_lowerHeightInverseParameter (s : ℂ) (V : ℝ → ℂ)
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    HasDerivAt (lowerHeightInverseParameter W hStrict hEnd hTop)
      ((V (lowerHeightInverseParameter W hStrict hEnd hTop y)).im)⁻¹ y := by
  let g := lowerHeightInverseParameter W hStrict hEnd hTop
  have hPos : 0 < g y := lowerHeightInverseParameter_pos W hStrict hEnd hTop hy
  have hD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (g y) (hDeriv (g y) hPos)
  have hCont : ContinuousAt g y :=
    (continuousOn_lowerHeightInverseParameter W hStrict hEnd hTop).continuousAt (isOpen_Ioo.mem_nhds hy)
  have hInv : ∀ᶠ z in 𝓝 y,(positiveCurveExtension W s (g z)).im=z := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    exact lowerHeightCurvePath_im W hStrict hEnd hTop s hz
  exact HasDerivAt.of_local_left_inverse hCont hD (hVIm (g y) hPos).ne hInv

def lowerHeightCurveVelocity (V : ℝ → ℂ) (y : ℝ) : ℂ :=
  V (lowerHeightInverseParameter W hStrict hEnd hTop y)/
    (((V (lowerHeightInverseParameter W hStrict hEnd hTop y)).im:ℝ):ℂ)

theorem hasDerivAt_lowerHeightCurvePath (s : ℂ) (V : ℝ → ℂ)
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    HasDerivAt (lowerHeightCurvePath W hStrict hEnd hTop s)
      (lowerHeightCurveVelocity W hStrict hEnd hTop V y) y := by
  let g := lowerHeightInverseParameter W hStrict hEnd hTop
  have hPos : 0 < g y := lowerHeightInverseParameter_pos W hStrict hEnd hTop hy
  have h := (hDeriv (g y) hPos).scomp y
    (hasDerivAt_lowerHeightInverseParameter W hStrict hEnd hTop s V hDeriv hVIm hy)
  change HasDerivAt (positiveCurveExtension W s ∘ g)
    (V (g y) / (((V (g y)).im : ℝ) : ℂ)) y
  simpa only [div_eq_mul_inv, real_smul, Complex.ofReal_inv, mul_comm] using h

theorem continuousOn_lowerHeightCurveVelocity (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ))) (hVIm : ∀ q,0 < q → (V q).im < 0) :
    ContinuousOn (lowerHeightCurveVelocity W hStrict hEnd hTop V) (Ioo (0:ℝ) v) := by
  have hComp : ContinuousOn (fun y => V (lowerHeightInverseParameter W hStrict hEnd hTop y)) (Ioo (0:ℝ) v) :=
    hV.comp (continuousOn_lowerHeightInverseParameter W hStrict hEnd hTop)
      (fun _ hy => lowerHeightInverseParameter_pos W hStrict hEnd hTop hy)
  exact hComp.div (Complex.continuous_ofReal.comp_continuousOn
    (Complex.continuous_im.comp_continuousOn hComp)) (fun y hy =>
      Complex.ofReal_ne_zero.mpr (hVIm _ (lowerHeightInverseParameter_pos W hStrict hEnd hTop hy)).ne)

theorem lowerHeightCurveVelocity_im (V : ℝ → ℂ)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    (lowerHeightCurveVelocity W hStrict hEnd hTop V y).im=1 := by
  unfold lowerHeightCurveVelocity
  rw [Complex.div_ofReal_im,div_self
    (hVIm _ (lowerHeightInverseParameter_pos W hStrict hEnd hTop hy)).ne]


/-- A native increasing-height arc on a compact subinterval below v.
Its velocity reverses the original curve orientation. -/
def lowerHeightDysonContourArc (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < v) : DysonContourArc a b where
  path := lowerHeightCurvePath W hStrict hEnd hTop s
  velocity := lowerHeightCurveVelocity W hStrict hEnd hTop V
  continuousOn_path := (continuousOn_lowerHeightCurvePath W hStrict hEnd hTop s).mono
    (fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩)
  hasDerivWithinAt_path := fun y hy =>
    (hasDerivAt_lowerHeightCurvePath W hStrict hEnd hTop s V hDeriv hVIm
      ⟨ha.trans hy.1,hy.2.trans hb⟩).hasDerivWithinAt
  intervalIntegrable_velocity := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_lowerHeightCurveVelocity W hStrict hEnd hTop V hV hVIm).mono
      (fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩)

theorem lowerHeightDysonContourArc_path_im (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < v) (y : ℝ) (hy : y ∈ Icc a b) :
    ((lowerHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha hb).path y).im=y :=
  lowerHeightCurvePath_im W hStrict hEnd hTop s ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩

theorem lowerHeightDysonContourArc_velocity_im (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < v) (y : ℝ) (hy : y ∈ Icc a b) :
    ((lowerHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha hb).velocity y).im=1 :=
  lowerHeightCurveVelocity_im W hStrict hEnd hTop V hVIm ⟨ha.trans_le hy.1,hy.2.trans_lt hb⟩

theorem lowerHeightCurveVelocity_norm (V : ℝ → ℂ)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {y : ℝ} (hy : y ∈ Ioo (0:ℝ) v) :
    ‖lowerHeightCurveVelocity W hStrict hEnd hTop V y‖=
      ‖V (lowerHeightInverseParameter W hStrict hEnd hTop y)‖/
        (-(V (lowerHeightInverseParameter W hStrict hEnd hTop y)).im) := by
  unfold lowerHeightCurveVelocity
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_neg (hVIm _ (lowerHeightInverseParameter_pos W hStrict hEnd hTop hy))]

@[simp] theorem lowerHeightDysonContourArc_path (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < v) :
    (lowerHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha hb).path=
      lowerHeightCurvePath W hStrict hEnd hTop s := rfl

@[simp] theorem lowerHeightDysonContourArc_velocity (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → (V q).im < 0) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < a) (hb : b < v) :
    (lowerHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha hb).velocity=
      lowerHeightCurveVelocity W hStrict hEnd hTop V := rfl

end InverseHeight
end
end AggarwalHuang
