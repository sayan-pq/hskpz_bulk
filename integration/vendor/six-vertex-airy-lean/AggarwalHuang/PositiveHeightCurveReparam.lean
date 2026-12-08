import AggarwalHuang.PositiveCurveExtension
import AggarwalHuang.DysonContourArcs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Reparameterizing a positive curve by its strictly increasing height

The actual height coordinate maps the positive parameter half-line
homeomorphically onto the half-line above its endpoint height. The
inverse height parameter then yields a genuine curve whose imaginary
coordinate is its parameter.
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Topology

noncomputable section

theorem positive_zero_comap_neBot :
    (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)).NeBot := by
  apply (Filter.map_neBot_iff (Subtype.val : Ioi (0:ℝ) → ℝ)).mp
  rw [Filter.map_comap_setCoe_val]
  change (𝓝[>] (0:ℝ)).NeBot
  infer_instance

theorem endpointHeight_lt_of_strictMono (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v)) :
    ∀ q,v < (W q).im := by
  letI := positive_zero_comap_neBot
  intro q
  let r : Ioi (0:ℝ) := ⟨q.val/2,show 0 < q.val/2 from half_pos q.property⟩
  have hrq : r < q := by
    have hq : 0 < q.val := q.property
    change q.val/2 < q.val
    linarith only [hq]
  have hVal : Tendsto (Subtype.val : Ioi (0:ℝ) → ℝ)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 0) := tendsto_comap
  have hBound : ∀ᶠ z in Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0),(W z).im ≤ (W r).im :=
    (hVal.eventually (Iio_mem_nhds r.property)).mono (fun z hz => hStrict.monotone hz.le)
  have hLower : v ≤ (W r).im := le_of_tendsto_of_tendsto hEnd tendsto_const_nhds hBound
  exact hLower.trans_lt (hStrict hrq)

def positiveHeightMap (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v)) : Ioi (0:ℝ) → Ioi v :=
  fun q => ⟨(W q).im,endpointHeight_lt_of_strictMono W hStrict hEnd q⟩

theorem positiveHeightMap_surjective (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) :
    Function.Surjective (positiveHeightMap W hStrict hEnd) := by
  letI := positive_zero_comap_neBot
  letI : PreconnectedSpace (Ioi (0:ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Ioi (0:ℝ)).isPreconnected
  have hCont : Continuous (fun q => (W q).im) := Complex.continuous_im.comp W.continuous
  have hRange : Ioi v ⊆ (fun q => (W q).im) '' (univ : Set (Ioi (0:ℝ))) :=
    isPreconnected_univ.intermediate_value_Ioi (by simp) (by simp) hCont.continuousOn hEnd hTop
  intro y
  obtain ⟨q,-,hq⟩ := hRange y.property
  exact ⟨q,Subtype.ext hq⟩

noncomputable def positiveHeightOrderIso (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) : Ioi (0:ℝ) ≃o Ioi v :=
  StrictMono.orderIsoOfSurjective (positiveHeightMap W hStrict hEnd)
    (fun _ _ h => hStrict h) (positiveHeightMap_surjective W hStrict hEnd hTop)

@[simp] theorem positiveHeightOrderIso_apply (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) (q : Ioi (0:ℝ)) :
    (positiveHeightOrderIso W hStrict hEnd hTop q).val=(W q).im := rfl

noncomputable def positiveHeightCurve (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) : C(Ioi v,ℂ) :=
  ⟨fun y => W ((positiveHeightOrderIso W hStrict hEnd hTop).symm y),
    W.continuous.comp (positiveHeightOrderIso W hStrict hEnd hTop).symm.continuous⟩

@[simp] theorem positiveHeightCurve_im (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop) (y : Ioi v) :
    (positiveHeightCurve W hStrict hEnd hTop y).im=y.val := by
  have h := congrArg Subtype.val ((positiveHeightOrderIso W hStrict hEnd hTop).apply_symm_apply y)
  exact h

section InverseHeight

variable (W : C(Ioi (0:ℝ),ℂ)) {v : ℝ}
    (hStrict : StrictMono (fun q => (W q).im))
    (hEnd : Tendsto (fun q => (W q).im)
      (Filter.comap (Subtype.val : Ioi (0:ℝ) → ℝ) (𝓝 0)) (𝓝 v))
    (hTop : Tendsto (fun q => (W q).im) atTop atTop)

local notation "H" => positiveHeightOrderIso W hStrict hEnd hTop

noncomputable def positiveHeightHomeomorph : Ioi (0:ℝ) ≃ₜ Ioi v := (H).toHomeomorph

def positiveHeightInverseParameter (y : ℝ) : ℝ :=
  if hy : v < y then ((H).symm ⟨y,hy⟩).val else 0

@[simp] theorem positiveHeightInverseParameter_of_gt {y : ℝ} (hy : v < y) :
    positiveHeightInverseParameter W hStrict hEnd hTop y=((H).symm ⟨y,hy⟩).val := by
  simp only [positiveHeightInverseParameter,dif_pos hy]

theorem positiveHeightInverseParameter_pos {y : ℝ} (hy : v < y) :
    0 < positiveHeightInverseParameter W hStrict hEnd hTop y := by
  rw [positiveHeightInverseParameter_of_gt W hStrict hEnd hTop hy]
  exact ((H).symm ⟨y,hy⟩).property

theorem continuousOn_positiveHeightInverseParameter :
    ContinuousOn (positiveHeightInverseParameter W hStrict hEnd hTop) (Ioi v) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun y : Ioi v => positiveHeightInverseParameter W hStrict hEnd hTop y.val)
  simpa only [Function.comp_def, positiveHeightInverseParameter_of_gt W hStrict hEnd hTop (show v < _ from Subtype.property _)] using
    continuous_subtype_val.comp (H).symm.continuous

def positiveHeightCurvePath (s : ℂ) (y : ℝ) : ℂ :=
  positiveCurveExtension W s (positiveHeightInverseParameter W hStrict hEnd hTop y)

@[simp] theorem positiveHeightCurvePath_of_gt (s : ℂ) {y : ℝ} (hy : v < y) :
    positiveHeightCurvePath W hStrict hEnd hTop s y=W ((H).symm ⟨y,hy⟩) := by
  unfold positiveHeightCurvePath
  rw [positiveHeightInverseParameter_of_gt W hStrict hEnd hTop hy,
    positiveCurveExtension_of_pos W s ((H).symm ⟨y,hy⟩).property]

theorem positiveHeightCurvePath_im (s : ℂ) {y : ℝ} (hy : v < y) :
    (positiveHeightCurvePath W hStrict hEnd hTop s y).im=y := by
  rw [positiveHeightCurvePath_of_gt W hStrict hEnd hTop s hy]
  exact positiveHeightCurve_im W hStrict hEnd hTop ⟨y,hy⟩

theorem continuousOn_positiveHeightCurvePath (s : ℂ) :
    ContinuousOn (positiveHeightCurvePath W hStrict hEnd hTop s) (Ioi v) :=
  (continuousOn_positiveCurveExtension_Ioi W s).comp
    (continuousOn_positiveHeightInverseParameter W hStrict hEnd hTop)
    (fun _ hy => positiveHeightInverseParameter_pos W hStrict hEnd hTop hy)

theorem hasDerivAt_positiveHeightInverseParameter (s : ℂ) (V : ℝ → ℂ)
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {y : ℝ} (hy : v < y) :
    HasDerivAt (positiveHeightInverseParameter W hStrict hEnd hTop)
      ((V (positiveHeightInverseParameter W hStrict hEnd hTop y)).im)⁻¹ y := by
  let g := positiveHeightInverseParameter W hStrict hEnd hTop
  have hPos : 0 < g y := positiveHeightInverseParameter_pos W hStrict hEnd hTop hy
  have hD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (g y) (hDeriv (g y) hPos)
  have hCont : ContinuousAt g y :=
    (continuousOn_positiveHeightInverseParameter W hStrict hEnd hTop).continuousAt (isOpen_Ioi.mem_nhds hy)
  have hInv : ∀ᶠ z in 𝓝 y,(positiveCurveExtension W s (g z)).im=z := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact positiveHeightCurvePath_im W hStrict hEnd hTop s hz
  exact HasDerivAt.of_local_left_inverse hCont hD (hVIm (g y) hPos).ne' hInv

def positiveHeightCurveVelocity (V : ℝ → ℂ) (y : ℝ) : ℂ :=
  V (positiveHeightInverseParameter W hStrict hEnd hTop y)/
    (((V (positiveHeightInverseParameter W hStrict hEnd hTop y)).im:ℝ):ℂ)

theorem hasDerivAt_positiveHeightCurvePath (s : ℂ) (V : ℝ → ℂ)
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {y : ℝ} (hy : v < y) :
    HasDerivAt (positiveHeightCurvePath W hStrict hEnd hTop s)
      (positiveHeightCurveVelocity W hStrict hEnd hTop V y) y := by
  let g := positiveHeightInverseParameter W hStrict hEnd hTop
  have hPos : 0 < g y := positiveHeightInverseParameter_pos W hStrict hEnd hTop hy
  have h := (hDeriv (g y) hPos).scomp y
    (hasDerivAt_positiveHeightInverseParameter W hStrict hEnd hTop s V hDeriv hVIm hy)
  change HasDerivAt (positiveCurveExtension W s ∘ g)
    (V (g y) / (((V (g y)).im : ℝ) : ℂ)) y
  simpa only [div_eq_mul_inv, real_smul, Complex.ofReal_inv, mul_comm] using h

theorem continuousOn_positiveHeightCurveVelocity (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ))) (hVIm : ∀ q,0 < q → 0 < (V q).im) :
    ContinuousOn (positiveHeightCurveVelocity W hStrict hEnd hTop V) (Ioi v) := by
  have hComp : ContinuousOn (fun y => V (positiveHeightInverseParameter W hStrict hEnd hTop y)) (Ioi v) :=
    hV.comp (continuousOn_positiveHeightInverseParameter W hStrict hEnd hTop)
      (fun _ hy => positiveHeightInverseParameter_pos W hStrict hEnd hTop hy)
  exact hComp.div (Complex.continuous_ofReal.comp_continuousOn
    (Complex.continuous_im.comp_continuousOn hComp)) (fun y hy =>
      Complex.ofReal_ne_zero.mpr (hVIm _ (positiveHeightInverseParameter_pos W hStrict hEnd hTop hy)).ne')

theorem positiveHeightCurveVelocity_im (V : ℝ → ℂ)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {y : ℝ} (hy : v < y) :
    (positiveHeightCurveVelocity W hStrict hEnd hTop V y).im=1 := by
  unfold positiveHeightCurveVelocity
  rw [Complex.div_ofReal_im,div_self
    (hVIm _ (positiveHeightInverseParameter_pos W hStrict hEnd hTop hy)).ne']

/-- The native arc is asserted only on compact height intervals above
v. No global vertical-graph extension hypothesis is needed. -/
def positiveHeightDysonContourArc (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {a b : ℝ} (hab : a ≤ b) (ha : v < a) :
    DysonContourArc a b where
  path := positiveHeightCurvePath W hStrict hEnd hTop s
  velocity := positiveHeightCurveVelocity W hStrict hEnd hTop V
  continuousOn_path := (continuousOn_positiveHeightCurvePath W hStrict hEnd hTop s).mono
    (fun _ h => ha.trans_le h.1)
  hasDerivWithinAt_path := fun y hy =>
    (hasDerivAt_positiveHeightCurvePath W hStrict hEnd hTop s V hDeriv hVIm (ha.trans hy.1)).hasDerivWithinAt
  intervalIntegrable_velocity := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (continuousOn_positiveHeightCurveVelocity W hStrict hEnd hTop V hV hVIm).mono
      (fun _ h => ha.trans_le h.1)

theorem positiveHeightDysonContourArc_path_im (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {a b : ℝ} (hab : a ≤ b) (ha : v < a)
    (y : ℝ) (hy : y ∈ Icc a b) :
    ((positiveHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha).path y).im=y :=
  positiveHeightCurvePath_im W hStrict hEnd hTop s (ha.trans_le hy.1)

theorem positiveHeightDysonContourArc_velocity_im (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {a b : ℝ} (hab : a ≤ b) (ha : v < a)
    (y : ℝ) (hy : y ∈ Icc a b) :
    ((positiveHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha).velocity y).im=1 :=
  positiveHeightCurveVelocity_im W hStrict hEnd hTop V hVIm (ha.trans_le hy.1)

theorem positiveHeightCurveVelocity_norm (V : ℝ → ℂ)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {y : ℝ} (hy : v < y) :
    ‖positiveHeightCurveVelocity W hStrict hEnd hTop V y‖=
      ‖V (positiveHeightInverseParameter W hStrict hEnd hTop y)‖/
        (V (positiveHeightInverseParameter W hStrict hEnd hTop y)).im := by
  unfold positiveHeightCurveVelocity
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hVIm _ (positiveHeightInverseParameter_pos W hStrict hEnd hTop hy))]

@[simp] theorem positiveHeightDysonContourArc_path (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {a b : ℝ} (hab : a ≤ b) (ha : v < a) :
    (positiveHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha).path=
      positiveHeightCurvePath W hStrict hEnd hTop s := rfl

@[simp] theorem positiveHeightDysonContourArc_velocity (s : ℂ) (V : ℝ → ℂ)
    (hV : ContinuousOn V (Ioi (0:ℝ)))
    (hDeriv : ∀ q,0 < q → HasDerivAt (positiveCurveExtension W s) (V q) q)
    (hVIm : ∀ q,0 < q → 0 < (V q).im) {a b : ℝ} (hab : a ≤ b) (ha : v < a) :
    (positiveHeightDysonContourArc W hStrict hEnd hTop s V hV hDeriv hVIm hab ha).velocity=
      positiveHeightCurveVelocity W hStrict hEnd hTop V := rfl

end InverseHeight

end
end AggarwalHuang
