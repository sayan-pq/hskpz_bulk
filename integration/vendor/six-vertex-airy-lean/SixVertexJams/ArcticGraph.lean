import SixVertexJams.CurveAllRegimes
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The arctic curve as a strictly concave graph

The height is a strictly increasing coordinate with the physical
endpoints. Its inverse is continuous and differentiable throughout the
open interval, and the graph's slope is the row-walk mean.
-/

namespace SixVertexJams.Spectral

open Set Filter
open scoped Topology

noncomputable section

theorem continuousOn_curveHeightAtTilt (P : Parameters) :
    ContinuousOn (curveHeightAtTilt P) (Ioi 0) := by
  intro l hl
  obtain ⟨d, _, hd, _⟩ := curveAtTilt_derivatives P hl
  exact hd.continuousAt.continuousWithinAt

theorem deriv_curveHeightAtTilt_pos (P : Parameters) {l : ℝ} (hl : 0 < l) :
    0 < deriv (curveHeightAtTilt P) l := by
  obtain ⟨_, hd, hy, _⟩ := curveAtTilt_derivatives P hl
  rwa [hy.deriv]

theorem curveHeightAtTilt_strictMonoOn (P : Parameters) :
    StrictMonoOn (curveHeightAtTilt P) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_curveHeightAtTilt P) (by
    rw [isOpen_Ioi.interior_eq]
    exact fun _ hl => deriv_curveHeightAtTilt_pos P hl)

/-- The possible heights on the open arctic curve. -/
def arcticHeightRange (P : Parameters) : Set ℝ := Ioo 0 (1 - lowerEndpointAbscissa P)

theorem curveHeightAtTilt_mem_range (P : Parameters) {l : ℝ} (hl : 0 < l) :
    curveHeightAtTilt P l ∈ arcticHeightRange P := by
  refine ⟨curveHeightAtTilt_pos P hl, ?_⟩
  have hPos : l + 1 ∈ Ioi (0 : ℝ) := by change 0 < l + 1; linarith
  have hUpper : curveHeightAtTilt P (l + 1) ≤ 1 - lowerEndpointAbscissa P := by
    apply ge_of_tendsto (tendsto_curveHeightAtTilt_atTop P)
    filter_upwards [eventually_ge_atTop (l + 1)] with u hu
    have huPos : u ∈ Ioi (0 : ℝ) := by
      change 0 < u
      exact (show 0 < l + 1 from hPos).trans_le hu
    exact (curveHeightAtTilt_strictMonoOn P).monotoneOn hPos huPos hu
  exact ((curveHeightAtTilt_strictMonoOn P) hl hPos (by linarith)).trans_le hUpper

theorem curveHeightAtTilt_surjOn (P : Parameters) :
    SurjOn (curveHeightAtTilt P) (Ioi 0) (arcticHeightRange P) := by
  intro y hy
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨a, ha, hya⟩ :=
    (hNear.and ((tendsto_curveHeightAtTilt_zero P).eventually_lt_const hy.1)).exists
  obtain ⟨b, hab, hyb⟩ := ((eventually_gt_atTop a).and
    ((tendsto_curveHeightAtTilt_atTop P).eventually_const_lt hy.2)).exists
  have hIn : Icc a b ⊆ Ioi (0 : ℝ) := fun x hx => (show 0 < x from ha.trans_le hx.1)
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc hab.le ((continuousOn_curveHeightAtTilt P).mono hIn)
    (show y ∈ Icc (curveHeightAtTilt P a) (curveHeightAtTilt P b) from ⟨hya.le, hyb.le⟩)
  exact ⟨l, hIn hl, he⟩

theorem curveHeightAtTilt_image (P : Parameters) :
    curveHeightAtTilt P '' Ioi 0 = arcticHeightRange P := by
  apply subset_antisymm
  · exact image_subset_iff.mpr fun _ hl => curveHeightAtTilt_mem_range P hl
  · exact curveHeightAtTilt_surjOn P

/-- The height coordinate as an order isomorphism. -/
def curveHeightOrderIso (P : Parameters) : Ioi (0 : ℝ) ≃o arcticHeightRange P := by
  let f : Ioi (0 : ℝ) → arcticHeightRange P := fun l =>
    ⟨curveHeightAtTilt P l, curveHeightAtTilt_mem_range P l.property⟩
  have hm : StrictMono f := fun x y h =>
    (curveHeightAtTilt_strictMonoOn P) x.property y.property h
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨l, hl, he⟩ := curveHeightAtTilt_surjOn P y.property
    exact ⟨⟨l, hl⟩, Subtype.ext he⟩
  exact StrictMono.orderIsoOfSurjective f hm hs

@[simp] theorem curveHeightOrderIso_apply (P : Parameters) (l : Ioi (0 : ℝ)) :
    ((curveHeightOrderIso P l : arcticHeightRange P) : ℝ) = curveHeightAtTilt P l := rfl

/-- The tilt of the unique point at height (y). Only its values on the height interval are used. -/
def curveTiltAtHeight (P : Parameters) (y : ℝ) : ℝ :=
  open Classical in
  if hy : y ∈ arcticHeightRange P then ((curveHeightOrderIso P).symm ⟨y, hy⟩ : ℝ) else 0

theorem curveTiltAtHeight_pos (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    0 < curveTiltAtHeight P y := by
  rw [curveTiltAtHeight, dif_pos hy]
  exact ((curveHeightOrderIso P).symm ⟨y, hy⟩).property

theorem curveHeightAtTilt_curveTiltAtHeight (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    curveHeightAtTilt P (curveTiltAtHeight P y) = y := by
  rw [curveTiltAtHeight, dif_pos hy, ← curveHeightOrderIso_apply, OrderIso.apply_symm_apply]

theorem curveTiltAtHeight_curveHeightAtTilt (P : Parameters) {l : ℝ} (hl : 0 < l) :
    curveTiltAtHeight P (curveHeightAtTilt P l) = l := by
  rw [curveTiltAtHeight, dif_pos (curveHeightAtTilt_mem_range P hl)]
  have h := congrArg (fun u : Ioi (0 : ℝ) => (u : ℝ))
    ((curveHeightOrderIso P).symm_apply_apply ⟨l, hl⟩)
  exact h

theorem curveTiltAtHeight_strictMonoOn (P : Parameters) :
    StrictMonoOn (curveTiltAtHeight P) (arcticHeightRange P) := by
  intro x hx y hy h
  rw [curveTiltAtHeight, dif_pos hx, curveTiltAtHeight, dif_pos hy]
  exact (curveHeightOrderIso P).symm.strictMono (show (⟨x, hx⟩ : arcticHeightRange P) < ⟨y, hy⟩ from h)

theorem continuousOn_curveTiltAtHeight (P : Parameters) :
    ContinuousOn (curveTiltAtHeight P) (arcticHeightRange P) := by
  letI : OrderTopology (arcticHeightRange P) := by
    unfold arcticHeightRange
    infer_instance
  apply continuousOn_iff_continuous_restrict.mpr
  have hC : Continuous (fun y : arcticHeightRange P => ((curveHeightOrderIso P).symm y : ℝ)) :=
    continuous_subtype_val.comp (curveHeightOrderIso P).symm.continuous
  convert hC using 1
  funext y
  rw [restrict_apply, curveTiltAtHeight, dif_pos y.property]

theorem hasDerivAt_curveTiltAtHeight (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    HasDerivAt (curveTiltAtHeight P) (deriv (curveHeightAtTilt P) (curveTiltAtHeight P y))⁻¹ y := by
  have hOpen : IsOpen (arcticHeightRange P) := isOpen_Ioo
  have hC := (continuousOn_curveTiltAtHeight P).continuousAt (hOpen.mem_nhds hy)
  have hl := curveTiltAtHeight_pos P hy
  obtain ⟨d, hd, hD, _⟩ := curveAtTilt_derivatives P hl
  rw [hD.deriv]
  apply HasDerivAt.of_local_left_inverse hC hD hd.ne'
  exact (hOpen.eventually_mem hy).mono fun _ hz => curveHeightAtTilt_curveTiltAtHeight P hz

/-- The horizontal coordinate of the arctic graph as a function of its height. -/
def arcticGraph (P : Parameters) (y : ℝ) : ℝ :=
  curveAbscissaAtTilt P (curveTiltAtHeight P y)

theorem arcticGraph_curveHeightAtTilt (P : Parameters) {l : ℝ} (hl : 0 < l) :
    arcticGraph P (curveHeightAtTilt P l) = curveAbscissaAtTilt P l := by
  rw [arcticGraph, curveTiltAtHeight_curveHeightAtTilt P hl]

theorem hasDerivAt_arcticGraph (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    HasDerivAt (arcticGraph P) (stepMean P.weights (curveTiltAtHeight P y)) y := by
  let l := curveTiltAtHeight P y
  obtain ⟨d, hd, hY, hX⟩ := curveAtTilt_derivatives P (curveTiltAtHeight_pos P hy)
  have hI := hasDerivAt_curveTiltAtHeight P hy
  rw [hY.deriv] at hI
  simpa only [arcticGraph, Function.comp_def, mul_inv_cancel_right₀ hd.ne'] using! hX.comp y hI

theorem hasDerivAt_deriv_arcticGraph (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    HasDerivAt (deriv (arcticGraph P))
      (-rowVariance ((P.weights.c / P.weights.b) ^ 2) (curveTiltAtHeight P y) /
        deriv (curveHeightAtTilt P) (curveTiltAtHeight P y)) y := by
  have h := (hasDerivAt_stepMean P.weights (curveTiltAtHeight_pos P hy)).comp y
    (hasDerivAt_curveTiltAtHeight P hy)
  have hOpen : IsOpen (arcticHeightRange P) := isOpen_Ioo
  have hEq : deriv (arcticGraph P) =ᶠ[𝓝 y] fun t => stepMean P.weights (curveTiltAtHeight P t) :=
    (hOpen.eventually_mem hy).mono fun _ ht => (hasDerivAt_arcticGraph P ht).deriv
  simpa only [div_eq_mul_inv] using h.congr_of_eventuallyEq hEq

theorem deriv_deriv_arcticGraph_neg (P : Parameters) {y : ℝ} (hy : y ∈ arcticHeightRange P) :
    deriv (deriv (arcticGraph P)) y < 0 := by
  have hl := curveTiltAtHeight_pos P hy
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  rw [(hasDerivAt_deriv_arcticGraph P hy).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (rowVariance_pos hq hl))
    (deriv_curveHeightAtTilt_pos P hl)

/-- The graph is the minimum of its tangent lines at the fixed height. -/
theorem arcticGraph_lt_tangentLine (P : Parameters) {y l : ℝ} (hy : y ∈ arcticHeightRange P)
    (hl : 0 < l) (hne : curveTiltAtHeight P y ≠ l) :
    arcticGraph P y <
      tangentLine ((P.weights.c / P.weights.b) ^ 2) (secantMeanAtTilt P) y l := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  let z := curveTiltAtHeight P y
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  have hz : 0 < z := curveTiltAtHeight_pos P hy
  have hH (t : ℝ) (ht : 0 < t) : arcticHeight q (secantMeanDerivativeAtTilt P) t = curveHeightAtTilt P t :=
    (curveHeightAtTilt_eq_arcticHeight P ht).symm
  have hMono : StrictMonoOn (arcticHeight q (secantMeanDerivativeAtTilt P)) (Ioi 0) := by
    intro a ha b hb hab
    rw [hH a ha, hH b hb]
    exact curveHeightAtTilt_strictMonoOn P ha hb hab
  have h := tangentLine_at_arcticHeight_gt hq hz hl hne
    (fun _ hk => hasDerivAt_secantMeanAtTilt P hk) hMono
  rw [hH z hz, show curveHeightAtTilt P z = y from curveHeightAtTilt_curveTiltAtHeight P hy,
    ← curveAbscissaAtTilt_eq_arcticAbscissa P hz] at h
  exact h

/-- Strict concavity of (x=g(y)) in Proposition 3.12. -/
theorem strictConcaveOn_arcticGraph (P : Parameters) :
    StrictConcaveOn ℝ (arcticHeightRange P) (arcticGraph P) := by
  have hOpen : IsOpen (arcticHeightRange P) := isOpen_Ioo
  have hConv : Convex ℝ (arcticHeightRange P) := convex_Ioo _ _
  have hDiff : ContinuousOn (arcticGraph P) (arcticHeightRange P) :=
    fun _ h => (hasDerivAt_arcticGraph P h).continuousAt.continuousWithinAt
  apply StrictAntiOn.strictConcaveOn_of_deriv hConv hDiff
  rw [hOpen.interior_eq]
  intro x hx y hy hxy
  rw [(hasDerivAt_arcticGraph P hx).deriv, (hasDerivAt_arcticGraph P hy).deriv, stepMean_eq_rowSlope]
  exact (rowSlope_strictAntiOn (pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _))
    (curveTiltAtHeight_pos P hx) (curveTiltAtHeight_pos P hy) (curveTiltAtHeight_strictMonoOn P hx hy hxy)

end

end SixVertexJams.Spectral
