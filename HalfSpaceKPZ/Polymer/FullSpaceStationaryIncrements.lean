module

public import HalfSpaceKPZ.Polymer.FullSpaceSlopeComparison
import Mathlib.Probability.Moments.Basic

/-! # Gaussian increments of the stationary full-space SHE profile -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- Two deterministic locations of the two-sided Brownian motion have a
centered Gaussian increment with variance their separation. -/
theorem hasLaw_twoSidedBrownianPath_increment {x y : ℝ} (hxy : x ≤ y) :
    HasLaw (fun p : BrownianPathPair => twoSidedBrownianPath p y-twoSidedBrownianPath p x)
      (gaussianReal 0 (y-x).toNNReal) brownianPathPairLaw := by
  by_cases hx : 0 ≤ x
  · have hy := hx.trans hxy
    have h := isBrownianReal_twoSidedBrownianPath_nonneg.toIsPreBrownianReal.hasLaw_sub
      y.toNNReal x.toNNReal
    have hv : nnDist (y.toNNReal : ℝ) (x.toNNReal : ℝ) = (y-x).toNNReal := by
      apply NNReal.coe_injective
      rw [Real.nnDist_eq,Real.coe_nnabs,Real.coe_toNNReal _ hy,Real.coe_toNNReal _ hx,
        abs_of_nonneg (sub_nonneg.mpr hxy),Real.coe_toNNReal _ (sub_nonneg.mpr hxy)]
    change HasLaw _ (gaussianReal 0 (nnDist (y.toNNReal:ℝ) (x.toNNReal:ℝ))) _ at h
    rw [hv] at h
    refine h.congr (ae_of_all _ fun p => ?_)
    change twoSidedBrownianPath p y-twoSidedBrownianPath p x =
      twoSidedBrownianPath p (y.toNNReal:ℝ)-twoSidedBrownianPath p (x.toNNReal:ℝ)
    rw [Real.coe_toNNReal _ hy,Real.coe_toNNReal _ hx]
  · by_cases hy : y ≤ 0
    · have hx' : 0 ≤ -x := by linarith
      have hy' : 0 ≤ -y := by linarith
      have h := isBrownianReal_twoSidedBrownianPath_nonpos.toIsPreBrownianReal.hasLaw_sub
        (-y).toNNReal (-x).toNNReal
      have hv : nnDist ((-y).toNNReal : ℝ) ((-x).toNNReal : ℝ) = (y-x).toNNReal := by
        apply NNReal.coe_injective
        rw [Real.nnDist_eq',Real.coe_nnabs,Real.coe_toNNReal _ hy',Real.coe_toNNReal _ hx',
          show -x-(-y) = y-x by ring,abs_of_nonneg (sub_nonneg.mpr hxy),
          Real.coe_toNNReal _ (sub_nonneg.mpr hxy)]
      change HasLaw _ (gaussianReal 0 (nnDist ((-y).toNNReal:ℝ) ((-x).toNNReal:ℝ))) _ at h
      rw [hv] at h
      refine h.congr (ae_of_all _ fun p => ?_)
      change twoSidedBrownianPath p y-twoSidedBrownianPath p x =
        twoSidedBrownianPath p (-↑(-y).toNNReal)-twoSidedBrownianPath p (-↑(-x).toNNReal)
      rw [Real.coe_toNNReal _ hy',Real.coe_toNNReal _ hx',neg_neg,neg_neg]
    · have hx' : 0 ≤ -x := by linarith
      have hy' : 0 ≤ y := by linarith
      let X (p : BrownianPathPair) := twoSidedBrownianPath p (y.toNNReal:ℝ)
      let Y : BrownianPathPair → ℝ := -(fun p => twoSidedBrownianPath p (-↑(-x).toNNReal))
      have hX : HasLaw X (gaussianReal 0 y.toNNReal) brownianPathPairLaw :=
        isBrownianReal_twoSidedBrownianPath_nonneg.hasLaw_eval _
      have hY : HasLaw Y (gaussianReal 0 (-x).toNNReal) brownianPathPairLaw := by
        simpa only [neg_zero] using
          gaussianReal_neg (isBrownianReal_twoSidedBrownianPath_nonpos.hasLaw_eval (-x).toNNReal)
      have hXY : IndepFun X Y brownianPathPairLaw := by
        exact indepFun_twoSidedBrownianPath_branches.comp
          (measurable_pi_apply _) (measurable_pi_apply _).neg
      have hv : y.toNNReal+(-x).toNNReal = (y-x).toNNReal := by
        apply NNReal.coe_injective
        rw [NNReal.coe_add,Real.coe_toNNReal _ hy',Real.coe_toNNReal _ hx',
          Real.coe_toNNReal _ (sub_nonneg.mpr hxy),sub_eq_add_neg]
      have h : HasLaw (X+Y) (gaussianReal 0 (y-x).toNNReal) brownianPathPairLaw := by
        refine ⟨hX.aemeasurable.add hY.aemeasurable,?_⟩
        simpa only [add_zero,hv] using gaussianReal_add_gaussianReal_of_indepFun hXY hX hY
      refine h.congr (ae_of_all _ fun p => ?_)
      change twoSidedBrownianPath p y-twoSidedBrownianPath p x =
        twoSidedBrownianPath p (y.toNNReal:ℝ)+(-twoSidedBrownianPath p (-↑(-x).toNNReal))
      rw [Real.coe_toNNReal _ hy',Real.coe_toNNReal _ hx',neg_neg,sub_eq_add_neg]

/-- For deterministic endpoints, the stationary full-space SHE log increment
has its Brownian variance and drift mean. -/
theorem hasLaw_twoSidedStationarySHE_log_increment {x y t α : ℝ} (hxy : x ≤ y) (ht : 0 < t)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (R : ContinuousSHEVersion (robinSHEKernelBound α) (Ici 0))
    (mF : Measurable (Function.uncurry F.kernel))
    (mR : Measurable (Function.uncurry R.kernel)) :
    HasLaw (fun z => log (twoSidedStationarySHEPartition ht F α y z)-
      log (twoSidedStationarySHEPartition ht F α x z))
      (gaussianReal (α*(y-x)) (y-x).toNNReal) (brownianPathPairLaw.prod whiteNoiseLaw) := by
  let E := BrownianPathPair × (NoiseTests → ℝ)
  let P (a : ℝ) (z : E) := log (twoSidedStationarySHEPartition ht F α a z)
  let B (a : ℝ) (p : BrownianPathPair) := twoSidedBrownianPath p a+α*a
  let v (i : Bool) := if i then y else x
  let Q (z : E) (i : Bool) := P (v i) z-P 0 z
  let W (p : BrownianPathPair) (i : Bool) := B (v i) p
  let L (f : Bool → ℝ) := f true-f false
  have mP (a : ℝ) : Measurable (P a) := (measurable_twoSidedStationarySHEPartition ht F mF α a).log
  have mB (a : ℝ) : Measurable (B a) :=
    ((ContinuousMap.measurable_eval _).comp measurable_twoSidedBrownianPath).add_const _
  have mQ : Measurable Q := Measurable.of_eval fun i => (mP (v i)).sub (mP 0)
  have mW : Measurable W := Measurable.of_eval fun i => mB (v i)
  have mL : Measurable L := (measurable_pi_apply true).sub (measurable_pi_apply false)
  have hQ := congrArg (Measure.map L) (map_twoSidedStationarySHE_logProfile_fdd ht D F R mF mR v)
  change ((brownianPathPairLaw.prod whiteNoiseLaw).map Q).map L =
    (brownianPathPairLaw.map W).map L at hQ
  rw [Measure.map_map mL mQ,Measure.map_map mL mW] at hQ
  have hLQ : L ∘ Q = fun z => P y z-P x z := by
    funext z
    simp only [Function.comp_apply,L,Q,v,ite_true,Bool.false_eq_true,ite_false]
    ring
  have hLW : L ∘ W = fun p => twoSidedBrownianPath p y-twoSidedBrownianPath p x+α*(y-x) := by
    funext p
    simp only [Function.comp_apply,L,W,v,ite_true,Bool.false_eq_true,ite_false,B]
    ring
  rw [hLQ,hLW] at hQ
  refine ⟨((mP y).sub (mP x)).aemeasurable,hQ.trans ?_⟩
  simpa only [zero_add] using
    (gaussianReal_add_const (hasLaw_twoSidedBrownianPath_increment hxy) (α*(y-x))).map_eq

/-- The one-sided Gaussian estimate with its exact variance. -/
theorem measure_add_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal a v) μ) (hv : 0 < v) {r : ℝ} (hr : 0 ≤ r) :
    μ {ω | a+r ≤ X ω} ≤ ENNReal.ofReal (exp (-r^2/(2*(v:ℝ)))) := by
  let θ := r/(v:ℝ)
  have hv' : 0 < (v:ℝ) := hv
  have hθ : 0 ≤ θ := div_nonneg hr hv'.le
  have hI : Integrable (fun ω => exp (θ*X ω)) μ := by
    have h := integrable_exp_mul_gaussianReal (μ := a) (v := v) θ
    rw [← hX.map_eq] at h
    exact h.comp_aemeasurable hX.aemeasurable
  have h := measure_ge_le_exp_mul_mgf (μ := μ) (X := X) (a+r) hθ hI
  rw [mgf_gaussianReal hX,← exp_add] at h
  have he : -θ*(a+r)+(a*θ+(v:ℝ)*θ^2/2) = -r^2/(2*(v:ℝ)) := by
    unfold θ
    field_simp [hv'.ne']
    ring
  rw [he] at h
  have hh := ENNReal.ofReal_le_ofReal h
  rwa [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh

/-- Reflection gives the opposite one-sided Gaussian estimate. -/
theorem measure_le_sub_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal a v) μ) (hv : 0 < v) {r : ℝ} (hr : 0 ≤ r) :
    μ {ω | X ω ≤ a-r} ≤ ENNReal.ofReal (exp (-r^2/(2*(v:ℝ)))) := by
  have he : {ω | X ω ≤ a-r} = {ω | -a+r ≤ (-X) ω} := by
    ext ω
    change (X ω ≤ a-r) ↔ (-a+r ≤ -X ω)
    constructor <;> intro h <;> linarith
  rw [he]
  exact measure_add_le_of_hasLaw_gaussianReal (gaussianReal_neg hX) hv hr

/-- A one-edge bound for the narrow-wedge profile. The two exceptional source
mass events appear explicitly, and the stationary increments contribute
Gaussian errors with variance equal to the endpoint separation. -/
theorem measure_fullSHE_abs_logSpatialIncrement_gt_le {t x y : ℝ}
    (ht : 0 < t) (hxy : x < y)
    (D : ContinuousSHEVersion dirichletSHEKernelBound (Ici 0))
    (F : ContinuousSHEVersion fullSHEKernelBound univ)
    (mF : Measurable (Function.uncurry F.kernel)) {θ r q : ℝ}
    (hr : 0 ≤ r) (hq : 0 < q)
    (Rneg : ContinuousSHEVersion (robinSHEKernelBound (-θ)) (Ici 0))
    (Rpos : ContinuousSHEVersion (robinSHEKernelBound θ) (Ici 0))
    (mNeg : Measurable (Function.uncurry Rneg.kernel))
    (mPos : Measurable (Function.uncurry Rpos.kernel)) :
    let ν := brownianPathPairLaw.prod whiteNoiseLaw
    let X (u : ℝ) := F.kernel ⟨((0,0),(u,t)),mem_univ _,mem_univ _,ht⟩
    let P := twoSidedStationarySHEPartition ht F
    let M := twoSidedStationarySHERestrictedMass ht F
    whiteNoiseLaw {ω | θ*(y-x)+r-log q < |log (X y ω)-log (X x ω)|} ≤
      ν {z | M θ x (Ici 0) z < q*P θ x z} +
      ν {z | M (-θ) y (Iic 0) z < q*P (-θ) y z} +
      2*ENNReal.ofReal (exp (-r^2/(2*(y-x)))) := by
  intro ν X P M
  let h (a : ℝ) z := log (P a y z)-log (P a x z)
  let A := {ω | θ*(y-x)+r-log q < |log (X y ω)-log (X x ω)|}
  let B := {z | M θ x (Ici 0) z < q*P θ x z}
  let C := {z | M (-θ) y (Iic 0) z < q*P (-θ) y z}
  let U := {z | θ*(y-x)+r ≤ h θ z}
  let L := {z | h (-θ) z ≤ (-θ)*(y-x)-r}
  have mX (u : ℝ) : Measurable (X u) := mF.comp (measurable_const.prodMk measurable_id)
  have mA : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp ((mX y).log.sub (mX x).log))
  have hShape : ν (Prod.snd ⁻¹' A) = whiteNoiseLaw A :=
    (measurePreserving_snd (μ := brownianPathPairLaw) (ν := whiteNoiseLaw)).measure_preimage
      mA.nullMeasurableSet
  have hIn : ∀ᵐ z ∂ν, z ∈ Prod.snd ⁻¹' A → z ∈ (B ∪ C) ∪ (U ∪ L) := by
    filter_upwards [ae_fullSHE_logSpatialIncrement_sandwich ht hxy.le F mF (-θ) θ hq] with z hz hA
    by_contra hBad
    have hB : z ∉ B := fun h => hBad (Or.inl (Or.inl h))
    have hC : z ∉ C := fun h => hBad (Or.inl (Or.inr h))
    have hU : h θ z < θ*(y-x)+r := lt_of_not_ge (fun h => hBad (Or.inr (Or.inl h)))
    have hL : (-θ)*(y-x)-r < h (-θ) z := lt_of_not_ge (fun h => hBad (Or.inr (Or.inr h)))
    have hUpper := hz.1 (le_of_not_gt hB)
    have hLower := hz.2 (le_of_not_gt hC)
    change log (X y z.2)-log (X x z.2) ≤ h θ z-log q at hUpper
    change h (-θ) z+log q ≤ log (X y z.2)-log (X x z.2) at hLower
    change θ*(y-x)+r-log q < |log (X y z.2)-log (X x z.2)| at hA
    rw [abs_eq_max_neg] at hA
    rcases lt_max_iff.mp hA with ha | ha <;> linarith
  have hv : 0 < (y-x).toNNReal := Real.toNNReal_pos.mpr (sub_pos.mpr hxy)
  have hu' := measure_add_le_of_hasLaw_gaussianReal
    (hasLaw_twoSidedStationarySHE_log_increment hxy.le ht D F Rpos mF mPos) hv hr
  have hl' := measure_le_sub_of_hasLaw_gaussianReal
    (hasLaw_twoSidedStationarySHE_log_increment hxy.le ht D F Rneg mF mNeg) hv hr
  have hu : ν U ≤ ENNReal.ofReal (exp (-r^2/(2*(y-x)))) := by
    simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hxy.le)] using hu'
  have hl : ν L ≤ ENNReal.ofReal (exp (-r^2/(2*(y-x)))) := by
    simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hxy.le)] using hl'
  change whiteNoiseLaw A ≤ ν B+ν C+2*_
  rw [← hShape]
  calc
    _ ≤ ν ((B ∪ C) ∪ (U ∪ L)) := measure_mono_ae hIn
    _ ≤ ν (B ∪ C)+ν (U ∪ L) := measure_union_le _ _
    _ ≤ ν B+ν C+(ν U+ν L) := add_le_add (measure_union_le _ _) (measure_union_le _ _)
    _ ≤ _ := by rw [two_mul]; exact add_le_add le_rfl (add_le_add hu hl)

end HalfSpaceKPZ.Polymer
