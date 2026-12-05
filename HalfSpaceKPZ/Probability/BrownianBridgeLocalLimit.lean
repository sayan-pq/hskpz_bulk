module

public import HalfSpaceKPZ.Probability.BrownianBridgeWindowDeviations
public import HalfSpaceKPZ.Probability.BrownianScaling
public import HalfSpaceKPZ.Probability.BrownianInteriorRecentering
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Microscopic increments at the midpoint of a shrinking Brownian bridge -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace HalfSpaceKPZ

/-- The observation a distance `r² t` from the midpoint of a bridge of duration `2r`. -/
@[expose] def brownianBridgeLocalTime (r : ℝ≥0) (t : ℝ) : ℝ≥0 :=
  ((r:ℝ)+(r:ℝ)^2*t).toNNReal

private theorem map_brownianLocalIncrements_eq {I : Type*} [Fintype I]
    {r : ℝ≥0} (hr : 0 < r) (σ : ℝ) (s : I → ℝ) (hs : ∀ i, -((r⁻¹ : ℝ≥0):ℝ) ≤ s i) :
    brownianPathLaw.map (fun p (i : I) ↦ σ*((r:ℝ)⁻¹*(p (brownianBridgeLocalTime r (s i))-p r))) =
      brownianPathPairLaw.map (fun p (i : I) ↦ σ*twoSidedBrownianPath p (s i)) := by
  let u := r⁻¹
  let E (p : C(ℝ,ℝ)) (i : I) := σ*p (s i)
  let A (p : C(ℝ≥0,ℝ)) := twoSidedBrownianPath
    (shiftedBrownianPath u p, backwardRecenteringPath u p)
  let B (p : BrownianPathPair) := twoSidedBrownianPath (Prod.map id (stoppedBrownianPath u) p)
  have mE : Measurable E := Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval (s i)).const_mul σ
  have mA : Measurable A := measurable_twoSidedBrownianPath.comp
    ((measurable_shiftedBrownianPath u).prodMk (measurable_backwardRecenteringPath u))
  have mB : Measurable B := measurable_twoSidedBrownianPath.comp
    (measurable_id.prodMap (measurable_stoppedBrownianPath u))
  have hScale (t : ℝ) (ht : -(u:ℝ) ≤ t) : r^2*((u:ℝ)+t).toNNReal = brownianBridgeLocalTime r t := by
    have hPos : 0 < (r:ℝ) := NNReal.coe_pos.mpr hr
    have h₀ : 0 ≤ (u:ℝ)+t := by linarith only [ht]
    have h₁ : 0 ≤ (r:ℝ)+(r:ℝ)^2*t := by
      have he : (r:ℝ)^2*(u:ℝ) = r := by
        dsimp [u]
        field_simp [hPos.ne']
      calc
        0 ≤ (r:ℝ)^2*((u:ℝ)+t) := mul_nonneg (sq_nonneg _) h₀
        _ = _ := by rw [mul_add, he]
    apply NNReal.eq
    push_cast
    rw [brownianBridgeLocalTime, Real.coe_toNNReal _ h₀, Real.coe_toNNReal _ h₁]
    dsimp [u]
    field_simp [hPos.ne']
  have hMid : r^2*u = r := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  have hObs : (fun p (i : I) ↦ σ*((r:ℝ)⁻¹*(p (brownianBridgeLocalTime r (s i))-p r))) =
      E ∘ A ∘ scaledBrownianPath r := by
    funext p i
    change _ = σ*twoSidedBrownianPath
      (shiftedBrownianPath u (scaledBrownianPath r p), backwardRecenteringPath u (scaledBrownianPath r p)) (s i)
    rw [twoSidedBrownianPath_interior_branches_apply u (scaledBrownianPath r p) (hs i)]
    change _ = σ*((r:ℝ)⁻¹*p (r^2*((u:ℝ)+s i).toNNReal)-(r:ℝ)⁻¹*p (r^2*u))
    rw [hScale _ (hs i), hMid, mul_sub]
  have hStop : E ∘ B = E ∘ twoSidedBrownianPath := by
    funext p i
    exact congrArg (σ * ·) (twoSidedBrownianPath_stopped_apply u p (hs i))
  rw [hObs, ← Function.comp_assoc, ← Measure.map_map (mE.comp mA) (measurable_scaledBrownianPath r),
    (hasLaw_scaledBrownianPath hr).map_eq, ← Measure.map_map mE mA]
  have hAB : brownianPathLaw.map A = brownianPathPairLaw.map B := map_BrownianPath_interior_recentered u
  rw [hAB, Measure.map_map mE mB, hStop]
  rfl

/-- When the pins converge to the same value, the finite-dimensional
increments of the shrinking bridge about its midpoint converge to a
two-sided Brownian motion with the same variance coefficient. -/
theorem tendstoInDistribution_brownianBridgeLocalIncrements {I : Type*} [Fintype I]
    {σ : ℝ} (hσ : 0 < σ) (s : I → ℝ) {r : ℕ → ℝ≥0} (hr : ∀ n, 0 < r n)
    (hr₀ : Tendsto r atTop (𝓝 0)) {x y : ℕ → ℝ} {z : ℝ}
    (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z)) :
    TendstoInDistribution
      (fun n p (i : I) ↦ ((r n:ℝ)⁻¹)*(scaledBrownianBridgePath σ (2*r n) (x n) (y n) p
        (brownianBridgeLocalTime (r n) (s i))-scaledBrownianBridgePath σ (2*r n) (x n) (y n) p (r n)))
      atTop (fun p (i : I) ↦ σ*twoSidedBrownianPath p (s i)) (fun _ ↦ brownianPathLaw) brownianPathPairLaw := by
  let A (n : ℕ) (p : C(ℝ≥0,ℝ)) (i : I) :=
    σ*((r n:ℝ)⁻¹*(p (brownianBridgeLocalTime (r n) (s i))-p (r n)))
  let B (n : ℕ) (p : C(ℝ≥0,ℝ)) (i : I) := ((r n:ℝ)⁻¹) *
    (scaledBrownianBridgePath σ (2*r n) (x n) (y n) p (brownianBridgeLocalTime (r n) (s i))-
      scaledBrownianBridgePath σ (2*r n) (x n) (y n) p (r n))
  let C (p : BrownianPathPair) (i : I) := σ*twoSidedBrownianPath p (s i)
  have mA n : Measurable (A n) := Measurable.of_eval fun i ↦
    (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).const_mul _).const_mul _
  have mB n : Measurable (B n) := by
    have mPath := (measurable_brownianBridgePath (2*r n) (x n/σ) (y n/σ)).const_smul σ
    exact Measurable.of_eval fun i ↦ (((ContinuousMap.measurable_eval _).comp mPath).sub
      ((ContinuousMap.measurable_eval _).comp mPath)).const_mul _
  have mC : Measurable C := Measurable.of_eval fun i ↦
    ((ContinuousMap.measurable_eval (s i)).comp measurable_twoSidedBrownianPath).const_mul _
  have hrR : Tendsto (fun n ↦ (r n:ℝ)) atTop (𝓝 0) := NNReal.continuous_coe.continuousAt.tendsto.comp hr₀
  have hbound : ∀ᶠ n in atTop, ∀ i, -(((r n)⁻¹ : ℝ≥0):ℝ) ≤ s i := by
    rw [eventually_all]
    intro i
    have h := hrR.mul_const (s i)
    rw [zero_mul] at h
    filter_upwards [h.eventually_const_lt (show (-1:ℝ) < 0 by norm_num)] with n hn
    have hR : 0 < (r n:ℝ) := NNReal.coe_pos.mpr (hr n)
    rw [NNReal.coe_inv, inv_eq_one_div, ← neg_div, div_le_iff₀ hR]
    linarith only [hn]
  have hA : TendstoInDistribution A atTop C (fun _ ↦ brownianPathLaw) brownianPathPairLaw := by
    refine ⟨fun n ↦ (mA n).aemeasurable, mC.aemeasurable, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hbound] with n hn
    exact ProbabilityMeasure.toMeasure_injective (map_brownianLocalIncrements_eq (hr n) σ s hn).symm
  apply tendstoInDistribution_of_tendstoInMeasure_sub B C hA _ (fun n ↦ (mB n).aemeasurable)
  apply tendstoInMeasure_of_tendsto_ae (fun n ↦ ((mB n).sub (mA n)).aestronglyMeasurable)
  filter_upwards [isBrownianReal_eval_brownianPathLaw.toIsPreBrownianReal.eval_zero_ae_eq_zero] with p hp
  apply tendsto_pi_nhds.mpr
  intro i
  have hT : Tendsto (fun n ↦ 2*r n) atTop (𝓝 0) := by simpa only [mul_zero] using hr₀.const_mul 2
  have hP : Tendsto (fun n ↦ p (2*r n)-p 0) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self] using (p.continuous.continuousAt.tendsto.comp hT).sub
      (tendsto_const_nhds (x := p 0))
  have hLimit : Tendsto (fun n ↦ s i/2*((y n-x n)-σ*(p (2*r n)-p 0))) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using (((hy.sub hx).sub (hP.const_mul σ)).const_mul (s i/2))
  refine hLimit.congr' ?_
  filter_upwards [hbound] with n hn
  have hR : 0 < (r n:ℝ) := NNReal.coe_pos.mpr (hr n)
  have hW : 0 ≤ (r n:ℝ)+(r n:ℝ)^2*s i := by
    have h : -1 ≤ (r n:ℝ)*s i := by
      have he := hn i
      rw [NNReal.coe_inv] at he
      calc
        -1 = (r n:ℝ)*(-(r n:ℝ)⁻¹) := by field_simp [hR.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left he hR.le
    nlinarith only [mul_nonneg hR.le (show 0 ≤ (r n:ℝ)*s i+1 by linarith only [h])]
  change _ = B n p i-A n p i
  change p 0 = 0 at hp
  simp only [B, A, scaledBrownianBridgePath, smul_apply, smul_eq_mul, brownianBridgePath,
    ContinuousMap.coe_mk, bridge, centeredBridge, brownianBridgeLocalTime, Real.coe_toNNReal _ hW,
    NNReal.coe_mul, NNReal.coe_ofNat, hp, sub_zero]
  field_simp [hσ.ne', hR.ne']
  ring

end HalfSpaceKPZ
