import SixVertexJams.TwoSidedBrownian
import SixVertexJams.BrownianGaussianTools

/-!
# Gaussian law of two-sided Brownian motion

Finite linear tests involve finitely many independent blocks. The
block covariances telescope to the sum of the two one-sided minimum
kernels.
-/

namespace SixVertexJams.Brownian

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

/-- Covariance of the two independent sides pinned at time zero. -/
def twoSidedCovariance (s t : ℝ) : ℝ :=
  max 0 (min s t) + max 0 (min (-s) (-t))

theorem twoSidedCovariance_eq_abs (s t : ℝ) :
    twoSidedCovariance s t = (|s| + |t| - |s - t|) / 2 := by
  wlog hst : s ≤ t generalizing s t
  · have h := this t s (le_of_not_ge hst)
    simpa only [twoSidedCovariance, min_comm t, min_comm (-t), add_comm |t|, abs_sub_comm t] using h
  unfold twoSidedCovariance
  rw [min_eq_left hst, min_eq_right (neg_le_neg hst), abs_of_nonpos (sub_nonpos.mpr hst)]
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_left (hst.trans ht), max_eq_right (neg_nonneg.mpr ht),
      abs_of_nonpos (hst.trans ht), abs_of_nonpos ht]
    ring
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_left hs, max_eq_left (neg_nonpos.mpr ht.le), abs_of_nonpos hs, abs_of_pos ht]
    ring
  · rw [max_eq_right hs.le, max_eq_left (neg_nonpos.mpr ht.le), abs_of_pos hs, abs_of_pos ht]
    ring

private theorem sum_blockTime_min (N : ℕ) (s t : ℝ) (hs : |s| ≤ (N : ℝ)) :
    (∑ k : Fin N, ∑ b : Bool,
      min (blockTime b k s : ℝ) (blockTime b k t : ℝ)) = twoSidedCovariance s t := by
  rw [Finset.sum_comm]
  have h (b : Bool) :
      (∑ k : Fin N, min (blockTime b k s : ℝ) (blockTime b k t : ℝ)) =
        max 0 (min (sideSign b * s) (sideSign b * t)) := by
    let x := min (sideSign b * s) (sideSign b * t)
    have hEach (k : Fin N) :
        min (blockTime b k s : ℝ) (blockTime b k t : ℝ) = clipUnit (x - (k : ℕ)) := by
      change min (clipUnit (sideSign b * s - (k : ℕ))) (clipUnit (sideSign b * t - (k : ℕ))) = _
      rcases le_total (sideSign b * s) (sideSign b * t) with hle | hle
      · have hm : x = sideSign b * s := min_eq_left hle
        rw [hm, min_eq_left (clipUnit_mono (sub_le_sub_right hle _))]
      · have hm : x = sideSign b * t := min_eq_right hle
        rw [hm, min_eq_right (clipUnit_mono (sub_le_sub_right hle _))]
    simp_rw [hEach]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => clipUnit (x - (k : ℝ))), clipUnit_sum_range]
    change max 0 x - max 0 (x - N) = max 0 x
    have hx : x ≤ (N : ℝ) := (min_le_left _ _).trans ((sideSign_mul_le_abs b s).trans hs)
    rw [max_eq_left (sub_nonpos.mpr hx), sub_zero]
  simp_rw [h]
  simp [twoSidedCovariance, sideSign]

/-- All finite linear evaluations of the constructed two-sided law
have the centered Gaussian law of two-sided Brownian motion. -/
theorem twoSidedBrownianMeasure_linearCombination_gaussian {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (a : ι → ℝ) :
    twoSidedBrownianMeasure.map (fun f => ∑ i, a i * f (t i)) =
      gaussianReal 0 (∑ i, ∑ j, (a i * a j) * twoSidedCovariance (t i) (t j)).toNNReal := by
  classical
  let B := ∑ i, |t i|
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hTime (i : ι) : |t i| ≤ (N : ℝ) :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (t j)) (Finset.mem_univ i)).trans hN.le
  let J := Fin N × Bool
  let e : J → Bool × ℕ := fun j => (j.2, j.1)
  have hEinj : Function.Injective e := by
    intro i j h
    apply Prod.ext
    · exact Fin.ext (congrArg Prod.snd h)
    · exact congrArg Prod.fst h
  let T : J → NoiseSpace → ℝ := fun j z =>
    ∑ i, a i * pinnedUnitSample z (blockTime j.2 j.1 (t i))
  let X : J → TwoSidedNoise → ℝ := fun j ω => T j (ω (e j))
  let v : J → ℝ := fun k => ∑ i, ∑ j, (a i * a j) *
    min (blockTime k.2 k.1 (t i) : ℝ) (blockTime k.2 k.1 (t j) : ℝ)
  have hT (j : J) : Measurable (T j) := by
    exact (continuous_finset_sum _ fun i _ => continuous_const.mul
      (continuous_eval_const (x := blockTime j.2 j.1 (t i)))).measurable.comp measurable_pinnedUnitSample
  have hX (j : J) : Measurable (X j) := (hT j).comp (measurable_pi_apply _)
  have hi : iIndepFun (fun i (ω : TwoSidedNoise) => ω i) twoSidedNoiseMeasure :=
    iIndepFun_infinitePi (μ := fun _ : Bool × ℕ => normalProduct)
      (X := fun _ (z : NoiseSpace) => z) (fun _ => measurable_id)
  have hIndep : iIndepFun X twoSidedNoiseMeasure := (hi.precomp hEinj).comp T hT
  have hLaw (j : J) : twoSidedNoiseMeasure.map (X j) = gaussianReal 0 (v j).toNNReal := by
    let H : UnitPath → ℝ := fun f => ∑ i, a i * f (blockTime j.2 j.1 (t i))
    have hmH : Measurable H :=
      (continuous_finset_sum _ fun i _ => continuous_const.mul
      (continuous_eval_const (x := blockTime j.2 j.1 (t i)))).measurable
    have hp : twoSidedNoiseMeasure.map (fun ω : TwoSidedNoise => ω (e j)) = normalProduct :=
      (measurePreserving_eval_infinitePi (fun _ : Bool × ℕ => normalProduct) (e j)).map_eq
    change twoSidedNoiseMeasure.map (T j ∘ fun ω => ω (e j)) = _
    rw [← Measure.map_map (hT j) (measurable_pi_apply _), hp]
    change normalProduct.map (H ∘ pinnedUnitSample) = _
    rw [← Measure.map_map hmH measurable_pinnedUnitSample, pinnedUnitSample_law]
    exact brownianUnitMeasure_linearCombination_gaussian _ _
  have hv (j : J) : 0 ≤ v j := brownianCovariance_nonneg _ _
  have hSum := gaussianReal_sum_independent_centered hIndep hX (fun j => (v j).toNNReal)
    hLaw (fun _ => 1) Finset.univ
  simp only [one_mul, one_pow, Real.toNNReal_one] at hSum
  let H : Probe.ContinuousPath → ℝ := fun f => ∑ i, a i * f (t i)
  have hmH : Measurable H :=
    (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_eval_const (x := t i))).measurable
  have hEq : H ∘ twoSidedSample = (fun ω => ∑ j, X j ω) := by
    funext ω
    have he (i : ι) : twoSidedSample ω (t i) =
        ∑ k : Fin N, ∑ b : Bool, pinnedUnitSample (ω (b, k)) (blockTime b k (t i)) := by
      rw [twoSidedSample_apply_eq_approx ω (hTime i), twoSidedApprox_apply]
      exact (Fin.sum_univ_eq_sum_range
        (fun k : ℕ => ∑ b : Bool, pinnedUnitSample (ω (b, k)) (blockTime b k (t i))) _).symm
    dsimp only [Function.comp_apply, H]
    simp_rw [he, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    dsimp only [X, T, e]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
  rw [twoSidedBrownianMeasure, Measure.map_map hmH measurable_twoSidedSample, hEq, hSum]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_sum, Real.coe_toNNReal _ (hv _)]
  have hVar : (∑ k, v k) = ∑ i, ∑ j, (a i * a j) * twoSidedCovariance (t i) (t j) := by
    unfold v
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, Fintype.sum_prod_type, sum_blockTime_min _ _ _ (hTime i)]
  rw [← hVar, Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ => hv j)]

end

end SixVertexJams.Brownian
