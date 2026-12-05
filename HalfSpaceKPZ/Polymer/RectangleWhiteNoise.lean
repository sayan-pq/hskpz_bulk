module

public import HalfSpaceKPZ.Probability.GaussianField
public import HalfSpaceKPZ.Polymer.RectangleArray
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Rectangle increments of the common space-time white noise -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace HalfSpaceKPZ.Polymer

private theorem volume_rectangle_ne_top (a b c d : ℝ) :
    volume (Ico c d ×ˢ Ico a b) ≠ ∞ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- The white-noise test supported on the rectangle with time interval `[a,b)`
and spatial interval `[c,d)`. The continuum noise places space before time. -/
noncomputable def rectangleWhiteNoiseTest (a b c d : ℝ) :
    SupportedTests (Ico c d ×ˢ Ico a b) :=
  ⟨indicatorConstLp 2 (measurableSet_Ico.prod measurableSet_Ico) (volume_rectangle_ne_top a b c d) 1,
    indicatorConstLp_coeFn_notMem⟩

theorem coeFn_rectangleWhiteNoiseTest (a b c d : ℝ) :
    ⇑(rectangleWhiteNoiseTest a b c d).val =ᵐ[volume]
      (Ico c d ×ˢ Ico a b).indicator (fun _ ↦ 1) :=
  indicatorConstLp_coeFn (hs := measurableSet_Ico.prod measurableSet_Ico)
    (hμs := volume_rectangle_ne_top a b c d)

theorem inner_rectangleWhiteNoiseTest_eq_volume_inter (a b c d a' b' c' d' : ℝ) :
    ⟪(rectangleWhiteNoiseTest a b c d).val, (rectangleWhiteNoiseTest a' b' c' d').val⟫_ℝ =
      (volume ((Ico a b ×ˢ Ico c d) ∩ (Ico a' b' ×ˢ Ico c' d'))).toReal := by
  let R := Ico c d ×ˢ Ico a b
  let S := Ico c' d' ×ˢ Ico a' b'
  have hRS : MeasurableSet (R ∩ S) :=
    (measurableSet_Ico.prod measurableSet_Ico).inter (measurableSet_Ico.prod measurableSet_Ico)
  let f := (rectangleWhiteNoiseTest a b c d).val
  let g := (rectangleWhiteNoiseTest a' b' c' d').val
  change ⟪f, g⟫_ℝ = _
  rw [L2.inner_def]
  have heq : (∫ z, ⟪f z, g z⟫_ℝ ∂volume) =
      ∫ z, (R ∩ S).indicator (fun _ ↦ (1 : ℝ)) z ∂volume := by
    apply integral_congr_ae
    filter_upwards [coeFn_rectangleWhiteNoiseTest a b c d, coeFn_rectangleWhiteNoiseTest a' b' c' d'] with z hf hg
    change f z = R.indicator (fun _ ↦ 1) z at hf
    change g z = S.indicator (fun _ ↦ 1) z at hg
    rw [hf, hg, Real.inner_apply]
    by_cases hr : z ∈ R <;> by_cases hs : z ∈ S <;> simp [hr, hs]
  rw [heq, integral_indicator hRS, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  simp only [R, S, Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
  rw [mul_comm]

/-- A real projection of white-noise rectangle increments has Gaussian variance
given by the intersection areas. -/
theorem hasLaw_rectangleWhiteNoise_projection {J : Type*} [Fintype J] (a b c d t : J → ℝ) :
    HasLaw (fun ω ↦ ∑ j, t j * whiteNoiseIntegral (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val ω)
      (gaussianReal 0 (rectangleProjectionVariance a b c d t).toNNReal) whiteNoiseLaw := by
  let f (j : J) := (rectangleWhiteNoiseTest (a j) (b j) (c j) (d j)).val
  let F : NoiseTests := ∑ j, t j • f j
  have hnorm : ⟪F, F⟫_ℝ = rectangleProjectionVariance a b c d t := by
    unfold F rectangleProjectionVariance
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
    rw [inner_rectangleWhiteNoiseTest_eq_volume_inter (a j) (b j) (c j) (d j) (a l) (b l) (c l) (d l)]
  have hae : ⇑(whiteNoiseIntegral F) =ᵐ[whiteNoiseLaw] fun ω ↦
      ∑ j, t j * whiteNoiseIntegral (f j) ω := by
    simp only [F, map_sum, map_smul]
    refine (Lp.coeFn_fun_finsetSum _ (fun j ↦ t j • whiteNoiseIntegral (f j))).trans ?_
    filter_upwards [ae_all_iff.mpr (fun j ↦ Lp.coeFn_smul (t j) (whiteNoiseIntegral (f j)))] with ω h
    exact Finset.sum_congr rfl fun j _ ↦ h j
  have hlaw := hasLaw_whiteNoiseIntegral F
  rw [hnorm] at hlaw
  exact hlaw.congr hae.symm

end HalfSpaceKPZ.Polymer
