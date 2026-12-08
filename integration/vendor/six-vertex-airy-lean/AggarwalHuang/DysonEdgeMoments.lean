import AHMeasureCompat
import AggarwalHuang.DysonEmpiricalConvergence
import AggarwalHuang.DysonVerticalPhase

/-!
# Reciprocal moments of the limiting square-root initial law
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

def squareRootDysonReciprocalMoment (a : ℝ) (k : ℕ) : ℝ :=
  ∫ y, ((a-y)^k)⁻¹ ∂squareRootEdgeMeasure

private def clippedDysonReciprocalPower (a b : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ((a-min y b)^k)⁻¹

private theorem clippedDysonReciprocalPower_pos {a b : ℝ} (hb : b < a)
    (k : ℕ) (y : ℝ) : 0 < clippedDysonReciprocalPower a b k y :=
  inv_pos.mpr (pow_pos (sub_pos.mpr ((min_le_right _ _).trans_lt hb)) _)

private theorem clippedDysonReciprocalPower_le {a b : ℝ} (hb : b < a)
    (k : ℕ) (y : ℝ) : clippedDysonReciprocalPower a b k y ≤ ((a-b)^k)⁻¹ := by
  apply inv_anti₀ (pow_pos (sub_pos.mpr hb) _)
  exact pow_le_pow_left₀ (sub_nonneg.mpr hb.le) (sub_le_sub_left (min_le_right _ _) _) _

private theorem continuous_clippedDysonReciprocalPower {a b : ℝ} (hb : b < a) (k : ℕ) :
    Continuous (clippedDysonReciprocalPower a b k) :=
  ((continuous_const.sub (continuous_id.min continuous_const)).pow k).inv₀
    (fun y => pow_ne_zero _ (sub_pos.mpr ((min_le_right y b).trans_lt hb)).ne')

private theorem dysonReciprocalPower_ae_eq_clipped {b : ℝ} (hb : 0 ≤ b) (a : ℝ) (k : ℕ) :
    (fun y => ((a-y)^k)⁻¹) =ᵐ[squareRootEdgeMeasure] clippedDysonReciprocalPower a b k := by
  have hSup := Measure.support_mem_ae (μ := squareRootEdgeMeasure)
  rw [squareRootEdgeMeasure_support] at hSup
  filter_upwards [hSup] with y hy
  simp only [clippedDysonReciprocalPower,min_eq_left (hy.2.trans hb)]

theorem tendsto_squareRootDysonReciprocalMoment {m : ℕ → ℕ} {η : ℕ → ℝ}
    (x : ∀ j, Fin (m j+1) → ℝ) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j))
    {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun j => finiteDysonReciprocalMoment
        (fun i => x j i/criticalCount (m j)) a k / criticalCount (m j)) atTop
      (𝓝 (squareRootDysonReciprocalMoment a k)) := by
  let b := a/2
  have hb : b < a := by dsimp [b]; linarith
  let f : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (continuous_clippedDysonReciprocalPower hb k)
      (((a-b)^k)⁻¹) fun y => by
        rw [Real.norm_of_nonneg (clippedDysonReciprocalPower_pos hb k y).le]
        exact clippedDysonReciprocalPower_le hb k y
  have hWeak := tendsto_squareRootDysonEmpiricalLaw x hη hx
  have hConv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak f
  have hRef : (∫ y, f y ∂squareRootEdgeMeasure) = squareRootDysonReciprocalMoment a k := by
    apply integral_congr_ae
    exact (dysonReciprocalPower_ae_eq_clipped (half_pos ha).le a k).symm
  change Tendsto _ atTop (𝓝 (∫ y, f y ∂squareRootEdgeMeasure)) at hConv
  rw [hRef] at hConv
  refine hConv.congr' ?_
  filter_upwards [hη.eventually_lt_const (half_pos ha)] with j hj
  rw [integral_dysonEmpiricalLaw _ f.continuous.measurable,finiteDysonReciprocalMoment]
  change (∑ i, clippedDysonReciprocalPower a b k (x j i/criticalCount (m j)))/(m j+1) =
    (∑ i, ((a-x j i/criticalCount (m j))^k)⁻¹)/(m j+1)
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨z,hz,hd⟩ := (hx j).1 i
  rw [squareRootEdgeMeasure_support] at hz
  have hi : x j i/criticalCount (m j) ≤ b := by
    dsimp [b]
    linarith [hz.2,(abs_le.mp hd).2]
  simp only [clippedDysonReciprocalPower,min_eq_left hi]

theorem integrable_squareRootDysonReciprocalPower {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun y => ((a-y)^k)⁻¹) squareRootEdgeMeasure := by
  have hClip : Integrable (clippedDysonReciprocalPower a 0 k) squareRootEdgeMeasure := by
    refine Integrable.of_bound (continuous_clippedDysonReciprocalPower ha k).aestronglyMeasurable
      (a^k)⁻¹ (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (clippedDysonReciprocalPower_pos ha k y).le]
    simpa only [sub_zero] using clippedDysonReciprocalPower_le ha k y
  exact hClip.congr (dysonReciprocalPower_ae_eq_clipped le_rfl a k).symm

theorem continuousOn_squareRootDysonReciprocalMoment (k : ℕ) :
    ContinuousOn (fun a => squareRootDysonReciprocalMoment a k) (Ioi 0) := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  have ha0 : 0 < a := ha
  have hA : ∀ᶠ b in 𝓝 a, a/2 < b := Ioi_mem_nhds (by linarith)
  apply continuousAt_of_dominated (bound := fun _ => ((a/2)^k)⁻¹)
  · exact Eventually.of_forall fun b =>
      (((continuous_const.sub continuous_id).pow k).measurable.inv).aestronglyMeasurable
  · filter_upwards [hA] with b hb
    have hEq := dysonReciprocalPower_ae_eq_clipped le_rfl b k
    filter_upwards [hEq] with y hy
    rw [hy,Real.norm_of_nonneg (clippedDysonReciprocalPower_pos
      ((half_pos ha0).trans hb) k y).le]
    refine (clippedDysonReciprocalPower_le ((half_pos ha0).trans hb) k y).trans ?_
    rw [sub_zero]
    exact inv_anti₀ (pow_pos (half_pos ha0) _) (pow_le_pow_left₀ (half_pos ha0).le hb.le _)
  · exact integrable_const _
  · have hSup := Measure.support_mem_ae (μ := squareRootEdgeMeasure)
    rw [squareRootEdgeMeasure_support] at hSup
    filter_upwards [hSup] with y hy
    exact (((continuous_id.sub continuous_const).pow k).continuousAt).inv₀
      (pow_ne_zero _ (sub_pos.mpr (hy.2.trans_lt ha0)).ne')

theorem squareRootDysonReciprocalMoment_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < squareRootDysonReciprocalMoment a k := by
  have hPos : ∀ᵐ y ∂squareRootEdgeMeasure, 0 < ((a-y)^k)⁻¹ := by
    have hSup := Measure.support_mem_ae (μ := squareRootEdgeMeasure)
    rw [squareRootEdgeMeasure_support] at hSup
    filter_upwards [hSup] with y hy
    exact inv_pos.mpr (pow_pos (sub_pos.mpr (hy.2.trans_lt ha)) _)
  apply (integral_pos_iff_support_of_nonneg_ae (hPos.mono fun _ hy => hy.le)
    (integrable_squareRootDysonReciprocalPower ha k)).mpr
  have hFull : Function.support (fun y => ((a-y)^k)⁻¹) =ᵐ[squareRootEdgeMeasure] univ := by
    filter_upwards [hPos] with y hy
    change (((a-y)^k)⁻¹ ≠ 0) ↔ True
    exact iff_true_intro hy.ne'
  rw [measure_congr hFull,measure_univ]
  simp

theorem squareRootDysonReciprocalMoment_le {a : ℝ} (ha : 0 < a) (k : ℕ) :
    squareRootDysonReciprocalMoment a k ≤ (a^k)⁻¹ := by
  have hClip := dysonReciprocalPower_ae_eq_clipped le_rfl a k
  have hBound : (fun y => ((a-y)^k)⁻¹) ≤ᵐ[squareRootEdgeMeasure] fun _ => (a^k)⁻¹ := by
    filter_upwards [hClip] with y hy
    simpa only [hy,sub_zero] using clippedDysonReciprocalPower_le ha k y
  have h := integral_mono_ae (integrable_squareRootDysonReciprocalPower ha k)
    (integrable_const (μ := squareRootEdgeMeasure) ((a^k)⁻¹)) hBound
  simpa only [integral_const,measureReal_univ_eq_one,one_smul,squareRootDysonReciprocalMoment] using h

theorem strictAntiOn_squareRootDysonReciprocalMoment {k : ℕ} (hk : k ≠ 0) :
    StrictAntiOn (fun a => squareRootDysonReciprocalMoment a k) (Ioi 0) := by
  intro a ha b hb hab
  have hPos : ∀ᵐ y ∂squareRootEdgeMeasure, 0 < ((a-y)^k)⁻¹-((b-y)^k)⁻¹ := by
    have hSup := Measure.support_mem_ae (μ := squareRootEdgeMeasure)
    rw [squareRootEdgeMeasure_support] at hSup
    filter_upwards [hSup] with y hy
    have ha' : 0 < a-y := sub_pos.mpr (hy.2.trans_lt ha)
    exact sub_pos.mpr (inv_strictAnti₀ (pow_pos ha' _) (pow_lt_pow_left₀
      (sub_lt_sub_right hab _) ha'.le hk))
  have hA := integrable_squareRootDysonReciprocalPower (show 0 < a from ha) k
  have hB := integrable_squareRootDysonReciprocalPower (show 0 < b from hb) k
  have hInt : 0 < ∫ y, ((a-y)^k)⁻¹-((b-y)^k)⁻¹ ∂squareRootEdgeMeasure := by
    apply (integral_pos_iff_support_of_nonneg_ae (hPos.mono fun _ hy => hy.le) (hA.sub hB)).mpr
    have hFull : Function.support (fun y => ((a-y)^k)⁻¹-((b-y)^k)⁻¹) =ᵐ[squareRootEdgeMeasure]
        univ := by
      filter_upwards [hPos] with y hy
      change (((a-y)^k)⁻¹-((b-y)^k)⁻¹ ≠ 0) ↔ True
      exact iff_true_intro hy.ne'
    rw [measure_congr hFull,measure_univ]
    simp
  rw [integral_sub hA hB] at hInt
  exact sub_pos.mp hInt

end

end AggarwalHuang
