import AggarwalHuang.RightDerivativeMinMax
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Lattice

/-!
# Exponential lower bounds from a relative derivative bound below a threshold

Clipping a positive height at the threshold gives a logarithm with a
bounded right derivative. This handles every threshold crossing and
also endpoints where the unclipped height has no finite derivative.
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

theorem clipped_log_sub_abs_le_of_relative_right_derivative
    {a b h K : ℝ} (hab : a ≤ b) (hh : 0 < h) (hK : 0 ≤ K) {y : ℝ → ℝ}
    (hCont : ContinuousOn y (Icc a b)) (hPos : ∀ q ∈ Icc a b,0 < y q)
    (hDeriv : ∀ q ∈ Ico a b,y q ≤ h →
      ∃ d : ℝ,HasDerivWithinAt y d (Ioi q) q ∧ |d| ≤ K*y q) :
    |Real.log (min h (y b))-Real.log (min h (y a))| ≤ K*(b-a) := by
  let f := fun q => Real.log (min h (y q))
  have hMinPos (q : ℝ) (hq : q ∈ Icc a b) : 0 < min h (y q) := lt_min hh (hPos q hq)
  have hClipCont : ContinuousOn (fun q => min h (y q)) (Icc a b) := fun q hq =>
    Filter.Tendsto.min tendsto_const_nhds (hCont q hq)
  have hLogCont : ContinuousOn f (Icc a b) :=
    hClipCont.log (fun q hq => (hMinPos q hq).ne')
  have hExists (q : ℝ) (hq : q ∈ Ico a b) :
      ∃ d : ℝ,HasDerivWithinAt f d (Ici q) q ∧ |d| ≤ K := by
    have hqI : q ∈ Icc a b := ⟨hq.1,hq.2.le⟩
    have hy : 0 < y q := hPos q hqI
    by_cases hHigh : h < y q
    · have hN : Icc a b ∈ 𝓝[Ioi q] q := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hq.2)] with r hr hrb
        exact ⟨hq.1.trans hr.le,hrb.le⟩
      have hRightCont := (hCont q hqI).mono_of_mem_nhdsWithin hN
      have hGt : ∀ᶠ r in 𝓝[Ioi q] q,h < y r := hRightCont.eventually (Ioi_mem_nhds hHigh)
      have hConst : HasDerivWithinAt (fun r => min h (y r)) 0 (Ioi q) q := by
        apply (hasDerivWithinAt_const q (Ioi q) h).congr_of_eventuallyEq
          (hGt.mono fun r hr => min_eq_left hr.le)
        exact min_eq_left hHigh.le
      refine ⟨0,?_,by simpa only [abs_zero] using hK⟩
      simpa only [f,zero_div] using (hConst.log (hMinPos q hqI).ne').Ici_of_Ioi
    · have hLow : y q ≤ h := le_of_not_gt hHigh
      obtain ⟨d,hDy,hD⟩ := hDeriv q hq hLow
      obtain ⟨e,hMin,hE⟩ := exists_hasDerivWithinAt_min_right_abs_le
        (hasDerivWithinAt_const q (Ioi q) h) hDy
        (by simpa only [abs_zero] using mul_nonneg hK hy.le) hD
      refine ⟨e/min h (y q),(hMin.log (hMinPos q hqI).ne').Ici_of_Ioi,?_⟩
      rw [min_eq_right hLow,abs_div,abs_of_pos hy]
      exact (div_le_iff₀ hy).mpr hE
  classical
  let D (q : ℝ) := if hq : q ∈ Ico a b then Classical.choose (hExists q hq) else 0
  have hD (q : ℝ) (hq : q ∈ Ico a b) : HasDerivWithinAt f (D q) (Ici q) q := by
    simpa only [D,dif_pos hq] using (Classical.choose_spec (hExists q hq)).1
  have hDBound (q : ℝ) (hq : q ∈ Ico a b) : ‖D q‖ ≤ K := by
    simpa only [D,dif_pos hq,Real.norm_eq_abs] using (Classical.choose_spec (hExists q hq)).2
  simpa only [f,Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_right_le_segment hLogCont hD hDBound b ⟨hab,le_rfl⟩

theorem height_mul_exp_neg_le_of_relative_right_derivative
    {a b h K : ℝ} (hab : a ≤ b) (hh : 0 < h) (hK : 0 ≤ K) {y : ℝ → ℝ}
    (hCont : ContinuousOn y (Icc a b)) (hPos : ∀ q ∈ Icc a b,0 < y q)
    (hDeriv : ∀ q ∈ Ico a b,y q ≤ h →
      ∃ d : ℝ,HasDerivWithinAt y d (Ioi q) q ∧ |d| ≤ K*y q) :
    min h (y a)*Real.exp (-K*(b-a)) ≤ y b := by
  have hLip := clipped_log_sub_abs_le_of_relative_right_derivative hab hh hK hCont hPos hDeriv
  have hMinA : 0 < min h (y a) := lt_min hh (hPos a ⟨le_rfl,hab⟩)
  have hMinB : 0 < min h (y b) := lt_min hh (hPos b ⟨hab,le_rfl⟩)
  calc
    _ = Real.exp (Real.log (min h (y a))+-K*(b-a)) := by rw [Real.exp_add,Real.exp_log hMinA]
    _ ≤ Real.exp (Real.log (min h (y b))) := Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hLip).1])
    _ = min h (y b) := Real.exp_log hMinB
    _ ≤ y b := min_le_right _ _

theorem height_exp_lower_bound_of_positive_endpoint_limit
    {h K v q : ℝ} (hh : 0 < h) (hK : 0 ≤ K) (hq : 0 < q) (hv : h < v)
    {y : ℝ → ℝ} (hCont : ContinuousOn y (Ioi 0)) (hPos : ∀ r > 0,0 < y r)
    (hLimit : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 v))
    (hDeriv : ∀ r > 0,y r ≤ h →
      ∃ d : ℝ,HasDerivWithinAt y d (Ioi r) r ∧ |d| ≤ K*y r) :
    h*Real.exp (-K*q) ≤ y q := by
  have hInterval : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ),a ∈ Ioo 0 q := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hq)] with a ha haq
    exact ⟨ha,haq⟩
  have hAbove : ∀ᶠ a in 𝓝[>] (0:ℝ),h < y a := hLimit.eventually (Ioi_mem_nhds hv)
  obtain ⟨a,ha,haY⟩ := (hInterval.and hAbove).exists
  have hRange : Icc a q ⊆ Ioi (0:ℝ) := fun r hr => ha.1.trans_le hr.1
  have hBound := height_mul_exp_neg_le_of_relative_right_derivative ha.2.le hh hK
    (hCont.mono hRange) (fun r hr => hPos r (hRange hr))
    (fun r hr hLow => hDeriv r (ha.1.trans_le hr.1) hLow)
  calc
    _ ≤ h*Real.exp (-K*(q-a)) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [hK,ha.1])) hh.le
    _ ≤ y q := by simpa only [min_eq_left haY.le] using hBound

end
end AggarwalHuang
