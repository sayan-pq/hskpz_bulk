import AggarwalHuang.DysonCountSourceSimpleResidues
import AggarwalHuang.DysonSourcePoleMeanIntegral

/-! # The signed actual Gaussian-Lagrange residue sum is exactly the count mean -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem sum_dysonCountSourceResidue_eq_countMean {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t r c : ℝ} (ht : 0 < t) (hr : 0 < r) (hc : r < c)
    (hx : StrictMono x) (hInside : ∀ i,|x i| < r) (E : ℝ) :
    (∑ i : Fin n,dysonCountSourceResidue x t E c i)=
      (2*Real.pi*I:ℂ)*(deformedDysonCountMean t x E:ℂ) := by
  let A := dysonCountSourceResidue x t E c
  let PP := finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c)
  have hNode (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) (i : Fin n) : z ≠ (x i:ℂ) := by
    intro he
    have hNorm : ‖z‖=r := by simpa only [mem_sphere,dist_zero_right] using hz
    rw [he,Complex.norm_real,Real.norm_eq_abs] at hNorm
    exact (hInside i).ne hNorm
  have hPoint (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : PP z=∑ i : Fin n,A i/(z-(x i:ℂ)) := by
    exact finiteNodeNewtonPolePart_ofFn_eq_sum_simplePoles (fun i => (x i:ℂ))
      (fun i j h => hx.injective (Complex.ofReal_injective h)) _ (hNode z hz)
  have hCi (i : Fin n) : CircleIntegrable (fun z : ℂ => A i/(z-(x i:ℂ))) 0 r :=
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (hNode z hz i))).circleIntegrable hr.le
  have hSum : (∮ z in C((0:ℂ),r),∑ i : Fin n,A i/(z-(x i:ℂ)))=
      ∑ i : Fin n,∮ z in C((0:ℂ),r),A i/(z-(x i:ℂ)) := by
    unfold circleIntegral
    simp only [Finset.smul_sum]
    exact intervalIntegral.integral_finsetSum (fun i _ => (hCi i).out)
  have hInt (i : Fin n) : (∮ z in C((0:ℂ),r),A i/(z-(x i:ℂ)))=(2*Real.pi*I:ℂ)*A i := by
    apply Complex.circleIntegral_div_sub_of_differentiable_on_off_countable countable_empty
    · rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
      exact hInside i
    · exact continuous_const.continuousOn
    · intro z _
      exact differentiableAt_const _
  have hAggregate : (2*Real.pi*I:ℂ)*(∑ i : Fin n,A i)=
      -((4*Real.pi^2:ℝ):ℂ)*(deformedDysonCountMean t x E:ℂ) := by
    have hMean := circleIntegral_dysonCountSourceNewtonPolePart_eq_countMean x ht hr hc hx hInside E
    change (∮ z in C((0:ℂ),r),PP z)=_ at hMean
    rw [circleIntegral.integral_congr hr.le hPoint,hSum] at hMean
    simp only [hInt,←Finset.mul_sum] at hMean
    exact hMean
  have hPi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ (show (2*Real.pi*I:ℂ) ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) hPi) I_ne_zero)
  change (2*Real.pi*I:ℂ)*(∑ i : Fin n,A i)=_
  rw [hAggregate]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end
end AggarwalHuang
