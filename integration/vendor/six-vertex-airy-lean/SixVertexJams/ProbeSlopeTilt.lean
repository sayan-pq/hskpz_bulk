import SixVertexJams.RowWalk
import Mathlib.Analysis.Real.Sqrt

/-!
# The probe tilt determined by a bridge slope
-/

open Set

namespace SixVertexJams.Probe

noncomputable section

private def tiltExcess (W : Weights) (v : ℝ) : ℝ :=
  let q := (W.c / W.b) ^ 2
  let b := q * (v - 1)
  (Real.sqrt (b ^ 2 + 4 * v * q) - b) / (2 * v)

/-- The tilt for which the mean increment is the prescribed positive slope. -/
def tiltForSlope (W : Weights) (v : ℝ) : ℝ :=
  Real.log (1 + tiltExcess W v)

private theorem tiltExcess_pos (W : Weights) {v : ℝ} (hv : 0 < v) : 0 < tiltExcess W v := by
  let q := (W.c / W.b) ^ 2
  let b := q * (v - 1)
  have hq : 0 < q := pow_pos (div_pos W.c_pos W.b_pos) _
  have hD : b ^ 2 < b ^ 2 + 4 * v * q := lt_add_of_pos_right _ (by positivity)
  have hS := Real.sqrt_lt_sqrt (sq_nonneg b) hD
  rw [Real.sqrt_sq_eq_abs] at hS
  change 0 < (Real.sqrt (b ^ 2 + 4 * v * q) - b) / (2 * v)
  exact div_pos (sub_pos.mpr ((le_abs_self b).trans_lt hS)) (by positivity)

theorem tiltForSlope_pos (W : Weights) {v : ℝ} (hv : 0 < v) : 0 < tiltForSlope W v := by
  unfold tiltForSlope
  exact Real.log_pos (lt_add_of_pos_right _ (tiltExcess_pos W hv))

theorem stepMean_tiltForSlope (W : Weights) {v : ℝ} (hv : 0 < v) :
    stepMean W (tiltForSlope W v) = v := by
  let q := (W.c / W.b) ^ 2
  let b := q * (v - 1)
  let t := tiltExcess W v
  have ht : 0 < t := tiltExcess_pos W hv
  have hq : 0 < q := pow_pos (div_pos W.c_pos W.b_pos) _
  have hQ : v * t ^ 2 + b * t - q = 0 := by
    let D := b ^ 2 + 4 * v * q
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hS : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
    have hT : 2 * v * t = Real.sqrt D - b := by
      change 2 * v * ((Real.sqrt D - b) / (2 * v)) = _
      field_simp [hv.ne']
    have hEq : (2 * v * t + b) ^ 2 = D := by rw [hT, sub_add_cancel, hS]
    apply (mul_right_cancel₀ (show 4 * v ≠ 0 by positivity))
    dsimp only [D] at hEq
    nlinarith
  have hExp : Real.exp (tiltForSlope W v) = 1 + t :=
    Real.exp_log (by linarith)
  unfold stepMean
  rw [hExp, add_sub_cancel_left]
  change q * (1 + t) / (t * (t + q)) = v
  apply (div_eq_iff (mul_ne_zero ht.ne' (add_pos ht hq).ne')).mpr
  dsimp only [b] at hQ
  nlinarith

theorem continuousOn_tiltForSlope (W : Weights) : ContinuousOn (tiltForSlope W) (Ioi 0) := by
  have ht : ContinuousOn (tiltExcess W) (Ioi 0) := by
    unfold tiltExcess
    apply ContinuousOn.div
    · exact ((ContinuousOn.sqrt (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).pow 2).add
        ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))).sub
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    · exact continuousOn_const.mul continuousOn_id
    · intro v hv
      exact (mul_pos (by norm_num : (0 : ℝ) < 2) (show 0 < v from hv)).ne'
  unfold tiltForSlope
  exact (continuousOn_const.add ht).log (fun v hv => (add_pos zero_lt_one (tiltExcess_pos W hv)).ne')

end

end SixVertexJams.Probe
