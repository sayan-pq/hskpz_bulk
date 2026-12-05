module

public import HalfSpaceKPZ.Polymer.MatsumotoYorMidpointCost

/-! # Summable errors of the exact midpoint Gaussian costs -/

noncomputable section
public section

open Real

namespace HalfSpaceKPZ.Polymer

/-- Write the step as `r^48`. An increment of size at most `K r^17`
then makes the cubic midpoint error bounded by the time step times
`O(r^3)`. -/
theorem abs_matsumotoYorMidpointCost_sub_telescope_le {c r h H H' x y M K : ℝ}
    (hr : 0 < r) (hr₁ : r ≤ 1) (hh : 0 < h) (hH : h ≤ H) (hH' : h ≤ H')
    (hx : x ≤ M) (hy : y ≤ M) (hK : 0 ≤ K)
    (hStep : H' = H-c*r^48*exp (x+y)) (hEdge : |y-x| ≤ K*r^17) :
    let B := |c| * exp (2*M)/h
    let W := K+B
    B*r^48 ≤ 1 → W*r^17 ≤ 1 →
    let b := log (H/H')
    |(((y-x+b)^2-(y-x)^2)/r^48)-(c*exp (2*y)/H' - c*exp (2*x)/H)| ≤
      (4*B^3*W + 2*B*W^3)*r^51 := by
  intro B W hSmallB hSmallW b
  have hδ : 0 < r^48 := pow_pos hr _
  have hB : 0 ≤ B := by unfold B; positivity
  have hW : 0 ≤ W := add_nonneg hK hB
  have hH'₀ := hh.trans_le hH'
  have hH₀ := hh.trans_le hH
  have hBnd : |b| ≤ B*r^48 :=
    abs_log_matsumotoYorMidpoint_ratio_le_abs hδ.le hh hH hH' hx hy hStep
  let z := y-x+b/2
  have hb : |b/2| ≤ B*r^48 := by
    rw [abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans hBnd
  have hPow : r^48 ≤ r^17 :=
    pow_le_pow_of_le_one hr.le hr₁ (by decide)
  have hz : |z| ≤ W*r^17 := by
    calc
      _ ≤ |y-x| + |b/2| := abs_add_le _ _
      _ ≤ K*r^17+B*r^48 := add_le_add hEdge hb
      _ ≤ W*r^17 := by
        unfold W
        rw [add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hPow hB) _
  refine (abs_matsumotoYorMidpointCost_sub_telescope hδ hH₀ hH'₀ hStep
    (hb.trans hSmallB) (hz.trans hSmallW)).trans ?_
  change (4 * |b/2|^3 * |z| + 2 * |b/2| * |z|^3)/r^48 ≤ _
  apply (div_le_iff₀ hδ).mpr
  calc
    _ ≤ 4*(B*r^48)^3*(W*r^17)+2*(B*r^48)*(W*r^17)^3 := by gcongr
    _ = (4*B^3*W)*r^161+(2*B*W^3)*r^99 := by ring
    _ ≤ (4*B^3*W)*r^99+(2*B*W^3)*r^99 := by
      have hPow' : r^161 ≤ r^99 := pow_le_pow_of_le_one hr.le hr₁ (by decide)
      exact add_le_add_left (mul_le_mul_of_nonneg_left hPow' (by positivity)) _
    _ = _ := by ring

end HalfSpaceKPZ.Polymer
