import AggarwalHuang.SmallSupportDysonGap25Scaling

/-!
# The fixed-time gap estimate with its logarithmic margin

Keeping the logarithmic-nineteenth error before the time mesh leaves
the logarithmic-twentieth allowance available for path increments.
The time and source normalization here are those of Lemma 4.24.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem eventually_smallSupport_dysonGap_twentyFive_paper_time :
    ∀ᶠ m : ℕ in atTop,∀ t : ℝ,0 < t → ∀ b : ℝ,∀ x : closedChamber (m+1),
      (∀ i,|x.val i-b| ≤ Real.sqrt t*onScaleTime (m+1)^2/200) →
      dysonMotionMeasure (t*onScaleTime (m+1)) x
        (spectralGapFailure (m+1) (25*Real.sqrt t) (Real.sqrt t*(Real.log (criticalCount m))^19)) ≤
        ENNReal.ofReal (2*Real.exp (-(1/2:ℝ)*(Real.log (criticalCount m))^2)) := by
  filter_upwards [eventually_smallSupport_dysonGap_twentyFive_scaled] with m hm
  intro t ht b x hx
  let S := onScaleTime (m+1)
  let c := S^2
  have hS : 0 < S := onScaleTime_pos (by omega)
  have hc : 0 < c := sq_pos_of_pos hS
  let z : closedChamber (m+1) := ⟨fun i => x.val i/c,
    fun i j hij => (div_le_div_iff_of_pos_right hc).mpr (x.property hij)⟩
  have hz : ∀ i,|z.val i-b/c| ≤ Real.sqrt t/200 := by
    intro i
    change |x.val i/c-b/c| ≤ Real.sqrt t/200
    rw [← sub_div,abs_div,abs_of_pos hc]
    apply (div_le_iff₀ hc).mpr
    convert hx i using 1
    dsimp only [c,S]
    ring
  have h := hm t ht (b/c) z hz
  have hSource : scaleChamberPoint c hc.le z=x := by
    apply Subtype.ext
    funext i
    change c*(x.val i/c)=x.val i
    field_simp
  have hCube : S^3=criticalCount m := by
    dsimp only [S,onScaleTime,criticalCount]
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (m+1:ℕ))]
    norm_num
  have hTime : c^2*(t/criticalCount m)=t*S := by
    dsimp only [c]
    rw [← hCube]
    field_simp
  rw [← hSource,← hTime,
    show 25*Real.sqrt t=c*(25*Real.sqrt t/c) by field_simp,
    show Real.sqrt t*(Real.log (criticalCount m))^19=
      c*(Real.sqrt t*(Real.log (criticalCount m))^19/c) by field_simp,
    dysonMotionMeasure_spectralGapFailure_scale (div_pos ht (criticalCount_pos m)) hc]
  exact h

end
end AggarwalHuang
