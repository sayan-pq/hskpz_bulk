import AggarwalHuang.SmallSupportDysonFarPhase
import AggarwalHuang.DysonPairDescentGraph

/-!
# Global descent of the piecewise-linear count contour
-/

namespace AggarwalHuang

open Set Complex

noncomputable section

theorem re_finiteDysonPhase_dysonPairDescentGraph_abs {n : ℕ} (x : Fin n → ℝ)
    (t y u v a : ℝ) :
    (finiteDysonPhase t y x ((dysonPairDescentGraph u v).path a)).re =
      (finiteDysonPhase t y x ((dysonPairDescentGraph u v).path |a|)).re := by
  let h := dysonPairDescentReal u v a
  have hAbs : dysonPairDescentReal u v |a|=h := by simp [h,dysonPairDescentReal,abs_abs]
  change (finiteDysonPhase t y x ((h:ℂ)+(a:ℂ)*I)).re =
    (finiteDysonPhase t y x ((dysonPairDescentReal u v |a|:ℂ)+((|a|:ℝ):ℂ)*I)).re
  rw [hAbs,← mul_comm I (a:ℂ),← mul_comm I ((|a|:ℝ):ℂ),
    ← dysonHeightPhase_eq_phase_re,← dysonHeightPhase_eq_phase_re]
  simp only [dysonHeightPhase,dysonDistanceSq,sq_abs]

/-- Every point on the full piecewise-linear descent contour has real
phase at most the phase at the upper saddle. -/
theorem smallSupport_finiteDysonPhase_descentGraph_le_saddle {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hMass : dysonHeightMass x u v=criticalCount m) (a : ℝ) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    let s := (u:ℂ)+(v:ℂ)*I
    (finiteDysonPhase t y x ((dysonPairDescentGraph u v).path a)).re≤(finiteDysonPhase t y x s).re := by
  intro N t y s
  have hN : 0<N := criticalCount_pos m
  rw [re_finiteDysonPhase_dysonPairDescentGraph_abs x t y u v a]
  by_cases ha : (1/8:ℝ)≤|a|
  · have h := smallSupport_finiteDysonPhase_far_vertical hx hu hv hv' hMass
      (by simpa only [abs_abs] using ha) (a:=|a|)
    dsimp only at h
    have hW : (dysonPairDescentGraph u v).path |a|=
        ((u+1/16-v/2:ℝ):ℂ)+((|a|:ℝ):ℂ)*I := by
      change (dysonPairDescentReal u v |a|:ℂ)+((|a|:ℝ):ℂ)*I=_
      rw [dysonPairDescentReal_eq_constant (by simpa only [abs_abs] using ha)]
    rw [hW]
    have hSq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/8) ha 2
    have hNd := mul_nonneg hN.le (sub_nonneg.mpr hSq)
    change (finiteDysonPhase t y x (((u+1/16-v/2:ℝ):ℂ)+((|a|:ℝ):ℂ)*I)).re-
      (finiteDysonPhase t y x s).re≤-N/61440-(N/50)*(|a|^2-(1/8:ℝ)^2) at h
    linarith only [h,hNd,hN]
  · have ha' : |a|≤(1/8:ℝ) := (lt_of_not_ge ha).le
    let q := |a|-v
    have hU := (smallSupport_dysonRightSaddle_bounds hx hu hv hv' hMass).1
    have hu' : u∈Icc (3/4:ℝ) (5/4) := ⟨by linarith only [hU.1],by linarith only [hU.2]⟩
    have hq : q∈Icc (-v) (1/8-v) := ⟨by unfold q; linarith only [abs_nonneg a],by unfold q; linarith only [ha']⟩
    have hM : dysonHeightMass x u v=t⁻¹ := by rw [show t⁻¹=N from inv_inv N]; exact hMass
    have h := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx (inv_pos.mpr hN) hu' hv
      (by linarith only [hv'] : v≤1/8) (by norm_num : (1:ℝ)^2=1) hM hq
    have hW : (dysonPairDescentGraph u v).path |a|=dysonPairSaddleRay 1 u v q := by
      change (dysonPairDescentReal u v |a|:ℂ)+((|a|:ℝ):ℂ)*I=_
      rw [dysonPairDescentReal_eq_tilted (by simpa only [abs_abs] using ha')]
      unfold dysonPairSaddleRay q
      push_cast
      simp only [abs_abs,one_mul]
      ring
    rw [hW]
    change 1*((finiteDysonPhase t y x (dysonPairSaddleRay 1 u v q)).re-
      (finiteDysonPhase t y x s).re)≤-t⁻¹*(v*q^2/40+(max q 0)^3/15) at h
    have hNonneg : 0≤t⁻¹*(v*q^2/40+(max q 0)^3/15) := by
      have ht : 0<t := inv_pos.mpr hN
      positivity
    linarith only [h,hNonneg]

end
end AggarwalHuang
