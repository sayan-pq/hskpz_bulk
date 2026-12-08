import AggarwalHuang.DysonMixedSteepPhaseGapStrong
import AggarwalHuang.DysonGraphCountExtension

/-! # Every far ascent point is separated from the genuine descent graph -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1200000

theorem dyson_far_ascent_avoids_descent_graph {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u₁ v₁ u₂ v₂ a b A P r : ℝ} (ht : 0 < t) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hGraph₁ : dysonGraphEdge t x u₁ v₁=a) (hGraph₂ : dysonGraphEdge t x u₂ v₂=b)
    (hP : 1 ≤ P) (hN : criticalCount m ≤ P) (hT : t ≤ P) (hInv : t⁻¹ ≤ P)
    (hA : 0 ≤ A) (hAP : A ≤ P) (hX : ∀ i,|x i| ≤ A) (ha : |a| ≤ P) (hb : |b| ≤ P)
    (hShift : |a-b| ≤ (10000*P^10)⁻¹) (G : VerticalGraph)
    (hReal : ∀ y,0 < y → (finiteDysonPhase t a x (G.path y)).re ≤ (dysonCriticalPhase x ht a).re)
    (hImag : ∀ y,0 < y → (finiteDysonPhase t a x (G.path y)).im = (dysonCriticalPhase x ht a).im)
    (hr : (P^2)⁻¹ ≤ r) {z : ℂ} (hz : 0 < z.im)
    (hZ : finiteDysonPhase t b x z=dysonCriticalPhase x ht b+(r:ℂ)) :
    (G.path z.im).re ≠ z.re := by
  intro hEqual
  let w := G.path z.im
  have hw : w=z := by
    apply Complex.ext
    · exact hEqual
    · exact G.im_path z.im
  let q := (dysonCriticalPhase x ht a).re-(finiteDysonPhase t a x w).re
  have hq : 0 ≤ q := sub_nonneg.mpr (hReal z.im hz)
  have hW : finiteDysonPhase t a x w=dysonCriticalPhase x ht a+(((-1:ℝ)*q:ℝ):ℂ) := by
    apply Complex.ext
    · dsimp only [q]
      simp only [Complex.add_re,Complex.ofReal_re]
      ring
    · simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hImag z.im hz
  have hZ' : finiteDysonPhase t b x z=dysonCriticalPhase x ht b-(((-1:ℝ)*r:ℝ):ℂ) := by
    simpa only [neg_one_mul,Complex.ofReal_neg,sub_neg_eq_add] using hZ
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hε : 0 < (P^2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hP0)
  have hr0 : 0 < r := hε.trans_le hr
  have hCut : (P^2)⁻¹ ≤ q+r := by linarith only [hq,hr]
  have hGap := (dyson_mixed_steep_commonCap_sum_phase_gap x ht hv₁ hv₂ hMass₁ hMass₂ hGraph₁ hGraph₂
    hP hN hT hInv hA hAP hX ha hb hShift hq hr0.le hCut (by norm_num : |(-1:ℝ)|=1) hW hZ').1
  rw [hw,sub_self,norm_zero] at hGap
  linarith only [hGap,hq,hr0]

end
end AggarwalHuang
