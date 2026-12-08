import AggarwalHuang.DysonRealStartedWeakCountPolarization
import AggarwalHuang.DysonRightRealFinishedWeakCountPolarization
import AggarwalHuang.DysonCappedFarRectangleBounds

/-! # The actual real-capped far arms polarize with no remote connector terms -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

private theorem left_real_point {S : ℝ→ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (hUpper : ∀p,0<(S p).im)
    {q : ℝ} (hq : q∈Icc (-T-1) (-r)) (hIm : (C.leftArc.path q).im=0) :
    (C.leftArc.path q).re=(S (-T)).re := by
  by_cases hqT : q≤ -T
  · rw [C.left_cap q ⟨hq.1,hqT⟩]
    simp only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  · have h := hUpper q
    rw [C.left_radial q ⟨le_of_not_ge hqT,hq.2⟩] at hIm
    exact (h.ne' hIm).elim

private theorem right_real_point {S : ℝ→ℂ} {GA GB : VerticalGraph} {r T : ℝ}
    (C : DysonRealCappedFarArcPair S GA GB r T) (hUpper : ∀p,0<(S p).im)
    {q : ℝ} (hq : q∈Icc r (T+1)) (hIm : (C.rightArc.path q).im=0) :
    (C.rightArc.path q).re=(S T).re := by
  by_cases hqT : T≤q
  · rw [C.right_cap q ⟨hqT,hq.2⟩]
    simp only [verticalLinePoint,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  · have h := hUpper q
    rw [C.right_radial q ⟨hq.1,le_of_not_ge hqT⟩] at hIm
    exact (h.ne' hIm).elim

theorem dyson_capped_far_self_weak_polarizations {n : ℕ} (x : Fin n→ℝ)
    {t : ℝ} (ht : 0<t) (a b : ℝ) (GA GB : VerticalGraph) {BA MA BB MB A : ℝ}
    (hBA : ∀y,|(GA.path y).re|≤BA) (hVA : AEStronglyMeasurable GA.velocity volume)
    (hMA : ∀y,‖GA.velocity y‖≤MA) (hRA : ∀y,GA.path (-y)=conj (GA.path y))
    (hBB : ∀y,|(GB.path y).re|≤BB) (hVB : AEStronglyMeasurable GB.velocity volume)
    (hMB : ∀y,‖GB.velocity y‖≤MB) (hRB : ∀y,GB.path (-y)=conj (GB.path y))
    {S₁ S₂ : ℝ→ℂ} {r₁ r₂ T : ℝ}
    (C₁ : DysonRealCappedFarArcPair S₁ GB GA r₁ T)
    (C₂ : DysonRealCappedFarArcPair S₂ GA GB r₂ T)
    (hUpper₁ : ∀p,0<(S₁ p).im) (hUpper₂ : ∀p,0<(S₂ p).im)
    (hX : ∀i,|x i|≤A)
    (hLeft₁ : (S₁ (-T)).re< -A) (hLeft₂ : (S₂ (-T)).re< -A)
    (hRight₁ : A<(S₁ T).re) (hRight₂ : A<(S₂ T).re)
    (CL CR : DysonContourArc 0 1)
    (hCLS : CL.path 0=S₁ (-r₁)) (hCLE : CL.path 1=S₂ (-r₂))
    (hCRS : CR.path 0=S₂ r₂) (hCRE : CR.path 1=S₁ r₁)
    (hCL : ∀q∈Icc (0:ℝ) 1,0<(CL.path q).im ∧ (CL.path q).re<(GA.path (CL.path q).im).re)
    (hCR : ∀q∈Icc (0:ℝ) 1,0<(CR.path q).im ∧ (GB.path (CR.path q).im).re<(CR.path q).re) :
    (2*nativeReflectedDividedDifferencePair C₁.leftArc C₂.leftArc (dysonGraphCountIntegrand x t a GA)=
      nativeReflectedDividedDifferencePair C₁.leftArc C₁.leftArc (dysonGraphCountIntegrand x t a GA)+
      nativeReflectedDividedDifferencePair C₂.leftArc C₂.leftArc (dysonGraphCountIntegrand x t a GA)-
      nativeReflectedDividedDifferencePair CL CL (dysonGraphCountIntegrand x t a GA)) ∧
    (2*nativeReflectedDividedDifferencePair C₂.rightArc C₁.rightArc (dysonGraphCountIntegrand x t b GB)=
      nativeReflectedDividedDifferencePair C₂.rightArc C₂.rightArc (dysonGraphCountIntegrand x t b GB)+
      nativeReflectedDividedDifferencePair C₁.rightArc C₁.rightArc (dysonGraphCountIntegrand x t b GB)-
      nativeReflectedDividedDifferencePair CR CR (dysonGraphCountIntegrand x t b GB)) := by
  have hL₁ : -T-1≤ -r₁ := by linarith only [C₁.order]
  have hL₂ : -T-1≤ -r₂ := by linarith only [C₂.order]
  have hR₁ : r₁≤T+1 := by linarith only [C₁.order]
  have hR₂ : r₂≤T+1 := by linarith only [C₂.order]
  have hStart₁ : (S₁ (-T)).re<(GA.path 0).re := by
    have h:=(C₁.left_data (-T-1) ⟨le_rfl,hL₁⟩).2.2
    simpa only [C₁.left_start,Complex.ofReal_re,Complex.ofReal_im] using h
  have hStart₂ : (S₂ (-T)).re<(GA.path 0).re := by
    have h:=(C₂.left_data (-T-1) ⟨le_rfl,hL₂⟩).2.1
    simpa only [C₂.left_start,Complex.ofReal_re,Complex.ofReal_im] using h
  have hEnd₁ : (GB.path 0).re<(S₁ T).re := by
    have h:=(C₁.right_data (T+1) ⟨hR₁,le_rfl⟩).2.1
    simpa only [C₁.right_end,Complex.ofReal_re,Complex.ofReal_im] using h
  have hEnd₂ : (GB.path 0).re<(S₂ T).re := by
    have h:=(C₂.right_data (T+1) ⟨hR₂,le_rfl⟩).2.2
    simpa only [C₂.right_end,Complex.ofReal_re,Complex.ofReal_im] using h
  constructor
  · apply dyson_left_graph_count_real_started_polarization x ht a GA hBA hVA hMA hRA hL₁ hL₂
      (by norm_num) C₁.leftArc C₂.leftArc CL (L:= -A)
      (fun i => (abs_le.mp (hX i)).1) hLeft₁ hLeft₂ hStart₁ hStart₂ C₁.left_start C₂.left_start
      (by rw [hCLS,C₁.left_end]) (by rw [hCLE,C₂.left_end])
    intro z hz
    rcases hz with (hz|hz)|hz
    · obtain ⟨q,hq,rfl⟩:=hz
      exact ⟨(C₁.left_data q hq).1,(C₁.left_data q hq).2.2,
        fun hi => by rw [left_real_point C₁ hUpper₁ hq hi];exact hLeft₁⟩
    · obtain ⟨q,hq,rfl⟩:=hz
      exact ⟨(C₂.left_data q hq).1,(C₂.left_data q hq).2.1,
        fun hi => by rw [left_real_point C₂ hUpper₂ hq hi];exact hLeft₂⟩
    · obtain ⟨q,hq,rfl⟩:=hz
      exact ⟨(hCL q hq).1.le,(hCL q hq).2,fun hi=>((hCL q hq).1.ne' hi).elim⟩
  · apply dyson_right_graph_count_real_finished_polarization x ht b GB hBB hVB hMB hRB hR₂ hR₁
      (by norm_num) C₂.rightArc C₁.rightArc CR (L:=A)
      (fun i => (abs_le.mp (hX i)).2) hRight₂ hRight₁ hEnd₂ hEnd₁ C₂.right_end C₁.right_end
      (by rw [hCRS,C₂.right_start]) (by rw [hCRE,C₁.right_start])
    intro z hz
    rcases hz with (hz|hz)|hz
    · obtain ⟨q,hq,rfl⟩:=hz
      exact ⟨(C₂.right_data q hq).1,(C₂.right_data q hq).2.2,
        fun hi => by rw [right_real_point C₂ hUpper₂ hq hi];exact hRight₂⟩
    · obtain ⟨q,hq,rfl⟩:=hz
      exact ⟨(C₁.right_data q hq).1,(C₁.right_data q hq).2.1,
        fun hi => by rw [right_real_point C₁ hUpper₁ hq hi];exact hRight₁⟩
    · obtain ⟨q,hq,rfl⟩:=hz
      exact ⟨(hCR q hq).1.le,(hCR q hq).2,fun hi=>((hCR q hq).1.ne' hi).elim⟩

end
end AggarwalHuang
