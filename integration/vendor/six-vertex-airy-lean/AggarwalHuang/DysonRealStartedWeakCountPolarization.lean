import AggarwalHuang.DysonWeakUpperCountPolarization
import AggarwalHuang.DysonStraightCrossCoreGeometry

/-! # The real remote connector disappears exactly from the capped reflected count polarization -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

private theorem real_straight_integral_conjugate (A B : ℝ) (F : ℂ → ℂ) :
    (straightDysonContourArc (A:ℂ) (B:ℂ)).conjugate.integral F=
      (straightDysonContourArc (A:ℂ) (B:ℂ)).integral F := by
  unfold DysonContourArc.integral
  simp only [DysonContourArc.conjugate,straightDysonContourArc,map_add,map_mul,map_sub,Complex.conj_ofReal]

theorem dyson_left_graph_count_real_started_polarization {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B₀ M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B₀) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d j k A B L : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (C : DysonContourArc j k)
    (hSource : ∀ i,L ≤ x i) (hAL : A<L) (hBL : B<L)
    (hAG : A<(G.path 0).re) (hBG : B<(G.path 0).re)
    (hStartU : U.path a=(A:ℂ)) (hStartV : V.path c=(B:ℂ))
    (hStartC : C.path j=U.path b) (hEndC : C.path k=V.path d)
    (hMeta : ∀ z ∈ U.path '' Icc a b ∪ V.path '' Icc c d ∪ C.path '' Icc j k,
      0 ≤ z.im ∧ z.re<(G.path z.im).re ∧ (z.im=0 → z.re<L)) :
    let H := dysonGraphCountIntegrand x t E G
    2*nativeReflectedDividedDifferencePair U V H=
      nativeReflectedDividedDifferencePair U U H+nativeReflectedDividedDifferencePair V V H-
        nativeReflectedDividedDifferencePair C C H := by
  intro H
  let T := straightDysonContourArc (A:ℂ) (B:ℂ)
  have hWeighted (q X : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (hA : A<X) (hB : B<X) :
      (1-q)*A+q*B<X := by
    by_cases hq0 : q=0
    · simpa only [hq0,sub_zero,one_mul,zero_mul,add_zero] using hA
    · have hp : 0<q := lt_of_le_of_ne hq.1 (Ne.symm hq0)
      have h₁ := mul_le_mul_of_nonneg_left hA.le (sub_nonneg.mpr hq.2)
      have h₂ := mul_lt_mul_of_pos_left hB hp
      nlinarith only [h₁,h₂]
  have hPoint (q : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
      0 ≤ (T.path q).im ∧ (T.path q).re<(G.path (T.path q).im).re ∧
        ((T.path q).im=0 → (T.path q).re<L) := by
    have hPath : T.path q=(((1-q)*A+q*B:ℝ):ℂ) := by
      dsimp only [T,straightDysonContourArc]
      push_cast
      ring
    rw [hPath,Complex.ofReal_im,Complex.ofReal_re]
    refine ⟨le_rfl,?_,fun _ => ?_⟩
    · exact hWeighted q _ hq hAG hBG
    · exact hWeighted q _ hq hAL hBL
  have hAll : ∀ z ∈ (U.path '' Icc a b ∪ V.path '' Icc c d) ∪
      (T.path '' Icc (0:ℝ) 1 ∪ C.path '' Icc j k),
      0 ≤ z.im ∧ z.re<(G.path z.im).re ∧ (z.im=0 → z.re<L) := by
    intro z hz
    rcases hz with (hz|hz)|(hz|hz)
    · exact hMeta z (Or.inl (Or.inl hz))
    · exact hMeta z (Or.inl (Or.inr hz))
    · obtain ⟨q,hq,rfl⟩ := hz
      exact hPoint q hq
    · exact hMeta z (Or.inr hz)
  have h := dyson_left_graph_count_four_endpoint_polarization_weak_upper x ht E G hBound hVel hVelocity
    hReflection hab hcd (by norm_num) hjk U V T C L hSource hAll
    (by simp only [T,straightDysonContourArc_start,hStartU])
    (by simp only [T,straightDysonContourArc_end,hStartV]) hStartC hEndC
  have hTT : nativeReflectedDividedDifferencePair T T H=0 := by
    unfold nativeReflectedDividedDifferencePair nativeDividedDifferencePair
    simp_rw [show ∀ F,T.conjugate.integral F=T.integral F from real_straight_integral_conjugate A B]
    ring
  have hTC : nativeReflectedDividedDifferencePair T C H=0 := by
    unfold nativeReflectedDividedDifferencePair nativeDividedDifferencePair
    simp_rw [show ∀ F,T.conjugate.integral F=T.integral F from real_straight_integral_conjugate A B]
    ring
  change 2*nativeReflectedDividedDifferencePair U V H=
    nativeReflectedDividedDifferencePair U U H+nativeReflectedDividedDifferencePair V V H-
      nativeReflectedDividedDifferencePair T T H-nativeReflectedDividedDifferencePair C C H+
        2*nativeReflectedDividedDifferencePair T C H at h
  simpa only [hTT,hTC,sub_zero,mul_zero,add_zero] using h

end
end AggarwalHuang
