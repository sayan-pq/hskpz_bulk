import AggarwalHuang.DysonRealFinishedWeakCountPolarization
import AggarwalHuang.DysonRightGraphCountFourEndpointPolarization

/-! # Real-finished RIGHT polarization retains its actual source colors -/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem dyson_right_graph_count_real_finished_polarization {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B₀ M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B₀) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d j k A B L : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (C : DysonContourArc j k)
    (hSource : ∀ i,x i ≤ L) (hAL : L<A) (hBL : L<B)
    (hAG : (G.path 0).re<A) (hBG : (G.path 0).re<B)
    (hFinishU : U.path b=(A:ℂ)) (hFinishV : V.path d=(B:ℂ))
    (hStartC : C.path j=U.path a) (hEndC : C.path k=V.path c)
    (hMeta : ∀ z ∈ U.path '' Icc a b ∪ V.path '' Icc c d ∪ C.path '' Icc j k,
      0 ≤ z.im ∧ (G.path z.im).re<z.re ∧ (z.im=0 → L<z.re)) :
    let H := dysonGraphCountIntegrand x t E G
    2*nativeReflectedDividedDifferencePair U V H=
      nativeReflectedDividedDifferencePair U U H+nativeReflectedDividedDifferencePair V V H-
        nativeReflectedDividedDifferencePair C C H := by
  intro H
  let K := U.path '' Icc a b ∪ V.path '' Icc c d ∪ C.path '' Icc j k
  have hNR (y : ℝ) : G.negConj.path (-y)=conj (G.negConj.path y) := by
    simp only [G.negConj_path,hReflection,map_neg,Complex.conj_conj]
  have hNK (z : ℂ) (hz : z∈K) :
      0 ≤ (-conj z).im ∧ (-conj z).re<(G.negConj.path (-conj z).im).re ∧
        ((-conj z).im=0 → (-conj z).re< -L) := by
    have h := hMeta z hz
    simp only [Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re,G.negConj_path]
    exact ⟨h.1,by linarith only [h.2.1],fun hz => by linarith only [h.2.2 hz]⟩
  have hUK : U.path '' Icc a b ⊆ K := fun _ hz => Or.inl (Or.inl hz)
  have hVK : V.path '' Icc c d ⊆ K := fun _ hz => Or.inl (Or.inr hz)
  have hCK : C.path '' Icc j k ⊆ K := fun _ hz => Or.inr hz
  have hArc {p q : ℝ} (W : DysonContourArc p q) (hW : W.path '' Icc p q ⊆ K) :
      ∀ z ∈ W.negConj.path '' Icc p q,
        0 ≤ z.im ∧ z.re<(G.negConj.path z.im).re ∧ (z.im=0 → z.re< -L) := by
    rintro z ⟨r,hr,rfl⟩
    exact hNK _ (hW (mem_image_of_mem _ hr))
  have hNM : ∀ z ∈ U.negConj.path '' Icc a b ∪ V.negConj.path '' Icc c d ∪
      C.negConj.path '' Icc j k,
      0 ≤ z.im ∧ z.re<(G.negConj.path z.im).re ∧ (z.im=0 → z.re< -L) := by
    intro z hz
    rcases hz with (hz|hz)|hz
    · exact hArc U hUK z hz
    · exact hArc V hVK z hz
    · exact hArc C hCK z hz
  have h := dyson_left_graph_count_real_finished_polarization (fun i => -x i) ht (-E) G.negConj
    (G.negConj_real_bound hBound) (G.negConj_velocity_aestronglyMeasurable hVel)
    (G.negConj_velocity_bound hVelocity) hNR hab hcd hjk U.negConj V.negConj C.negConj
    (A:= -A) (B:= -B) (L:= -L) (fun i => neg_le_neg (hSource i))
    (neg_lt_neg hAL) (neg_lt_neg hBL)
    (by simpa only [G.negConj_path,Complex.neg_re,Complex.conj_re] using neg_lt_neg hAG)
    (by simpa only [G.negConj_path,Complex.neg_re,Complex.conj_re] using neg_lt_neg hBG)
    (by simp only [DysonContourArc.negConj_path,hFinishU,Complex.conj_ofReal,Complex.ofReal_neg])
    (by simp only [DysonContourArc.negConj_path,hFinishV,Complex.conj_ofReal,Complex.ofReal_neg])
    (congrArg (fun z : ℂ => -conj z) hStartC)
    (congrArg (fun z : ℂ => -conj z) hEndC) hNM
  have hPair {p q r s : ℝ} (hpq : p ≤ q) (hrs : r ≤ s)
      (W : DysonContourArc p q) (Z : DysonContourArc r s)
      (hW : W.path '' Icc p q ⊆ K) (hZ : Z.path '' Icc r s ⊆ K) :=
    nativeReflectedDividedDifferencePair_negConj_graphCount x ht E G hBound hVel hVelocity hReflection
      hpq hrs W Z (fun z hz => (hMeta z (hW hz)).2.1.ne) (fun z hz => (hMeta z (hZ hz)).2.1.ne)
  dsimp only at h
  rw [hPair hab hcd U V hUK hVK,hPair hab hab U U hUK hUK,
    hPair hcd hcd V V hVK hVK,hPair hjk hjk C C hCK hCK] at h
  have hc := congrArg conj h
  simpa only [map_mul,map_add,map_sub,map_ofNat,Complex.conj_conj] using hc

end
end AggarwalHuang
