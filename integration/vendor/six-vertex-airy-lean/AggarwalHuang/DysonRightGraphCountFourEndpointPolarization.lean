import AggarwalHuang.DysonDividedDifferenceNegConjugate
import AggarwalHuang.DysonLeftGraphCountFourEndpointPolarization
import AggarwalHuang.DysonSourceWeightedSelfPair

/-! # Actual RIGHT self-DD polarization preserves the source-reflected count transform -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem nativeReflectedDividedDifferencePair_negConj_graphCount {n : ℕ}
    (x : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflect : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hU : ∀ z ∈ U.path '' Icc a b,(G.path z.im).re ≠ z.re)
    (hV : ∀ z ∈ V.path '' Icc c d,(G.path z.im).re ≠ z.re) :
    nativeReflectedDividedDifferencePair U.negConj V.negConj
      (dysonGraphCountIntegrand (fun i => -x i) t (-E) G.negConj)=
      conj (nativeReflectedDividedDifferencePair U V (dysonGraphCountIntegrand x t E G)) := by
  let H := dysonGraphCountIntegrand x t E G
  let HN := dysonGraphCountIntegrand (fun i => -x i) t (-E) G.negConj
  let S := {z : ℂ | (G.negConj.path z.im).re ≠ z.re}
  have hS : IsOpen S := isOpen_ne_fun
    (Complex.continuous_re.comp (G.negConj.continuous_path.comp Complex.continuous_im)) Complex.continuous_re
  have hEq : EqOn HN (dysonNegConjugateFunction H) S := by
    intro z hz
    have hSep : (G.path (-conj z).im).re ≠ (-conj z).re := by
      simp only [Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re]
      change (-conj (G.path z.im)).re ≠ z.re at hz
      simp only [Complex.neg_re,Complex.conj_re] at hz
      intro he
      apply hz
      linarith only [he]
    have h := dysonGraphCountIntegrand_neg_conj_source x ht E G hBound hVel hM hSep
    simpa only [map_neg,Complex.conj_conj,neg_neg,dysonNegConjugateFunction,H,HN] using h
  have hSepStar (z : ℂ) (hz : (G.path z.im).re ≠ z.re) :
      (G.path (conj z).im).re ≠ (conj z).re := by
    simpa only [Complex.conj_im,Complex.conj_re,hReflect] using hz
  have hImage {j k : ℝ} (A : DysonContourArc j k)
      (hA : ∀ z ∈ A.path '' Icc j k,(G.path z.im).re ≠ z.re) :
      A.negConj.path '' Icc j k ⊆ S ∧ A.negConj.conjugate.path '' Icc j k ⊆ S := by
    constructor
    · rintro z ⟨q,hq,rfl⟩
      exact G.negConj_separated (hA _ (mem_image_of_mem _ hq))
    · rintro z ⟨q,hq,rfl⟩
      have h := G.negConj_separated (hSepStar _ (hA _ (mem_image_of_mem _ hq)))
      simpa only [S,Set.mem_setOf_eq,DysonContourArc.negConj_path,DysonContourArc.conjugate,map_neg,Complex.conj_conj] using h
  have hUI := hImage U hU
  have hVI := hImage V hV
  have hPair {j k l r : ℝ} (hjk : j ≤ k) (hlr : l ≤ r)
      (A : DysonContourArc j k) (B : DysonContourArc l r)
      (hA : A.path '' Icc j k ⊆ S) (hB : B.path '' Icc l r ⊆ S) :
      nativeDividedDifferencePair A B HN=nativeDividedDifferencePair A B (dysonNegConjugateFunction H) := by
    apply nativeDividedDifferencePair_congr_on_paths hjk hlr A B
    intro z hz w hw
    exact dslope_congr_of_eventuallyEq (hEq.eventuallyEq_of_mem (hS.mem_nhds (hA hz)))
      (hEq.eventuallyEq_of_mem (hS.mem_nhds (hB hw)))
  have hRef : nativeReflectedDividedDifferencePair U.negConj V.negConj HN=
      nativeReflectedDividedDifferencePair U.negConj V.negConj (dysonNegConjugateFunction H) := by
    unfold nativeReflectedDividedDifferencePair
    rw [hPair hab hcd _ _ hUI.1 hVI.1,hPair hab hcd _ _ hUI.1 hVI.2,
      hPair hab hcd _ _ hUI.2 hVI.1,hPair hab hcd _ _ hUI.2 hVI.2]
  exact hRef.trans (nativeReflectedDividedDifferencePair_negConj U V H)

theorem dyson_right_graph_count_four_endpoint_polarization {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ y,‖G.velocity y‖ ≤ M) (hReflect : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d j k l u : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (C0 : DysonContourArc j k) (T : DysonContourArc l u)
    (hMeta : ∀ z ∈ (U.path '' Icc a b ∪ V.path '' Icc c d) ∪
        (C0.path '' Icc j k ∪ T.path '' Icc l u),
      0 < z.im ∧ (G.path z.im).re < z.re)
    (hCS : C0.path j=U.path a) (hCE : C0.path k=V.path c)
    (hTS : T.path l=U.path b) (hTE : T.path u=V.path d) :
    let H := dysonGraphCountIntegrand x t E G
    2*nativeReflectedDividedDifferencePair U V H=
      nativeReflectedDividedDifferencePair U U H+nativeReflectedDividedDifferencePair V V H-
        nativeReflectedDividedDifferencePair C0 C0 H-nativeReflectedDividedDifferencePair T T H+
        2*nativeReflectedDividedDifferencePair C0 T H := by
  intro H
  let K := (U.path '' Icc a b ∪ V.path '' Icc c d) ∪ (C0.path '' Icc j k ∪ T.path '' Icc l u)
  have hNReflect (y : ℝ) : G.negConj.path (-y)=conj (G.negConj.path y) := by
    simp only [G.negConj_path,hReflect,map_neg,Complex.conj_conj]
  have hNPoint (z : ℂ) (hz : z ∈ K) : 0 < (-conj z).im ∧
      (-conj z).re < (G.negConj.path (-conj z).im).re := by
    have h := hMeta z hz
    simp only [Complex.neg_im,Complex.conj_im,neg_neg,Complex.neg_re,Complex.conj_re,G.negConj_path]
    exact ⟨h.1,by linarith only [h.2]⟩
  have hArc {p q : ℝ} (A : DysonContourArc p q) (hA : A.path '' Icc p q ⊆ K) :
      ∀ z ∈ A.negConj.path '' Icc p q,0 < z.im ∧ z.re < (G.negConj.path z.im).re := by
    rintro z ⟨r,hr,rfl⟩
    exact hNPoint (A.path r) (hA (mem_image_of_mem _ hr))
  have hUK : U.path '' Icc a b ⊆ K := fun _ hz => Or.inl (Or.inl hz)
  have hVK : V.path '' Icc c d ⊆ K := fun _ hz => Or.inl (Or.inr hz)
  have hCK : C0.path '' Icc j k ⊆ K := fun _ hz => Or.inr (Or.inl hz)
  have hTK : T.path '' Icc l u ⊆ K := fun _ hz => Or.inr (Or.inr hz)
  have hNMeta : ∀ z ∈ (U.negConj.path '' Icc a b ∪ V.negConj.path '' Icc c d) ∪
      (C0.negConj.path '' Icc j k ∪ T.negConj.path '' Icc l u),
      0 < z.im ∧ z.re < (G.negConj.path z.im).re := by
    intro z hz
    rcases hz with (hz|hz)|(hz|hz)
    · exact hArc U hUK z hz
    · exact hArc V hVK z hz
    · exact hArc C0 hCK z hz
    · exact hArc T hTK z hz
  have hMirror := dyson_left_graph_count_four_endpoint_polarization (fun i => -x i) ht (-E) G.negConj
    (G.negConj_real_bound hBound) (G.negConj_velocity_aestronglyMeasurable hVel)
    (G.negConj_velocity_bound hM) hNReflect hab hcd hjk hlu U.negConj V.negConj C0.negConj T.negConj hNMeta
    (congrArg (fun z : ℂ => -conj z) hCS) (congrArg (fun z : ℂ => -conj z) hCE)
    (congrArg (fun z : ℂ => -conj z) hTS) (congrArg (fun z : ℂ => -conj z) hTE)
  have hPair {p q r s : ℝ} (hpq : p ≤ q) (hrs : r ≤ s)
      (A : DysonContourArc p q) (B : DysonContourArc r s)
      (hA : A.path '' Icc p q ⊆ K) (hB : B.path '' Icc r s ⊆ K) :=
    nativeReflectedDividedDifferencePair_negConj_graphCount x ht E G hBound hVel hM hReflect hpq hrs A B
      (fun z hz => ne_of_lt (hMeta z (hA hz)).2) (fun z hz => ne_of_lt (hMeta z (hB hz)).2)
  dsimp only at hMirror
  rw [hPair hab hcd U V hUK hVK,hPair hab hab U U hUK hUK,hPair hcd hcd V V hVK hVK,
    hPair hjk hjk C0 C0 hCK hCK,hPair hlu hlu T T hTK hTK,hPair hjk hlu C0 T hCK hTK] at hMirror
  have h := congrArg conj hMirror
  simpa only [map_add,map_sub,map_mul,map_ofNat,Complex.conj_conj] using h

end
end AggarwalHuang
