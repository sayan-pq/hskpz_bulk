import AggarwalHuang.DysonReflectedLeftDividedDifferenceDeformation
import AggarwalHuang.DysonReflectedDividedDifferenceChain

/-! # Actual left-graph polarization keeps both core and remote endpoint connectors -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem dyson_left_graph_count_four_endpoint_polarization {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d j k l u : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (C0 : DysonContourArc j k) (T : DysonContourArc l u)
    (hMeta : ∀ z ∈ (U.path '' Icc a b ∪ V.path '' Icc c d) ∪
        (C0.path '' Icc j k ∪ T.path '' Icc l u),
      0 < z.im ∧ z.re < (G.path z.im).re)
    (hCS : C0.path j=U.path a) (hCE : C0.path k=V.path c)
    (hTS : T.path l=U.path b) (hTE : T.path u=V.path d) :
    let H := dysonGraphCountIntegrand x t E G
    2*nativeReflectedDividedDifferencePair U V H=
      nativeReflectedDividedDifferencePair U U H+nativeReflectedDividedDifferencePair V V H-
        nativeReflectedDividedDifferencePair C0 C0 H-nativeReflectedDividedDifferencePair T T H+
        2*nativeReflectedDividedDifferencePair C0 T H := by
  intro H
  let K := (U.path '' Icc a b ∪ V.path '' Icc c d) ∪
    (C0.path '' Icc j k ∪ T.path '' Icc l u)
  have hK : IsCompact K := ((isCompact_Icc.image_of_continuousOn U.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn V.continuousOn_path)).union
    ((isCompact_Icc.image_of_continuousOn C0.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn T.continuousOn_path))
  obtain ⟨R,_hR,hBall⟩ := AggarwalHuang.IsCompact.exists_upper_tangent_ball hK (fun z hz => (hMeta z hz).1)
  let C : ℂ := (R:ℂ)*I
  let D := fun e : Bool => ball (if e then conj C else C) R
  let F := fun z => I*dysonVerticalCountKernel x t E (R+1) z
  have hConjBall (z : ℂ) (hz : z ∈ ball (conj C) R) : conj z ∈ ball C R := by
    have hDist := Complex.dist_conj_conj z (conj C)
    simp only [Complex.conj_conj] at hDist
    simpa only [mem_ball,hDist] using hz
  have hDMeta (e : Bool) : D e ⊆ {z : ℂ | z.im ≠ 0 ∧ z.re < R+1} := by
    intro z hz
    cases e
    · have h := upper_tangent_ball_subset_upper_left R hz
      exact ⟨ne_of_gt h.1,h.2⟩
    · have h := upper_tangent_ball_subset_upper_left R (hConjBall z hz)
      change 0 < (conj z).im ∧ (conj z).re < R+1 at h
      simp only [Complex.conj_im,Complex.conj_re] at h
      exact ⟨by linarith only [h.1],h.2⟩
  have hF (e f : Bool) : DifferentiableOn ℂ F (D e ∪ D f) :=
    ((differentiableOn_dysonVerticalCountKernel_nonreal_left x ht E (R+1)).mono
      (union_subset (hDMeta e) (hDMeta f))).const_mul I
  have hLeftConj (z : ℂ) (hz : z.re < (G.path z.im).re) :
      (conj z).re < (G.path (conj z).im).re := by
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact hz
  have hArc {l u : ℝ} (A : DysonContourArc l u)
      (hA : A.path '' Icc l u ⊆ K) (e : Bool) :
      (if e then A.conjugate else A).path '' Icc l u ⊆ D e ∧
      ∀ z ∈ (if e then A.conjugate else A).path '' Icc l u,z.re < (G.path z.im).re := by
    cases e
    · exact ⟨fun z hz => hBall (hA hz),fun z hz => (hMeta z (hA hz)).2⟩
    · constructor
      · rintro z ⟨q,hq,rfl⟩
        change conj (A.path q) ∈ ball (conj C) R
        have hDist := Complex.dist_conj_conj (A.path q) C
        simpa only [mem_ball,hDist] using hBall (hA (mem_image_of_mem _ hq))
      · rintro z ⟨q,hq,rfl⟩
        exact hLeftConj _ (hMeta _ (hA (mem_image_of_mem _ hq))).2
  have hUA (e : Bool) := hArc U (fun z hz => Or.inl (Or.inl hz)) e
  have hVA (e : Bool) := hArc V (fun z hz => Or.inl (Or.inr hz)) e
  have hCA (e : Bool) := hArc C0 (fun z hz => Or.inr (Or.inl hz)) e
  have hTA (e : Bool) := hArc T (fun z hz => Or.inr (Or.inr hz)) e
  have hEq {l u j k : ℝ} (hl : l ≤ u) (hj : j ≤ k)
      (A : DysonContourArc l u) (B : DysonContourArc j k) (e f : Bool)
      (hA : A.path '' Icc l u ⊆ D e) (hB : B.path '' Icc j k ⊆ D f)
      (hAL : ∀ z ∈ A.path '' Icc l u,z.re < (G.path z.im).re)
      (hBL : ∀ z ∈ B.path '' Icc j k,z.re < (G.path z.im).re) :
      nativeDividedDifferencePair A B H=nativeDividedDifferencePair A B F :=
    nativeDividedDifferencePair_congr_on_paths hl hj A B (fun z hz w hw =>
      dyson_left_graph_count_dslope_eq_verticalKernel x ht E (R+1) G hBound hVel hVelocity
        (hAL z hz) (hBL w hw) ((hDMeta e) (hA hz)).2 ((hDMeta f) (hB hw)).2)
  have hPair {l u j k : ℝ} (hl : l ≤ u) (hj : j ≤ k)
      (A : DysonContourArc l u) (B : DysonContourArc j k)
      (hA : A.path '' Icc l u ⊆ K) (hB : B.path '' Icc j k ⊆ K) :
      nativeReflectedDividedDifferencePair A B H=nativeReflectedDividedDifferencePair A B F := by
    have hAA (e : Bool) := hArc A hA e
    have hBB (e : Bool) := hArc B hB e
    have h00 := hEq hl hj A B false false (hAA false).1 (hBB false).1 (hAA false).2 (hBB false).2
    have h01 := hEq hl hj A B.conjugate false true (hAA false).1 (hBB true).1 (hAA false).2 (hBB true).2
    have h10 := hEq hl hj A.conjugate B true false (hAA true).1 (hBB false).1 (hAA true).2 (hBB false).2
    have h11 := hEq hl hj A.conjugate B.conjugate true true (hAA true).1 (hBB true).1 (hAA true).2 (hBB true).2
    unfold nativeReflectedDividedDifferencePair
    rw [h00,h01,h10,h11]
  have hUK : U.path '' Icc a b ⊆ K := fun _ hz => Or.inl (Or.inl hz)
  have hVK : V.path '' Icc c d ⊆ K := fun _ hz => Or.inl (Or.inr hz)
  have hCK : C0.path '' Icc j k ⊆ K := fun _ hz => Or.inr (Or.inl hz)
  have hTK : T.path '' Icc l u ⊆ K := fun _ hz => Or.inr (Or.inr hz)
  rw [hPair hab hcd U V hUK hVK,hPair hab hab U U hUK hUK,hPair hcd hcd V V hVK hVK,
    hPair hjk hjk C0 C0 hCK hCK,hPair hlu hlu T T hTK hTK,hPair hjk hlu C0 T hCK hTK]
  exact nativeReflectedDividedDifferencePair_four_endpoint_polarization hab hcd hjk hlu U V C0 T
    (hF false true) (hUA false).1 (hVA false).1 (hCA false).1 (hTA false).1 hCS hCE hTS hTE

end
end AggarwalHuang
