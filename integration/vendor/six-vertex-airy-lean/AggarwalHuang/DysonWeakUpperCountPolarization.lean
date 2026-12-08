import AggarwalHuang.CompactWeakUpperSourceBall
import AggarwalHuang.DysonLeftGraphCountFourEndpointPolarization
import AggarwalHuang.DysonNativeExteriorCountContinuity

/-! # Left count polarization on real-ended capped paths away from sources -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 3200000

theorem dyson_left_graph_count_four_endpoint_polarization_weak_upper {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d j k l u : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (C0 : DysonContourArc j k) (T : DysonContourArc l u)
    (L : ℝ) (hSource : ∀ i,L ≤ x i)
    (hMeta : ∀ z ∈ (U.path '' Icc a b ∪ V.path '' Icc c d) ∪
        (C0.path '' Icc j k ∪ T.path '' Icc l u),
      0 ≤ z.im ∧ z.re < (G.path z.im).re ∧ (z.im=0 → z.re<L))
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
  obtain ⟨z₀,R,_hR,hBall,hAvoid⟩ := AggarwalHuang.IsCompact.exists_weak_upper_ball_avoiding_real_right hK L
    (fun z hz => (hMeta z hz).1) (fun z hz => (hMeta z hz).2.2)
  let cAux := z₀.re+R+1
  let F := fun z => I*dysonVerticalCountKernel x t E cAux z
  let D := fun e : Bool => ball (if e then conj z₀ else z₀) R
  let S := ball z₀ R ∪ ball (conj z₀) R
  have hConjBall {z : ℂ} (hz : z ∈ ball (conj z₀) R) : conj z ∈ ball z₀ R := by
    have hDist := Complex.dist_conj_conj z (conj z₀)
    rw [Complex.conj_conj] at hDist
    simpa only [mem_ball,hDist] using hz
  have hSNodes {z : ℂ} (hz : z ∈ S) : ∀ i,z ≠ (x i:ℂ) := by
    intro i he
    rcases hz with hz|hz
    · exact hAvoid (x i) (hSource i) (he ▸ hz)
    · have hc := hConjBall hz
      rw [he,Complex.conj_ofReal] at hc
      exact hAvoid (x i) (hSource i) hc
  have hRe {z w : ℂ} (hz : z ∈ ball w R) : z.re<w.re+R := by
    have h := (Complex.re_le_norm (z-w)).trans_lt (mem_ball_iff_norm.mp hz)
    simp only [Complex.sub_re] at h
    linarith only [h]
  have hSRe {z : ℂ} (hz : z ∈ S) : z.re<cAux := by
    rcases hz with hz|hz
    · have h := hRe hz
      dsimp only [cAux]
      linarith only [h]
    · have h := hRe hz
      rw [Complex.conj_re] at h
      dsimp only [cAux]
      linarith only [h]
  have hNZ : ∀ z ∈ S,gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E z ≠ 0 :=
    fun z hz => gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E z (hSNodes hz)
  have hF : DifferentiableOn ℂ F S :=
    ((((differentiable_gaussianInverseHeatIntegrand _ _ _).differentiableOn.inv hNZ).mul
      ((differentiableOn_verticalGaussianDoublePole_left (dysonStartingPolynomial x) ht E cAux).mono
        (fun _ hz => hSRe hz))).const_mul I)
  have hLeftConj (z : ℂ) (hz : z.re < (G.path z.im).re) :
      (conj z).re < (G.path (conj z).im).re := by
    rw [Complex.conj_im,hReflection,Complex.conj_re,Complex.conj_re]
    exact hz
  have hArc {p q : ℝ} (A : DysonContourArc p q)
      (hA : A.path '' Icc p q ⊆ K) (e : Bool) :
      (if e then A.conjugate else A).path '' Icc p q ⊆ D e ∧
      ∀ z ∈ (if e then A.conjugate else A).path '' Icc p q,z.re < (G.path z.im).re := by
    cases e
    · exact ⟨fun z hz => hBall (hA hz),fun z hz => (hMeta z (hA hz)).2.1⟩
    · constructor
      · rintro z ⟨q,hq,rfl⟩
        change conj (A.path q) ∈ ball (conj z₀) R
        simpa only [mem_ball,Complex.dist_conj_conj] using hBall (hA (mem_image_of_mem _ hq))
      · rintro z ⟨q,hq,rfl⟩
        exact hLeftConj _ (hMeta _ (hA (mem_image_of_mem _ hq))).2.1
  have hPair {p q r s : ℝ} (hpq : p ≤ q) (hrs : r ≤ s)
      (A : DysonContourArc p q) (B : DysonContourArc r s)
      (hA : A.path '' Icc p q ⊆ K) (hB : B.path '' Icc r s ⊆ K) :
      nativeReflectedDividedDifferencePair A B H=nativeReflectedDividedDifferencePair A B F := by
    have hAA (e : Bool) := hArc A hA e
    have hBB (e : Bool) := hArc B hB e
    have hEach (e f : Bool) : nativeDividedDifferencePair (if e then A.conjugate else A)
        (if f then B.conjugate else B) H=nativeDividedDifferencePair (if e then A.conjugate else A)
          (if f then B.conjugate else B) F := by
      apply nativeDividedDifferencePair_congr_on_paths hpq hrs _ _
      intro z hz w hw
      have hzS : z ∈ S := by cases e <;> [exact Or.inl ((hAA false).1 hz);exact Or.inr ((hAA true).1 hz)]
      have hwS : w ∈ S := by cases f <;> [exact Or.inl ((hBB false).1 hw);exact Or.inr ((hBB true).1 hw)]
      exact dyson_left_graph_count_dslope_eq_verticalKernel x ht E cAux G hBound hVel hVelocity
        ((hAA e).2 z hz) ((hBB f).2 w hw) (hSRe hzS) (hSRe hwS)
    unfold nativeReflectedDividedDifferencePair
    have h00 : nativeDividedDifferencePair A B H=nativeDividedDifferencePair A B F := hEach false false
    have h01 : nativeDividedDifferencePair A B.conjugate H=nativeDividedDifferencePair A B.conjugate F := hEach false true
    have h10 : nativeDividedDifferencePair A.conjugate B H=nativeDividedDifferencePair A.conjugate B F := hEach true false
    have h11 : nativeDividedDifferencePair A.conjugate B.conjugate H=nativeDividedDifferencePair A.conjugate B.conjugate F := hEach true true
    rw [h00,h01,h10,h11]
  have hUK : U.path '' Icc a b ⊆ K := fun _ hz => Or.inl (Or.inl hz)
  have hVK : V.path '' Icc c d ⊆ K := fun _ hz => Or.inl (Or.inr hz)
  have hCK : C0.path '' Icc j k ⊆ K := fun _ hz => Or.inr (Or.inl hz)
  have hTK : T.path '' Icc l u ⊆ K := fun _ hz => Or.inr (Or.inr hz)
  rw [hPair hab hcd U V hUK hVK,hPair hab hab U U hUK hUK,hPair hcd hcd V V hVK hVK,
    hPair hjk hjk C0 C0 hCK hCK,hPair hlu hlu T T hTK hTK,hPair hjk hlu C0 T hCK hTK]
  exact nativeReflectedDividedDifferencePair_four_endpoint_polarization hab hcd hjk hlu U V C0 T
    hF (hArc U hUK false).1 (hArc V hVK false).1 (hArc C0 hCK false).1 (hArc T hTK false).1 hCS hCE hTS hTE

end
end AggarwalHuang
