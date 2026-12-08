import AggarwalHuang.DysonLeftGraphCountDividedDifferencePair
import AggarwalHuang.DysonSeparateBallDividedDifferencePair

/-! # Finite four-sector deformation on the left of a reflected descent graph

Upper and lower paths are kept in separate holomorphic disks. No
extension through a real source or unreflected infinite integral is used.
-/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

theorem differentiableOn_dysonVerticalCountKernel_nonreal_left {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c : ℝ) :
    DifferentiableOn ℂ (dysonVerticalCountKernel x t E c) {z : ℂ | z.im ≠ 0 ∧ z.re < c} := by
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E
  have hF : Differentiable ℂ F := differentiable_gaussianInverseHeatIntegrand _ _ _
  have hNZ (z : ℂ) (hz : z.im ≠ 0 ∧ z.re < c) : F z ≠ 0 := by
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    apply hz.1
    rw [he,Complex.ofReal_im]
  have hFOn : DifferentiableOn ℂ F {z : ℂ | z.im ≠ 0 ∧ z.re < c} := hF.differentiableOn
  have hInv := hFOn.inv (fun z hz => hNZ z hz)
  have hDouble := (differentiableOn_verticalGaussianDoublePole_left (dysonStartingPolynomial x) ht E c).mono
    (show {z : ℂ | z.im ≠ 0 ∧ z.re < c} ⊆ {z : ℂ | z.re < c} from fun _ hz => hz.2)
  exact hInv.mul hDouble

theorem dyson_left_graph_count_reflected_pair_path_independence {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b c d a' b' c' d' : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hab' : a' ≤ b') (hcd' : c' ≤ d')
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (U' : DysonContourArc a' b') (V' : DysonContourArc c' d')
    (hMeta : ∀ z ∈ (U.path '' Icc a b ∪ V.path '' Icc c d) ∪
        (U'.path '' Icc a' b' ∪ V'.path '' Icc c' d'),
      0 < z.im ∧ z.re < (G.path z.im).re)
    (hUS : U.path a=U'.path a') (hUE : U.path b=U'.path b')
    (hVS : V.path c=V'.path c') (hVE : V.path d=V'.path d') :
    let H := dysonGraphCountIntegrand x t E G
    nativeDividedDifferencePair U V H-nativeDividedDifferencePair U V.conjugate H-
      nativeDividedDifferencePair U.conjugate V H+nativeDividedDifferencePair U.conjugate V.conjugate H=
    nativeDividedDifferencePair U' V' H-nativeDividedDifferencePair U' V'.conjugate H-
      nativeDividedDifferencePair U'.conjugate V' H+nativeDividedDifferencePair U'.conjugate V'.conjugate H := by
  intro H
  let K := (U.path '' Icc a b ∪ V.path '' Icc c d) ∪
    (U'.path '' Icc a' b' ∪ V'.path '' Icc c' d')
  have hK : IsCompact K := ((isCompact_Icc.image_of_continuousOn U.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn V.continuousOn_path)).union
    ((isCompact_Icc.image_of_continuousOn U'.continuousOn_path).union
      (isCompact_Icc.image_of_continuousOn V'.continuousOn_path))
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
  have hU'A (e : Bool) := hArc U' (fun z hz => Or.inr (Or.inl hz)) e
  have hV'A (e : Bool) := hArc V' (fun z hz => Or.inr (Or.inr hz)) e
  have hEq {l u j k : ℝ} (hl : l ≤ u) (hj : j ≤ k)
      (A : DysonContourArc l u) (B : DysonContourArc j k) (e f : Bool)
      (hA : A.path '' Icc l u ⊆ D e) (hB : B.path '' Icc j k ⊆ D f)
      (hAL : ∀ z ∈ A.path '' Icc l u,z.re < (G.path z.im).re)
      (hBL : ∀ z ∈ B.path '' Icc j k,z.re < (G.path z.im).re) :
      nativeDividedDifferencePair A B H=nativeDividedDifferencePair A B F :=
    nativeDividedDifferencePair_congr_on_paths hl hj A B (fun z hz w hw =>
      dyson_left_graph_count_dslope_eq_verticalKernel x ht E (R+1) G hBound hVel hVelocity
        (hAL z hz) (hBL w hw) ((hDMeta e) (hA hz)).2 ((hDMeta f) (hB hw)).2)
  have hEach (e f : Bool) :
      nativeDividedDifferencePair (if e then U.conjugate else U) (if f then V.conjugate else V) H=
      nativeDividedDifferencePair (if e then U'.conjugate else U') (if f then V'.conjugate else V') H := by
    rw [hEq hab hcd _ _ e f (hUA e).1 (hVA f).1 (hUA e).2 (hVA f).2,
      hEq hab' hcd' _ _ e f (hU'A e).1 (hV'A f).1 (hU'A e).2 (hV'A f).2]
    apply nativeDividedDifferencePair_eq_of_same_endpoints_on_two_balls hab hcd hab' hcd' _ _ _ _
      (hF e f) (hUA e).1 (hVA f).1 (hU'A e).1 (hV'A f).1
    · cases e
      · exact hUS
      · exact congrArg conj hUS
    · cases e
      · exact hUE
      · exact congrArg conj hUE
    · cases f
      · exact hVS
      · exact congrArg conj hVS
    · cases f
      · exact hVE
      · exact congrArg conj hVE
  have h00 := hEach false false
  have h01 := hEach false true
  have h10 := hEach true false
  have h11 := hEach true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  linear_combination h00-h01-h10+h11

end
end AggarwalHuang
