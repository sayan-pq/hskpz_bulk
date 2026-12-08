import AggarwalHuang.DysonFourEndpointDividedDifferenceChain

/-! # Four-reflection finite polarization retains the moving remote connector -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

def nativeReflectedDividedDifferencePair {a b c d : ℝ}
    (U : DysonContourArc a b) (V : DysonContourArc c d) (f : ℂ → ℂ) : ℂ :=
  nativeDividedDifferencePair U V f-nativeDividedDifferencePair U V.conjugate f-
    nativeDividedDifferencePair U.conjugate V f+nativeDividedDifferencePair U.conjugate V.conjugate f

theorem DysonContourArc.conjugate_image_subset_conjugate_ball
    {a b : ℝ} (U : DysonContourArc a b) {z : ℂ} {R : ℝ}
    (hU : U.path '' Icc a b ⊆ ball z R) :
    U.conjugate.path '' Icc a b ⊆ ball (conj z) R := by
  rintro w ⟨q,hq,rfl⟩
  change conj (U.path q) ∈ ball (conj z) R
  simpa only [mem_ball,Complex.dist_conj_conj] using hU (mem_image_of_mem _ hq)

theorem nativeReflectedDividedDifferencePair_swap_on_conjugate_balls
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    {f : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z R ∪ ball (conj z) R))
    (hU : U.path '' Icc a b ⊆ ball z R) (hV : V.path '' Icc c d ⊆ ball z R) :
    nativeReflectedDividedDifferencePair U V f=nativeReflectedDividedDifferencePair V U f := by
  have hUC := U.conjugate_image_subset_conjugate_ball hU
  have hVC := V.conjugate_image_subset_conjugate_ball hV
  have h00 := nativeDividedDifferencePair_swap_on_open hab hcd U V
    (isOpen_ball.union isOpen_ball) hf (hU.trans subset_union_left) (hV.trans subset_union_left)
  have h01 := nativeDividedDifferencePair_swap_on_open hab hcd U V.conjugate
    (isOpen_ball.union isOpen_ball) hf (hU.trans subset_union_left) (hVC.trans subset_union_right)
  have h10 := nativeDividedDifferencePair_swap_on_open hab hcd U.conjugate V
    (isOpen_ball.union isOpen_ball) hf (hUC.trans subset_union_right) (hV.trans subset_union_left)
  have h11 := nativeDividedDifferencePair_swap_on_open hab hcd U.conjugate V.conjugate
    (isOpen_ball.union isOpen_ball) hf (hUC.trans subset_union_right) (hVC.trans subset_union_right)
  unfold nativeReflectedDividedDifferencePair
  linear_combination h00-h01-h10+h11

theorem nativeReflectedDividedDifferencePair_four_endpoint_chain
    {a b c d j k l u p q : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k) (hlu : l ≤ u) (hpq : p ≤ q)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (C : DysonContourArc j k) (T : DysonContourArc l u) (A : DysonContourArc p q)
    {f : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z R ∪ ball (conj z) R))
    (hU : U.path '' Icc a b ⊆ ball z R) (hV : V.path '' Icc c d ⊆ ball z R)
    (hC : C.path '' Icc j k ⊆ ball z R) (hT : T.path '' Icc l u ⊆ ball z R)
    (hA : A.path '' Icc p q ⊆ ball z R)
    (hCS : C.path j=U.path a) (hCE : C.path k=V.path c)
    (hTS : T.path l=U.path b) (hTE : T.path u=V.path d) :
    nativeReflectedDividedDifferencePair U A f-nativeReflectedDividedDifferencePair V A f=
      nativeReflectedDividedDifferencePair C A f-nativeReflectedDividedDifferencePair T A f := by
  let B := fun e : Bool => ball (if e then conj z else z) R
  have hB (e : Bool) : B e ⊆ ball z R ∪ ball (conj z) R := by
    cases e
    · exact subset_union_left
    · exact subset_union_right
  have hArc {s t : ℝ} (D : DysonContourArc s t) (hD : D.path '' Icc s t ⊆ ball z R) (e : Bool) :
      (if e then D.conjugate else D).path '' Icc s t ⊆ B e := by
    cases e
    · exact hD
    · exact D.conjugate_image_subset_conjugate_ball hD
  have hEach (e g : Bool) :
      nativeDividedDifferencePair (if e then U.conjugate else U) (if g then A.conjugate else A) f-
        nativeDividedDifferencePair (if e then V.conjugate else V) (if g then A.conjugate else A) f=
      nativeDividedDifferencePair (if e then C.conjugate else C) (if g then A.conjugate else A) f-
        nativeDividedDifferencePair (if e then T.conjugate else T) (if g then A.conjugate else A) f := by
    apply nativeDividedDifferencePair_four_endpoint_chain_on_two_balls hab hcd hjk hlu hpq
      _ _ _ _ _ (hf.mono (union_subset (hB e) (hB g)))
      (hArc U hU e) (hArc V hV e) (hArc C hC e) (hArc T hT e) (hArc A hA g)
    · cases e
      · exact hCS
      · exact congrArg conj hCS
    · cases e
      · exact hCE
      · exact congrArg conj hCE
    · cases e
      · exact hTS
      · exact congrArg conj hTS
    · cases e
      · exact hTE
      · exact congrArg conj hTE
  have h00 := hEach false false
  have h01 := hEach false true
  have h10 := hEach true false
  have h11 := hEach true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  unfold nativeReflectedDividedDifferencePair
  linear_combination h00-h01-h10+h11

theorem nativeReflectedDividedDifferencePair_four_endpoint_polarization
    {a b c d j k l u : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hjk : j ≤ k) (hlu : l ≤ u)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (C : DysonContourArc j k) (T : DysonContourArc l u)
    {f : ℂ → ℂ} {z : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball z R ∪ ball (conj z) R))
    (hU : U.path '' Icc a b ⊆ ball z R) (hV : V.path '' Icc c d ⊆ ball z R)
    (hC : C.path '' Icc j k ⊆ ball z R) (hT : T.path '' Icc l u ⊆ ball z R)
    (hCS : C.path j=U.path a) (hCE : C.path k=V.path c)
    (hTS : T.path l=U.path b) (hTE : T.path u=V.path d) :
    2*nativeReflectedDividedDifferencePair U V f=
      nativeReflectedDividedDifferencePair U U f+nativeReflectedDividedDifferencePair V V f-
        nativeReflectedDividedDifferencePair C C f-nativeReflectedDividedDifferencePair T T f+
        2*nativeReflectedDividedDifferencePair C T f := by
  have h₁ := nativeReflectedDividedDifferencePair_four_endpoint_chain hab hcd hjk hlu hab U V C T U
    hf hU hV hC hT hU hCS hCE hTS hTE
  have h₂ := nativeReflectedDividedDifferencePair_four_endpoint_chain hab hcd hjk hlu hcd U V C T V
    hf hU hV hC hT hV hCS hCE hTS hTE
  have h₃ := nativeReflectedDividedDifferencePair_four_endpoint_chain hab hcd hjk hlu hjk U V C T C
    hf hU hV hC hT hC hCS hCE hTS hTE
  have h₄ := nativeReflectedDividedDifferencePair_four_endpoint_chain hab hcd hjk hlu hlu U V C T T
    hf hU hV hC hT hT hCS hCE hTS hTE
  rw [nativeReflectedDividedDifferencePair_swap_on_conjugate_balls hcd hab V U hf hV hU,
    nativeReflectedDividedDifferencePair_swap_on_conjugate_balls hjk hab C U hf hC hU,
    nativeReflectedDividedDifferencePair_swap_on_conjugate_balls hlu hab T U hf hT hU] at h₁
  rw [nativeReflectedDividedDifferencePair_swap_on_conjugate_balls hjk hcd C V hf hC hV,
    nativeReflectedDividedDifferencePair_swap_on_conjugate_balls hlu hcd T V hf hT hV] at h₂
  rw [nativeReflectedDividedDifferencePair_swap_on_conjugate_balls hlu hjk T C hf hT hC] at h₃
  linear_combination -h₁+h₂-h₃+h₄

end
end AggarwalHuang
