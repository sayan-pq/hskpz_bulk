import AggarwalHuang.DysonOneSidedFarCrossAlgebra
import AggarwalHuang.DysonMixedRadialNineIntegral
import AggarwalHuang.DysonNormalizedCappedFarCells

/-! # The actual native cross kernel with one far point and explicit core cuts

The local graph-cut factors remain inside a single integrable kernel.  No
separate integrability of the rational and exponential summands is asserted.
-/
namespace AggarwalHuang
open Complex Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

def dysonOneSidedFarCrossExpansion {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph)
    (t a b : ℝ) (first left : Bool) (z₁ z₂ : ℂ) : ℂ :=
  let C := (2*Real.pi*I:ℂ)*(t:ℂ)^2
  let Ra := dysonRationalGraphCrossKernel x t a GA z₁ z₂
  let Ea := dysonExponentialGraphCrossKernel x t a b GA z₂ z₁
  let Rb := dysonRationalGraphCrossKernel x t b GB z₂ z₁
  let Eb := dysonExponentialGraphCrossKernel x t b a GB z₁ z₂
  if left then -C*(Ra+Ea)+C*(if first then
    Rb*verticalGraphCutValue GA z₂+Ea*verticalGraphCutValue GB z₂ else
    Ra*verticalGraphCutValue GB z₁+Eb*verticalGraphCutValue GA z₁)
  else C*(Rb+Eb)-C*(if first then
    Rb*(1-verticalGraphCutValue GA z₂)+Ea*(1-verticalGraphCutValue GB z₂) else
    Eb*(1-verticalGraphCutValue GA z₁)+Ra*(1-verticalGraphCutValue GB z₁))

theorem dyson_combined_cross_eq_one_sided_far_expansion {n : ℕ}
    (x : Fin n → ℝ) (GA GB : VerticalGraph) {t : ℝ} (ht : 0 < t) (a b cR cL : ℝ)
    (first left : Bool) (z₁ z₂ : ℂ) (hz₁ : ∀ i,z₁ ≠ (x i:ℂ)) (hz₂ : ∀ i,z₂ ≠ (x i:ℂ))
    (hL₁ : cL < z₁.re) (hL₂ : cL < z₂.re) (hR₁ : z₁.re < cR) (hR₂ : z₂.re < cR)
    (hSide : let z := if first then z₁ else z₂
      if left then z.re < (GA.path z.im).re ∧ z.re < (GB.path z.im).re
      else (GA.path z.im).re < z.re ∧ (GB.path z.im).re < z.re) :
    dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL z₁ z₂=
      dysonOneSidedFarCrossExpansion x GA GB t a b first left z₁ z₂ := by
  cases first <;> cases left
  · simpa only [dysonOneSidedFarCrossExpansion,Bool.false_eq_true,if_false,if_true,neg_mul] using dyson_combined_cross_second_right_eq_principal_sub_cut_error x GA GB ht a b cR cL z₁ z₂
      hz₁ hz₂ hL₁ hL₂ hR₁ hR₂ hSide.1 hSide.2
  · simpa only [dysonOneSidedFarCrossExpansion,Bool.false_eq_true,if_false,if_true,neg_mul] using dyson_combined_cross_second_left_eq_principal_add_cut_error x GA GB ht a b cR cL z₁ z₂
      hz₁ hz₂ hL₁ hL₂ hR₁ hR₂ hSide.1 hSide.2
  · simpa only [dysonOneSidedFarCrossExpansion,Bool.false_eq_true,if_false,if_true,neg_mul] using dyson_combined_cross_first_right_eq_principal_sub_cut_error x GA GB ht a b cR cL z₁ z₂
      hz₁ hz₂ hL₁ hL₂ hR₁ hR₂ hSide.1 hSide.2
  · simpa only [dysonOneSidedFarCrossExpansion,Bool.false_eq_true,if_false,if_true,neg_mul] using dyson_combined_cross_first_left_eq_principal_add_cut_error x GA GB ht a b cR cL z₁ z₂
      hz₁ hz₂ hL₁ hL₂ hR₁ hR₂ hSide.1 hSide.2

theorem DysonContourArc.one_sided_far_cross_expansion
    {n : ℕ} (x : Fin n → ℝ) (GA GB : VerticalGraph) {t l₁ u₁ l₂ u₂ : ℝ}
    (ht : 0 < t) (a b cR cL : ℝ) (first left : Bool)
    (U : DysonContourArc l₁ u₁) (V : DysonContourArc l₂ u₂) (hU : l₁ ≤ u₁) (hV : l₂ ≤ u₂)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (hNodesU : ∀ p ∈ Icc l₁ u₁,∀ i,U.path p ≠ (x i:ℂ))
    (hNodesV : ∀ q ∈ Icc l₂ u₂,∀ i,V.path q ≠ (x i:ℂ))
    (hWindowU : ∀ p ∈ Icc l₁ u₁,cL < (U.path p).re ∧ (U.path p).re < cR)
    (hWindowV : ∀ q ∈ Icc l₂ u₂,cL < (V.path q).re ∧ (V.path q).re < cR)
    (hSide : ∀ p ∈ Icc l₁ u₁,∀ q ∈ Icc l₂ u₂,
      let z := if first then U.path p else V.path q
      if left then z.re < (GA.path z.im).re ∧ z.re < (GB.path z.im).re
      else (GA.path z.im).re < z.re ∧ (GB.path z.im).re < z.re)
    (hI : ∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V)
      (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL))
        ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) :
    (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V)
      (dysonOneSidedFarCrossExpansion x GA GB t a b first left))
        ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂)))) ∧
    nativeFourReflectedDoubleIntegral U V (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)=
      nativeFourReflectedDoubleIntegral U V (dysonOneSidedFarCrossExpansion x GA GB t a b first left) := by
  have hNode {z : ℂ} (hz : ∀ i,z ≠ (x i:ℂ)) (e : Bool) : ∀ i,dysonConjugateIf e z ≠ (x i:ℂ) := by
    intro i he
    cases e
    · exact hz i he
    · apply hz i
      have h := congrArg conj he
      simpa only [dysonConjugateIf,if_true,Complex.conj_conj,Complex.conj_ofReal] using h
  have hGRe (G : VerticalGraph) (hEven : ∀ y,(G.path (-y)).re=(G.path y).re) (e : Bool) (z : ℂ) :
      (G.path (dysonConjugateIf e z).im).re=(G.path z.im).re := by
    cases e <;> simp only [dysonConjugateIf,Bool.false_eq_true,if_false,if_true,Complex.conj_im,hEven]
  have hEq (e f : Bool) (p : ℝ) (hp : p ∈ Icc l₁ u₁) (q : ℝ) (hq : q ∈ Icc l₂ u₂) :
      dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL
        ((if e then U.conjugate else U).path p) ((if f then V.conjugate else V).path q)=
      dysonOneSidedFarCrossExpansion x GA GB t a b first left
        ((if e then U.conjugate else U).path p) ((if f then V.conjugate else V).path q) := by
    have hPathU : (if e then U.conjugate else U).path p=dysonConjugateIf e (U.path p) := by cases e <;> rfl
    have hPathV : (if f then V.conjugate else V).path q=dysonConjugateIf f (V.path q) := by cases f <;> rfl
    rw [hPathU,hPathV]
    apply dyson_combined_cross_eq_one_sided_far_expansion x GA GB ht a b cR cL first left _ _
      (hNode (hNodesU p hp) e) (hNode (hNodesV q hq) f)
      (by simpa only [re_dysonConjugateIf] using (hWindowU p hp).1)
      (by simpa only [re_dysonConjugateIf] using (hWindowV q hq).1)
      (by simpa only [re_dysonConjugateIf] using (hWindowU p hp).2)
      (by simpa only [re_dysonConjugateIf] using (hWindowV q hq).2)
    cases first <;> simpa only [Bool.false_eq_true,if_false,if_true,re_dysonConjugateIf,hGRe GA hEvenA,hGRe GB hEvenB] using hSide p hp q hq
  have hNew (e f : Bool) : Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V)
      (dysonOneSidedFarCrossExpansion x GA GB t a b first left))
        ((volume.restrict (Ioc l₁ u₁)).prod (volume.restrict (Ioc l₂ u₂))) := by
    apply (hI e f).congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    dsimp only [dysonNativeProductKernel]
    rw [hEq e f p.1 ⟨hp.1.1.le,hp.1.2⟩ p.2 ⟨hp.2.1.le,hp.2.2⟩]
  refine ⟨hNew,?_⟩
  have hEach (e f : Bool) := DysonContourArc.double_integral_congr_on_rectangle hU hV
    (if e then U.conjugate else U) (if f then V.conjugate else V) _ _ (hEq e f)
  have h00 := hEach false false
  have h01 := hEach false true
  have h10 := hEach true false
  have h11 := hEach true true
  simp only [Bool.false_eq_true,if_false,if_true] at h00 h01 h10 h11
  unfold nativeFourReflectedDoubleIntegral
  rw [h00,h01,h10,h11]


theorem DysonCappedCombinedCovarianceData.radial_nine_cell_one_sided_far_cross_expansion {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL ra rb T : ℝ}
    {Sb Sa : ℝ → ℂ} {hDb : Differentiable ℝ Sb} {hDCb : Continuous (deriv Sb)}
    {hDa : Differentiable ℝ Sa} {hDCa : Continuous (deriv Sa)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T Sb Sa hDb hDCb hDa hDCa)
    (ht : 0 < t) (hra : 0 ≤ ra) (hrb : 0 ≤ rb) (hTa : ra ≤ T) (hTb : rb ≤ T)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (hUpperb : ∀ p,0 < (Sb p).im) (hUppera : ∀ q,0 < (Sa q).im)
    (hLinesb : ∀ p ∈ Icc (-T) T,cL < (Sb p).re ∧ (Sb p).re < cR)
    (hLinesa : ∀ q ∈ Icc (-T) T,cL < (Sa q).re ∧ (Sa q).re < cR)
    (i j : Fin 3) (first left : Bool)
    (hSide : ∀ p ∈ Icc (threePieceIntervalLower (-T) (-rb) rb i) (threePieceIntervalUpper (-rb) rb T i),
      ∀ q ∈ Icc (threePieceIntervalLower (-T) (-ra) ra j) (threePieceIntervalUpper (-ra) ra T j),
      let z := if first then Sb p else Sa q
      if left then z.re < (GA.path z.im).re ∧ z.re < (GB.path z.im).re
      else (GA.path z.im).re < z.re ∧ (GB.path z.im).re < z.re) :
    let U := dysonRadialThreeBlocks Sb hDb hDCb rb T i
    let V := dysonRadialThreeBlocks Sa hDa hDCa ra T j
    (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V)
      (dysonOneSidedFarCrossExpansion x GA GB t a b first left))
        ((threePieceIntervalMeasure (-T) (-rb) rb T i).prod (threePieceIntervalMeasure (-T) (-ra) ra T j))) ∧
    nativeFourReflectedDoubleIntegral U V (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)=
      nativeFourReflectedDoubleIntegral U V (dysonOneSidedFarCrossExpansion x GA GB t a b first left) := by
  intro U V
  have hbL : -T ≤ -rb := neg_le_neg hTb
  have hbM : -rb ≤ rb := by linarith only [hrb]
  have haL : -T ≤ -ra := neg_le_neg hTa
  have haM : -ra ≤ ra := by linarith only [hra]
  have hBoundsb := threePieceInterval_bounds hbL hbM hTb i
  have hBoundsa := threePieceInterval_bounds haL haM hTa j
  have hpT {p : ℝ} (hp : p ∈ Icc (threePieceIntervalLower (-T) (-rb) rb i) (threePieceIntervalUpper (-rb) rb T i)) :
      p ∈ Icc (-T) T := ⟨hBoundsb.1.trans hp.1,hp.2.trans hBoundsb.2.2⟩
  have hqT {q : ℝ} (hq : q ∈ Icc (threePieceIntervalLower (-T) (-ra) ra j) (threePieceIntervalUpper (-ra) ra T j)) :
      q ∈ Icc (-T) T := ⟨hBoundsa.1.trans hq.1,hq.2.trans hBoundsa.2.2⟩
  have hNodesb (p : ℝ) (_hp : p ∈ Icc (threePieceIntervalLower (-T) (-rb) rb i) (threePieceIntervalUpper (-rb) rb T i))
      (l : Fin (m+1)) : U.path p ≠ (x l:ℂ) := by
    intro he
    have hi := congrArg Complex.im he
    change (Sb p).im=0 at hi
    linarith only [hi,hUpperb p]
  have hNodesa (q : ℝ) (_hq : q ∈ Icc (threePieceIntervalLower (-T) (-ra) ra j) (threePieceIntervalUpper (-ra) ra T j))
      (l : Fin (m+1)) : V.path q ≠ (x l:ℂ) := by
    intro he
    have hi := congrArg Complex.im he
    change (Sa q).im=0 at hi
    linarith only [hi,hUppera q]
  exact DysonContourArc.one_sided_far_cross_expansion x GA GB ht a b cR cL first left U V
    hBoundsb.2.1 hBoundsa.2.1 hEvenA hEvenB hNodesb hNodesa
    (fun p hp => hLinesb p (hpT hp)) (fun q hq => hLinesa q (hqT hq)) hSide
    (fun e f => (C.mixed_radial_core_eq_four_nine hra hrb hTa hTb).1 e f i j)


def dysonMixedNineFarFirst (i : Fin 3) : Bool := decide (i ≠ 1)
def dysonMixedNineFarLeft (i j : Fin 3) : Bool := decide (if i=1 then j=0 else i=0)

theorem DysonCappedCombinedCovarianceData.radial_nine_far_cell_cross_expansion {m : ℕ}
    {x : Fin (m+1) → ℝ} {GA GB : VerticalGraph} {t a b cR cL ra rb T : ℝ}
    {Sb Sa : ℝ → ℂ} {hDb : Differentiable ℝ Sb} {hDCb : Continuous (deriv Sb)}
    {hDa : Differentiable ℝ Sa} {hDCa : Continuous (deriv Sa)}
    (C : DysonCappedCombinedCovarianceData x GA GB t a b cR cL T Sb Sa hDb hDCb hDa hDCa)
    (Cb : DysonRealCappedFarArcPair Sb GB GA rb T) (Ca : DysonRealCappedFarArcPair Sa GA GB ra T)
    (ht : 0 < t) (hra : 0 ≤ ra) (hrb : 0 ≤ rb)
    (hEvenA : ∀ y,(GA.path (-y)).re=(GA.path y).re)
    (hEvenB : ∀ y,(GB.path (-y)).re=(GB.path y).re)
    (hUpperb : ∀ p,0 < (Sb p).im) (hUppera : ∀ q,0 < (Sa q).im)
    (hLinesb : ∀ p ∈ Icc (-T) T,cL < (Sb p).re ∧ (Sb p).re < cR)
    (hLinesa : ∀ q ∈ Icc (-T) T,cL < (Sa q).re ∧ (Sa q).re < cR)
    (i j : Fin 3) (hFar : (i,j) ≠ (1,1)) :
    let U := dysonRadialThreeBlocks Sb hDb hDCb rb T i
    let V := dysonRadialThreeBlocks Sa hDa hDCa ra T j
    let F := dysonOneSidedFarCrossExpansion x GA GB t a b (dysonMixedNineFarFirst i) (dysonMixedNineFarLeft i j)
    (∀ e f : Bool,Integrable (dysonNativeProductKernel
      (if e then U.conjugate else U) (if f then V.conjugate else V) F)
        ((threePieceIntervalMeasure (-T) (-rb) rb T i).prod (threePieceIntervalMeasure (-T) (-ra) ra T j))) ∧
    nativeFourReflectedDoubleIntegral U V (dysonCovarianceCombinedCrossOuterKernel x GA GB t a b cR cL)=
      nativeFourReflectedDoubleIntegral U V F := by
  intro U V F
  apply C.radial_nine_cell_one_sided_far_cross_expansion ht hra hrb Ca.order Cb.order
    hEvenA hEvenB hUpperb hUppera hLinesb hLinesa i j (dysonMixedNineFarFirst i) (dysonMixedNineFarLeft i j)
  intro p hp q hq
  fin_cases i
  · change p ∈ Icc (-T) (-rb) at hp
    have hP := (Cb.left_data p ⟨by linarith only [hp.1],hp.2⟩).2
    rw [Cb.left_radial p hp] at hP
    exact hP.symm
  · fin_cases j
    · change q ∈ Icc (-T) (-ra) at hq
      have hQ := (Ca.left_data q ⟨by linarith only [hq.1],hq.2⟩).2
      rw [Ca.left_radial q hq] at hQ
      exact hQ
    · exact False.elim (hFar rfl)
    · change q ∈ Icc ra T at hq
      have hQ := (Ca.right_data q ⟨hq.1,by linarith only [hq.2]⟩).2
      rw [Ca.right_radial q hq] at hQ
      exact hQ
  · change p ∈ Icc rb T at hp
    have hP := (Cb.right_data p ⟨hp.1,by linarith only [hp.2]⟩).2
    rw [Cb.right_radial p hp] at hP
    exact hP.symm

end
end AggarwalHuang
