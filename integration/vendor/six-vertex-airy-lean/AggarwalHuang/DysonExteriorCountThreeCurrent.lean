import AggarwalHuang.NativeThreeReflectedCurrent

/-! # The three-piece exterior-count current equals the actual count-mean difference -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory Filter
open scoped Topology ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 3200000

private theorem reflected_pair_analytic_add_sources
    {n : ℕ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d) (x : Fin n → ℝ) (A : Fin n → ℂ)
    {S : Set ℂ} (hS : IsOpen S) (R : ℂ → ℂ) (hR : DifferentiableOn ℂ R S)
    (hFi : ∀ i,DifferentiableOn ℂ (fun z => A i/(z-(x i:ℂ))) S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc c d ⊆ S)
    (hUC : U.conjugate.path '' Icc a b ⊆ S) (hVC : V.conjugate.path '' Icc c d ⊆ S) :
    nativeReflectedDividedDifferencePair U V (fun z => R z+∑ i,A i/(z-(x i:ℂ)))=
      nativeReflectedDividedDifferencePair U V R+
        ∑ i,nativeReflectedDividedDifferencePair U V (fun z => A i/(z-(x i:ℂ))) := by
  have hSum : DifferentiableOn ℂ (fun z => ∑ i,A i/(z-(x i:ℂ))) S := DifferentiableOn.fun_sum (fun i _ => hFi i)
  unfold nativeReflectedDividedDifferencePair
  rw [nativeDividedDifferencePair_add_on_open hab hcd U V hS hR hSum hU hV,
    nativeDividedDifferencePair_add_on_open hab hcd U V.conjugate hS hR hSum hU hVC,
    nativeDividedDifferencePair_add_on_open hab hcd U.conjugate V hS hR hSum hUC hV,
    nativeDividedDifferencePair_add_on_open hab hcd U.conjugate V.conjugate hS hR hSum hUC hVC]
  rw [nativeDividedDifferencePair_finset_sum_on_open Finset.univ hab hcd U V _ hS (fun i _ => hFi i) hU hV,
    nativeDividedDifferencePair_finset_sum_on_open Finset.univ hab hcd U V.conjugate _ hS (fun i _ => hFi i) hU hVC,
    nativeDividedDifferencePair_finset_sum_on_open Finset.univ hab hcd U.conjugate V _ hS (fun i _ => hFi i) hUC hV,
    nativeDividedDifferencePair_finset_sum_on_open Finset.univ hab hcd U.conjugate V.conjugate _ hS (fun i _ => hFi i) hUC hVC]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

private theorem conjugate_avoids_real_sources {n : ℕ} (x : Fin n → ℝ) {a b : ℝ}
    (U : DysonContourArc a b) (hN : ∀ i,(x i:ℂ) ∉ U.path '' Icc a b) :
    ∀ i,(x i:ℂ) ∉ U.conjugate.path '' Icc a b := by
  intro i
  rintro ⟨q,hq,he⟩
  apply hN i
  refine ⟨q,hq,?_⟩
  have h := congrArg conj he
  simpa only [DysonContourArc.conjugate,Complex.conj_conj,Complex.conj_ofReal] using h

theorem nativeThreeReflectedCurrent_analytic_add_source_poles
    {n : ℕ} (x : Fin n → ℝ) {a b c d e f C A B : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (L : DysonContourArc a b) (K : DysonContourArc c d) (R : DysonContourArc e f)
    (hStart : L.path a=(A:ℂ)) (hJoin₁ : L.path b=K.path c) (hJoin₂ : K.path d=R.path e) (hFinish : R.path f=(B:ℂ))
    (hUL : ∀ q ∈ Icc a b,0 ≤ (L.path q).im) (hUK : ∀ q ∈ Icc c d,0 ≤ (K.path q).im)
    (hUR : ∀ q ∈ Icc e f,0 ≤ (R.path q).im)
    (hNL : ∀ i,(x i:ℂ) ∉ L.path '' Icc a b) (hNK : ∀ i,(x i:ℂ) ∉ K.path '' Icc c d)
    (hNR : ∀ i,(x i:ℂ) ∉ R.path '' Icc e f)
    (hLeftL : ∀ z ∈ L.path '' Icc a b,z.re<C) (hLeftK : ∀ z ∈ K.path '' Icc c d,z.re<C)
    (hLeftR : ∀ z ∈ R.path '' Icc e f,z.re<C) (hInside : ∀ i,x i ∈ Ioo A B)
    (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H {z : ℂ | z.re<C}) (coef : Fin n → ℂ) :
    nativeThreeReflectedDividedDifferenceSelfCurrent L K R (fun z => H z+∑ i,coef i/(z-(x i:ℂ)))=
      -(2*Real.pi*I:ℂ)^2*(∑ i,coef i) := by
  classical
  let S := {z : ℂ | z.re<C ∧ ∀ i : Fin n,z ≠ (x i:ℂ)}
  have hS : IsOpen S := (isOpen_lt Complex.continuous_re continuous_const).inter
    (by simpa only [Set.iInter_setOf,id_eq] using
      (isOpen_iInter_of_finite (fun i : Fin n => isOpen_ne_fun continuous_id (continuous_const : Continuous (fun _ : ℂ => (x i:ℂ))))))
  have hFi (i : Fin n) : DifferentiableOn ℂ (fun z => coef i/(z-(x i:ℂ))) S := by
    intro z hz
    exact ((differentiableAt_const _).div (differentiableAt_id.sub_const (x i:ℂ))
      (sub_ne_zero.mpr (hz.2 i))).differentiableWithinAt
  have hHM : DifferentiableOn ℂ H S := hH.mono (fun _ hz => hz.1)
  have hIncl {j k : ℝ} (U : DysonContourArc j k)
      (hLeft : ∀ z ∈ U.path '' Icc j k,z.re<C) (hN : ∀ i,(x i:ℂ) ∉ U.path '' Icc j k) :
      U.path '' Icc j k ⊆ S ∧ U.conjugate.path '' Icc j k ⊆ S := by
    constructor
    · intro z hz
      exact ⟨hLeft z hz,fun i he => hN i (he ▸ hz)⟩
    · rintro z ⟨q,hq,rfl⟩
      refine ⟨?_,?_⟩
      · simpa only [DysonContourArc.conjugate,Complex.conj_re] using hLeft (U.path q) (mem_image_of_mem _ hq)
      · intro i he
        exact conjugate_avoids_real_sources x U hN i ⟨q,hq,he⟩
  obtain ⟨hL,hLC⟩ := hIncl L hLeftL hNL
  obtain ⟨hK,hKC⟩ := hIncl K hLeftK hNK
  obtain ⟨hR,hRC⟩ := hIncl R hLeftR hNR
  have hSplit : nativeThreeReflectedDividedDifferenceSelfCurrent L K R (fun z => H z+∑ i,coef i/(z-(x i:ℂ)))=
      nativeThreeReflectedDividedDifferenceSelfCurrent L K R H+
        ∑ i,nativeThreeReflectedDividedDifferenceSelfCurrent L K R (fun z => coef i/(z-(x i:ℂ))) := by
    unfold nativeThreeReflectedDividedDifferenceSelfCurrent
    rw [
      reflected_pair_analytic_add_sources hab hab L L x coef hS H hHM hFi hL hL hLC hLC,
      reflected_pair_analytic_add_sources hab hcd L K x coef hS H hHM hFi hL hK hLC hKC,
      reflected_pair_analytic_add_sources hab hef L R x coef hS H hHM hFi hL hR hLC hRC,
      reflected_pair_analytic_add_sources hcd hab K L x coef hS H hHM hFi hK hL hKC hLC,
      reflected_pair_analytic_add_sources hcd hcd K K x coef hS H hHM hFi hK hK hKC hKC,
      reflected_pair_analytic_add_sources hcd hef K R x coef hS H hHM hFi hK hR hKC hRC,
      reflected_pair_analytic_add_sources hef hab R L x coef hS H hHM hFi hR hL hRC hLC,
      reflected_pair_analytic_add_sources hef hcd R K x coef hS H hHM hFi hR hK hRC hKC,
      reflected_pair_analytic_add_sources hef hef R R x coef hS H hHM hFi hR hR hRC hRC]
    simp only [Finset.sum_add_distrib]
    ring
  rw [hSplit,nativeThreeReflectedCurrent_eq_zero_of_left_holomorphic hab hcd hef L K R
    hStart hJoin₁ hJoin₂ hFinish hLeftL hLeftK hLeftR H hH,zero_add]
  simp_rw [nativeThreeReflectedCurrent_simplePole hab hcd hef L K R hStart hJoin₁ hJoin₂ hFinish
    hUL hUK hUR (hNL _) (hNK _) (hNR _) (hInside _).1 (hInside _).2]
  rw [Finset.mul_sum]

theorem dyson_exterior_count_three_current_difference_eq_countMean_difference
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x)
    {t radius C A B a b c d e f : ℝ} (ht : 0 < t) (hr : 0 < radius) (hrC : radius<C)
    (hRadius : ∀ i,|x i|<radius) (E₁ E₂ : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (L : DysonContourArc a b) (K : DysonContourArc c d) (R : DysonContourArc e f)
    (hStart : L.path a=(A:ℂ)) (hJoin₁ : L.path b=K.path c) (hJoin₂ : K.path d=R.path e) (hFinish : R.path f=(B:ℂ))
    (hUL : ∀ q ∈ Icc a b,0 ≤ (L.path q).im) (hUK : ∀ q ∈ Icc c d,0 ≤ (K.path q).im)
    (hUR : ∀ q ∈ Icc e f,0 ≤ (R.path q).im)
    (hNL : ∀ i,(x i:ℂ) ∉ L.path '' Icc a b) (hNK : ∀ i,(x i:ℂ) ∉ K.path '' Icc c d)
    (hNR : ∀ i,(x i:ℂ) ∉ R.path '' Icc e f)
    (hLeftL : ∀ z ∈ L.path '' Icc a b,z.re<C) (hLeftK : ∀ z ∈ K.path '' Icc c d,z.re<C)
    (hLeftR : ∀ z ∈ R.path '' Icc e f,z.re<C) (hInside : ∀ i,x i ∈ Ioo A B) :
    nativeThreeReflectedDividedDifferenceSelfCurrent L K R
      (fun z => I*dysonVerticalCountKernel x t E₁ C z-I*dysonVerticalCountKernel x t E₂ C z)=
      (8*Real.pi^3*I:ℂ)*((deformedDysonCountMean t x E₁:ℂ)-(deformedDysonCountMean t x E₂:ℂ)) := by
  let Rem := fun z =>
    finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E₁ C) z-
      finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E₂ C) z
  let coef := fun i => dysonCountSourceResidue x t E₁ C i-dysonCountSourceResidue x t E₂ C i
  let H := fun z => I*dysonVerticalCountKernel x t E₁ C z-I*dysonVerticalCountKernel x t E₂ C z
  let F := fun z => Rem z+∑ i,coef i/(z-(x i:ℂ))
  have hNear (z : ℂ) (hz : ∀ i,z ≠ (x i:ℂ)) : H =ᶠ[𝓝 z] F := by
    have hOpen : IsOpen {w : ℂ | ∀ i : Fin n,w ≠ (x i:ℂ)} := by
      simpa only [Set.iInter_setOf,id_eq] using
        isOpen_iInter_of_finite (fun i : Fin n => isOpen_ne_fun continuous_id
          (continuous_const : Continuous (fun _ : ℂ => (x i:ℂ))))
    filter_upwards [hOpen.mem_nhds hz] with w hw
    dsimp only [H,F,Rem,coef]
    rw [dyson_exterior_count_eq_newton_remainder_add_source_residues x hx t E₁ C hw,
      dyson_exterior_count_eq_newton_remainder_add_source_residues x hx t E₂ C hw]
    simp only [sub_div,Finset.sum_sub_distrib]
    ring
  have hPair {j k l u : ℝ} (hjk : j ≤ k) (hlu : l ≤ u) (U : DysonContourArc j k) (V : DysonContourArc l u)
      (hNU : ∀ i,(x i:ℂ) ∉ U.path '' Icc j k) (hNV : ∀ i,(x i:ℂ) ∉ V.path '' Icc l u) :
      nativeReflectedDividedDifferencePair U V H=nativeReflectedDividedDifferencePair U V F := by
    have hUC := conjugate_avoids_real_sources x U hNU
    have hVC := conjugate_avoids_real_sources x V hNV
    have hEach {r s p q : ℝ} (hrs : r ≤ s) (hpq : p ≤ q) (X : DysonContourArc r s) (Y : DysonContourArc p q)
        (hNX : ∀ i,(x i:ℂ) ∉ X.path '' Icc r s) (hNY : ∀ i,(x i:ℂ) ∉ Y.path '' Icc p q) :
        nativeDividedDifferencePair X Y H=nativeDividedDifferencePair X Y F := by
      apply nativeDividedDifferencePair_congr_on_paths hrs hpq X Y
      intro z hz w hw
      exact dslope_congr_of_eventuallyEq (hNear z (fun i he => hNX i (he ▸ hz)))
        (hNear w (fun i he => hNY i (he ▸ hw)))
    unfold nativeReflectedDividedDifferencePair
    rw [hEach hjk hlu U V hNU hNV,hEach hjk hlu U V.conjugate hNU hVC,
      hEach hjk hlu U.conjugate V hUC hNV,hEach hjk hlu U.conjugate V.conjugate hUC hVC]
  have hCurrent : nativeThreeReflectedDividedDifferenceSelfCurrent L K R H=
      nativeThreeReflectedDividedDifferenceSelfCurrent L K R F := by
    unfold nativeThreeReflectedDividedDifferenceSelfCurrent
    rw [
      hPair hab hab L L hNL hNL,
      hPair hab hcd L K hNL hNK,
      hPair hab hef L R hNL hNR,
      hPair hcd hab K L hNK hNL,
      hPair hcd hcd K K hNK hNK,
      hPair hcd hef K R hNK hNR,
      hPair hef hab R L hNR hNL,
      hPair hef hcd R K hNR hNK,
      hPair hef hef R R hNR hNR]
  have hSource (i : Fin n) : x i<C := ((le_abs_self _).trans_lt (hRadius i)).trans hrC
  have hRem : DifferentiableOn ℂ Rem {z : ℂ | z.re<C} :=
    (differentiableOn_dysonCountSourceNewtonRemainder x ht E₁ C hSource).sub
      (differentiableOn_dysonCountSourceNewtonRemainder x ht E₂ C hSource)
  change nativeThreeReflectedDividedDifferenceSelfCurrent L K R H=_
  rw [hCurrent,nativeThreeReflectedCurrent_analytic_add_source_poles x hab hcd hef L K R
    hStart hJoin₁ hJoin₂ hFinish hUL hUK hUR hNL hNK hNR hLeftL hLeftK hLeftR hInside Rem hRem coef]
  simp only [coef,Finset.sum_sub_distrib]
  rw [sum_dysonCountSourceResidue_eq_countMean x ht hr hrC hx hRadius E₁,
    sum_dysonCountSourceResidue_eq_countMean x ht hr hrC hx hRadius E₂]
  simp only [mul_pow,Complex.I_sq]
  ring

end
end AggarwalHuang
