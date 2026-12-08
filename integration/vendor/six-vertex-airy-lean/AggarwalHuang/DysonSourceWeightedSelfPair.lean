import AggarwalHuang.DysonCountSourceSimpleResidues
import AggarwalHuang.DysonCountSourcePoleNativePair
import AggarwalHuang.DysonReflectedSimplePolePair

/-! # Exact weighted source contributions to the reflected self-pair -/
namespace AggarwalHuang
open Complex Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2600000

theorem dslope_congr_of_eventuallyEq {f g : ℂ → ℂ} {z w : ℂ}
    (hz : f =ᶠ[𝓝 z] g) (hw : f =ᶠ[𝓝 w] g) : dslope f z w=dslope g z w := by
  by_cases he : z=w
  · subst w
    rw [dslope_same,dslope_same,hz.deriv_eq]
  · rw [dslope_of_ne _ (Ne.symm he),dslope_of_ne _ (Ne.symm he),slope_def_field,slope_def_field,
      hz.eq_of_nhds,hw.eq_of_nhds]

theorem nativeDividedDifferencePair_finset_sum_on_open {ι : Type*} (s : Finset ι)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (F : ι → ℂ → ℂ) {S : Set ℂ} (hS : IsOpen S)
    (hF : ∀ i ∈ s,DifferentiableOn ℂ (F i) S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc c d ⊆ S) :
    nativeDividedDifferencePair U V (fun z => ∑ i ∈ s,F i z)=∑ i ∈ s,nativeDividedDifferencePair U V (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hZero (z w : ℂ) : dslope (fun _ : ℂ => (0:ℂ)) z w=0 := by
      by_cases he : w=z
      · subst w
        simp only [dslope_same,deriv_const]
      · rw [dslope_of_ne _ he,slope_def_field]
        simp only [sub_self,zero_div]
    simp only [Finset.sum_empty,nativeDividedDifferencePair,DysonContourArc.integral,hZero,
      mul_zero,intervalIntegral.integral_zero]
  | @insert i s hi ih =>
    have hFi := hF i (Finset.mem_insert_self _ _)
    have hFs : ∀ j ∈ s,DifferentiableOn ℂ (F j) S := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [nativeDividedDifferencePair_add_on_open hab hcd U V hS hFi (DifferentiableOn.fun_sum hFs) hU hV,
      ih hFs]

theorem nativeReflectedDividedDifferencePair_finset_sum_on_open {ι : Type*} (s : Finset ι)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (U : DysonContourArc a b) (V : DysonContourArc c d)
    (F : ι → ℂ → ℂ) {S : Set ℂ} (hS : IsOpen S)
    (hF : ∀ i ∈ s,DifferentiableOn ℂ (F i) S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc c d ⊆ S)
    (hUS : U.conjugate.path '' Icc a b ⊆ S) (hVS : V.conjugate.path '' Icc c d ⊆ S) :
    nativeReflectedDividedDifferencePair U V (fun z => ∑ i ∈ s,F i z)=
      ∑ i ∈ s,nativeReflectedDividedDifferencePair U V (F i) := by
  unfold nativeReflectedDividedDifferencePair
  rw [nativeDividedDifferencePair_finset_sum_on_open s hab hcd U V F hS hF hU hV,
    nativeDividedDifferencePair_finset_sum_on_open s hab hcd U V.conjugate F hS hF hU hVS,
    nativeDividedDifferencePair_finset_sum_on_open s hab hcd U.conjugate V F hS hF hUS hV,
    nativeDividedDifferencePair_finset_sum_on_open s hab hcd U.conjugate V.conjugate F hS hF hUS hVS]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem dysonCountSourceNewtonPolePart_reflected_self_pair_eq_weighted_sources
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x) (t E c₀ : ℝ)
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hUpper : ∀ q ∈ Icc a b,0 < (U.path q).im) :
    nativeReflectedDividedDifferencePair U U
      (finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c₀))=
      -(∑ i : Fin n,dysonCountSourceResidue x t E c₀ i*(nativeReflectedPoleIntegral U (x i:ℂ))^2) := by
  let PP := finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c₀)
  let F := fun (i : Fin n) (z : ℂ) => dysonCountSourceResidue x t E c₀ i/(z-(x i:ℂ))
  let S := {z : ℂ | z.im ≠ 0}
  have hS : IsOpen S := isOpen_ne.preimage Complex.continuous_im
  have hEq (z : ℂ) (hz : z ∈ S) : PP =ᶠ[𝓝 z] (fun z => ∑ i : Fin n,F i z) := by
    filter_upwards [hS.mem_nhds hz] with w hw
    exact dysonCountSourceNewtonPolePart_eq_sum_simpleResidues x hx t E c₀ hw
  have hUP : U.path '' Icc a b ⊆ S := by
    rintro z ⟨q,hq,rfl⟩
    exact (hUpper q hq).ne'
  have hUS : U.conjugate.path '' Icc a b ⊆ S := by
    rintro z ⟨q,hq,rfl⟩
    change -(U.path q).im ≠ 0
    exact neg_ne_zero.mpr (hUpper q hq).ne'
  have hPair {j k l r : ℝ} (hjk : j ≤ k) (hlr : l ≤ r)
      (A : DysonContourArc j k) (B : DysonContourArc l r)
      (hA : A.path '' Icc j k ⊆ S) (hB : B.path '' Icc l r ⊆ S) :
      nativeDividedDifferencePair A B PP=nativeDividedDifferencePair A B (fun z => ∑ i : Fin n,F i z) :=
    nativeDividedDifferencePair_congr_on_paths hjk hlr A B
      (fun z hz w hw => dslope_congr_of_eventuallyEq (hEq z (hA hz)) (hEq w (hB hw)))
  have hRef : nativeReflectedDividedDifferencePair U U PP=
      nativeReflectedDividedDifferencePair U U (fun z => ∑ i : Fin n,F i z) := by
    unfold nativeReflectedDividedDifferencePair
    rw [hPair hab hab U U hUP hUP,hPair hab hab U U.conjugate hUP hUS,
      hPair hab hab U.conjugate U hUS hUP,hPair hab hab U.conjugate U.conjugate hUS hUS]
  have hFD (i : Fin n) (_ : i ∈ Finset.univ) : DifferentiableOn ℂ (F i) S := by
    intro z hz
    apply ((differentiableAt_const _).div ((differentiableAt_id).sub_const (x i:ℂ)) ?_).differentiableWithinAt
    intro he
    have h := congrArg Complex.im (sub_eq_zero.mp he)
    exact hz (by simpa only [id_eq,Complex.ofReal_im] using h)
  change nativeReflectedDividedDifferencePair U U PP=_
  rw [hRef,nativeReflectedDividedDifferencePair_finset_sum_on_open Finset.univ hab hab U U F hS hFD hUP hUP hUS hUS,
    ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hNo : (x i:ℂ) ∉ U.path '' Icc a b := by
    rintro ⟨q,hq,he⟩
    have h := congrArg Complex.im he
    exact (hUpper q hq).ne' (by simpa only [Complex.ofReal_im] using h)
  have hNoS : (x i:ℂ) ∉ U.conjugate.path '' Icc a b := by
    rintro ⟨q,hq,he⟩
    have h := congrArg Complex.im he
    change -(U.path q).im=0 at h
    linarith only [h,hUpper q hq]
  rw [show F i=(fun z => dysonCountSourceResidue x t E c₀ i/(z-(x i:ℂ))) from rfl,
    nativeReflectedDividedDifferencePair_simplePole hab hab U U _ _ hNo hNo hNoS hNoS]
  ring

end
end AggarwalHuang
