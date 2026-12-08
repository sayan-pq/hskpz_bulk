import AggarwalHuang.DysonRightCountSourceResidues
import AggarwalHuang.DysonFiniteWeightedRealPolePair

/-! # The actual right self-pair retains its complementary weighted source residues -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_right_graphCount_reflected_self_pair_eq_analyticRemainder_sub_weighted_sources
    {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) (hx : StrictMono x)
    {t : ℝ} (ht : 0 < t) (E c₀ : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hSource : ∀ i,x i < c₀)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hU : ∀ z ∈ U.path '' Icc a b,0 < z.im ∧ z.re < c₀ ∧ (G.path z.im).re < z.re) :
    nativeReflectedDividedDifferencePair U U (dysonGraphCountIntegrand x t E G)=
      nativeReflectedDividedDifferencePair U U (dysonCountRightAnalyticRemainder x t E c₀)-
        (∑ i : Fin n,dysonCountRightSourceResidue x t E c₀ i*(nativeReflectedPoleIntegral U (x i:ℂ))^2) := by
  let R := dysonCountRightAnalyticRemainder x t E c₀
  let F := fun z : ℂ => ∑ i : Fin n,dysonCountRightSourceResidue x t E c₀ i/(z-(x i:ℂ))
  let S := {z : ℂ | z.im ≠ 0 ∧ z.re < c₀ ∧ (G.path z.im).re < z.re}
  have hS : IsOpen S := (isOpen_ne.preimage Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (Complex.continuous_re.comp (G.continuous_path.comp Complex.continuous_im)) Complex.continuous_re))
  have hRD : DifferentiableOn ℂ R S :=
    (differentiableOn_dysonCountRightAnalyticRemainder x ht E c₀ hSource).mono (fun _ hz => hz.2.1)
  have hFD : DifferentiableOn ℂ F S := DifferentiableOn.fun_sum (fun i _ => by
    intro z hz
    apply ((differentiableAt_const _).div ((differentiableAt_id).sub_const (x i:ℂ)) ?_).differentiableWithinAt
    intro he
    have h := congrArg Complex.im (sub_eq_zero.mp he)
    exact hz.1 (by simpa only [Complex.ofReal_im] using h))
  have hEqOn : EqOn (dysonGraphCountIntegrand x t E G) (fun z => R z+F z) S := fun z hz =>
    dyson_right_graphCount_eq_analyticRemainder_add_simpleResidues x hx ht E c₀ G hBound hVel hVelocity
      hz.2.2 hz.2.1 hz.1
  have hUP : U.path '' Icc a b ⊆ S := fun z hz => ⟨(hU z hz).1.ne',(hU z hz).2⟩
  have hUS : U.conjugate.path '' Icc a b ⊆ S := by
    rintro z ⟨q,hq,rfl⟩
    have h := hU _ (mem_image_of_mem _ hq)
    change (conj (U.path q)).im ≠ 0 ∧ (conj (U.path q)).re < c₀ ∧
      (G.path (conj (U.path q)).im).re < (conj (U.path q)).re
    rw [Complex.conj_im,Complex.conj_re,hReflection,Complex.conj_re]
    exact ⟨neg_ne_zero.mpr h.1.ne',h.2⟩
  have hPair {j k l r : ℝ} (hjk : j ≤ k) (hlr : l ≤ r)
      (A : DysonContourArc j k) (B : DysonContourArc l r)
      (hA : A.path '' Icc j k ⊆ S) (hB : B.path '' Icc l r ⊆ S) :
      nativeDividedDifferencePair A B (dysonGraphCountIntegrand x t E G)=
        nativeDividedDifferencePair A B R+nativeDividedDifferencePair A B F := by
    have hEq : nativeDividedDifferencePair A B (dysonGraphCountIntegrand x t E G)=
        nativeDividedDifferencePair A B (fun z => R z+F z) := by
      apply nativeDividedDifferencePair_congr_on_paths hjk hlr A B
      intro z hz w hw
      exact dslope_congr_of_eventuallyEq
        (hEqOn.eventuallyEq_of_mem (hS.mem_nhds (hA hz)))
        (hEqOn.eventuallyEq_of_mem (hS.mem_nhds (hB hw)))
    exact hEq.trans (nativeDividedDifferencePair_add_on_open hjk hlr A B hS hRD hFD hA hB)
  have hRef : nativeReflectedDividedDifferencePair U U (dysonGraphCountIntegrand x t E G)=
      nativeReflectedDividedDifferencePair U U R+nativeReflectedDividedDifferencePair U U F := by
    have h00 := hPair hab hab U U hUP hUP
    have h01 := hPair hab hab U U.conjugate hUP hUS
    have h10 := hPair hab hab U.conjugate U hUS hUP
    have h11 := hPair hab hab U.conjugate U.conjugate hUS hUS
    unfold nativeReflectedDividedDifferencePair
    linear_combination h00-h01-h10+h11
  rw [hRef,nativeReflected_self_pair_sum_real_poles x (dysonCountRightSourceResidue x t E c₀) hab U
    (fun q hq => (hU _ (mem_image_of_mem _ hq)).1)]
  ring

end
end AggarwalHuang
