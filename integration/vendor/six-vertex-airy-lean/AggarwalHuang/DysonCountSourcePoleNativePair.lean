import AggarwalHuang.DysonCountSourcePoleSlope
import AggarwalHuang.DysonReflectedDividedDifferenceChain
import AggarwalHuang.DysonLeftGraphCountDividedDifferencePair

/-! # Native finite self-pairs keep the analytic remainder and every source-pole term explicit -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2600000

theorem nativeDividedDifferencePair_add_on_open
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    {f g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hf : DifferentiableOn ℂ f S) (hg : DifferentiableOn ℂ g S)
    (hU : U.path '' Icc a b ⊆ S) (hV : V.path '' Icc c d ⊆ S) :
    nativeDividedDifferencePair U V (fun z => f z+g z)=
      nativeDividedDifferencePair U V f+nativeDividedDifferencePair U V g := by
  have hIf := U.intervalIntegrable_outer_dslope_on_open hab hcd V hS hf hU hV
  have hIg := U.intervalIntegrable_outer_dslope_on_open hab hcd V hS hg hU hV
  have hInner (v : ℂ) (hv : v ∈ S) :
      U.integral (fun z => dslope (fun z => f z+g z) z v)=
        U.integral (fun z => dslope f z v)+U.integral (fun z => dslope g z v) := by
    have hDf := (Complex.differentiableOn_dslope (hS.mem_nhds hv)).mpr hf
    have hDg := (Complex.differentiableOn_dslope (hS.mem_nhds hv)).mpr hg
    have hCf : ContinuousOn (fun z => dslope f z v) (U.path '' Icc a b) :=
      (hDf.continuousOn.mono hU).congr (fun z _ => complex_dslope_swap f z v)
    have hCg : ContinuousOn (fun z => dslope g z v) (U.path '' Icc a b) :=
      (hDg.continuousOn.mono hU).congr (fun z _ => complex_dslope_swap g z v)
    have hIff := U.intervalIntegrable_integrand hab hCf
    have hIgg := U.intervalIntegrable_integrand hab hCg
    change (∫ q in a..b,U.velocity q*dslope (fun z => f z+g z) (U.path q) v)=
      (∫ q in a..b,U.velocity q*dslope f (U.path q) v)+
      (∫ q in a..b,U.velocity q*dslope g (U.path q) v)
    rw [←intervalIntegral.integral_add hIff hIgg]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hab] at hq
    dsimp only
    have hqS := hU (mem_image_of_mem _ hq)
    rw [dslope_eq_add_of_eventuallyEq Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
      ((hf _ hqS).differentiableAt (hS.mem_nhds hqS))
      ((hg _ hqS).differentiableAt (hS.mem_nhds hqS))]
    ring
  change (∫ r in c..d,V.velocity r*U.integral (fun z => dslope (fun z => f z+g z) z (V.path r)))=
    (∫ r in c..d,V.velocity r*U.integral (fun z => dslope f z (V.path r)))+
    (∫ r in c..d,V.velocity r*U.integral (fun z => dslope g z (V.path r)))
  rw [←intervalIntegral.integral_add hIf hIg]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hcd] at hr
  dsimp only
  rw [hInner _ (hV (mem_image_of_mem _ hr))]
  ring

theorem dyson_left_graphCount_native_pair_eq_sourceNewton_add_poles {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c₀ : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hSource : ∀ i,x i < c₀)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (U : DysonContourArc a b) (V : DysonContourArc c d)
    (hU : ∀ z ∈ U.path '' Icc a b,z.im ≠ 0 ∧ z.re < c₀ ∧ z.re < (G.path z.im).re)
    (hV : ∀ z ∈ V.path '' Icc c d,z.im ≠ 0 ∧ z.re < c₀ ∧ z.re < (G.path z.im).re) :
    let R := finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c₀)
    let P := finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c₀)
    nativeDividedDifferencePair U V (dysonGraphCountIntegrand x t E G)=
      nativeDividedDifferencePair U V R+nativeDividedDifferencePair U V P := by
  intro R P
  let S := {z : ℂ | z.re < c₀ ∧ z.im ≠ 0}
  have hS : IsOpen S := (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_ne.preimage Complex.continuous_im)
  have hRD : DifferentiableOn ℂ R S :=
    (differentiableOn_dysonCountSourceNewtonRemainder x ht E c₀ hSource).mono (fun _ hz => hz.1)
  have hPD : DifferentiableOn ℂ P S := by
    intro z hz
    apply (differentiableAt_finiteNodeNewtonPolePart (dysonCountSourceNodes x)
      (dysonCountHolomorphicNumerator x t E c₀) (z:=z) ?_).differentiableWithinAt
    intro a ha he
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    have h := congrArg Complex.im (he.trans hi.symm)
    exact hz.2 (by simpa only [Complex.ofReal_im] using h)
  have hUS : U.path '' Icc a b ⊆ S := fun z hz => ⟨(hU z hz).2.1,(hU z hz).1⟩
  have hVS : V.path '' Icc c d ⊆ S := fun z hz => ⟨(hV z hz).2.1,(hV z hz).1⟩
  have hEq : nativeDividedDifferencePair U V (dysonGraphCountIntegrand x t E G)=
      nativeDividedDifferencePair U V (fun z => R z+P z) := by
    apply nativeDividedDifferencePair_congr_on_paths hab hcd U V
    intro z hz w hw
    have hZ := hU z hz
    have hW := hV w hw
    rw [dyson_left_graphCount_dslope_eq_sourceNewton_add_poles x ht E c₀ G hBound hVel hVelocity
      hSource hZ.2.2 hW.2.2 hZ.2.1 hW.2.1 hZ.1 hW.1]
    exact (dslope_eq_add_of_eventuallyEq Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
      ((hRD _ (hUS hz)).differentiableAt (hS.mem_nhds (hUS hz)))
      ((hPD _ (hUS hz)).differentiableAt (hS.mem_nhds (hUS hz)))).symm
  exact hEq.trans (nativeDividedDifferencePair_add_on_open hab hcd U V hS hRD hPD hUS hVS)

theorem dyson_left_graphCount_reflected_self_pair_eq_sourceNewton_add_poles {n : ℕ} (x : Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) (E c₀ : ℝ) (G : VerticalGraph) {B M : ℝ}
    (hBound : ∀ y,|(G.path y).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hVelocity : ∀ y,‖G.velocity y‖ ≤ M) (hSource : ∀ i,x i < c₀)
    (hReflection : ∀ y,G.path (-y)=conj (G.path y))
    {a b : ℝ} (hab : a ≤ b) (U : DysonContourArc a b)
    (hU : ∀ z ∈ U.path '' Icc a b,0 < z.im ∧ z.re < c₀ ∧ z.re < (G.path z.im).re) :
    let R := finiteNodeNewtonRemainder (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c₀)
    let P := finiteNodeNewtonPolePart (dysonCountSourceNodes x) (dysonCountHolomorphicNumerator x t E c₀)
    nativeReflectedDividedDifferencePair U U (dysonGraphCountIntegrand x t E G)=
      nativeReflectedDividedDifferencePair U U R+nativeReflectedDividedDifferencePair U U P := by
  intro R P
  have hUP (z : ℂ) (hz : z ∈ U.path '' Icc a b) :
      z.im ≠ 0 ∧ z.re < c₀ ∧ z.re < (G.path z.im).re := ⟨(hU z hz).1.ne',(hU z hz).2⟩
  have hUS (z : ℂ) (hz : z ∈ U.conjugate.path '' Icc a b) :
      z.im ≠ 0 ∧ z.re < c₀ ∧ z.re < (G.path z.im).re := by
    obtain ⟨q,hq,rfl⟩ := hz
    have h := hU _ (mem_image_of_mem _ hq)
    change (conj (U.path q)).im ≠ 0 ∧ (conj (U.path q)).re < c₀ ∧
      (conj (U.path q)).re < (G.path (conj (U.path q)).im).re
    rw [Complex.conj_im,Complex.conj_re,hReflection,Complex.conj_re]
    exact ⟨neg_ne_zero.mpr h.1.ne',h.2⟩
  have h00 := dyson_left_graphCount_native_pair_eq_sourceNewton_add_poles x ht E c₀ G hBound hVel hVelocity
    hSource hab hab U U hUP hUP
  have h01 := dyson_left_graphCount_native_pair_eq_sourceNewton_add_poles x ht E c₀ G hBound hVel hVelocity
    hSource hab hab U U.conjugate hUP hUS
  have h10 := dyson_left_graphCount_native_pair_eq_sourceNewton_add_poles x ht E c₀ G hBound hVel hVelocity
    hSource hab hab U.conjugate U hUS hUP
  have h11 := dyson_left_graphCount_native_pair_eq_sourceNewton_add_poles x ht E c₀ G hBound hVel hVelocity
    hSource hab hab U.conjugate U.conjugate hUS hUS
  unfold nativeReflectedDividedDifferencePair
  linear_combination h00-h01-h10+h11

end
end AggarwalHuang
