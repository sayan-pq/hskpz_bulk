import AggarwalHuang.DysonPairDescentGeometry
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# The full crossed-pole residue on the tilted enclosing contour
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

private theorem arc_velocity_of_local_eq {a b q : ℝ} (γ : DysonContourArc a b)
    (hq : q∈Ioo a b) {W : ℝ → ℂ} {d : ℂ} (hW : HasDerivAt W d q)
    (hEq : γ.path=ᶠ[𝓝 q] W) : γ.velocity q=d := by
  have hD := hW.congr_of_eventuallyEq hEq
  exact ((γ.hasDerivWithinAt_path q hq).derivWithin (uniqueDiffWithinAt_Ioi q)).symm.trans
    (hD.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi q))

/-- The graph-crossing residue on a tilted contour is exactly the phase
at its upper saddle. The entire circular completion contributes zero. -/
theorem dysonTiltedContour_crossing_residue {a u v : ℝ} (hv : 0<v) (hv' : v<(1/16:ℝ))
    (ha : a<u-1/16+v/2) (Γ : DysonEnclosingContour a (u+v/2))
    (hLeft : ∀ q∈Icc a (u-1/16+v/2), (Γ.upper.path q).re≤u-1/16+v/2)
    (hRight : ∀ q∈Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q=(q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q))
    {n : ℕ} (x : Fin n → ℝ) {t : ℝ} (ht : 0<t) (hX : ∀ i, x i<u) (y : ℝ) :
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t y
    Γ.integral (fun z => if dysonPairDescentReal u v z.im<z.re then (F z)⁻¹*deriv F z else 0) =
      (((2*(finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).im:ℝ):ℂ)*I) := by
  intro F
  let b := u+v/2
  let s := u-1/16+v/2
  let U (q : ℝ) := (q:ℂ)+((2*(b-q):ℝ):ℂ)*I
  let L (q : ℝ) := (q:ℂ)-((2*(b-q):ℝ):ℂ)*I
  let dU := (1:ℂ)-2*I
  let dL := (1:ℂ)+2*I
  let R (z : ℂ) := if dysonPairDescentReal u v z.im<z.re then (F z)⁻¹*deriv F z else 0
  have hus : s<u := by unfold s; linarith only [hv']
  have hub : u<b := by unfold b; linarith only [hv]
  have hau : a<u := ha.trans hus
  have hab : a<b := hau.trans hub
  have hDRU (q : ℝ) : HasDerivAt U dU q := by
    have h := (hasDerivAt_id q).ofReal_comp.add
      (((((hasDerivAt_id q).const_sub b).const_mul 2).ofReal_comp).mul_const I)
    convert h using 1
    · rfl
    · simp [dU,sub_eq_add_neg]
  have hDRL (q : ℝ) : HasDerivAt L dL q := by
    have h := (hasDerivAt_id q).ofReal_comp.sub
      (((((hasDerivAt_id q).const_sub b).const_mul 2).ofReal_comp).mul_const I)
    convert h using 1
    · rfl
    · simp [dL]
  have hLowerRight (q : ℝ) (hq : q∈Icc s b) : Γ.lower.path q=L q := by
    rw [hConj,hRight q hq]
    simp only [L,b,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,sub_eq_add_neg]
  have hLowerLeft (q : ℝ) (hq : q∈Icc a s) : (Γ.lower.path q).re≤s := by
    rw [hConj,Complex.conj_re]
    exact hLeft q hq
  have hSide {γ : DysonContourArc a b} {W : ℝ → ℂ} {d : ℂ}
      (hW : ∀ q, HasDerivAt W d q)
      (hP : ∀ q∈Icc s b, γ.path q=W q)
      (hLC : ∀ q∈Icc a s, (γ.path q).re≤s)
      (hCut : ∀ q∈Icc s b, dysonPairDescentReal u v (W q).im<(W q).re ↔ u<q) :
      γ.integral R=(∫ q : ℝ in u..b, d*((F (W q))⁻¹*deriv F (W q))) := by
    have hEq (q : ℝ) (hq : q∈Ioo a b) :
        γ.velocity q*R (γ.path q)=
          (Ioi u).indicator (fun q => d*((F (W q))⁻¹*deriv F (W q))) q := by
      by_cases hqu : u<q
      · have hqs : s<q := hus.trans hqu
        have hPC := hP q ⟨hqs.le,hq.2.le⟩
        have hNear : γ.path=ᶠ[𝓝 q] W := by
          filter_upwards [Ioo_mem_nhds hqs hq.2] with z hz
          exact hP z (Ioo_subset_Icc_self hz)
        have hV : γ.velocity q=d := arc_velocity_of_local_eq γ hq (hW q) hNear
        rw [hV,hPC,show R (W q)=(F (W q))⁻¹*deriv F (W q) from
          if_pos ((hCut q ⟨hqs.le,hq.2.le⟩).mpr hqu),
          indicator_of_mem (show q∈Ioi u from hqu)]
      · rw [indicator_of_notMem (show q∉Ioi u from hqu)]
        have hNot : ¬dysonPairDescentReal u v (γ.path q).im<(γ.path q).re := by
          by_cases hqs : q≤s
          · exact (dysonPairDescentReal_leftArc_no_cut hv'.le (γ.path q) (hLC q ⟨hq.1.le,hqs⟩)).not_gt
          · rw [hP q ⟨(lt_of_not_ge hqs).le,hq.2.le⟩]
            exact (hCut q ⟨(lt_of_not_ge hqs).le,hq.2.le⟩).not.mpr hqu
        change γ.velocity q*(if _ then _ else 0)=0
        rw [if_neg hNot,mul_zero]
    unfold DysonContourArc.integral
    rw [intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ q in Ioo a b, (Ioi u).indicator
          (fun q => d*((F (W q))⁻¹*deriv F (W q))) q := by
        apply setIntegral_congr_fun measurableSet_Ioo
        exact hEq
      _ = ∫ q in Ioo u b, d*((F (W q))⁻¹*deriv F (W q)) := by
        rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
        have hInt : Ioi u∩Ioo a b=Ioo u b := by
          ext q
          simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
          constructor
          · rintro ⟨h1,h2,h3⟩
            exact ⟨h1,h3⟩
          · rintro ⟨h1,h2⟩
            exact ⟨h1,hau.trans h1,h2⟩
        rw [hInt]
      _ = _ := by rw [intervalIntegral.integral_of_le hub.le,integral_Ioc_eq_integral_Ioo]
  have hUCut (q : ℝ) (hq : q∈Icc s b) :
      dysonPairDescentReal u v (U q).im<(U q).re ↔ u<q := by
    have h := (dysonPairDescentReal_rightArc_cut hv.le (by norm_num : (1:ℝ)^2=1) hq).1
    simpa only [one_mul,U,b,s] using h
  have hLCut (q : ℝ) (hq : q∈Icc s b) :
      dysonPairDescentReal u v (L q).im<(L q).re ↔ u<q := by
    have h := (dysonPairDescentReal_rightArc_cut hv.le (by norm_num : (-1:ℝ)^2=1) hq).1
    simpa only [neg_one_mul,neg_mul,one_mul,Complex.ofReal_neg,← sub_eq_add_neg,L,b,s] using h
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral
  rw [hSide hDRL hLowerRight hLowerLeft hLCut,hSide hDRU hRight hLeft hUCut]
  have hResidue := dysonTilted_rightArc_phase_residue x ht hub.le hX y (κ:=2)
  change (∫ q : ℝ in u..b, dL*((F (L q))⁻¹*deriv F (L q)))-
    (∫ q : ℝ in u..b, dU*((F (U q))⁻¹*deriv F (U q))) =
      (((2*(finiteDysonPhase t y x (U u)).im:ℝ):ℂ)*I) at hResidue
  have hUu : U u=(u:ℂ)+(v:ℂ)*I := by unfold U b; push_cast; ring
  rwa [hUu] at hResidue

end
end AggarwalHuang
