import AggarwalHuang.DysonPairDescentGraph
import AggarwalHuang.DysonTiltedContourResidue

/-!
# The two negligible intersections of the tilted count contours
-/

namespace AggarwalHuang

open Set Filter Complex MeasureTheory
open scoped Interval Topology ComplexConjugate

noncomputable section

theorem re_joinedCirclePath_left_le {r s α : ℝ} (hr : 0≤r) (hs : 0<s+r)
    (hα : α∈Icc 0 Real.pi) (hJoin : (circleMap (0:ℂ) r α).re=s)
    (R : ℝ → ℂ) {q : ℝ} (hq : q∈Icc (-r) s) :
    (joinedContourPath s
      (fun q => circleMap (0:ℂ) r (Real.pi-(Real.pi-α)*(q+r)/(s+r))) R q).re≤s := by
  rw [joinedContourPath,if_pos hq.2,re_circleMap_zero]
  have hJoin' : r*Real.cos α=s := by rwa [re_circleMap_zero] at hJoin
  conv_rhs => rw [← hJoin']
  apply mul_le_mul_of_nonneg_left _ hr
  let θ := Real.pi-(Real.pi-α)*(q+r)/(s+r)
  have hFrac : (q+r)/(s+r)∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith only [hq.1]) hs.le,(div_le_one hs).2 (by linarith only [hq.2])⟩
  have hA : 0≤Real.pi-α := sub_nonneg.mpr hα.2
  have hMul := mul_le_mul_of_nonneg_left hFrac.2 hA
  rw [← mul_div_assoc] at hMul
  have hLo : α≤θ := by unfold θ; linarith only [hMul]
  have hHi : θ≤Real.pi := by
    unfold θ
    exact sub_le_self _ (div_nonneg (mul_nonneg hA (by linarith only [hq.1])) hs.le)
  exact Real.strictAntiOn_cos.antitoneOn hα ⟨hα.1.trans hLo,hHi⟩ hLo

theorem dysonTiltedContour_crossings_ae_ne {a u v : ℝ}
    (hv : 0<v) (hv' : v<(1/16:ℝ)) (Γ : DysonEnclosingContour a (u+v/2))
    (hLeft : ∀ q∈Icc a (u-1/16+v/2), (Γ.upper.path q).re≤u-1/16+v/2)
    (hRight : ∀ q∈Icc (u-1/16+v/2) (u+v/2),
      Γ.upper.path q=(q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    let γ := dysonPairDescentGraph u v
    (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a (u+v/2))),
      (γ.path (Γ.lower.path q).im).re≠(Γ.lower.path q).re) ∧
    (∀ᵐ q ∂((volume : Measure ℝ).restrict (Ioc a (u+v/2))),
      (γ.path (Γ.upper.path q).im).re≠(Γ.upper.path q).re) := by
  intro γ
  let ν := (volume : Measure ℝ).restrict (Ioc a (u+v/2))
  have hNe : ∀ᵐ q : ℝ ∂volume, q≠u := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_eq_eq_singleton] using (measure_singleton u : (volume : Measure ℝ) {u}=0)
  have hU : ∀ᵐ q ∂ν, dysonPairDescentReal u v (Γ.upper.path q).im≠(Γ.upper.path q).re := by
    filter_upwards [ae_restrict_of_ae hNe,ae_restrict_mem measurableSet_Ioc] with q hq hRange
    by_cases hqs : q≤u-1/16+v/2
    · exact (dysonPairDescentReal_leftArc_ne hv' (Γ.upper.path q)
        (hLeft q ⟨hRange.1.le,hqs⟩)).ne'
    · have hqr := hRight q ⟨(lt_of_not_ge hqs).le,hRange.2⟩
      rw [hqr]
      have he := (dysonPairDescentReal_rightArc_cut hv.le (by norm_num : (1:ℝ)^2=1)
        (show q∈Icc (u-1/16+v/2) (u+v/2) from ⟨(lt_of_not_ge hqs).le,hRange.2⟩)).2
      simp only [one_mul] at he
      exact he.not.mpr hq
  have hL : ∀ᵐ q ∂ν, dysonPairDescentReal u v (Γ.lower.path q).im≠(Γ.lower.path q).re := by
    filter_upwards [hU] with q hq
    rw [hConj,Complex.conj_im,Complex.conj_re,dysonPairDescentReal_even]
    exact hq
  have hRe (z : ℂ) : (γ.path z.im).re=dysonPairDescentReal u v z.im := by
    simp only [γ,dysonPairDescentGraph,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,add_zero]
  simp only [hRe]
  exact ⟨hL,hU⟩

end
end AggarwalHuang
