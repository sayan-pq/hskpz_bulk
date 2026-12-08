import AggarwalHuang.DysonContourArcs

/-!
# Second-order poles on enclosing contours
-/

namespace AggarwalHuang

open Set Filter Complex
open scoped Interval

noncomputable section

private theorem entire_dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    Differentiable ℂ (dslope f z) :=
  differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s:=univ) (by simp)).mpr hf.differentiableOn)

theorem DysonEnclosingContour.integral_inv_sq {a b : ℝ} (hab : a≤b)
    (Γ : DysonEnclosingContour a b) (q : ℂ)
    (hL : q∉Γ.lower.path '' Icc a b) (hU : q∉Γ.upper.path '' Icc a b) :
    Γ.integral (fun z => ((z-q)^2)⁻¹)=0 := by
  have hArc {γ : DysonContourArc a b} (hq : q∉γ.path '' Icc a b) :
      γ.integral (fun z => ((z-q)^2)⁻¹)=
        -(γ.path b-q)⁻¹-(-(γ.path a-q)⁻¹) := by
    apply γ.integral_eq_sub_of_primitive hab (F:=fun z => -(z-q)⁻¹)
    · rintro z ⟨u,hu,rfl⟩
      have hn : γ.path u-q≠0 := sub_ne_zero.mpr (fun he => hq (he ▸ mem_image_of_mem _ hu))
      have h := ((hasDerivAt_inv hn).comp (γ.path u)
        ((hasDerivAt_id (γ.path u)).sub_const q)).neg
      simpa only [Function.comp_def,Pi.neg_apply,id_eq,mul_one,neg_neg] using! h
    · apply ((continuousOn_id.sub continuousOn_const).pow 2).inv₀
      rintro z ⟨u,hu,rfl⟩
      exact pow_ne_zero _ (sub_ne_zero.mpr (fun he => hq (he ▸ mem_image_of_mem _ hu)))
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral
  rw [hArc hL,hArc hU,Γ.lower_start,Γ.upper_start,Γ.lower_end,Γ.upper_end,sub_self]

/-- The derivative is the only residue of an entire numerator divided
by a squared pole. -/
theorem DysonEnclosingContour.integral_numerator_doublePole {a b : ℝ} (hab : a≤b)
    (Γ : DysonEnclosingContour a b) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (q : ℂ)
    (hL : q∉Γ.lower.path '' Icc a b) (hU : q∉Γ.upper.path '' Icc a b) :
    Γ.integral (fun z => f z/(z-q)^2)=
      deriv f q*Γ.integral (fun z => (z-q)⁻¹) := by
  let G := dslope (dslope f q) q
  have hG : Differentiable ℂ G := entire_dslope (entire_dslope hf q) q
  have hEq {S : Set ℂ} (hS : q∉S) :
      EqOn (fun z => f z/(z-q)^2)
        (fun z => G z+deriv f q*(z-q)⁻¹+f q*((z-q)^2)⁻¹) S := by
    intro z hz
    have hn : z≠q := fun he => hS (he ▸ hz)
    dsimp only [G]
    rw [dslope_of_ne _ hn,slope_def_field,dslope_same,dslope_of_ne _ hn,slope_def_field]
    field_simp [sub_ne_zero.mpr hn]
    ring
  have hP {S : Set ℂ} (hS : q∉S) : ContinuousOn (fun z => (z-q)⁻¹) S := by
    exact (continuousOn_id.sub continuousOn_const).inv₀
      (fun z hz => sub_ne_zero.mpr (fun he => hS (he ▸ hz)))
  have hP2 {S : Set ℂ} (hS : q∉S) : ContinuousOn (fun z => ((z-q)^2)⁻¹) S := by
    exact ((continuousOn_id.sub continuousOn_const).pow 2).inv₀
      (fun z hz => pow_ne_zero _ (sub_ne_zero.mpr (fun he => hS (he ▸ hz))))
  have hM₁ {S : Set ℂ} (hS : q ∉ S) :
      ContinuousOn (fun z => deriv f q * (z - q)⁻¹) S :=
    continuousOn_const.mul (hP hS)
  have hM₂ {S : Set ℂ} (hS : q ∉ S) :
      ContinuousOn (fun z => f q * ((z - q)^2)⁻¹) S :=
    continuousOn_const.mul (hP2 hS)
  have hSum {S : Set ℂ} (hS : q ∉ S) :
      ContinuousOn (fun z => G z + deriv f q * (z - q)⁻¹) S :=
    hG.continuous.continuousOn.add (hM₁ hS)
  rw [Γ.integral_congr hab (hEq hL) (hEq hU),
    Γ.integral_add hab (hSum hL) (hM₂ hL) (hSum hU) (hM₂ hU),
    Γ.integral_add hab hG.continuous.continuousOn (hM₁ hL)
      hG.continuous.continuousOn (hM₁ hU),
    Γ.integral_const_mul,Γ.integral_const_mul,Γ.integral_inv_sq hab q hL hU,mul_zero,add_zero]
  have hz : Γ.integral G=0 := dysonTwoArcIntegral_eq_zero_of_differentiable hab Γ.lower Γ.upper
    (Γ.lower_start.trans Γ.upper_start.symm) (Γ.lower_end.trans Γ.upper_end.symm) hG
  rw [hz,zero_add]

theorem DysonEnclosingContour.integral_numerator_doublePole_right {a b : ℝ} (hab : a≤b)
    (Γ : DysonEnclosingContour a b) {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ} (hw : b<w.re) :
    Γ.integral (fun z => f z/(w-z)^2)=0 := by
  have hL : w∉Γ.lower.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact hw.not_ge (he ▸ Γ.lower_re_le u hu)
  have hU : w∉Γ.upper.path '' Icc a b := by
    rintro ⟨u,hu,he⟩
    exact hw.not_ge (he ▸ Γ.upper_re_le u hu)
  have hSq (z : ℂ) : (w-z)^2=(z-w)^2 := by ring
  simp_rw [hSq]
  rw [Γ.integral_numerator_doublePole hab hf w hL hU,
    Γ.integral_simplePole_right hab hw,mul_zero]

end
end AggarwalHuang
