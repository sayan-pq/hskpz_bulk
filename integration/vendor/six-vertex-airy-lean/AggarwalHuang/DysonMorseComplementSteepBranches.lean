import AggarwalHuang.DysonBoundaryGlobalPhaseSection
import AggarwalHuang.DysonPhaseLiftArc

/-!
# Constructed actual global ascent and descent branches

Positive real phase distance parametrizes each branch. The sign selects
ascent or descent, and covering-space continuation constructs the full
upper branch through the prescribed genuine local phase point.
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem exists_dyson_global_steep_branch {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hHalf : (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=
      Real.pi*((k:ℝ)+1/2))
    {σ q₀ : ℝ} (hσ : σ=1 ∨ σ= -1) (hq₀ : 0 < q₀) {w₀ : ℂ} (hw₀ : 0 < w₀.im)
    (hStart : finiteDysonPhase t (dysonGraphEdge t x u v) x w₀=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q₀:ℂ)*(σ:ℂ)) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ),W ⟨q₀,hq₀⟩=w₀ ∧ (∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s+(q.val:ℂ)*(σ:ℂ)) ∧ Function.Injective W := by
  intro P s
  let R := (P s).re
  let J := {r : ℝ | 0 < σ*(r-R)}
  have hσSq : σ^2=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hσNe : σ ≠ 0 := by intro he; rw [he,zero_pow (by decide)] at hσSq; norm_num at hσSq
  have hJ : IsOpen J := isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))
  have hConvex : Convex ℝ J := by
    rcases hσ with h|h
    · have hEq : J=Ioi R := by ext r; change (0 < σ*(r-R)) ↔ R < r; rw [h,one_mul]; exact sub_pos
      rw [hEq]
      exact convex_Ioi R
    · have hEq : J=Iio R := by
        ext r
        change (0 < σ*(r-R)) ↔ r < R
        rw [h]
        constructor <;> intro hr <;> linarith only [hr]
      rw [hEq]
      exact convex_Iio R
  have hAvoid : (P s).re ∉ J := by change ¬0 < σ*(R-R); simp only [sub_self,mul_zero,lt_self_iff_false,not_false_eq_true]
  have hStartRe : (P w₀).re=R+q₀*σ := by simpa only [Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using congrArg Complex.re hStart
  have hStartIm : (P w₀).im=Real.pi*((k:ℝ)+1/2) := by
    have h := congrArg Complex.im hStart
    simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      zero_mul,add_zero,hHalf] using h
  have hReal : (P w₀).re ∈ J := by
    change 0 < σ*((P w₀).re-R)
    rw [hStartRe]
    have hEq : σ*(R+q₀*σ-R)=q₀ := by
      calc
        _ = q₀*σ^2 := by ring
        _ = _ := by rw [hσSq,mul_one]
    rwa [hEq]
  obtain ⟨V,hVBase,hVUpper,hVP,hVInj⟩ :=
    exists_dysonHalfPhase_global_section x ht hv hMass k hJ hConvex hAvoid hw₀ hStartIm hReal
  let ρ : Ioi (0:ℝ) → J := fun q => ⟨R+q.val*σ,by
    change 0 < σ*(R+q.val*σ-R)
    have hEq : σ*(R+q.val*σ-R)=q.val := by
      calc
        _ = q.val*σ^2 := by ring
        _ = _ := by rw [hσSq,mul_one]
    rw [hEq]
    exact q.prop⟩
  have hρ : Continuous ρ := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_subtype_val.mul continuous_const)
  let W : C(Ioi (0:ℝ),ℂ) := ⟨fun q => V (ρ q),V.continuous.comp hρ⟩
  have hP (q : Ioi (0:ℝ)) : P (W q)=P s+(q.val:ℂ)*(σ:ℂ) := by
    have h := hVP (ρ q)
    apply Complex.ext
    · have hRe := congrArg Complex.re h
      change (P (W q)).re = _ at hRe
      simpa only [ρ, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using hRe
    · have hIm := congrArg Complex.im h
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,zero_add,add_zero] at hIm ⊢
      change (P (W q)).im=Real.pi*((k:ℝ)+1/2) at hIm
      exact hIm.trans hHalf.symm
  refine ⟨W,?_,fun q => hVUpper (ρ q),hP,?_⟩
  · have hArg : ρ ⟨q₀,hq₀⟩=⟨(P w₀).re,hReal⟩ := Subtype.ext hStartRe.symm
    change V (ρ ⟨q₀,hq₀⟩)=w₀
    rw [hArg]
    exact hVBase
  · intro q r hqr
    apply Subtype.ext
    have hEq := congrArg Subtype.val (hVInj hqr)
    change R+q.val*σ=R+r.val*σ at hEq
    exact mul_right_cancel₀ hσNe (by linarith only [hEq])

theorem exists_dyson_global_steep_native_arc {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {σ : ℝ} (hσ : σ ≠ 0)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ δ : DysonContourArc a b,
      (∀ q (hq : q ∈ Icc a b),δ.path q=W ⟨q,ha.trans_le hq.1⟩) ∧
      (∀ q ∈ Icc a b,finiteDysonPhase t (dysonGraphEdge t x u v) x (δ.path q)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)*(σ:ℂ)) ∧
      ∀ q,δ.velocity q=(σ:ℂ)*(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (δ.path q))⁻¹ := by
  let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  let Q : ℝ → Ioi (0:ℝ) := fun r => ⟨max a (min b r),ha.trans_le (le_max_left _ _)⟩
  have hQ : Continuous Q := by
    apply Continuous.subtype_mk
    exact continuous_const.max (continuous_const.min continuous_id)
  let V := fun r : ℝ => W (Q r)
  have hV : Continuous V := W.continuous.comp hQ
  have hEq (q : ℝ) (hq : q ∈ Icc a b) : (Q q).val=q := by
    dsimp only [Q]
    rw [min_eq_right hq.2,max_eq_right hq.1]
  have hP (q : ℝ) (hq : q ∈ Icc a b) : P (V q)=P s+(q:ℂ)*(σ:ℂ) := by
    have h := hPhase (Q q)
    rw [hEq q hq] at h
    exact h
  have hOff (q : ℝ) (hq : q ∈ Icc a b) : V q ≠ s := by
    intro he
    have h := hP q hq
    rw [he] at h
    have hZero : (q:ℂ)*(σ:ℂ)=0 := by linear_combination -h
    have hQPos := ha.trans_le hq.1
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hQPos.ne') (Complex.ofReal_ne_zero.mpr hσ)) hZero
  let δ := dysonPhaseLiftArc x ht hv hMass hab V hV.continuousOn
    (fun q _ => hUpper (Q q)) hOff (P s) (σ:ℂ) hP
  refine ⟨δ,?_,hP,fun _ => rfl⟩
  intro q hq
  change W (Q q)=W ⟨q,ha.trans_le hq.1⟩
  congr 1
  exact Subtype.ext (hEq q hq)

end
end AggarwalHuang
