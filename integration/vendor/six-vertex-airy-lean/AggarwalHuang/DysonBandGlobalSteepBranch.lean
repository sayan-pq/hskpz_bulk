import AggarwalHuang.DysonComplexPhaseSection
import Mathlib.Analysis.Complex.Convex

/-!
# Genuine global steep branches for saddle phases in a half-integer band

The complex covering supplies continuation along the entire positive
phase ray. The critical phase may vary within the open half-integer
band, as occurs when the observation is shifted by a small amount.
-/

namespace AggarwalHuang

open Complex Set

noncomputable section

theorem exists_dyson_band_global_steep_branch {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {σ q₀ : ℝ} (hσ : σ=1 ∨ σ= -1) (hq₀ : 0 < q₀) {w₀ : ℂ} (hw₀ : 0 < w₀.im)
    (hStart : finiteDysonPhase t (dysonGraphEdge t x u v) x w₀=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q₀:ℂ)*(σ:ℂ)) :
    let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ W : C(Ioi (0:ℝ),ℂ),W ⟨q₀,hq₀⟩=w₀ ∧ (∀ q,0 < (W q).im) ∧
      (∀ q,P (W q)=P s+(q.val:ℂ)*(σ:ℂ)) ∧ Function.Injective W := by
  intro P s
  let θ := Real.pi*((k:ℝ)+1/2)
  let c := P s
  let J := {z : ℂ | 0 < σ*(z.re-c.re) ∧ |z.im-θ| < 1/2}
  have hσSq : σ^2=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hσNe : σ ≠ 0 := by intro he;rw [he,zero_pow (by decide)] at hσSq;norm_num at hσSq
  have hJ : IsOpen J := by
    have hRe : Continuous (fun z : ℂ => σ*(z.re-c.re)) := by fun_prop
    have hIm : Continuous (fun z : ℂ => |z.im-θ|) := by fun_prop
    change IsOpen ({z : ℂ | 0 < σ*(z.re-c.re)} ∩ {z : ℂ | |z.im-θ| < 1/2})
    exact (isOpen_lt (continuous_const : Continuous (fun _ : ℂ => (0:ℝ))) hRe).inter
      (isOpen_lt hIm (continuous_const : Continuous (fun _ : ℂ => (1/2:ℝ))))
  have hConvex : Convex ℝ J := by
    have hStrip : Convex ℝ {z : ℂ | |z.im-θ| < 1/2} := by
      have hEq : {z : ℂ | |z.im-θ| < 1/2}=
          {z : ℂ | θ-1/2 < z.im} ∩ {z : ℂ | z.im < θ+1/2} := by
        ext z
        simp only [mem_setOf_eq,mem_inter_iff,abs_lt]
        constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
      rw [hEq]
      exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
    have hFirst : Convex ℝ {z : ℂ | 0 < σ*(z.re-c.re)} := by
      rcases hσ with h|h
      · have hEq : {z : ℂ | 0 < σ*(z.re-c.re)}={z : ℂ | c.re < z.re} := by
          ext z
          rw [h]
          simp only [mem_setOf_eq,one_mul,sub_pos]
        rw [hEq]
        exact convex_halfSpace_re_gt _
      · have hEq : {z : ℂ | 0 < σ*(z.re-c.re)}={z : ℂ | z.re < c.re} := by
          ext z
          rw [h]
          simp only [mem_setOf_eq]
          constructor <;> intro h <;> linarith only [h]
        rw [hEq]
        exact convex_halfSpace_re_lt _
    exact hFirst.inter hStrip
  have hTargetBand (z : ℂ) (hz : z ∈ J) : |z.im-Real.pi*((k:ℝ)+1/2)| ≤ 1/2 := hz.2.le
  have hAvoid : P s ∉ J := by
    intro he
    have h := he.1
    change 0 < σ*(c.re-c.re) at h
    simp only [sub_self,mul_zero,lt_self_iff_false] at h
  have hRealShift (a : ℝ) : σ*((c+(a:ℂ)*(σ:ℂ)).re-c.re)=a := by
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    calc
      _ = a*σ^2 := by ring
      _ = a := by rw [hσSq,mul_one]
  have hImagShift (a : ℝ) : (c+(a:ℂ)*(σ:ℂ)).im=c.im := by simp
  have hStartJ : P w₀ ∈ J := by
    change P w₀=c+(q₀:ℂ)*(σ:ℂ) at hStart
    rw [hStart]
    exact ⟨by rw [hRealShift];exact hq₀,by rw [hImagShift];exact hBand⟩
  obtain ⟨V,hBase,hUpper,hPhase,hInj⟩ := exists_dysonComplexPhase_continuous_section x ht hv hMass k
    hJ hConvex hTargetBand hAvoid hw₀ hStartJ
  let ρ : Ioi (0:ℝ) → J := fun q => ⟨c+(q.val:ℂ)*(σ:ℂ),
    ⟨by rw [hRealShift];exact q.prop,by rw [hImagShift];exact hBand⟩⟩
  have hρ : Continuous ρ := by
    apply Continuous.subtype_mk
    exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  let W : C(Ioi (0:ℝ),ℂ) := ⟨fun q => V (ρ q),V.continuous.comp hρ⟩
  have hP (q : Ioi (0:ℝ)) : P (W q)=P s+(q.val:ℂ)*(σ:ℂ) := hPhase (ρ q)
  refine ⟨W,?_,fun q => hUpper (ρ q),hP,?_⟩
  · have hArg : ρ ⟨q₀,hq₀⟩=⟨P w₀,hStartJ⟩ := Subtype.ext hStart.symm
    change V (ρ ⟨q₀,hq₀⟩)=w₀
    rw [hArg]
    exact hBase
  · intro q r he
    apply Subtype.ext
    have h := congrArg Complex.re ((hP q).symm.trans ((congrArg P he).trans (hP r)))
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h
    apply mul_right_cancel₀ hσNe
    linarith only [h]

end
end AggarwalHuang
