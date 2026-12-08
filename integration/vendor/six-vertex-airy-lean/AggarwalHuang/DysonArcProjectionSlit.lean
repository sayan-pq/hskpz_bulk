import AggarwalHuang.DysonArcBranchDefectReciprocity

/-! # An injective real projection supplies an actual slit-plane rotation -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1000000

theorem exists_slit_rotation_of_injOn_real_projection {ι : Type*}
    (f : ι → ℂ) (S : Set ι) {d v : ℂ} (hd : d ≠ 0)
    (hProj : InjOn (fun q => (f q/d).re) S) (hAway : ∀ q ∈ S,f q ≠ v) :
    ∃ α : ℂ,α ≠ 0 ∧ ∀ q ∈ S,α*(f q-v) ∈ Complex.slitPlane := by
  have hRot (q : ι) : (I/d)*(f q-v)=I*(f q/d-v/d) := by
    simp only [div_eq_mul_inv]
    ring
  by_cases hHit : ∃ q ∈ S,(f q/d).re=(v/d).re
  · obtain ⟨q₀,hq₀,hEq⟩ := hHit
    let w := f q₀/d-v/d
    have hWRe : w.re=0 := by simp only [w,Complex.sub_re,hEq,sub_self]
    have hWNe : w ≠ 0 := by
      intro hZero
      have hDiv : f q₀/d=v/d := sub_eq_zero.mp hZero
      apply hAway q₀ hq₀
      calc
        f q₀=(f q₀/d)*d := (div_mul_cancel₀ _ hd).symm
        _=(v/d)*d := congrArg (fun z : ℂ => z*d) hDiv
        _=v := div_mul_cancel₀ _ hd
    have hWIm : w.im ≠ 0 := by
      intro hZero
      exact hWNe (Complex.ext hWRe hZero)
    have hOther (q : ι) (hq : q ∈ S) (hNe : q ≠ q₀) : (f q/d).re ≠ (v/d).re := by
      intro hEqQ
      exact hNe (hProj hq hq₀ (hEqQ.trans hEq.symm))
    rcases lt_or_gt_of_ne hWIm with hNeg|hPos
    · refine ⟨I/d,div_ne_zero I_ne_zero hd,?_⟩
      intro q hq
      rw [hRot]
      apply Complex.mem_slitPlane_iff.mpr
      by_cases hSame : q=q₀
      · subst q
        apply Or.inl
        change 0 < (I*w).re
        simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] using neg_pos.mpr hNeg
      · apply Or.inr
        simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.sub_re]
          using sub_ne_zero.mpr (hOther q hq hSame)
    · refine ⟨-(I/d),neg_ne_zero.mpr (div_ne_zero I_ne_zero hd),?_⟩
      intro q hq
      rw [neg_mul,hRot]
      apply Complex.mem_slitPlane_iff.mpr
      by_cases hSame : q=q₀
      · subst q
        apply Or.inl
        change 0 < (-(I*w)).re
        simpa only [Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_neg] using hPos
      · apply Or.inr
        simpa only [Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.sub_re,neg_ne_zero]
          using sub_ne_zero.mpr (hOther q hq hSame)
  · refine ⟨I/d,div_ne_zero I_ne_zero hd,?_⟩
    intro q hq
    have hNe : (f q/d).re ≠ (v/d).re := fun h => hHit ⟨q,hq,h⟩
    rw [hRot]
    apply Complex.mem_slitPlane_iff.mpr
    apply Or.inr
    simpa only [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.sub_re]
      using sub_ne_zero.mpr hNe

theorem DysonContourArc.exists_slit_rotation_of_injOn_real_projection {a b : ℝ}
    (U : DysonContourArc a b) {d v : ℂ} (hd : d ≠ 0)
    (hProj : InjOn (fun q => (U.path q/d).re) (Icc a b))
    (hAway : v ∉ U.path '' Icc a b) :
    ∃ α : ℂ,α ≠ 0 ∧ ∀ q ∈ Icc a b,α*(U.path q-v) ∈ Complex.slitPlane := by
  exact AggarwalHuang.exists_slit_rotation_of_injOn_real_projection U.path (Icc a b) hd hProj
    (fun q hq hEq => hAway ⟨q,hq,hEq⟩)

end
end AggarwalHuang
