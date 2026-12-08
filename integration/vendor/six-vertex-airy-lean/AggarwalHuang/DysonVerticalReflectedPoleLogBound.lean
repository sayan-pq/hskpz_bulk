import AggarwalHuang.DysonReflectedPoleEndpointBound

/-! # A reflected vertical cap contributes only endpoint logarithms and a bounded argument -/
namespace AggarwalHuang
open Complex Set
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

theorem DysonContourArc.norm_reflected_vertical_pole_le_endpoint_log
    {a b c : ℝ} (hab : a ≤ b) (U : DysonContourArc a b) {z : ℂ}
    (hRe : ∀ p ∈ Icc a b, (U.path p).re=c) (hStart : conj (U.path a)=U.path a)
    (hAvoid : z ∉ U.path '' Icc a b) (hAvoidC : z ∉ U.conjugate.path '' Icc a b) :
    ‖nativeReflectedPoleIntegral U z‖ ≤
      ‖Complex.log (z-U.path b)-Complex.log (z-conj (U.path b))‖+4*Real.pi := by
  let s : ℂ := if z.re ≤ c then 1 else -1
  have hS : s ≠ 0 := by dsimp only [s]; split <;> norm_num
  have hNS : ‖s‖ = 1 := by dsimp only [s]; split <;> simp
  have hSlit (w : ℂ) (hw : w.re=c) (hNe : w ≠ z) : s*(w-z) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    by_cases hLe : z.re ≤ c
    · rw [show s=1 from if_pos hLe,one_mul]
      rcases hLe.lt_or_eq with hLt | he
      · exact Or.inl (by rw [Complex.sub_re,hw]; linarith only [hLt])
      · right
        intro hi
        apply hNe
        apply Complex.ext
        · exact hw.trans he.symm
        · rw [Complex.sub_im] at hi
          exact sub_eq_zero.mp hi
    · rw [show s=(-1:ℂ) from if_neg hLe,neg_one_mul,neg_sub]
      exact Or.inl (by rw [Complex.sub_re,hw]; exact sub_pos.mpr (lt_of_not_ge hLe))
  have hA := U.integral_simplePole_of_slit hab z s hS (fun p hp =>
    hSlit (U.path p) (hRe p hp) (fun he => hAvoid ⟨p,hp,he⟩))
  have hB := U.conjugate.integral_simplePole_of_slit hab z s hS (fun p hp =>
    hSlit (U.conjugate.path p) (by change (conj (U.path p)).re=c; rw [Complex.conj_re,hRe p hp])
      (fun he => hAvoidC ⟨p,hp,he⟩))
  let w := U.path b
  let F := Complex.log (s*(w-z))-Complex.log (s*(conj w-z))
  let L := Complex.log (z-w)-Complex.log (z-conj w)
  have hEq : nativeReflectedPoleIntegral U z=F := by
    unfold nativeReflectedPoleIntegral
    rw [hA,hB]
    change (Complex.log (s*(w-z))-Complex.log (s*(U.path a-z)))-
      (Complex.log (s*(conj w-z))-Complex.log (s*(conj (U.path a)-z)))=F
    rw [hStart]
    dsimp only [F]
    ring
  have hReal (v : ℂ) : (Complex.log (s*(v-z))).re=(Complex.log (z-v)).re := by
    rw [Complex.log_re,Complex.log_re,norm_mul,hNS,one_mul,norm_sub_rev]
  have hZero : (F-L).re=0 := by
    simp only [F,L,Complex.sub_re,hReal,sub_self]
  have hImag : |(F-L).im| ≤ 4*Real.pi := by
    dsimp only [F,L]
    simp only [Complex.sub_im,Complex.log_im]
    have hFirst := (abs_sub _ _).trans (add_le_add (Complex.abs_arg_le_pi (s*(w-z)))
      (Complex.abs_arg_le_pi (s*(conj w-z))))
    have hSecond := (abs_sub _ _).trans (add_le_add (Complex.abs_arg_le_pi (z-w))
      (Complex.abs_arg_le_pi (z-conj w)))
    exact (abs_sub _ _).trans (by linarith only [hFirst,hSecond])
  have hDelta : ‖F-L‖ ≤ 4*Real.pi := by
    have h := Complex.norm_le_abs_re_add_abs_im (F-L)
    rw [hZero,abs_zero,zero_add] at h
    exact h.trans hImag
  rw [hEq]
  have hT := norm_add_le (F-L) L
  rw [sub_add_cancel] at hT
  linarith only [hT,hDelta]

end
end AggarwalHuang
