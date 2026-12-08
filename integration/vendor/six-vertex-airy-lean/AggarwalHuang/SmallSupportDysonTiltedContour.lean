import AggarwalHuang.DysonTiltedEnclosingContour
import AggarwalHuang.SmallSupportDysonSaddleRadius

/-!
# The explicit two-saddle enclosing contour for normalized small data
-/

namespace AggarwalHuang

open Complex Set
open scoped ComplexConjugate

noncomputable section

/-- A small-support right saddle admits a node-enclosing contour that
is exactly the tilted ascent line on its right-hand segment. -/
theorem exists_smallSupport_dysonTiltedEnclosingContour {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) :
    let b := u+v/2
    let s := u-1/16+v/2
    let z := (s:ℂ)+((1/8:ℝ):ℂ)*I
    let r := ‖z‖
    let α := Complex.arg z
    ∃ Γ : DysonEnclosingContour (-r) b,
      (∀ i, x i∈Ioo (-r) b) ∧ (9/10:ℝ)≤r ∧ r≤2 ∧
      (let θ (q : ℝ) := Real.pi-(Real.pi-α)*(q+r)/(s+r)
       Γ.upper.path = joinedContourPath s (fun q => circleMap (0:ℂ) r (θ q))
          (fun q => (q:ℂ)+((2*(b-q):ℝ):ℂ)*I)) ∧
      Γ.lower.path = (fun q => conj (Γ.upper.path q)) ∧
      (∀ q∈Icc s b, Γ.upper.path q=(q:ℂ)+((2*(b-q):ℝ):ℂ)*I) := by
  intro b s z r α
  have hBounds := smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM
  have hSR : (9/10:ℝ)≤s := by unfold s; linarith only [hBounds.1.1,hv]
  have hSP : 0<s := (by norm_num : (0:ℝ)<9/10).trans_le hSR
  have hZre : z.re=s := by simp [z,Complex.add_re,Complex.mul_re]
  have hZim : z.im=1/8 := by simp [z,Complex.add_im,Complex.mul_im]
  have hZpos : 0<z.im := by rw [hZim]; norm_num
  have hZne : z≠0 := by intro he; simp [he] at hZpos
  have hr : 0<r := norm_pos_iff.mpr hZne
  have hrLo : (9/10:ℝ)≤r := hSR.trans (hZre ▸ Complex.re_le_norm z)
  have hrEq : r^2=s^2+(1/8:ℝ)^2 := by rw [Complex.sq_norm,Complex.normSq_apply,hZre,hZim]; ring
  have hbEq : b=s+1/16 := by unfold b s; ring
  have hrb : r≤b := by
    rw [hbEq]
    nlinarith only [hrEq,hSR,hr]
  have hbHi : b≤2 := by unfold b; linarith only [hBounds.1.2,hv']
  have hα : α∈Ioo 0 Real.pi := by
    have hNonneg : 0≤α := Complex.arg_nonneg_iff.2 hZpos.le
    have hNonzero : α≠0 := by
      intro he
      exact hZpos.ne' ((Complex.arg_eq_zero_iff.mp he).2)
    exact ⟨lt_of_le_of_ne hNonneg hNonzero.symm,Complex.arg_lt_pi_iff.2 (Or.inr hZpos.ne')⟩
  have hJoin : circleMap (0:ℂ) r α=(s:ℂ)+((2*(b-s):ℝ):ℂ)*I := by
    rw [circleMap_zero]
    have hNorm := Complex.norm_mul_exp_arg_mul_I z
    change (r:ℂ)*Complex.exp ((α:ℂ)*I)=z at hNorm
    rw [hNorm]
    unfold z
    congr 2
    rw [hbEq]
    norm_num
  obtain ⟨Γ,hPath,hConj⟩ := exists_dysonTiltedEnclosingContour hr
    (by linarith only [hSP,hr] : -r<s) (by rw [hbEq]; linarith)
    hrb hα hJoin
  refine ⟨Γ,?_,hrLo,hrb.trans hbHi,hPath,hConj,?_⟩
  · intro i
    have hi := abs_le.mp (hx i)
    constructor
    · linarith only [hi.1,hrLo]
    · unfold b
      linarith only [hi.2,hBounds.1.1,hv]
  · intro q hq
    dsimp only at hPath
    rw [hPath]
    unfold joinedContourPath
    split_ifs with hLe
    · have hqEq : q=s := le_antisymm hLe hq.1
      subst q
      dsimp only
      rw [show Real.pi-(Real.pi-α)*(s+r)/(s+r)=α by field_simp [(show s+r≠0 by linarith only [hSP,hr])]; ring]
      exact hJoin
    · rfl

end
end AggarwalHuang
