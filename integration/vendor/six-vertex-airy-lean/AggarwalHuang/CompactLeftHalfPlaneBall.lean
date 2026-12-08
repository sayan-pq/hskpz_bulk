import AggarwalHuang.CompactUpperTangentBall

/-! # A compact left half-plane set lies in one disk avoiding its boundary -/
namespace AggarwalHuang
open Complex Set Metric
open scoped ComplexConjugate

theorem IsCompact.exists_left_halfPlane_ball {K : Set ℂ} (hK : IsCompact K) {c : ℝ}
    (hLeft : ∀ z ∈ K,z.re < c) :
    ∃ R : ℝ,0 < R ∧ K ⊆ ball ((c-R:ℝ):ℂ) R ∧ ball ((c-R:ℝ):ℂ) R ⊆ {z : ℂ | z.re < c} := by
  let A := fun z : ℂ => ((c:ℂ)-z)*I
  have hAC : Continuous A := by fun_prop
  have hAK : IsCompact (A '' K) := hK.image hAC
  have hUpper (w : ℂ) (hw : w ∈ A '' K) : 0 < w.im := by
    obtain ⟨z,hz,rfl⟩ := hw
    have h := hLeft z hz
    simpa only [A,Complex.mul_I_im,Complex.sub_re,Complex.ofReal_re] using sub_pos.mpr h
  obtain ⟨R,hR,hBall⟩ := AggarwalHuang.IsCompact.exists_upper_tangent_ball hAK hUpper
  refine ⟨R,hR,?_,?_⟩
  · intro z hz
    have h := hBall (mem_image_of_mem A hz)
    rw [mem_ball,dist_eq_norm] at h ⊢
    have hEq : A z-(R:ℂ)*I= -(z-((c-R:ℝ):ℂ))*I := by dsimp only [A];push_cast;ring
    rwa [hEq,norm_mul,norm_neg,norm_I,mul_one] at h
  · intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h := (Complex.re_le_norm (z-((c-R:ℝ):ℂ))).trans_lt hz
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    change z.re < c
    linarith only [h]

end AggarwalHuang
