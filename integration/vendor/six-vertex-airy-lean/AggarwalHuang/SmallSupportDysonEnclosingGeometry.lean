import AggarwalHuang.SmallSupportDysonTiltedContour
import AggarwalHuang.SmallSupportDysonAscentGeometry
import AggarwalHuang.DysonTiltedContourCrossings

/-!
# Every point on the explicit enclosing contour lies on an ascent piece
-/

namespace AggarwalHuang

open Set Complex
open scoped ComplexConjugate

noncomputable section

theorem exists_smallSupport_dysonTiltedContour_with_ascentGeometry {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) :
    let b := u+v/2
    let s := u-1/16+v/2
    let z := (s:ℂ)+((1/8:ℝ):ℂ)*I
    let r := ‖z‖
    let α := Complex.arg z
    ∃ Γ : DysonEnclosingContour (-r) b,
      (∀ i, x i∈Ioo (-r) b) ∧
      (∀ q∈Icc (-r) b, dysonPairAscentPoint u v (Γ.upper.path q)) ∧
      (∀ q∈Icc (-r) b, dysonPairAscentPoint u v (Γ.lower.path q)) ∧
      (let θ (q : ℝ) := Real.pi-(Real.pi-α)*(q+r)/(s+r)
       Γ.upper.path = joinedContourPath s (fun q => circleMap (0:ℂ) r (θ q))
          (fun q => (q:ℂ)+((2*(b-q):ℝ):ℂ)*I)) ∧
      Γ.lower.path = (fun q => conj (Γ.upper.path q)) ∧
      (∀ q∈Icc s b, Γ.upper.path q=(q:ℂ)+((2*(b-q):ℝ):ℂ)*I) ∧
      (∀ q∈Icc (-r) s, (Γ.upper.path q).re≤s) ∧ r≤2 := by
  intro b s z r α
  have hU := (smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM).1
  have hSP : 0<s := by unfold s; linarith only [hU.1,hv]
  have hzIm : 0<z.im := by norm_num [z,Complex.add_im,Complex.mul_im]
  have hzNe : z≠0 := by intro he; simp [he] at hzIm
  have hr : 0<r := norm_pos_iff.mpr hzNe
  have hAlpha : α∈Icc 0 Real.pi := ⟨Complex.arg_nonneg_iff.2 hzIm.le,Complex.arg_le_pi _⟩
  have hCircleJoin : circleMap (0:ℂ) r α=z := by
    rw [circleMap_zero]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hJoinRe : (circleMap (0:ℂ) r α).re=s := by
    rw [hCircleJoin]
    simp [z,Complex.add_re,Complex.mul_re]
  have hR2 : r^2=s^2+(1/8:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two]
  obtain ⟨Γ,hNodes,hrLo,hrHi,hPath,hConj,hRight⟩ :=
    exists_smallSupport_dysonTiltedEnclosingContour hx hu hv hv' hM
  have hLeft (q : ℝ) (hq : q∈Icc (-r) s) : (Γ.upper.path q).re≤s := by
    rw [hPath]
    exact re_joinedCirclePath_left_le hr.le (by linarith only [hr,hSP]) hAlpha hJoinRe _ hq
  have hGeomU (q : ℝ) (hq : q∈Icc (-r) b) : dysonPairAscentPoint u v (Γ.upper.path q) := by
    by_cases hqs : q≤s
    · left
      refine ⟨hLeft q ⟨hq.1,hqs⟩,?_⟩
      have hNorm : ‖Γ.upper.path q‖=r := by
        rw [hPath]
        dsimp only
        rw [joinedContourPath,if_pos hqs]
        rw [norm_circleMap_zero,abs_of_nonneg (norm_nonneg _)]
      have h := Complex.sq_norm (Γ.upper.path q)
      rw [hNorm,hR2,Complex.normSq_apply] at h
      change (Γ.upper.path q).re^2+(Γ.upper.path q).im^2=s^2+(1/8:ℝ)^2
      nlinarith only [h]
    · rw [hRight q ⟨(lt_of_not_ge hqs).le,hq.2⟩]
      exact dysonPairAscentPoint_right ⟨(lt_of_not_ge hqs).le,hq.2⟩
  have hGeomL (q : ℝ) (hq : q∈Icc (-r) b) : dysonPairAscentPoint u v (Γ.lower.path q) := by
    rw [hConj]
    exact dysonPairAscentPoint_conj.mpr (hGeomU q hq)
  exact ⟨Γ,hNodes,hGeomU,hGeomL,hPath,hConj,hRight,hLeft,hrHi⟩

end
end AggarwalHuang
