import AggarwalHuang.SmallSupportDysonFarPhase
import AggarwalHuang.DysonPairFarSeparation

/-!
# Global ascent and separation for the circle-and-line enclosing contour
-/

namespace AggarwalHuang

open Set Complex

noncomputable section

/-- The circular completion and the two straight local pieces. -/
def dysonPairAscentPoint (u v : ℝ) (z : ℂ) : Prop :=
  (z.re≤u-1/16+v/2 ∧ z.re^2+z.im^2=(u-1/16+v/2)^2+(1/8:ℝ)^2) ∨
    (z.re∈Icc (u-1/16+v/2) (u+v/2) ∧ |z.im|=2*(u+v/2-z.re))

theorem re_finiteDysonPhase_eq_heightPhase_abs {n : ℕ} (x : Fin n → ℝ)
    (t y : ℝ) (z : ℂ) :
    (finiteDysonPhase t y x z).re=dysonHeightPhase t y x z.re |z.im| := by
  have h : (finiteDysonPhase t y x z).re=dysonHeightPhase t y x z.re z.im := by
    rw [dysonHeightPhase_eq_phase_re,mul_comm I,Complex.re_add_im]
  rw [h]
  simp only [dysonHeightPhase,dysonDistanceSq,sq_abs]

theorem smallSupport_finiteDysonPhase_ascentPoint_ge_saddle {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u v : ℝ} (hu : 0≤u) (hv : 0<v) (hv' : v≤1/16)
    (hM : dysonHeightMass x u v=criticalCount m) (z : ℂ) (hz : dysonPairAscentPoint u v z) :
    let N := criticalCount m
    let t := N⁻¹
    let y := dysonGraphEdge t x u v
    (finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).re≤(finiteDysonPhase t y x z).re := by
  intro N t y
  have hN : 0<N := criticalCount_pos m
  rcases hz with hz | hz
  · have h := smallSupport_finiteDysonPhase_far_circle hx hu hv hv' hM hz.2 hz.1
    dsimp only at h
    rw [Complex.re_add_im] at h
    change N/61440≤(finiteDysonPhase t y x z).re-(finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).re at h
    linarith only [h,hN]
  · let q := 2*(u-z.re)
    have hq : q∈Icc (-v) (1/8-v) := by
      unfold q
      constructor <;> linarith only [hz.1.1,hz.1.2]
    have hU := (smallSupport_dysonRightSaddle_bounds hx hu hv hv' hM).1
    have hu' : u∈Icc (3/4:ℝ) (5/4) := ⟨by linarith only [hU.1],by linarith only [hU.2]⟩
    have hMass : dysonHeightMass x u v=t⁻¹ := by rw [show t⁻¹=N from inv_inv N]; exact hM
    have h := smallSupport_signed_re_finiteDysonPhase_pairRay_le hx (inv_pos.mpr hN) hu' hv
      (by linarith only [hv'] : v≤1/8) (by norm_num : (-1:ℝ)^2=1) hMass hq
    have hRay : dysonPairSaddleRay (-1) u v q=
        (z.re:ℂ)+((|z.im|:ℝ):ℂ)*I := by
      rw [hz.2]
      unfold dysonPairSaddleRay q
      push_cast
      ring
    change (-1)*((finiteDysonPhase t y x (dysonPairSaddleRay (-1) u v q)).re-
      (finiteDysonPhase t y x ((u:ℂ)+(v:ℂ)*I)).re)≤-t⁻¹*(v*q^2/40+(max q 0)^3/15) at h
    rw [hRay,re_finiteDysonPhase_eq_heightPhase_abs] at h
    have hRe : (((z.re:ℂ)+((|z.im|:ℝ):ℂ)*I)).re=z.re := by simp [Complex.add_re,Complex.mul_re]
    have hIm : (((z.re:ℂ)+((|z.im|:ℝ):ℂ)*I)).im=|z.im| := by simp [Complex.add_im,Complex.mul_im]
    rw [hRe,hIm,abs_abs] at h
    rw [re_finiteDysonPhase_eq_heightPhase_abs x t y z]
    have hNonneg : 0≤t⁻¹*(v*q^2/40+(max q 0)^3/15) := by
      have ht : 0<t := inv_pos.mpr hN
      positivity
    linarith only [h,hNonneg]

theorem dysonPairAscentPoint_far_descent_separation {u v a : ℝ} (hv : v≤(1/16:ℝ))
    (ha : (1/8:ℝ)≤|a|) (z : ℂ) (hz : dysonPairAscentPoint u v z) :
    (1/32:ℝ)≤‖(dysonPairDescentGraph u v).path a-z‖ := by
  apply dysonPairDescent_far_separation hv ha z
  rcases hz with hz | hz
  · left
    linarith only [hz.1]
  · by_cases hRe : z.re≤u+v/2-1/32
    · exact Or.inl hRe
    · right
      rw [hz.2]
      linarith only [lt_of_not_ge hRe]

theorem dysonPairAscentPoint_conj {u v : ℝ} {z : ℂ} :
    dysonPairAscentPoint u v (starRingEnd ℂ z) ↔ dysonPairAscentPoint u v z := by
  simp only [dysonPairAscentPoint,Complex.conj_re,Complex.conj_im,neg_sq,abs_neg]

theorem dysonPairAscentPoint_right {u v q : ℝ}
    (hq : q∈Icc (u-1/16+v/2) (u+v/2)) :
    dysonPairAscentPoint u v ((q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I) := by
  right
  have hRe : (((q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)).re=q := by
    simp [Complex.add_re,Complex.mul_re]
  have hIm : (((q:ℂ)+((2*(u+v/2-q):ℝ):ℂ)*I)).im=2*(u+v/2-q) := by
    simp [Complex.add_im,Complex.mul_im]
  rw [hRe,hIm,abs_of_nonneg (by linarith only [hq.2])]
  exact ⟨hq,rfl⟩

end
end AggarwalHuang
