import AggarwalHuang.DysonPairLocalAffineIntegral
import AggarwalHuang.DysonPairDescentGraph

/-!
# Actual contour velocities and the local count-integral constants
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

noncomputable section

theorem DysonContourArc.velocity_eq_of_tilted_segment {a s b κ : ℝ}
    (γ : DysonContourArc a b) (has : a ≤ s)
    (hPath : ∀ q ∈ Icc s b, γ.path q = (q:ℂ)+((2*κ*(b-q):ℝ):ℂ)*I)
    {q : ℝ} (hq : q ∈ Ioo s b) : γ.velocity q = 1-((2*κ:ℝ):ℂ)*I := by
  let P (r : ℝ) := (r:ℂ)+((2*κ*(b-r):ℝ):ℂ)*I
  have hP : HasDerivAt P (1-((2*κ:ℝ):ℂ)*I) q := by
    have h := (hasDerivAt_id q).ofReal_comp.add
      (((((hasDerivAt_id q).const_sub b).const_mul (2*κ)).ofReal_comp).mul_const I)
    convert h using 1
    · rfl
    · simp only [Complex.ofReal_one,mul_neg_one,Complex.ofReal_neg,neg_mul,sub_eq_add_neg]
  have hEq : γ.path =ᶠ[𝓝[Ioi q] q] P := by
    have hN : ∀ᶠ r : ℝ in 𝓝 q, r ∈ Ioo s b := Ioo_mem_nhds hq.1 hq.2
    exact (hN.filter_mono nhdsWithin_le_nhds).mono fun r hr => hPath r ⟨hr.1.le,hr.2.le⟩
  have hAff : HasDerivWithinAt γ.path (1-((2*κ:ℝ):ℂ)*I) (Ioi q) q :=
    hP.hasDerivWithinAt.congr_of_eventuallyEq hEq (hPath q ⟨hq.1.le,hq.2.le⟩)
  exact ((γ.hasDerivWithinAt_path q ⟨has.trans_lt hq.1,hq.2⟩).derivWithin
    (uniqueDiffWithinAt_Ioi q)).symm.trans (hAff.derivWithin (uniqueDiffWithinAt_Ioi q))

theorem DysonEnclosingContour.upper_velocity_eq_of_tilted_segment {a s b : ℝ}
    (Γ : DysonEnclosingContour a b) (has : a ≤ s)
    (hPath : ∀ q ∈ Icc s b, Γ.upper.path q = (q:ℂ)+((2*(b-q):ℝ):ℂ)*I)
    {q : ℝ} (hq : q ∈ Ioo s b) : Γ.upper.velocity q = 1-2*I := by
  have h := Γ.upper.velocity_eq_of_tilted_segment (κ := 1) has
    (by simpa only [mul_one] using hPath) hq
  norm_num only [mul_one,Complex.ofReal_ofNat] at h
  exact h

theorem DysonEnclosingContour.lower_velocity_eq_of_tilted_segment {a s b : ℝ}
    (Γ : DysonEnclosingContour a b) (has : a ≤ s)
    (hPath : ∀ q ∈ Icc s b, Γ.upper.path q = (q:ℂ)+((2*(b-q):ℝ):ℂ)*I)
    (hConj : Γ.lower.path = fun q => conj (Γ.upper.path q))
    {q : ℝ} (hq : q ∈ Ioo s b) : Γ.lower.velocity q = 1+2*I := by
  have hPath' (q : ℝ) (hq : q ∈ Icc s b) :
      Γ.lower.path q = (q:ℂ)+((2*(-1)*(b-q):ℝ):ℂ)*I := by
    rw [congrFun hConj q,hPath q hq,map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  have h := Γ.lower.velocity_eq_of_tilted_segment has hPath' hq
  norm_num only [mul_neg, mul_one, Complex.ofReal_neg,Complex.ofReal_ofNat,mul_neg_one,neg_mul,sub_neg_eq_add] at h
  exact h

theorem dysonPairDescentGraph_path_positive {u v a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/8)) :
    (dysonPairDescentGraph u v).path a = dysonPairSaddleRay 1 u v (a-v) := by
  change (dysonPairDescentReal u v a:ℂ)+(a:ℂ)*I = _
  unfold dysonPairDescentReal dysonPairSaddleRay
  rw [abs_of_nonneg ha.1,min_eq_left ha.2]
  push_cast
  ring

theorem dysonPairDescentGraph_velocity_positive {u v a : ℝ} (ha : a ∈ Ioo (0:ℝ) (1/8)) :
    (dysonPairDescentGraph u v).velocity a = (1/2:ℂ)+I := by
  simp only [dysonPairDescentGraph,dysonPairDescentRealVelocity,
    if_neg (by linarith only [ha.1] : ¬a<(-1/8:ℝ)),if_neg (not_lt_of_ge ha.1.le),if_pos ha.2]
  norm_num

theorem norm_dysonPair_upper_velocity_product :
    ‖((1:ℂ)-2*I)*((1/2:ℂ)+I)‖ = 5/2 := by
  have h : ((1:ℂ)-2*I)*((1/2:ℂ)+I) = (5/2:ℂ) := by
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]
  rw [h,Complex.norm_div,Complex.norm_ofNat,Complex.norm_ofNat]

theorem norm_dysonPair_lower_velocity_product :
    ‖((1:ℂ)+2*I)*((1/2:ℂ)+I)‖ = 5/2 := by
  let C := ((1:ℂ)+2*I)*((1/2:ℂ)+I)
  have hSq : ‖C‖^2 = (5/2:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    norm_num [C,Complex.mul_re,Complex.mul_im]
  change ‖C‖ = _
  nlinarith only [hSq,norm_nonneg C]

theorem norm_integral_smallSupport_dysonPairLocalCount_velocity_affine_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v ≤ 1/8)
    (hM : dysonHeightMass x u v = criticalCount m) (hNv : 1 ≤ criticalCount m*v^3) :
    ‖∫ q in (u-1/16+v/2)..(u+v/2), ∫ a in (0:ℝ)..(1/8:ℝ),
      (((1:ℂ)-2*I)*((1/2:ℂ)+I))*
        dysonPairLocalCountIntegrand (criticalCount m)⁻¹ u v x (a-v,2*(u-q))‖ ≤ 134400*Real.pi := by
  simp_rw [intervalIntegral.integral_const_mul]
  rw [norm_mul,norm_dysonPair_upper_velocity_product]
  have h := mul_le_mul_of_nonneg_left
    (norm_integral_smallSupport_dysonPairLocalCount_affine_le hx hu hv hv' hM hNv)
    (by norm_num : (0:ℝ) ≤ 5/2)
  nlinarith only [h]

theorem norm_integral_smallSupport_dysonPairCrossLocalCount_velocity_affine_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i| ≤ (1/100:ℝ)) {u v : ℝ}
    (hu : u ∈ Icc (3/4:ℝ) (5/4)) (hv : 0 < v) (hv' : v ≤ 1/8)
    (hM : dysonHeightMass x u v = criticalCount m) (hNv : 1 ≤ criticalCount m*v^3) :
    ‖∫ q in (u-1/16+v/2)..(u+v/2), ∫ a in (0:ℝ)..(1/8:ℝ),
      (((1:ℂ)+2*I)*((1/2:ℂ)+I))*
        dysonPairCrossLocalCountIntegrand (criticalCount m)⁻¹ u v x (a-v,2*(u-q))‖ ≤ 307200*Real.pi := by
  simp_rw [intervalIntegral.integral_const_mul]
  rw [norm_mul,norm_dysonPair_lower_velocity_product]
  have h := mul_le_mul_of_nonneg_left
    (norm_integral_smallSupport_dysonPairCrossLocalCount_affine_le hx hu hv hv' hM hNv)
    (by norm_num : (0:ℝ) ≤ 5/2)
  nlinarith only [h]

end
end AggarwalHuang
