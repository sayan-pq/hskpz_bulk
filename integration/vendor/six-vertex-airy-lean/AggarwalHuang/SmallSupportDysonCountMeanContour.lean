import AggarwalHuang.DeformedDysonCrossedCountContour
import AggarwalHuang.SmallSupportDysonDensityBounds

/-!
# Count-centering at the small-support equilibrium density
-/

namespace AggarwalHuang

open Set Complex MeasureTheory
open scoped Interval

noncomputable section

/-- At a positive-height bulk saddle, the center of the deformed
count mean contour is the upper equilibrium mass times the particle count. -/
theorem smallSupport_dysonCountMean_sub_upperMass_eq_contour {m : ℕ}
    {x : Fin (m+1) → ℝ} (hx : StrictMono x) (hX : ∀ i, |x i|≤(1/100:ℝ))
    {a l e u : ℝ} (ha : a<l) (hle : l<e) (hxe : ∀ i, x i<e)
    {v f : ℝ → ℝ} (hv : Continuous v) (hve : v e=0)
    (hGraph : ∀ q ∈ Ioo a e, 0<v q ∧ dysonHeightMass x q (v q)=criticalCount m)
    (hf : Continuous f)
    (hF : ∀ q ∈ Icc l e, f (dysonGraphEdge (criticalCount m)⁻¹ x q (v q))=v q/Real.pi)
    (hu : u∈Ico l e) (hu₂ : |u|≤2) :
    let N := criticalCount m
    let t := N⁻¹
    let y (q : ℝ) := dysonGraphEdge t x q (v q)
    let z₀ := (u:ℂ)+(v u:ℂ)*I
    let Z := circleMap (0:ℂ) ‖z₀‖
    let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (y u)
    (deformedDysonCountMean t x (y u):ℂ)-
      ((N*(∫ s in y u..y e, f s):ℝ):ℂ) =
      (((2*Real.pi:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)*
        ∫ θ : ℝ in -Real.pi..Real.pi, (Z θ*I)*((F (Z θ))⁻¹*
          ∫ w : ℝ, let q := (u:ℂ)+(w:ℂ)*I; F q/(q-Z θ)^2) := by
  intro N t y z₀ Z F
  have hN : 0<N := criticalCount_pos m
  have ht : 0<t := inv_pos.mpr hN
  obtain ⟨hV,hMass⟩ := hGraph u ⟨ha.trans_le hu.1,hu.2⟩
  have hRe : z₀.re=u := by simp [z₀,Complex.add_re,Complex.mul_re]
  have hIm : z₀.im=v u := by simp [z₀,Complex.add_im,Complex.mul_im]
  have hz : z₀ ≠ 0 := by
    intro he
    rw [he,Complex.zero_im] at hIm
    exact hV.ne' hIm.symm
  let α := Complex.arg z₀
  let r := ‖z₀‖
  have hr : 0<r := norm_pos_iff.mpr hz
  have hZ : Z α=z₀ := by
    rw [show Z α=circleMap 0 r α from rfl,circleMap_zero]
    exact Complex.norm_mul_exp_arg_mul_I z₀
  have hα : α∈Ioo 0 Real.pi := by
    refine ⟨?_,Complex.arg_lt_pi_iff.2 (Or.inr (hIm.trans_ne hV.ne'))⟩
    have hle : 0≤α := Complex.arg_nonneg_iff.2 (hIm.symm ▸ hV.le)
    by_contra! hbad
    have hzero := le_antisymm hbad hle
    have he : Z α = (r:ℂ) := by simp [Z, hzero, r,circleMap_zero]
    rw [hZ] at he
    have hI := congrArg Complex.im he
    rw [hIm,Complex.ofReal_im] at hI
    exact hV.ne' hI
  have hInside (i : Fin (m+1)) : |x i| < r := by
    have hPos (j : Fin (m+1)) : 0<dysonDistanceSq (u-x j) (v u) := by
      unfold dysonDistanceSq
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hV)
    have hDen := (smallSupport_dysonDistanceSq_bounds hX hu₂ hPos hMass i).1
    by_contra! hbad
    have hNorm : ‖z₀-(x i:ℂ)‖ ≤ (1/50:ℝ) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs]
      change r+|x i|≤_
      linarith [hX i]
    have hEq : ‖z₀-(x i:ℂ)‖^2=dysonDistanceSq (u-x i) (v u) := by
      rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,
        Complex.sub_im,Complex.ofReal_im,sub_zero,hRe,hIm,dysonDistanceSq,pow_two,pow_two]
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
    rw [hEq] at hSq
    norm_num at hSq
    linarith only [hSq,hDen]
  have he := deformedDysonCountMean_eq_crossedContour ht hr
    (show r<r+1 by linarith) hx hInside hα (y u)
  dsimp only at he
  change (deformedDysonCountMean t x (y u):ℂ) =
    (((finiteDysonPhase t (y u) x (Z α)).im/Real.pi:ℝ):ℂ)+
    (((2*Real.pi:ℝ):ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹)*
      ∫ θ : ℝ in -Real.pi..Real.pi, (Z θ*I)*((F (Z θ))⁻¹*
        ∫ w : ℝ, let q := ((Z α).re:ℂ)+(w:ℂ)*I; F q/(q-Z θ)^2) at he
  rw [hZ,hRe] at he
  have hPrim := im_finiteDysonPhase_eq_heightGraph_upper_mass ht ha hle hxe hv hve
    (fun q hq => by
      obtain ⟨hP,hm⟩ := hGraph q hq
      exact ⟨hP,by rw [hm,show t⁻¹=N from inv_inv N]⟩) hf hF (Ico_subset_Icc_self hu)
  change (finiteDysonPhase t (y u) x z₀).im=(Real.pi/t)*(∫ s in y u..y e,f s) at hPrim
  have hMass' : (finiteDysonPhase t (y u) x z₀).im/Real.pi =
      N*(∫ s in y u..y e,f s) := by
    rw [hPrim,show Real.pi/t=Real.pi*N from by simp [t,div_eq_mul_inv] ]
    field_simp [Real.pi_ne_zero]
  rw [hMass'] at he
  linear_combination he

end
end AggarwalHuang
