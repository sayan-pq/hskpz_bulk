import AggarwalHuang.DysonMorseContourArcs

/-!
# Regularity of the actual local count kernel away from its single crossing
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem dysonMorse_inverse_ray_im_pos {u v : ℝ} (hv : 0 < v)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) {q : ℝ} (hq : q ∈ Icc (-v/1600) (v/1600)) :
    0 < (G.symm ((q:ℂ)*d)).im := by
  have hMem : (q:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one]
    exact abs_le.mpr ⟨by simpa only [neg_div] using hq.1,hq.2⟩)
  have hW := G.map_target hMem
  rw [hSrc] at hW
  have hDist : ‖G.symm ((q:ℂ)*d)-((u:ℂ)+(v:ℂ)*I)‖ < v/400 := by
    simpa only [dist_eq_norm] using Metric.mem_ball.mp hW
  have h := Complex.abs_im_le_norm (G.symm ((q:ℂ)*d)-((u:ℂ)+(v:ℂ)*I))
  simp only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_im,Complex.I_re,mul_one,zero_mul,zero_add] at h
  linarith only [(abs_le.mp h).1,hDist,hv]

theorem dysonMorse_orthogonal_rays_ne_off_origin {v : ℝ}
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hOrth : b=I*c)
    {p : ℝ × ℝ} (hp : p ∈ ((Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))))
    (hne : p ≠ (0,0)) : G.symm ((p.1:ℂ)*b) ≠ G.symm ((p.2:ℂ)*c) := by
  have hMem (q : ℝ) (d : ℂ) (hd : ‖d‖=1) (hq : q ∈ Icc (-v/1600) (v/1600)) :
      (q:ℂ)*d ∈ G.target := hTarget (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,mul_one]
    exact abs_le.mpr ⟨by simpa only [neg_div] using hq.1,hq.2⟩)
  have hcNe : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; norm_num)
  intro he
  have hCoord := congrArg (fun z : ℂ => G z) he
  change G (G.symm ((p.1:ℂ)*b)) = G (G.symm ((p.2:ℂ)*c)) at hCoord
  rw [G.right_inv (hMem p.1 b hb hp.1),G.right_inv (hMem p.2 c hc hp.2),hOrth] at hCoord
  have hEq : (p.1:ℂ)*I=(p.2:ℂ) := by
    apply mul_right_cancel₀ hcNe
    convert hCoord using 1
    ring
  have hq : p.1=0 := by simpa using congrArg Complex.im hEq
  have hr : p.2=0 := by simpa using (congrArg Complex.re hEq).symm
  exact hne (Prod.ext hq hr)

theorem continuousOn_weighted_entire_countKernel
    {S : Set (ℝ × ℝ)} {W Z Vw Vz : ℝ × ℝ → ℂ} {F : ℂ → ℂ}
    (hW : ContinuousOn W S) (hZ : ContinuousOn Z S)
    (hVw : ContinuousOn Vw S) (hVz : ContinuousOn Vz S) (hF : Differentiable ℂ F)
    (hFZ : ∀ p ∈ S,F (Z p) ≠ 0) (hPole : ∀ p ∈ S,W p ≠ Z p) :
    ContinuousOn (fun p => Vw p*Vz p*((F (Z p))⁻¹*deriv F (W p)/(W p-Z p))) S := by
  have hDerivF : Continuous (deriv F) :=
    continuousOn_univ.mp ((hF.differentiableOn.deriv isOpen_univ).continuousOn)
  exact (hVw.mul hVz).mul
    ((((hF.continuous.comp_continuousOn hZ).inv₀ hFZ).mul
      (hDerivF.comp_continuousOn hW)).div (hW.sub hZ)
      (fun p hp => sub_ne_zero.mpr (hPole p hp)))

theorem continuousOn_dysonMorseLocalCount_off_origin {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hOrth : b=I*c) :
    ContinuousOn (dysonMorseLocalCountIntegrand x t u v G b c)
      (((Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) \ {(0,0)}) := by
  let J := Icc (-v/1600) (v/1600)
  let S := (J ×ˢ J) \ {(0,0)}
  let δ := dysonMorseRayArc x ht hv hMass G hG hSrc hTarget b hb
  let γ := dysonMorseRayArc x ht hv hMass G hG hSrc hTarget c hc
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  have hW : ContinuousOn (fun p : ℝ × ℝ => δ.path p.1) S :=
    δ.continuousOn_path.comp continuous_fst.continuousOn (fun p hp => hp.1.1)
  have hZ : ContinuousOn (fun p : ℝ × ℝ => γ.path p.2) S :=
    γ.continuousOn_path.comp continuous_snd.continuousOn (fun p hp => hp.1.2)
  have hVw : ContinuousOn (fun p : ℝ × ℝ => δ.velocity p.1) S :=
    (continuousOn_dysonMorse_inverse_ray_velocity x ht hv hMass hSrc hTarget b hb).comp
      continuous_fst.continuousOn (fun p hp => hp.1.1)
  have hVz : ContinuousOn (fun p : ℝ × ℝ => γ.velocity p.2) S :=
    (continuousOn_dysonMorse_inverse_ray_velocity x ht hv hMass hSrc hTarget c hc).comp
      continuous_snd.continuousOn (fun p hp => hp.1.2)
  have hFZ (p : ℝ × ℝ) (hp : p ∈ S) : F (γ.path p.2) ≠ 0 := by
    have hPos := dysonMorse_inverse_ray_im_pos hv G hSrc hTarget c hc hp.1.2
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    exact hPos.ne' (by change (γ.path p.2).im=0; rw [he]; simp)
  have hPole (p : ℝ × ℝ) (hp : p ∈ S) : δ.path p.1 ≠ γ.path p.2 :=
    dysonMorse_orthogonal_rays_ne_off_origin G hTarget b c hb hc hOrth hp.1
      (by simpa only [mem_singleton_iff] using hp.2)
  have hRaw := continuousOn_weighted_entire_countKernel hW hZ hVw hVz
    (differentiable_gaussianInverseHeatIntegrand _ _ _) hFZ hPole
  exact hRaw.congr (fun p hp => dysonMorseLocalCountIntegrand_eq_actual x ht hv G hSrc hTarget b c hb hc hp.1)

theorem continuousOn_dysonMorseCrossLocalCount {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    ContinuousOn (dysonMorseCrossLocalCountIntegrand x t u v G b c)
      ((Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) := by
  let J := Icc (-v/1600) (v/1600)
  let S := J ×ˢ J
  let δ := dysonMorseRayArc x ht hv hMass G hG hSrc hTarget b hb
  let γ := dysonMorseRayArc x ht hv hMass G hG hSrc hTarget c hc
  let F := gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t (dysonGraphEdge t x u v)
  have hW : ContinuousOn (fun p : ℝ × ℝ => δ.path p.1) S :=
    δ.continuousOn_path.comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hZ : ContinuousOn (fun p : ℝ × ℝ => conj (γ.path p.2)) S :=
    Complex.continuous_conj.comp_continuousOn
      (γ.continuousOn_path.comp continuous_snd.continuousOn (fun p hp => hp.2))
  have hVw : ContinuousOn (fun p : ℝ × ℝ => δ.velocity p.1) S :=
    (continuousOn_dysonMorse_inverse_ray_velocity x ht hv hMass hSrc hTarget b hb).comp
      continuous_fst.continuousOn (fun p hp => hp.1)
  have hVz : ContinuousOn (fun p : ℝ × ℝ => conj (γ.velocity p.2)) S :=
    Complex.continuous_conj.comp_continuousOn
      ((continuousOn_dysonMorse_inverse_ray_velocity x ht hv hMass hSrc hTarget c hc).comp
        continuous_snd.continuousOn (fun p hp => hp.2))
  have hFZ (p : ℝ × ℝ) (hp : p ∈ S) : F (conj (γ.path p.2)) ≠ 0 := by
    have hPos := dysonMorse_inverse_ray_im_pos hv G hSrc hTarget c hc hp.2
    change 0 < (γ.path p.2).im at hPos
    apply gaussianInverseHeatIntegrand_ne_zero_of_not_start
    intro i he
    have him := congrArg Complex.im he
    change -(γ.path p.2).im=0 at him
    linarith only [hPos,him]
  have hPole (p : ℝ × ℝ) (hp : p ∈ S) : δ.path p.1 ≠ conj (γ.path p.2) := by
    have hPosW := dysonMorse_inverse_ray_im_pos hv G hSrc hTarget b hb hp.1
    have hPosZ := dysonMorse_inverse_ray_im_pos hv G hSrc hTarget c hc hp.2
    change 0 < (δ.path p.1).im at hPosW
    change 0 < (γ.path p.2).im at hPosZ
    intro he
    have him := congrArg Complex.im he
    change (δ.path p.1).im=-(γ.path p.2).im at him
    linarith only [hPosW,hPosZ,him]
  have hRaw := continuousOn_weighted_entire_countKernel hW hZ hVw hVz
    (differentiable_gaussianInverseHeatIntegrand _ _ _) hFZ hPole
  exact hRaw.congr (fun p hp => dysonMorseCrossLocalCountIntegrand_eq_actual x ht hv G hSrc hTarget b c hb hc hp)

end
end AggarwalHuang
