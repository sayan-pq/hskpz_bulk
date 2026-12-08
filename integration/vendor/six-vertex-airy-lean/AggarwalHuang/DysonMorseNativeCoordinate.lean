import AggarwalHuang.DysonMorseRealAxisCoordinate
import AggarwalHuang.HeightGraphRealCoordinate
import AggarwalHuang.DysonMorseRayRegularityBounds

/-!
# Actual native coordinates in the common physical Morse box

The coordinate is the real part of the genuine forward chart divided
by the chosen direction. Actual phase data give its exact inverse-ray
representation and range. Forward differentiation supplies the native
Jacobian and height inversion upgrades right derivatives where needed.
-/
namespace AggarwalHuang
open Set Complex Filter
open scoped Topology
noncomputable section

def dysonMorseNativeCoordinate {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ) (d : ℂ) (W : ℝ → ℂ) (y : ℝ) : ℝ :=
  dysonMorseRealAxisCoordinate x t u v d (W y)

theorem hasDerivAt_dysonMorseNativeCoordinate {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v y : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {d V : ℂ} {W : ℝ → ℂ}
    (hW : HasDerivAt W V y)
    (hw : W y ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) :
    HasDerivAt (dysonMorseNativeCoordinate x t u v d W)
      ((V*deriv (dysonSaddleMorseCoordinate x t u v) (W y)/d).re) y := by
  have hw' : W y ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm] at hw ⊢
    linarith only [hw,hv]
  have hC := ((dysonSaddleMorseCoordinate_properties x ht hv hMass).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hw')).hasDerivAt
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y ((hC.scomp y hW).div_const d)
  unfold dysonMorseNativeCoordinate dysonMorseRealAxisCoordinate
  simpa only [Function.comp_def,Complex.reCLM_apply,smul_eq_mul] using h

theorem hasDerivWithinAt_dysonMorseNativeCoordinate_right {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v y : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {d V : ℂ} {W : ℝ → ℂ}
    (hW : HasDerivWithinAt W V (Ioi y) y)
    (hw : W y ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) :
    HasDerivWithinAt (dysonMorseNativeCoordinate x t u v d W)
      ((V*deriv (dysonSaddleMorseCoordinate x t u v) (W y)/d).re) (Ioi y) y := by
  have hw' : W y ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm] at hw ⊢
    linarith only [hw,hv]
  have hC := ((dysonSaddleMorseCoordinate_properties x ht hv hMass).1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hw')).hasDerivAt
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt y
    ((hC.scomp_hasDerivWithinAt y hW).div_const d)
  unfold dysonMorseNativeCoordinate dysonMorseRealAxisCoordinate
  simpa only [Function.comp_def,Complex.reCLM_apply,smul_eq_mul] using h

theorem hasDerivAt_dysonMorseRay_on_target {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v p : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400)) (d : ℂ)
    (hArg : (p:ℂ)*d ∈ G.target) :
    HasDerivAt (dysonMorseRay G d) (deriv (dysonMorseRay G d) p) p := by
  have hInv := (dysonSaddleMorse_inverse_derivative_bound x ht hv hMass hG hSrc hArg).1
  have hD := hInv.scomp p (((hasDerivAt_id p).ofReal_comp).mul_const d)
  have hDiff : DifferentiableAt ℝ (dysonMorseRay G d) p := by
    unfold dysonMorseRay
    simpa only [Function.comp_def,id_eq] using hD.differentiableAt
  exact hDiff.hasDerivAt

theorem dyson_band_native_real_coordinate_basic {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ K ρ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) (hσ : σ=1 ∨ σ= -1)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {d : ℂ}
    (hK : 0 < K) (hDirection : dysonSaddleHessian x u v*d^2=((σ*K:ℝ):ℂ))
    (hd : ‖d‖ ≤ 8/7) (hρ : 0 ≤ ρ) (hρMax : ρ ≤ v/6400)
    {S : Set ℝ} (W : ℝ → ℂ) (hW : ContinuousOn W S) (q : ℝ → ℝ)
    (hUpper : ∀ y ∈ S,0 < (W y).im) (hq : ∀ y ∈ S,0 ≤ q y)
    (hqMax : ∀ y ∈ S,q y ≤ K*ρ^2/2)
    (hPhase : ∀ y ∈ S,finiteDysonPhase t (dysonGraphEdge t x u v) x (W y)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q y:ℂ)*(σ:ℂ)) :
    let Q := dysonMorseNativeCoordinate x t u v d W
    ContinuousOn Q S ∧ MapsTo Q S (Icc (-ρ) ρ) ∧
      (∀ y ∈ S,W y=dysonMorseRay G d (Q y)) ∧ (∀ y ∈ S,W y ∈ G.source) ∧
      ∀ y ∈ S,(Q y:ℂ)*d ∈ G.target := by
  intro Q
  have hPoint (y : ℝ) (hy : y ∈ S) := dyson_band_small_phase_real_coordinate_data_of_radius x ht hv hMass
    k hBand hσ hG hSrc hTarget hK hDirection hd hρ hρMax (hq y hy) (hqMax y hy) (hUpper y hy) (hPhase y hy)
  have hMem (y : ℝ) (hy : y ∈ S) : W y ∈ G.source := (hPoint y hy).2.1
  have hBig (y : ℝ) (hy : y ∈ S) : W y ∈ Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/100) := by
    have h := hMem y hy
    rw [hSrc,Metric.mem_ball,dist_eq_norm] at h
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [h,hv]
  have hCont : ContinuousOn Q S := Complex.continuous_re.comp_continuousOn
    ((((dysonSaddleMorseCoordinate_properties x ht hv hMass).1.continuousOn.comp hW hBig).div_const d))
  have hMap : MapsTo Q S (Icc (-ρ) ρ) := by
    intro y hy
    exact abs_le.mp (hPoint y hy).2.2.2.2.2
  refine ⟨hCont,hMap,?_,hMem,?_⟩
  · intro y hy
    exact (hPoint y hy).2.2.2.1
  · intro y hy
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := mul_le_mul ((abs_le.mpr (hMap hy)) : |Q y| ≤ ρ) hd (norm_nonneg d) hρ
    have hLast : ρ*(8/7:ℝ) ≤ v/1600 := by nlinarith only [hρMax,hv]
    exact h.trans hLast

end
end AggarwalHuang
