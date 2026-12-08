import AggarwalHuang.DysonSteepLocalMorseAgreement
import AggarwalHuang.DysonBandPhaseCriticalEndpoint

/-!
# Every upper small-phase point lies in the actual Morse chart

A global steep lift through the point has the proved saddle endpoint.
Local quadratic classification and uniqueness of phase lifts extend
its Morse agreement to the entire explicit chart phase interval.
-/
namespace AggarwalHuang
open Set Filter Complex
open scoped Topology
noncomputable section

theorem dyson_steep_phase_lift_eq_morse_on_chart_of_near {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ Q₀ : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (d : ℂ) (hd : ‖d‖=1) (hσ : σ ≠ 0)
    (hDirection : dysonSaddleHessian x u v*d^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ))
    (W : C(Ioi (0:ℝ),ℂ))
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ)*(σ:ℂ))
    (hQ₀ : 0 < Q₀)
    (hNear : ∀ q : Ioi (0:ℝ),q.val < Q₀ → W q=dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q.val) :
    ∀ q : Ioi (0:ℝ),q.val < ‖dysonSaddleHessian x u v‖*(v/1600)^2/2 →
      W q=dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖ q.val := by
  let P := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let s := stieltjesSpectralPoint u v
  let Q := ‖dysonSaddleHessian x u v‖*(v/1600)^2/2
  let ray := dysonPhaseMorseRay G d ‖dysonSaddleHessian x u v‖
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  let J := Ioo 0 Q
  haveI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo (0:ℝ) Q).isPreconnected
  have hRayCont : ContinuousOn ray (Icc 0 Q) := continuousOn_dysonPhaseMorseRay hv hH G hTarget d hd
  let L : C(J,ℂ) := ⟨fun q => ray q.val,hRayCont.comp_continuous continuous_subtype_val
    (fun q => ⟨q.prop.1.le,q.prop.2.le⟩)⟩
  let Z : C(J,ℂ) := ⟨fun q => W ⟨q.val,q.prop.1⟩,W.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hRayPhase (q : J) : P (ray q.val)=P s+(q.val:ℂ)*(σ:ℂ) := by
    have h := dysonPhaseMorseRay_phase x ht hv hMass hG hSrc hTarget d hd hDirection q.prop.1.le q.prop.2.le
    change P (ray q.val)-P s=(σ*q.val:ℝ) at h
    push_cast at h
    linear_combination h
  let q₀ := min Q Q₀/2
  have hq₀ : 0 < q₀ := by dsimp only [q₀]; exact div_pos (lt_min hQ hQ₀) (by norm_num)
  have hq₀Q : q₀ < Q := by
    have h := min_le_left Q Q₀
    dsimp only [q₀]
    linarith only [h,hQ]
  have hq₀Q₀ : q₀ < Q₀ := by
    have h := min_le_right Q Q₀
    dsimp only [q₀]
    linarith only [h,hQ₀]
  have hEq : L=Z := by
    apply finiteDysonPhase_lift_unique x ht hv hMass L Z
      (fun q => dysonPhaseMorseRay_upper x hv hSrc hTarget d hd q.prop.1.le q.prop.2.le)
      (fun q => dysonPhaseMorseRay_ne_saddle x ht hv hMass hG hSrc hTarget d hd hσ hDirection
        q.prop.1 q.prop.2.le)
      (fun q => (hRayPhase q).trans (hPhase ⟨q.val,q.prop.1⟩).symm) ⟨q₀,hq₀,hq₀Q⟩
    exact (hNear ⟨q₀,hq₀⟩ hq₀Q₀).symm
  intro q hq
  exact (congrFun (congrArg (fun F : C(J,ℂ) => (F : J → ℂ)) hEq) ⟨q.val,q.prop,hq⟩).symm

/-- Membership in the actual chart follows from the genuine small
signed phase displacement, including the critical phase itself. -/
theorem dyson_band_small_phase_point_mem_morse_source {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v σ q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    (hσ : σ=1 ∨ σ= -1) {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (hq : 0 ≤ q) (hSmall : q < ‖dysonSaddleHessian x u v‖*(v/1600)^2/2)
    {w : ℂ} (hw : 0 < w.im)
    (hPhase : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q:ℂ)*(σ:ℂ)) :
    w ∈ G.source := by
  by_cases hq0 : q=0
  · have hAt : finiteDysonPhase t (dysonGraphEdge t x u v) x w=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v) := by
      simpa only [hq0,Complex.ofReal_zero,zero_mul,add_zero] using hPhase
    rw [eq_dysonSaddle_of_upper_band_criticalPhase x ht hv hMass k hBand hw hAt,hSrc]
    change stieltjesSpectralPoint u v ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400)
    exact Metric.mem_ball_self (by positivity)
  have hqPos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  obtain ⟨b,c,hb,hc,hDes,hAsc,-⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  have hD : ∃ d : ℂ,‖d‖=1 ∧
      dysonSaddleHessian x u v*d^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
    rcases hσ with h|h
    · exact ⟨c,hc,by simpa only [h,one_mul] using hAsc⟩
    · exact ⟨b,hb,by simpa only [h,neg_one_mul,Complex.ofReal_neg] using hDes⟩
  obtain ⟨d,hd,hDirection⟩ := hD
  obtain ⟨W,hBase,hUpper,hWP,-⟩ := exists_dyson_band_global_steep_branch x ht hv hMass k hBand hσ hqPos hw hPhase
  have hEnd := dyson_band_affine_phase_lift_saddle_endpoint x ht hv hMass k hBand σ W hUpper hWP
  obtain ⟨Q₀,hQ₀,hNear⟩ := exists_dyson_steep_local_morse_agreement x ht hv hMass hG hSrc hTarget d hd
    hDirection W hWP hEnd
  have hσNe : σ ≠ 0 := by rcases hσ with rfl|rfl <;> norm_num
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  rcases hNear with hNear|hNear
  · have hAt := dyson_steep_phase_lift_eq_morse_on_chart_of_near x ht hv hMass hG hSrc hTarget
      d hd hσNe hDirection W hWP hQ₀ hNear ⟨q,hqPos⟩ hSmall
    rw [hBase] at hAt
    rw [hAt]
    exact G.map_target (dysonPhaseMorseRay_argument_mem hv hH hq hSmall.le G hTarget d hd)
  · have hNegNorm : ‖-d‖=1 := by simpa only [norm_neg] using hd
    have hNegDirection : dysonSaddleHessian x u v*(-d)^2=((σ*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
      simpa only [neg_sq] using hDirection
    have hAt := dyson_steep_phase_lift_eq_morse_on_chart_of_near x ht hv hMass hG hSrc hTarget
      (-d) hNegNorm hσNe hNegDirection W hWP hQ₀ hNear ⟨q,hqPos⟩ hSmall
    rw [hBase] at hAt
    rw [hAt]
    exact G.map_target (dysonPhaseMorseRay_argument_mem hv hH hq hSmall.le G hTarget (-d) hNegNorm)

end
end AggarwalHuang
