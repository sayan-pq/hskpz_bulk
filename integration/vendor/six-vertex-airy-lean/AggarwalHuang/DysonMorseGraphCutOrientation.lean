import AggarwalHuang.DysonMorseRealAxisCoordinate
import AggarwalHuang.DysonMorseInverseBounds
import AggarwalHuang.DysonMorseNativeCoordinate
import AggarwalHuang.DysonRadialMorseArmTransfer
import AggarwalHuang.DysonSmallPhaseAscentDisplacement

/-! # The orientation of an actual Morse ascent relative to a descent graph -/
namespace AggarwalHuang
open Set Complex
noncomputable section
set_option maxHeartbeats 1200000

theorem norm_dysonMorseCoordinate_pair_linear_error_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {w z : ℂ}
    (hw : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400)) :
    ‖dysonSaddleMorseCoordinate x t u v z-dysonSaddleMorseCoordinate x t u v w-(z-w)‖ ≤
      (1/8:ℝ)*‖z-w‖ := by
  let s := stieltjesSpectralPoint u v
  let C := dysonSaddleMorseCoordinate x t u v
  let R : ℂ → ℂ := fun q => C q-(q-s)
  have hD (q : ℂ) (hq : q ∈ Metric.ball s (v/400)) : HasDerivAt R (deriv C q-1) q := by
    have hLarge : q ∈ Metric.ball s (v/100) := by
      rw [Metric.mem_ball,dist_eq_norm] at hq ⊢;linarith only [hq,hv]
    have hC := ((dysonSaddleMorseCoordinate_properties x ht hv hMass).1.differentiableAt
      (Metric.isOpen_ball.mem_nhds hLarge)).hasDerivAt
    exact hC.sub ((hasDerivAt_id q).sub_const s)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq => (hD q hq).hasDerivWithinAt)
    (fun q hq => norm_deriv_dysonSaddleMorseCoordinate_sub_one_le x ht hv hMass hq)
    (convex_ball s (v/400)) hw hz
  convert h using 1
  congr 1
  dsimp only [R];ring

theorem re_eq_zero_of_complex_sq_eq_nonpos {z : ℂ} {a : ℝ}
    (ha : a ≤ 0) (hSq : z^2=(a:ℂ)) : z.re=0 := by
  have hRe := congrArg Complex.re hSq
  have hIm := congrArg Complex.im hSq
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hRe hIm
  have hProd : z.re*z.im=0 := by nlinarith only [hIm]
  rcases mul_eq_zero.mp hProd with hR|hI
  · exact hR
  · rw [hI] at hRe
    nlinarith only [hRe,ha,sq_nonneg z.re]

theorem dysonMorseCoordinate_descent_real_projection_eq_zero {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) {c w : ℂ} (hc : ‖c‖=1)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hw : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hIm : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hRe : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re) :
    (dysonSaddleMorseCoordinate x t u v w/c).re=0 := by
  let q := (finiteDysonPhase t (dysonGraphEdge t x u v) x w-
    finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re
  have hq : q ≤ 0 := by dsimp only [q];rw [Complex.sub_re];linarith only [hRe]
  have hLarge : w ∈ Metric.ball (stieltjesSpectralPoint u v) (v/100) := by
    rw [Metric.mem_ball,dist_eq_norm] at hw ⊢;linarith only [hw,hv]
  have hPhase := (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.2.1 w hLarge
  have hValue : dysonSaddleHessian x u v*(dysonSaddleMorseCoordinate x t u v w)^2/2=(q:ℂ) := by
    rw [←hPhase]
    apply Complex.ext
    · rfl
    · change (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im-
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im=0
      rw [hIm,sub_self]
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hcNe : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
  have hSq := complex_quadratic_axis_coordinate_sq (σ:=1) (by norm_num) hH hcNe
    (by simpa only [one_mul] using hDirection) (by simpa only [one_mul] using hValue)
  exact re_eq_zero_of_complex_sq_eq_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hq]) hH.le) hSq

theorem pos_iff_pos_of_axis_eighth_error {p D c : ℝ} (hc : (1/2:ℝ) ≤ c)
    (hErr : |p-D*c| ≤ |D|/8) : 0 < p ↔ 0 < D := by
  constructor
  · intro hp
    by_contra hD
    have hD0 : D ≤ 0 := le_of_not_gt hD
    rw [abs_of_nonpos hD0] at hErr
    have h := (abs_le.mp hErr).2
    have hProd := mul_nonpos_of_nonpos_of_nonneg hD0 (show 0 ≤ c-1/2 by linarith only [hc])
    nlinarith only [h,hProd,hp,hD0]
  · intro hD
    rw [abs_of_pos hD] at hErr
    have h := (abs_le.mp hErr).1
    have hProd := mul_nonneg hD.le (show 0 ≤ c-1/2 by linarith only [hc])
    nlinarith only [h,hProd,hD]

theorem morse_axis_cut_sign {w z Cw Cz c : ℂ} {p : ℝ}
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re) (hIm : z.im=w.im)
    (hCz : Cz=(p:ℂ)*c) (hCw : (Cw/c).re=0)
    (hErr : ‖Cz-Cw-(z-w)‖ ≤ (1/8:ℝ)*‖z-w‖) :
    w.re < z.re ↔ 0 < p := by
  let D := z.re-w.re
  have hReal : z-w=(D:ℂ) := by apply Complex.ext <;> simp [D,hIm]
  have hcNe : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];norm_num)
  have hNormSq : Complex.normSq c=1 := by rw [←Complex.sq_norm,hc];norm_num
  have hCzDiv : Cz/c=(p:ℂ) := by rw [hCz];field_simp
  have hRe := (Complex.abs_re_le_norm ((Cz-Cw-(z-w))/c)).trans
    (by simpa only [norm_div,hc,div_one] using hErr)
  rw [hReal,norm_real,Real.norm_eq_abs] at hRe
  have hDivRe : ((D:ℂ)/c).re=D*c.re := by
    simp only [Complex.div_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hNormSq,div_one]
  simp only [sub_div,Complex.sub_re,hCzDiv,Complex.ofReal_re,hCw,hDivRe,sub_zero] at hRe
  have hAbs : |p-D*c.re| ≤ |D|/8 := by linarith only [hRe]
  have h := pos_iff_pos_of_axis_eighth_error hcRe hAbs
  simpa only [D,sub_pos] using h.symm

theorem dysonMorseRay_graph_cut_orientation_local {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v p : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    {c w : ℂ} (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hArg : (p:ℂ)*c ∈ G.target) (hw : w ∈ G.source)
    (hImMatch : (dysonMorseRay G c p).im=w.im)
    (hIm : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).im=
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im)
    (hRe : (finiteDysonPhase t (dysonGraphEdge t x u v) x w).re ≤
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re) :
    w.re < (dysonMorseRay G c p).re ↔ 0 < p := by
  have hz : dysonMorseRay G c p ∈ G.source := G.map_target hArg
  have hCz : dysonSaddleMorseCoordinate x t u v (dysonMorseRay G c p)=(p:ℂ)*c := by
    rw [←hG];exact G.right_inv hArg
  have hW := dysonMorseCoordinate_descent_real_projection_eq_zero x ht hv hMass hc hDirection
    (hSrc ▸ hw) hIm hRe
  exact morse_axis_cut_sign hc hcRe hImMatch hCz hW
    (norm_dysonMorseCoordinate_pair_linear_error_le x ht hv hMass (hSrc ▸ hw) (hSrc ▸ hz))

theorem dyson_band_radial_arm_morse_coordinate_oriented {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v ρ Q α : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {c : ℂ}
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hρ : 0 ≤ ρ) (hρMax : ρ ≤ v/6400) (hQ : 0 < Q)
    (hBudget : Q ≤ ‖dysonSaddleHessian x u v‖*ρ^2/2) (hα : α=1 ∨ α= -1)
    (γ : VerticalGraph) (hγSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hγPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hOwnCut : ∀ r,(γ.path (S r).im).re < (S r).re ↔ 0 < r) :
    ∀ r : ℝ,0 < r → ‖dysonSaddleHessian x u v‖*r^2/2 ≤ Q →
      S (α*r)=dysonMorseRay G c (α*r) := by
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  obtain ⟨ε,hε,hArm⟩ := exists_dyson_band_radial_arm_morse_coordinate x ht hv hMass k hBand
    hG hSrc hTarget hH hDirection (by rw [hc];norm_num) hρ hρMax hQ hBudget hα S hS hUpper hPhase
  have hs : stieltjesSpectralPoint u v ∈ G.source := by rw [hSrc];exact Metric.mem_ball_self (by positivity)
  have hSAt : ContinuousAt (fun r : ℝ => S (α*r)) 0 := hS.continuousAt.comp (continuous_const.mul continuous_id).continuousAt
  have hSAt' : Filter.Tendsto (fun r : ℝ => S (α*r)) (nhds 0) (nhds (stieltjesSpectralPoint u v)) := by
    simpa only [mul_zero,hZero] using hSAt.tendsto
  have hWAt : Filter.Tendsto (fun r : ℝ => γ.path (S (α*r)).im) (nhds 0) (nhds (stieltjesSpectralPoint u v)) := by
    have h := γ.continuous_path.continuousAt.tendsto.comp (Complex.continuous_im.continuousAt.tendsto.comp hSAt')
    simpa only [stieltjesSpectralPoint_im,hγSaddle,Function.comp_def] using h
  have hSN : ∀ᶠ r : ℝ in nhds 0,S (α*r) ∈ G.source := hSAt'.eventually (G.open_source.eventually_mem hs)
  have hWN : ∀ᶠ r : ℝ in nhds 0,γ.path (S (α*r)).im ∈ G.source := hWAt.eventually (G.open_source.eventually_mem hs)
  have hPCont : ContinuousAt (fun r : ℝ => ‖dysonSaddleHessian x u v‖*r^2/2) 0 := by fun_prop
  have hPN : ∀ᶠ r : ℝ in nhds 0,‖dysonSaddleHessian x u v‖*r^2/2 < Q :=
    hPCont.eventually (Iio_mem_nhds (by simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,zero_div] using hQ))
  have hRN : ∀ᶠ r : ℝ in nhds 0,r < v/1600 := Iio_mem_nhds (by positivity)
  have hAll : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0),
      S (α*r) ∈ G.source ∧ γ.path (S (α*r)).im ∈ G.source ∧
      ‖dysonSaddleHessian x u v‖*r^2/2 < Q ∧ r < v/1600 ∧ 0 < r := by
    filter_upwards [hSN.filter_mono nhdsWithin_le_nhds,hWN.filter_mono nhdsWithin_le_nhds,
      hPN.filter_mono nhdsWithin_le_nhds,hRN.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hS hW hP hR hr
    exact ⟨hS,hW,hP,hR,hr⟩
  obtain ⟨r,hrS,hrW,hrP,hrR,hrPos⟩ := hAll.exists
  have hBind := hArm r hrPos hrP.le
  rw [hc,div_one] at hBind
  have hεAbs : |ε|=1 := by rcases hε with h|h <;> rw [h] <;> norm_num
  have hArg : ((ε*r:ℝ):ℂ)*c ∈ G.target := by
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,hεAbs,hc,one_mul,mul_one,abs_of_pos hrPos]
    exact hrR.le
  have hMatch : (dysonMorseRay G c (ε*r)).im=(γ.path (S (α*r)).im).im := by rw [←hBind,γ.im_path]
  have hGData := hγPhase (S (α*r)).im (hUpper _)
  have hLocal := dysonMorseRay_graph_cut_orientation_local x ht hv hMass hG hSrc hc hcRe hDirection
    hArg hrW hMatch hGData.1 hGData.2
  rw [←hBind] at hLocal
  have hSigns : 0 < ε*r ↔ 0 < α*r := hLocal.symm.trans (hOwnCut (α*r))
  have hEqual : ε=α := by
    rcases hε with hε|hε <;> rcases hα with hα|hα
    · rw [hε,hα]
    · exfalso;rw [hε,hα,one_mul,neg_one_mul] at hSigns; have h := hSigns.mp hrPos;linarith only [h,hrPos]
    · exfalso;rw [hε,hα,one_mul,neg_one_mul] at hSigns; have h := hSigns.mpr hrPos;linarith only [h,hrPos]
    · rw [hε,hα]
  intro r hr hSmall
  have h := hArm r hr hSmall
  simpa only [hEqual,hc,div_one] using h

theorem dyson_band_radial_morse_coordinate_oriented {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v ρ Q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {c : ℂ}
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hρ : 0 ≤ ρ) (hρMax : ρ ≤ v/6400) (hQ : 0 < Q)
    (hBudget : Q ≤ ‖dysonSaddleHessian x u v‖*ρ^2/2)
    (γ : VerticalGraph) (hγSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hγPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hOwnCut : ∀ r,(γ.path (S r).im).re < (S r).re ↔ 0 < r) :
    ∀ r : ℝ,‖dysonSaddleHessian x u v‖*r^2/2 ≤ Q → S r=dysonMorseRay G c r := by
  intro r hSmall
  rcases lt_trichotomy 0 r with hr|hr|hr
  · have h := dyson_band_radial_arm_morse_coordinate_oriented x ht hv hMass k hBand hG hSrc hTarget
      hc hcRe hDirection hρ hρMax hQ hBudget (Or.inl rfl) γ hγSaddle hγPhase S hS hZero hUpper hPhase hOwnCut r hr hSmall
    simpa only [one_mul] using h
  · subst r
    have hs : stieltjesSpectralPoint u v ∈ G.source := by rw [hSrc];exact Metric.mem_ball_self (by positivity)
    have hC0 : G (stieltjesSpectralPoint u v)=0 := by rw [hG];exact (dysonSaddleMorseCoordinate_properties x ht hv hMass).2.1
    rw [hZero]
    dsimp only [dysonMorseRay]
    rw [Complex.ofReal_zero,zero_mul,←hC0,G.left_inv hs]
  · have hNeg : 0 < -r := neg_pos.mpr hr
    have hSmall' : ‖dysonSaddleHessian x u v‖*(-r)^2/2 ≤ Q := by simpa only [neg_sq] using hSmall
    have h := dyson_band_radial_arm_morse_coordinate_oriented x ht hv hMass k hBand hG hSrc hTarget
      hc hcRe hDirection hρ hρMax hQ hBudget (Or.inr rfl) γ hγSaddle hγPhase S hS hZero hUpper hPhase hOwnCut (-r) hNeg hSmall'
    simpa only [neg_one_mul,neg_neg] using h

theorem dysonMorseRay_oriented_real_displacement {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v p : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    {c : ℂ} (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hArg : (p:ℂ)*c ∈ G.target) :
    (0 ≤ p → u+p/4 ≤ (dysonMorseRay G c p).re) ∧
      (p ≤ 0 → (dysonMorseRay G c p).re ≤ u+p/4) := by
  let z := dysonMorseRay G c p
  have hz : z ∈ Metric.ball (stieltjesSpectralPoint u v) (v/400) := hSrc ▸ G.map_target hArg
  have hCz : dysonSaddleMorseCoordinate x t u v z=(p:ℂ)*c := by rw [←hG];exact G.right_inv hArg
  have hErr := norm_dysonMorse_inverse_linear_error_le x ht hv hMass hz
  rw [hCz,norm_mul,Complex.norm_real,Real.norm_eq_abs,hc,mul_one] at hErr
  have hRe := (Complex.abs_re_le_norm ((z-stieltjesSpectralPoint u v)-(p:ℂ)*c)).trans hErr
  simp only [Complex.sub_re,stieltjesSpectralPoint_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero] at hRe
  constructor
  · intro hp
    rw [abs_of_nonneg hp] at hRe
    have h := (abs_le.mp hRe).1
    have hMult := mul_le_mul_of_nonneg_left hcRe hp
    change u+p/4 ≤ z.re
    nlinarith only [h,hMult]
  · intro hp
    rw [abs_of_nonpos hp] at hRe
    have h := (abs_le.mp hRe).2
    have hMult := mul_le_mul_of_nonpos_left hcRe hp
    change z.re ≤ u+p/4
    nlinarith only [h,hMult]

theorem dyson_band_radial_real_displacement_on_core {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v ρ Q : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    {G : OpenPartialHomeomorph ℂ ℂ}
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target) {c : ℂ}
    (hc : ‖c‖=1) (hcRe : (1/2:ℝ) ≤ c.re)
    (hDirection : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    (hρ : 0 ≤ ρ) (hρMax : ρ ≤ v/6400) (hQ : 0 < Q)
    (hBudget : Q ≤ ‖dysonSaddleHessian x u v‖*ρ^2/2)
    (γ : VerticalGraph) (hγSaddle : γ.path v=stieltjesSpectralPoint u v)
    (hγPhase : ∀ y,0 < y →
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).im=
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im ∧
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (γ.path y)).re ≤
        (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).re)
    (S : ℝ → ℂ) (hS : Continuous S) (hZero : S 0=stieltjesSpectralPoint u v)
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (hOwnCut : ∀ r,(γ.path (S r).im).re < (S r).re ↔ 0 < r) :
    ∀ r : ℝ,‖dysonSaddleHessian x u v‖*r^2/2 ≤ Q →
      (0 ≤ r → u+r/4 ≤ (S r).re) ∧ (r ≤ 0 → (S r).re ≤ u+r/4) := by
  intro r hSmall
  have hEq := dyson_band_radial_morse_coordinate_oriented x ht hv hMass k hBand hG hSrc hTarget
    hc hcRe hDirection hρ hρMax hQ hBudget γ hγSaddle hγPhase S hS hZero hUpper hPhase hOwnCut r hSmall
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hNorm : ‖dysonSaddleHessian x u v‖*‖c‖^2=‖dysonSaddleHessian x u v‖ := by rw [hc];ring
  have hRange := radial_morse_scaled_parameter_mem_Icc hH hH hNorm hρ (hSmall.trans hBudget) (Or.inl rfl)
  simp only [one_mul,hc,div_one] at hRange
  have hArg : (r:ℂ)*c ∈ G.target := by
    apply hTarget
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hc,mul_one]
    have hAbs : |r| ≤ ρ := abs_le.mpr hRange
    exact hAbs.trans (by linarith only [hρMax,hv])
  rw [hEq]
  exact dysonMorseRay_oriented_real_displacement x ht hv hMass hG hSrc hc hcRe hArg

end
end AggarwalHuang
