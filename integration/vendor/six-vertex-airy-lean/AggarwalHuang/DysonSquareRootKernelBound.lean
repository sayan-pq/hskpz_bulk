import AggarwalHuang.DysonSquareRootKernelLimit

/-!
# An integrable row bound for the centered Dyson edge kernel
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set SixVertexJams.Airy
open scoped Topology ComplexConjugate

noncomputable section

theorem eventually_dysonScaledCenteredKernel_bound
    {m : ℕ → ℕ} {η : ℕ → ℝ} {x : ∀ j, Fin (m j + 1) → ℝ}
    (hm : Tendsto m atTop atTop) (hη : Tendsto η atTop (𝓝 0))
    (hx : ∀ j, HasSquareRootDysonEmpirical (η j) (x j)) (hxMono : ∀ j, StrictMono (x j))
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hRoot : squareRootDysonReciprocalMoment a 2 = t⁻¹)
    (b : ℕ → ℝ)
    (hSaddle : ∀ j, (∀ i, x j i / criticalCount (m j) < b j) ∧
      finiteDysonReciprocalMoment (fun i => x j i / criticalCount (m j)) (b j) 2 =
        criticalCount (m j) / t)
    (lower : ℝ) :
    ∃ D ≥ 0, ∀ᶠ j in atTop, ∀ u v : ℝ, lower ≤ v →
      let N := criticalCount (m j)
      let T := t/N
      let h := dysonSaddleStep (m j)
      let z (i : Fin (m j+1)) := x j i/N
      let E := b j+T*finiteDysonReciprocalMoment z (b j) 1
      ‖dysonScaledCenteredKernel z T (b j) E h u v‖ ≤ D*Real.exp (-u) := by
  let N (j : ℕ) := criticalCount (m j)
  let T (j : ℕ) := t/N j
  let h (j : ℕ) := dysonSaddleStep (m j)
  let z (j : ℕ) (i : Fin (m j+1)) := x j i/N j
  let E (j : ℕ) := b j+T j*finiteDysonReciprocalMoment (z j) (b j) 1
  let A := squareRootDysonReciprocalMoment a 3
  let A₀ := A/2
  have hA : 0 < A := squareRootDysonReciprocalMoment_pos ha 3
  have hA₀ : 0 < A₀ := half_pos hA
  have hB := tendsto_finiteDysonSaddle hη hx ht ha hRoot b hSaddle
  have hh (j : ℕ) : 0 < h j := dysonSaddleStep_pos _
  have hT (j : ℕ) : 0 < T j := div_pos ht (criticalCount_pos _)
  obtain ⟨C,c,hc,hOuter⟩ := eventually_dysonOuterPhase_gaussian hm hη hx ht ha hB
    (fun j => (hSaddle j).2)
  obtain ⟨r,hr,d,hd,W,_,L,_,hSmall,hGeo⟩ :=
    eventually_nonempty_dysonSteepContourData hη hx ht ha hB hSaddle
  have hMoment : ∀ᶠ j in atTop, A₀ ≤ finiteDysonReciprocalMoment (z j) (b j) 3 / N j :=
    ((tendsto_finiteDysonReciprocalMoment_at_saddle hη hx ha hB (k := 3) (by decide)).eventually
      (Ioi_mem_nhds (show A₀ < A by dsimp only [A₀]; linarith))).mono fun _ hj => hj.le
  have hScale : ∀ᶠ j in atTop, |lower| * W * h j^2 ≤ A₀*r^3 := by
    have hLim : Tendsto (fun j => |lower| * W * h j^2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
        ((tendsto_dysonSaddleStep hm).pow 2).const_mul (|lower| * W)
    exact (hLim.eventually_lt_const (mul_pos hA₀ (pow_pos hr 3))).mono fun _ hj => hj.le
  have hRemSmall : ∀ᶠ j in atTop, (2*L)*(Real.exp (-(A₀*r^3)*N j)/h j) ≤ 1 := by
    have hLim : Tendsto (fun j => (2*L)*(Real.exp (-(A₀*r^3)*N j)/h j)) atTop (𝓝 0) := by
      simpa only [N,h,mul_zero] using
        (tendsto_dysonFarArcPrefactor_zero hm (mul_pos hA₀ (pow_pos hr 3))).const_mul (2*L)
    exact (hLim.eventually_lt_const zero_lt_one).mono fun _ hj => hj.le
  let M := 2*∫ s in Ioi (0:ℝ), Real.exp (-A₀*s^3+|lower| * s)
  let H (τ : ℝ) := Real.exp (-c*τ^2)
  let K : ℂ := (2*Real.pi:ℂ)⁻¹*(2*Real.pi*I:ℂ)⁻¹
  let D := ‖K‖*((2*M+1)*Real.exp C)*(∫ τ, H τ)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (integral_nonneg fun _ => Real.exp_nonneg _)
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => Real.exp_nonneg _)
  refine ⟨D,hD,?_⟩
  filter_upwards [hOuter,hGeo,hMoment,hScale,hRemSmall] with j hjOuter hjGeo hjMoment hjScale hjSmall
  intro u v hv
  change ‖dysonScaledCenteredKernel (z j) (T j) (b j) (E j) (h j) u v‖ ≤ _
  let G := hjGeo.some
  let B := airyUpperRaySlope
  let Φ (y : ℝ) := dysonCenteredPhase (z j) (T j) (E j+T j/h j*y) (b j) (h j)
  let U (τ : ℝ) : ℂ := 1+I*(τ:ℂ)
  let P (τ : ℝ) := dysonLocalRayIntegral r (h j) (Φ v) B (U τ) -
    dysonLocalRayIntegral r (h j) (Φ v) (conj B) (U τ) +
    dysonContourRemainder G.contour r (h j) (Φ v) (U τ)
  let F (τ : ℝ) := Complex.exp (Φ u (U τ))*P τ
  have hSplit : G.left ≤ b j-r := by linarith [G.left_lt]
  have hAB : G.left < b j := by linarith [G.left_lt]
  have hW (τ : ℝ) : (U τ).re = 1 := by simp [U, Complex.add_re, Complex.mul_re]
  have hBr : B.re = 1 := by simp [B,airyUpperRaySlope,Complex.add_re,Complex.mul_re]
  have hBcr : (conj B).re = 1 := by simpa using hBr
  have hBn : ‖B‖ = 2 := norm_airyUpperRaySlope
  have hBcn : ‖conj B‖ = 2 := by simpa using hBn
  have hKernel : dysonScaledCenteredKernel (z j) (T j) (b j) (E j) (h j) u v =
      K * ∫ τ, F τ := by
    have hMono : StrictMono (z j) := fun i k hik =>
      div_lt_div_of_pos_right (hxMono j hik) (criticalCount_pos _)
    rw [dysonScaledCenteredKernel_eq_contour hAB G.contour (hT j) (hh j) hMono
      G.particle_inside (E j) u v]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro τ
    have hs := dysonSteepContour_eq_rays_add_remainder hr (hh j) hSplit G.contour
      G.particle_inside G.height (dysonHeightGraphVelocity (z j) G.height) G.lower_path
      G.upper_path G.lower_velocity G.upper_velocity (T j) (E j+T j/h j*v) (U τ) (hW τ)
    change G.contour.integral (dysonContourIntegrand (b j) (h j) (Φ v) (U τ)) = P τ at hs
    change G.contour.integral (fun q => Complex.exp (Φ u (U τ) -
      Φ v ((q-(b j:ℂ))/(h j:ℂ))) / ((b j:ℂ)+(h j:ℂ)*U τ-q)) = Complex.exp (Φ u (U τ))*P τ
    rw [← hs,← G.contour.integral_const_mul]
    simp only [dysonContourIntegrand,Complex.exp_sub,Complex.exp_neg,div_eq_mul_inv,mul_assoc]
  have hNear (s : ℝ) (hs : s ∈ Ioc (0:ℝ) (r/h j)) :
      A₀*s^3+lower*s ≤ (Φ v (-(B*(s:ℂ)))).re ∧
      A₀*s^3+lower*s ≤ (Φ v (-(conj B*(s:ℂ)))).re := by
    have hCoef : A₀ ≤ 2*(finiteDysonReciprocalMoment (z j) (b j) 3/N j) :=
      by linarith only [hA₀,hjMoment]
    have hLow := add_le_add (mul_le_mul_of_nonneg_right hCoef (pow_nonneg hs.1.le 3))
      (mul_le_mul_of_nonneg_right hv hs.1.le)
    refine ⟨hLow.trans ?_,hLow.trans ?_⟩
    · simpa only [Φ,B,airyUpperRaySlope,neg_one_mul,ofReal_neg,mul_neg,sub_neg_eq_add] using
        dysonInnerPhase_nearRay_lower ht hd G.particle_inside G.particle_distance (hSaddle j).2
          hr hSmall G.left_lt G.height_continuous G.height_right G.height_mass hs v (-1) (Or.inr rfl)
    · simpa only [Φ,B,airyUpperRaySlope,one_mul,map_add,map_one,map_mul,conj_I,conj_ofReal,
        neg_mul,← sub_eq_add_neg] using
        dysonInnerPhase_nearRay_lower ht hd G.particle_inside G.particle_distance (hSaddle j).2
          hr hSmall G.left_lt G.height_continuous G.height_right G.height_mass hs v 1 (Or.inl rfl)
  let D₀ := (2*M+1)*Real.exp C*Real.exp (-u)
  have hInt : Integrable (fun τ => D₀*H τ) := (integrable_exp_neg_mul_sq hc).const_mul _
  have hDom (τ : ℝ) : ‖F τ‖ ≤ D₀*H τ := by
    have hL : ‖dysonLocalRayIntegral r (h j) (Φ v) B (U τ)‖ ≤ M := by
      simpa only [M,hBn,hW,div_one] using
        norm_dysonLocalRayIntegral_le hA₀ (Φ v) (B := B) (W := U τ)
          (by rw [hBr]; norm_num) (by rw [hW]; norm_num) lower (fun s hs => (hNear s hs).1)
    have hR : ‖dysonLocalRayIntegral r (h j) (Φ v) (conj B) (U τ)‖ ≤ M := by
      simpa only [M,hBcn,hW,div_one] using
        norm_dysonLocalRayIntegral_le hA₀ (Φ v) (B := conj B) (W := U τ)
          (by rw [hBcr]; norm_num) (by rw [hW]; norm_num) lower (fun s hs => (hNear s hs).2)
    have hRem : ‖dysonContourRemainder G.contour r (h j) (Φ v) (U τ)‖ ≤ 1 :=
      (norm_dysonContourRemainder_le_of_phase ht hr hd hSmall G (hSaddle j).2
        hjMoment v τ hv hjScale).trans hjSmall
    have hP : ‖P τ‖ ≤ M + M + 1 :=
      (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hL hR)) hRem)
    have hOut : ‖Complex.exp (Φ u (U τ))‖ ≤ Real.exp (C-u-c*τ^2) := by
      rw [Complex.norm_exp,Real.exp_le_exp]
      simpa only [Φ,dysonCenteredPhase,T,h,N,E,z,U,dysonSaddleStep_time_div] using hjOuter u τ
    calc
      ‖F τ‖ ≤ Real.exp (C-u-c*τ^2)*(M+M+1) := by
        change ‖Complex.exp (Φ u (U τ))*P τ‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul hOut hP (norm_nonneg _) (Real.exp_nonneg _)
      _ = D₀*H τ := by
        dsimp only [D₀,H]
        rw [sub_eq_add_neg,Real.exp_add,sub_eq_add_neg,Real.exp_add,neg_mul]
        ring
  rw [hKernel,norm_mul]
  have h := norm_integral_le_of_norm_le hInt (ae_of_all _ hDom)
  rw [integral_const_mul] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by
    dsimp only [D,D₀]
    ring)

end

end AggarwalHuang
