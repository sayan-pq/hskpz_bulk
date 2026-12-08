import SixVertexJams.GeometricPNGTransitionContourShift

/-! # A separated envelope for the forward geometric kernel -/

namespace SixVertexJams.GeometricLPP

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

theorem pngTransition_re_sub_radial_le {a b η n₁ u₁ x₁ n₂ u₂ x₂ : ℝ} (ha : 0 < a)
    (hb : b < 1) (hp : a*Real.exp η ∈ Icc (a/2) b) (hm : a*Real.exp (-η) ∈ Icc (a/2) b)
    (hpq : |n₂-n₁| ≤ u₂-u₁) (θ : ℝ) :
    (pngPhase a n₁ u₁ x₁ ((η : ℂ)+(θ : ℂ)*Complex.I) -
      pngPhase a n₂ u₂ x₂ ((η : ℂ)+(θ : ℂ)*Complex.I)).re -
    (pngPhase a n₁ u₁ x₁ (η : ℂ) - pngPhase a n₂ u₂ x₂ (η : ℂ)).re ≤
      -(u₂-u₁) * (a/(1+2*pngAngularRate b)) * (1-Real.cos θ) := by
  let p := a*Real.exp η
  let m := a*Real.exp (-η)
  let γ := 1+2*pngAngularRate b
  let T := 1-Real.cos θ
  have h₀ : 0 ≤ T := sub_nonneg.mpr (Real.cos_le_one θ)
  have hγ : 0 < γ := by
    have hb₀ : 0 < b := (half_pos ha).trans_le (hp.1.trans hp.2)
    unfold γ pngAngularRate
    positivity
  have hLog {v : ℝ} (hv : v ∈ Icc (a/2) b) :
      ((a/2)/γ)*T ≤ pngAngularLog v θ := by
    have h₁ := pngAngularLog_sub_ge (m := 0) le_rfl ((half_pos ha).le.trans hv.1) hv.2 hb θ
    have hZ : pngAngularLog 0 θ = 0 := by simp [pngAngularLog, pngAngularRate]
    rw [hZ, sub_zero, sub_zero] at h₁
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv.1 hγ.le) h₀).trans h₁
  have hRe :
      (pngPhase a n₁ u₁ x₁ ((η : ℂ)+(θ : ℂ)*Complex.I) -
        pngPhase a n₂ u₂ x₂ ((η : ℂ)+(θ : ℂ)*Complex.I)).re -
      (pngPhase a n₁ u₁ x₁ (η : ℂ) - pngPhase a n₂ u₂ x₂ (η : ℂ)).re =
        -((u₂-u₁) - (n₂-n₁))*pngAngularLog p θ -
          ((u₂-u₁)+(n₂-n₁))*pngAngularLog m θ := by
    simp only [Complex.sub_re]
    have h₁ := pngPhase_re_sub_radial (n := n₁) (u := u₁) (x := x₁) ha (hp.2.trans_lt hb) (hm.2.trans_lt hb) θ
    have h₂ := pngPhase_re_sub_radial (n := n₂) (u := u₂) (x := x₂) ha (hp.2.trans_lt hb) (hm.2.trans_lt hb) θ
    change _ = -n₁*(pngAngularLog p θ-pngAngularLog m θ) + u₁*(pngAngularLog p θ+pngAngularLog m θ) at h₁
    change _ = -n₂*(pngAngularLog p θ-pngAngularLog m θ) + u₂*(pngAngularLog p θ+pngAngularLog m θ) at h₂
    linear_combination h₁-h₂
  rw [hRe]
  obtain ⟨hR,hL⟩ := abs_le.mp hpq
  calc
    _ ≤ -((u₂-u₁)-(n₂-n₁))*((a/2)/γ*T) -
        ((u₂-u₁)+(n₂-n₁))*((a/2)/γ*T) := by
      exact sub_le_sub (mul_le_mul_of_nonpos_left (hLog hp) (by linarith))
        (mul_le_mul_of_nonneg_left (hLog hm) (by linarith))
    _ = _ := by change _ = -(u₂-u₁)*(a/γ)*T; ring

theorem norm_pngShiftedTransitionIntegrand_add_height
    (a n₁ u₁ x₁ n₂ u₂ x₂ ε c X Y t : ℝ) :
    ‖pngShiftedTransitionIntegrand a n₁ u₁ (x₁+X) n₂ u₂ (x₂+Y) ε c t‖ =
      Real.exp (c*ε*(Y-X)) * ‖pngShiftedTransitionIntegrand a n₁ u₁ x₁ n₂ u₂ x₂ ε c t‖ := by
  by_cases ht : t ∈ Icc (-(Real.pi/ε)) (Real.pi/ε)
  · rw [pngShiftedTransitionIntegrand, pngShiftedTransitionIntegrand, indicator_of_mem ht, indicator_of_mem ht,
      pngTransitionEntire, pngTransitionEntire]
    have hs (a n u x X : ℝ) (w : ℂ) :
        pngPhase a n u (x+X) w = pngPhase a n u x w - (X : ℂ)*w := by unfold pngPhase; push_cast; ring
    rw [hs, hs, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [pngVerticalCoordinate, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, zero_mul, mul_zero, add_zero, sub_zero]
    ring
  · rw [pngShiftedTransitionIntegrand, pngShiftedTransitionIntegrand, indicator_of_notMem ht,
      indicator_of_notMem ht, norm_zero, mul_zero]

private theorem measurable_pngShiftedTransitionIntegrand (a n₁ u₁ x₁ n₂ u₂ x₂ ε c : ℝ) :
    Measurable (pngShiftedTransitionIntegrand a n₁ u₁ x₁ n₂ u₂ x₂ ε c) := by
  unfold pngShiftedTransitionIntegrand
  apply Measurable.indicator _ measurableSet_Icc
  unfold pngTransitionEntire pngPhase pngOddPhase pngEvenPhase pngLog pngVerticalCoordinate
  fun_prop

/-- Arbitrarily shifting the transition contour supplies the spatial
gauge needed before expanding the finite-dimensional Fredholm determinant. -/
theorem eventually_pngScaledShiftedTransition_exp_bound {ι : Type*} {l : Filter ι}
    {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {ε n₁ u₁ x₁ n₂ u₂ x₂ : ι → ℝ} (he : Tendsto ε l (𝓝 0)) (hε : ∀ᶠ m in l, 0 < ε m)
    (hn₁ : Tendsto (fun m => n₁ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    (hn₂ : Tendsto (fun m => n₂ m * (ε m)^3) l (𝓝 (pngCubicConstant a)⁻¹))
    {τ σ x y : ℝ} (hτ : τ < σ)
    (hu₁ : Tendsto (fun m => u₁ m * (ε m)^2) l (𝓝 (τ / pngQuadraticConstant a)))
    (hu₂ : Tendsto (fun m => u₂ m * (ε m)^2) l (𝓝 (σ / pngQuadraticConstant a)))
    (hx₁ : Tendsto (fun m => (x₁ m - pngHeightConstant a * n₁ m) * ε m) l (𝓝 (x - τ^2)))
    (hx₂ : Tendsto (fun m => (x₂ m - pngHeightConstant a * n₂ m) * ε m) l (𝓝 (y - σ^2)))
    (hOrder : ∀ᶠ m in l, |n₂ m-n₁ m| ≤ u₂ m-u₁ m) :
    ∃ C > 0, ∀ᶠ m in l, ∀ X Y : ℝ,
      |pngScaledShiftedTransition a (n₁ m) (u₁ m) (x₁ m+X/(ε m))
        (n₂ m) (u₂ m) (x₂ m+Y/(ε m)) (ε m) c| ≤ C * Real.exp (c*(Y-X)) := by
  let H := Icc (a/2) b
  have hNear (s : ℝ) : ∀ᶠ m in l, a*Real.exp (ε m * s) ∈ H := by
    have h := he.mul_const s
    rw [zero_mul] at h
    have hL : Tendsto (fun m => a*Real.exp (ε m*s)) l (𝓝 a) := by
      simpa only [Real.exp_zero,mul_one] using (Real.continuous_exp.continuousAt.tendsto.comp h).const_mul a
    exact hL.eventually (Icc_mem_nhds (by linarith) hab)
  let B := a/(1+2*pngAngularRate b)
  have hB : 0 < B := by
    have hb₀ : 0 < b := ha.trans hab
    unfold B pngAngularRate
    positivity
  let U := (σ-τ)/pngQuadraticConstant a
  have hU : 0 < U := div_pos (sub_pos.mpr hτ) (pngQuadraticConstant_pos ha (hab.trans hb))
  have hStep : Tendsto (fun m => (u₂ m-u₁ m)*(ε m)^2) l (𝓝 U) := by
    simpa only [sub_mul, sub_div, U] using hu₂.sub hu₁
  let D := U*B/2
  have hD : 0 < D := half_pos (mul_pos hU hB)
  have hStep' := (hStep.mul_const B).eventually (lt_mem_nhds (half_lt_self (mul_pos hU hB)))
  let Lim := pngAiryFactor τ x c 0 / pngAiryFactor σ y c 0
  have hRad : Tendsto (fun m => pngTransitionEntire a (n₁ m) (u₁ m) (x₁ m) (n₂ m) (u₂ m) (x₂ m)
      ((ε m : ℂ) * (c : ℂ))) l (𝓝 Lim) := by
    have hF₁ := tendsto_pngPhase ha (hab.trans hb) he hε hn₁ hu₁ hx₁ (c : ℂ)
    have hF₂ := tendsto_pngPhase ha (hab.trans hb) he hε hn₂ hu₂ hx₂ (c : ℂ)
    have h := Complex.continuous_exp.continuousAt.tendsto.comp (hF₁.sub hF₂)
    simpa [pngTransitionEntire, Lim, pngAiryFactor, pngVerticalCoordinate, Complex.exp_sub, Function.comp_def] using h
  let A := ‖Lim‖+1
  have hRad' := hRad.norm.eventually (gt_mem_nhds (lt_add_one ‖Lim‖))
  let G (t : ℝ) := Real.exp (-(D*(2/Real.pi^2))*t^2)
  have hG : Integrable G := integrable_exp_neg_mul_sq (by positivity)
  have hGI : 0 ≤ ∫ t : ℝ, G t := integral_nonneg fun _ => Real.exp_nonneg _
  let C := 1 + A*(∫ t : ℝ, G t)/(2*Real.pi)
  refine ⟨C, by unfold C A; positivity, ?_⟩
  filter_upwards [hε, hNear c, hNear (-c), hStep', hRad', hOrder] with m hem hmp hmm hUm hAm hOrd X Y
  change a*Real.exp (ε m*c) ∈ H at hmp
  have hmn : a*Real.exp (-(ε m*c)) ∈ H := by simpa only [mul_neg] using hmm
  let S := Real.exp (c*(Y-X))
  let F := pngShiftedTransitionIntegrand a (n₁ m) (u₁ m) (x₁ m+X/(ε m))
    (n₂ m) (u₂ m) (x₂ m+Y/(ε m)) (ε m) c
  have hBd (t : ℝ) : ‖F t‖ ≤ S*A*G t := by
    unfold F
    rw [norm_pngShiftedTransitionIntegrand_add_height]
    rw [show c*ε m*(Y/ε m-X/ε m) = c*(Y-X) by field_simp [hem.ne']]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    by_cases ht : t ∈ Icc (-(Real.pi/ε m)) (Real.pi/ε m)
    · have hθ : |ε m*t| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos hem]
        exact (le_div_iff₀' hem).mp (abs_le.mpr ht)
      have hArg : (ε m : ℂ)*pngVerticalCoordinate c t =
          (((ε m*c : ℝ) : ℂ) + ((ε m*t : ℝ) : ℂ)*Complex.I) := by
        unfold pngVerticalCoordinate
        push_cast
        ring
      have hA := pngTransition_re_sub_radial_le (x₁ := x₁ m) (x₂ := x₂ m) ha hb hmp hmn hOrd (ε m*t)
      have hCos : (2/Real.pi^2)*(ε m*t)^2 ≤ 1-Real.cos (ε m*t) := by
        linarith [Real.cos_le_one_sub_mul_cos_sq hθ]
      have hNeg : -(u₂ m-u₁ m)*B ≤ -D/(ε m)^2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hem)]
        have hEq : -(u₂ m-u₁ m)*B*(ε m)^2 = -((u₂ m-u₁ m)*(ε m)^2*B) := by ring
        rw [hEq]
        exact neg_le_neg hUm.le
      have hR : ((ε m*c : ℝ) : ℂ) = (ε m : ℂ)*(c : ℂ) := by push_cast; rfl
      rw [pngShiftedTransitionIntegrand, indicator_of_mem ht]
      refine (show _ ≤ ‖pngTransitionEntire a (n₁ m) (u₁ m) (x₁ m) (n₂ m) (u₂ m) (x₂ m)
        ((ε m : ℂ)*(c : ℂ))‖ * G t by
          unfold pngTransitionEntire G
          rw [hArg, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add, ← hR]
          apply Real.exp_le_exp.mpr
          rw [← sub_le_iff_le_add']
          calc
            _ ≤ -(u₂ m-u₁ m)*B*(1-Real.cos (ε m*t)) := hA
            _ ≤ (-D/(ε m)^2)*(1-Real.cos (ε m*t)) :=
              mul_le_mul_of_nonneg_right hNeg (sub_nonneg.mpr (Real.cos_le_one _))
            _ ≤ (-D/(ε m)^2)*((2/Real.pi^2)*(ε m*t)^2) :=
              mul_le_mul_of_nonpos_left hCos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (sq_nonneg _))
            _ = _ := by rw [mul_pow]; field_simp [hem.ne']).trans
        (mul_le_mul_of_nonneg_right hAm.le (Real.exp_pos _).le)
    · rw [pngShiftedTransitionIntegrand, indicator_of_notMem ht, norm_zero]
      dsimp only [A, G]
      positivity
  have hM : Measurable F := measurable_pngShiftedTransitionIntegrand _ _ _ _ _ _ _ _ _
  have hInt : Integrable F := (hG.const_mul _).mono' hM.aestronglyMeasurable (ae_of_all _ hBd)
  have hN := (Complex.abs_re_le_norm (∫ t : ℝ, F t)).trans
    ((norm_integral_le_integral_norm F).trans (integral_mono hInt.norm (hG.const_mul _) hBd))
  rw [integral_const_mul] at hN
  change |(∫ t, F t).re/(2*Real.pi)| ≤ C*S
  have hPi : 0 ≤ 2*Real.pi := by positivity
  rw [abs_div, abs_of_nonneg hPi]
  apply (div_le_div_of_nonneg_right hN hPi).trans
  unfold C
  have hS : 0 ≤ S := Real.exp_nonneg _
  linarith only [hS, show S*A*(∫ t : ℝ, G t)/(2*Real.pi) =
    A*(∫ t : ℝ, G t)/(2*Real.pi)*S by ring]

end

end SixVertexJams.GeometricLPP
