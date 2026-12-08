import AggarwalHuang.AiryScaledDoubleContour
import AggarwalHuang.DysonLocalRayLimit

/-!
# Convergence of the deformed Dyson contours to the Airy kernel
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set SixVertexJams.Airy
open scoped ComplexConjugate Topology

noncomputable section

theorem measurable_dysonLocalRayIntegral (r h : ℝ) {Φ : ℂ → ℂ} (hΦ : Measurable Φ)
    (B : ℂ) : Measurable (dysonLocalRayIntegral r h Φ B) := by
  let F (p : ℂ × ℝ) :=
    B * Complex.exp (-Φ (-(B * (p.2 : ℂ)))) / (p.1 + B * (p.2 : ℂ))
  have hf : Measurable F := by
    have hArg : Measurable (fun p : ℂ × ℝ => -(B * (p.2 : ℂ))) := by fun_prop
    have hComp := hΦ.comp hArg
    unfold F
    fun_prop
  exact (hf.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0:ℝ) (r / h)))).measurable

theorem tendsto_dysonContourIntegral
    {h : ℕ → ℝ} (h₀ : ∀ n, 0 < h n) (hLim : Tendsto h atTop (𝓝 0))
    {r ell cInner cOuter : ℝ} (hr : 0 < r) (hell : 0 < ell)
    (hInnerPos : 0 < cInner) (hOuterPos : 0 < cOuter) (C u v : ℝ)
    (outer inner : ℕ → ℂ → ℂ) (remainder : ℕ → ℝ → ℂ)
    (hOuterMeas : ∀ n, Measurable (outer n)) (hInnerMeas : ∀ n, Measurable (inner n))
    (hRemMeas : ∀ n, Measurable (remainder n))
    (hOuterLimit : ∀ z, Tendsto (fun n => outer n z) atTop
      (𝓝 (dysonCubicPhase (ell ^ 3) u z)))
    (hInnerLimit : ∀ z, Tendsto (fun n => inner n z) atTop
      (𝓝 (dysonCubicPhase (ell ^ 3) v z)))
    (hOuter : ∀ᶠ n in atTop, ∀ τ : ℝ,
      (outer n (1 + I * (τ : ℂ))).re ≤ C - u - cOuter * τ ^ 2)
    (hInner : ∀ᶠ n in atTop, ∀ s ∈ Ioc (0:ℝ) (r / h n),
      cInner * s ^ 3 + v * s ≤ (inner n (-(airyUpperRaySlope * (s : ℂ)))).re ∧
      cInner * s ^ 3 + v * s ≤ (inner n (-(conj airyUpperRaySlope * (s : ℂ)))).re)
    (hRemLimit : ∀ τ, Tendsto (fun n => remainder n τ) atTop (𝓝 0))
    (hRemBound : ∀ᶠ n in atTop, ∀ τ, ‖remainder n τ‖ ≤ 1) :
    Tendsto (fun n => (2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi * I : ℂ)⁻¹ *
      (∫ τ : ℝ, let W := 1 + I * (τ : ℂ)
       Complex.exp (outer n W) *
        (dysonLocalRayIntegral r (h n) (inner n) airyUpperRaySlope W -
         dysonLocalRayIntegral r (h n) (inner n) (conj airyUpperRaySlope) W +
         remainder n τ))) atTop
      (𝓝 ((ell⁻¹ * extendedKernel 0 (u / ell) 0 (v / ell) : ℝ) : ℂ)) := by
  let B := airyUpperRaySlope
  let W (τ : ℝ) : ℂ := 1 + I * (τ : ℂ)
  let R (n : ℕ) (D : ℂ) (τ : ℝ) := dysonLocalRayIntegral r (h n) (inner n) D (W τ)
  let J (D : ℂ) (τ : ℝ) := ∫ s in Ioi (0:ℝ),
    D * Complex.exp (-dysonCubicPhase (ell ^ 3) v (-(D * (s : ℂ)))) /
      (W τ + D * (s : ℂ))
  let F (n : ℕ) (τ : ℝ) :=
    Complex.exp (outer n (W τ)) * (R n B τ - R n (conj B) τ + remainder n τ)
  let f (τ : ℝ) :=
    Complex.exp (dysonCubicPhase (ell ^ 3) u (W τ)) * (J B τ - J (conj B) τ)
  let M := 2 * ∫ s in Ioi (0:ℝ), Real.exp (-cInner * s ^ 3 + |v| * s)
  have hB : B.re = 1 := by simp [B, airyUpperRaySlope, Complex.add_re, Complex.mul_re]
  have hBc : (conj B).re = 1 := by simpa using hB
  have hW (τ : ℝ) : (W τ).re = 1 := by simp [W, Complex.add_re, Complex.mul_re]
  have hWM : Measurable W := by unfold W; fun_prop
  have hBn : ‖B‖ = 2 := norm_airyUpperRaySlope
  have hBcn : ‖conj B‖ = 2 := by simpa using hBn
  have hMeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    apply Measurable.aestronglyMeasurable
    have hO := (hOuterMeas n).comp hWM
    have hR (D : ℂ) : Measurable (R n D) :=
      (measurable_dysonLocalRayIntegral r (h n) (hInnerMeas n) D).comp hWM
    unfold F
    exact (Complex.continuous_exp.measurable.comp hO).mul
      (((hR B).sub (hR (conj B))).add (hRemMeas n))
  have hConv (τ : ℝ) : Tendsto (fun n => F n τ) atTop (𝓝 (f τ)) := by
    have hPlus : Tendsto (fun n => R n B τ) atTop (𝓝 (J B τ)) :=
      tendsto_dysonLocalRayIntegral h₀ hLim hr hInnerPos inner _ hInnerMeas
        (by rw [hB]; norm_num) (by rw [hW]; norm_num) v hInnerLimit
        (hInner.mono fun _ hn s hs => (hn s hs).1)
    have hMinus : Tendsto (fun n => R n (conj B) τ) atTop (𝓝 (J (conj B) τ)) :=
      tendsto_dysonLocalRayIntegral h₀ hLim hr hInnerPos inner _ hInnerMeas
        (by rw [hBc]; norm_num) (by rw [hW]; norm_num) v hInnerLimit
        (hInner.mono fun _ hn s hs => (hn s hs).2)
    have hO := Complex.continuous_exp.continuousAt.tendsto.comp (hOuterLimit (W τ))
    simpa only [F,f,add_zero,Function.comp_def] using hO.mul ((hPlus.sub hMinus).add (hRemLimit τ))
  let G (τ : ℝ) := ((2 * M + 1) * Real.exp (C - u)) * Real.exp (-cOuter * τ ^ 2)
  have hG : Integrable G := (integrable_exp_neg_mul_sq hOuterPos).const_mul _
  have hBound : ∀ᶠ n in atTop, ∀ᵐ τ ∂(volume : Measure ℝ), ‖F n τ‖ ≤ G τ := by
    filter_upwards [hOuter,hInner,hRemBound] with n hnOut hnIn hnRem
    apply ae_of_all
    intro τ
    have hPlus : ‖R n B τ‖ ≤ M := by
      simpa only [hBn,hW,div_one,M] using
        (norm_dysonLocalRayIntegral_le (r := r) (h := h n) hInnerPos (inner n)
          (B := B) (W := W τ) (by rw [hB]; norm_num) (by rw [hW]; norm_num) v
          (fun s hs => (hnIn s hs).1))
    have hMinus : ‖R n (conj B) τ‖ ≤ M := by
      simpa only [hBcn,hW,div_one,M] using
        (norm_dysonLocalRayIntegral_le (r := r) (h := h n) hInnerPos (inner n)
          (B := conj B) (W := W τ) (by rw [hBc]; norm_num) (by rw [hW]; norm_num) v
          (fun s hs => (hnIn s hs).2))
    have hSum := (norm_add_le (R n B τ - R n (conj B) τ) (remainder n τ)).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hPlus hMinus)) (hnRem τ))
    have hExp : ‖Complex.exp (outer n (W τ))‖ ≤ Real.exp (C - u - cOuter * τ ^ 2) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr (hnOut τ)
    calc
      ‖F n τ‖ ≤ Real.exp (C - u - cOuter * τ ^ 2) * (M + M + 1) := by
        change ‖Complex.exp (outer n (W τ)) *
          (R n B τ - R n (conj B) τ + remainder n τ)‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul hExp hSum (norm_nonneg _) (Real.exp_nonneg _)
      _ = G τ := by
        unfold G
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
  have hDCT := tendsto_integral_filter_of_dominated_convergence G
    (Eventually.of_forall hMeas) hBound hG (ae_of_all _ hConv)
  have hLimValue : (2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi * I : ℂ)⁻¹ * (∫ τ : ℝ, f τ) =
      ((ell⁻¹ * extendedKernel 0 (u / ell) 0 (v / ell) : ℝ) : ℂ) :=
    integral_scaled_dysonCubicContour_eq_airyKernel hell u v
  simpa only [hLimValue] using hDCT.const_mul
    ((2 * Real.pi : ℂ)⁻¹ * (2 * Real.pi * I : ℂ)⁻¹)

end

end AggarwalHuang
