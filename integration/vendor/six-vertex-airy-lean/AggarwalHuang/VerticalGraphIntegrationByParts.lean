import AggarwalHuang.GaussianVerticalGraphCrossing

/-!
# Integration by parts along a bounded vertical graph
-/

namespace AggarwalHuang

open Complex Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

theorem integral_gaussian_verticalGraph_doublePole_eq_deriv_singlePole (γ : VerticalGraph)
    {B M : ℝ} (hB : ∀ a : ℝ, |(γ.path a).re| ≤ B)
    (hVel : AEStronglyMeasurable γ.velocity volume)
    (hM : ∀ a : ℝ, ‖γ.velocity a‖ ≤ M)
    (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (y : ℝ) (z : ℂ)
    (hz : (γ.path z.im).re ≠ z.re) :
    (∫ a : ℝ, γ.velocity a*(gaussianInverseHeatIntegrand p t y (γ.path a)/(γ.path a-z)^2)) =
      ∫ a : ℝ, γ.velocity a*(deriv (gaussianInverseHeatIntegrand p t y) (γ.path a)/(γ.path a-z)) := by
  let F := gaussianInverseHeatIntegrand p t y
  let V (a : ℝ) := γ.velocity a*(F (γ.path a)/(γ.path a-z)^2)
  let W (a : ℝ) := γ.velocity a*(deriv F (γ.path a)/(γ.path a-z))
  let D (w : ℂ) := deriv F w/(w-z)-F w/(w-z)^2
  have hNe (a : ℝ) : γ.path a-z ≠ 0 := sub_ne_zero.mpr (γ.path_ne hz a)
  have hVI : Integrable V := γ.integrable_gaussian_div_pole hB hVel hM p ht y z hz 2
  have hWI : Integrable W := by
    unfold W F
    rw [deriv_gaussianInverseHeatIntegrand_eq p ht y]
    simpa only [pow_one] using γ.integrable_gaussian_div_pole hB hVel hM
      (gaussianInverseHeatDerivativePolynomial p t y) ht y z hz 1
  have hD (a : ℝ) : HasDerivAt (fun w : ℂ => F w/(w-z)) (D (γ.path a)) (γ.path a) := by
    have h := ((differentiable_gaussianInverseHeatIntegrand p t y (γ.path a)).hasDerivAt).div
      ((hasDerivAt_id (γ.path a)).sub_const z) (hNe a)
    simp only [id_eq,mul_one] at h
    convert h using 1
    unfold D F
    field_simp [hNe a]
  have hDC (a b : ℝ) : ContinuousOn D (γ.path '' Icc a b) := by
    have hNonzero : ∀ w ∈ γ.path '' Icc a b, w-z ≠ 0 := by
      rintro w ⟨q,hq,rfl⟩
      exact hNe q
    have hDeriv : Continuous (deriv F) := by
      dsimp only [F]
      rw [deriv_gaussianInverseHeatIntegrand_eq p ht y]
      exact (differentiable_gaussianInverseHeatIntegrand _ t y).continuous
    exact (hDeriv.continuousOn.div (continuousOn_id.sub continuousOn_const) hNonzero).sub
      ((differentiable_gaussianInverseHeatIntegrand p t y).continuous.continuousOn.div
        ((continuousOn_id.sub continuousOn_const).pow 2) (fun w hw => pow_ne_zero 2 (hNonzero w hw)))
  have hFTC (n : ℕ) : (∫ a : ℝ in -(n:ℝ)..(n:ℝ), W a-V a) =
      F (γ.path n)/(γ.path n-z)-F (γ.path (-(n:ℝ)))/(γ.path (-(n:ℝ))-z) := by
    have hN : -(n:ℝ) ≤ (n:ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have h := (γ.arc (-(n:ℝ)) n).integral_eq_sub_of_primitive hN
      (f := D) (F := fun w => F w/(w-z)) (by rintro w ⟨a,ha,rfl⟩; exact hD a) (hDC _ _)
    convert h using 1
    · apply intervalIntegral.integral_congr
      intro a ha
      dsimp only [W,V,D,VerticalGraph.arc]
      ring
    · rfl
  obtain ⟨K,hK,hInv⟩ := γ.exists_inverse_norm_bound z hz
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  obtain ⟨g,hgi,hNeg,hPos,hBound⟩ := exists_gaussianInverseHeatIntegrand_strip_bound p ht y (-B) B
  have hBoundGraph (a : ℝ) : ‖F (γ.path a)‖ ≤ g a := by
    change ‖gaussianInverseHeatIntegrand p t y (γ.path a)‖ ≤ _
    rw [γ.path_eq_linePoint a]
    apply hBound _ _ a
    rw [uIcc_of_le (by linarith : -B ≤ B)]
    exact abs_le.mp (hB a)
  have hDiv (q : ℕ → ℝ) (hq : Tendsto q atTop atTop ∨ Tendsto q atTop atBot) :
      Tendsto (fun n => F (γ.path (q n))/(γ.path (q n)-z)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => g (q n)*K)
    · intro n
      rw [div_eq_mul_inv,norm_mul]
      exact mul_le_mul (hBoundGraph _) (hInv _) (norm_nonneg _)
        ((norm_nonneg _).trans (hBoundGraph _))
    · have hg : Tendsto (g ∘ q) atTop (𝓝 0) := hq.elim (hPos.comp ·) (hNeg.comp ·)
      simpa only [zero_mul,Function.comp_def] using hg.mul_const K
  have hR := hDiv (fun n => (n:ℝ)) (Or.inl tendsto_natCast_atTop_atTop)
  have hL := hDiv (fun n => -(n:ℝ)) (Or.inr
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hLim := intervalIntegral_tendsto_integral (hWI.sub hVI)
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    (tendsto_natCast_atTop_atTop (R := ℝ))
  change Tendsto (fun n : ℕ => ∫ a in -(n:ℝ)..(n:ℝ), W a-V a) atTop
    (𝓝 (∫ a, W a-V a)) at hLim
  simp_rw [hFTC] at hLim
  have hZero : (∫ a, W a-V a) = 0 :=
    tendsto_nhds_unique hLim (by simpa only [sub_self] using hR.sub hL)
  rw [integral_sub hWI hVI] at hZero
  exact (sub_eq_zero.mp hZero).symm

end

end AggarwalHuang
