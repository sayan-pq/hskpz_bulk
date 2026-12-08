import AggarwalHuang.DysonMorseCrossLocalCount

/-!
# Arbitrary local subregions of the actual curved Morse count integral
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory

noncomputable section

theorem norm_integral_region_le_gaussian_square {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (f : ℝ × ℝ → ℂ) {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    (hBound : ∀ p ∈ R,‖f p‖ ≤ C*Real.exp (-a*(p.1^2+p.2^2))) :
    ‖∫ p : ℝ × ℝ in R,f p ∂((volume : Measure ℝ).prod volume)‖ ≤ C*Real.pi/a := by
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let B (p : ℝ × ℝ) := C*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))
  have hBI : Integrable B μ :=
    ((integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq ha)).const_mul C
  have hDom (p : ℝ × ℝ) : ‖R.indicator f p‖ ≤ B p := by
    by_cases hp : p ∈ R
    · rw [indicator_of_mem hp]
      dsimp only [B]
      rw [←Real.exp_add,show -a*p.1^2+-a*p.2^2 = -a*(p.1^2+p.2^2) by ring]
      exact hBound p hp
    · rw [indicator_of_notMem hp,norm_zero]
      dsimp only [B]
      positivity
  rw [←integral_indicator hR]
  apply (norm_integral_le_of_norm_le hBI (ae_of_all _ hDom)).trans_eq
  rw [show B=(fun p : ℝ × ℝ => C*(Real.exp (-a*p.1^2)*Real.exp (-a*p.2^2))) from rfl,
    integral_const_mul,integral_prod_mul (μ := volume) (ν := volume)
      (fun q : ℝ => Real.exp (-a*q^2)) (fun q : ℝ => Real.exp (-a*q^2)),integral_gaussian a,
    ←pow_two,Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]
  ring

theorem norm_integral_region_dysonMorseLocalCount_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1) (hOrth : b=I*c)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    (hSubset : R ⊆ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
    IntegrableOn (dysonMorseLocalCountIntegrand x t u v G b c) R ((volume : Measure ℝ).prod volume) ∧
      ‖∫ p : ℝ × ℝ in R,dysonMorseLocalCountIntegrand x t u v G b c p
        ∂((volume : Measure ℝ).prod volume)‖ ≤ 8*Real.pi := by
  let H := dysonSaddleHessian x u v
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm H)
  have hFull := (norm_integral_dysonMorseLocalCount_le x ht hv hMass G hG hSrc hTarget b c hb hc hOrth hDes hAsc).1
  have hI : IntegrableOn (dysonMorseLocalCountIntegrand x t u v G b c) R ((volume : Measure ℝ).prod volume) :=
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mp hFull).mono_set hSubset
  refine ⟨hI,?_⟩
  have h := norm_integral_region_le_gaussian_square (a := ‖H‖/2) (C := 4*‖H‖)
    (by positivity) (by positivity) (dysonMorseLocalCountIntegrand x t u v G b c) hR
    (fun p hp => norm_dysonMorseLocalCountIntegrand_le x ht hv hMass G hG hSrc hTarget b c hb hc hOrth hDes hAsc (hSubset hp))
  have hConst : (4*‖H‖)*Real.pi/(‖H‖/2)=8*Real.pi := by field_simp; norm_num
  rwa [hConst] at h

theorem norm_integral_region_dysonMorseCrossLocalCount_le {n : ℕ} [Nonempty (Fin n)]
    (x : Fin n → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=Metric.ball ((u:ℂ)+(v:ℂ)*I) (v/400))
    (hTarget : Metric.closedBall 0 (v/1600) ⊆ G.target)
    (b c : ℂ) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (hDes : dysonSaddleHessian x u v*b^2=-(‖dysonSaddleHessian x u v‖:ℂ))
    (hAsc : dysonSaddleHessian x u v*c^2=(‖dysonSaddleHessian x u v‖:ℂ))
    {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    (hSubset : R ⊆ (Icc (-v/1600) (v/1600)) ×ˢ (Icc (-v/1600) (v/1600))) :
    IntegrableOn (dysonMorseCrossLocalCountIntegrand x t u v G b c) R ((volume : Measure ℝ).prod volume) ∧
      ‖∫ p : ℝ × ℝ in R,dysonMorseCrossLocalCountIntegrand x t u v G b c p
        ∂((volume : Measure ℝ).prod volume)‖ ≤ 8*Real.pi := by
  let H := dysonSaddleHessian x u v
  have hH : 0 < ‖H‖ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm H)
  have hFull := (norm_integral_dysonMorseCrossLocalCount_le x ht hv hMass G hG hSrc hTarget b c hb hc hDes hAsc).1
  have hI : IntegrableOn (dysonMorseCrossLocalCountIntegrand x t u v G b c) R ((volume : Measure ℝ).prod volume) :=
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mp hFull).mono_set hSubset
  refine ⟨hI,?_⟩
  have h := norm_integral_region_le_gaussian_square (a := ‖H‖/2) (C := 4*‖H‖)
    (by positivity) (by positivity) (dysonMorseCrossLocalCountIntegrand x t u v G b c) hR
    (fun p hp => norm_dysonMorseCrossLocalCountIntegrand_le x ht hv hMass G hG hSrc hTarget b c hb hc hDes hAsc (hSubset hp))
  have hConst : (4*‖H‖)*Real.pi/(‖H‖/2)=8*Real.pi := by field_simp; norm_num
  rwa [hConst] at h

end
end AggarwalHuang
