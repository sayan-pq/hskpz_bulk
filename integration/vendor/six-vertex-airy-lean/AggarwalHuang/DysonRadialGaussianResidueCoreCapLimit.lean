import AggarwalHuang.DysonGaussianResidueCoreCapLimit
import AggarwalHuang.DysonRadialPhaseBranch
import AggarwalHuang.DysonSignedRadialEnds

/-! # Actual radial ascent caps have vanishing Gaussian residue mass on both ends -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

theorem dyson_radial_gaussian_residue_core_cap_l1_tendsto_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (a b : ℝ) (X V τ : ℝ → ℂ) (hX : Continuous X) (hV : Continuous V)
    (hτ : Measurable τ) (hτBound : ∀ r,‖τ r‖ ≤ 1) (left e : Bool) :
    let E := dysonGraphEdge t x u v
    let z := fun T => S (if left then -T else T)
    (∀ᶠ T in atTop,IntegrableOn (gaussianResidueCoreCapKernel x t E X V τ e (z T).re)
      (Icc a b ×ˢ Icc (0:ℝ) (z T).im) ((volume : Measure ℝ).prod volume)) ∧
    Tendsto (fun T => ∫ p in Icc a b ×ˢ Icc (0:ℝ) (z T).im,
      ‖gaussianResidueCoreCapKernel x t E X V τ e (z T).re p‖ ∂((volume : Measure ℝ).prod volume))
      atTop (𝓝 0) := by
  intro E z
  let B := fun r => S (if left then -r else r)
  have hBC : Continuous B := by
    cases left
    · simpa only [B,Bool.false_eq_true,↓reduceIte] using hS
    · simpa only [B,↓reduceIte,Function.comp_def] using hS.comp continuous_neg
  have hBU (r : ℝ) : 0 < (B r).im := hUpper _
  have hBP (r : ℝ) : finiteDysonPhase t E x (B r)=
      finiteDysonPhase t E x (stieltjesSpectralPoint u v)+((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ) := by
    cases left
    · simpa only [B,Bool.false_eq_true,↓reduceIte] using hPhase r
    · simpa only [B,↓reduceIte,neg_sq] using hPhase (-r)
  let H := ‖dysonSaddleHessian x u v‖
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  let Z := dysonRadialPhaseBranch B hBC H
  have hZ := dysonRadialPhaseBranch_properties x hv B hBC hBU hBP
  have hBase := dyson_gaussian_residue_core_cap_l1_tendsto_zero x ht E A hSource
    (finiteDysonPhase t E x (stieltjesSpectralPoint u v)) Z hZ.1 hZ.2
    a b X V τ hX hV hτ hτBound e
  let q : ℝ → Ioi (0:ℝ) := fun T => ⟨H*(max T 1)^2/2,by
    change 0 < H*(max T 1)^2/2
    have hMax : 0 < max T 1 := zero_lt_one.trans_le (le_max_right _ _)
    positivity⟩
  have hqVal : Tendsto (fun T => (q T).val) atTop atTop := by
    apply (tendsto_dysonRadialPhaseParameter_atTop hH).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    simp only [q,max_eq_left hT,dysonRadialPhaseParameter]
  have hq : Tendsto q atTop atTop := tendsto_Ioi_atTop.mpr hqVal
  have hEnd : ∀ᶠ T in atTop,Z (q T)=z T := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans_le hT
    have h := dysonRadialPhaseBranch_at_quadratic B hBC hH hT0
    simpa only [Z,q,max_eq_left hT,B,z] using h
  refine ⟨?_,?_⟩
  · filter_upwards [hq.eventually hBase.1,hEnd] with T hI hEq
    simpa only [hEq] using hI
  · apply (hBase.2.comp hq).congr'
    filter_upwards [hEnd] with T hEq
    simp only [Function.comp_def,hEq]

end
end AggarwalHuang
