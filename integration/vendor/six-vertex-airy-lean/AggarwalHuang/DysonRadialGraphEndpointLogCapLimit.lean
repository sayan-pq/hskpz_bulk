import AggarwalHuang.DysonGraphEndpointLogCapLimit
import AggarwalHuang.DysonRadialPhaseBranch
import AggarwalHuang.DysonSignedRadialEnds

/-! # Fixed-endpoint logarithm caps on both actual radial ascent ends -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem dyson_radial_graph_endpointLog_caps_l1_tendsto_zero {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (E A : ℝ) (hSource : ∀ i,|x i| ≤ A) (G : VerticalGraph) {B M : ℝ}
    (hB : ∀ q,|(G.path q).re| ≤ B) (hVel : AEStronglyMeasurable G.velocity volume)
    (hM : ∀ q,‖G.velocity q‖ ≤ M)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    (z₀ : ℂ) (left e f : Bool) :
    let z := fun T => S (if left then -T else T)
    let K := fun T => dysonGraphEndpointLogCapKernel x t E G (z T).re z₀ e f
    (∀ᶠ T in atTop,IntegrableOn (K T) (Icc (0:ℝ) (z T).im) volume ∧
      IntervalIntegrable (K T) volume 0 (z T).im) ∧
    Tendsto (fun T => ∫ y in Icc (0:ℝ) (z T).im,‖K T y‖) atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ y in (0:ℝ)..(z T).im,K T y) atTop (𝓝 0) := by
  intro z K
  let C := fun r => S (if left then -r else r)
  have hCC : Continuous C := by
    cases left
    · simpa only [C,Bool.false_eq_true,↓reduceIte] using hS
    · simpa only [C,↓reduceIte,Function.comp_def] using hS.comp continuous_neg
  have hCU (r : ℝ) : 0 < (C r).im := hUpper _
  have hCP (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u v) x (C r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ) := by
    cases left
    · simpa only [C,Bool.false_eq_true,↓reduceIte] using hPhase r
    · simpa only [C,↓reduceIte,neg_sq] using hPhase (-r)
  let H := ‖dysonSaddleHessian x u v‖
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  let Z := dysonRadialPhaseBranch C hCC H
  have hZ := dysonRadialPhaseBranch_properties x hv C hCC hCU hCP
  have hBase := dyson_graph_endpointLog_cap_l1_tendsto_zero_of_ascent_phase x ht E
    (dysonGraphEdge t x u v) A hSource G hB hVel hM
      (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) Z hZ.1 hZ.2 z₀ e f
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
    have h := dysonRadialPhaseBranch_at_quadratic C hCC hH hT0
    simpa only [Z,q,max_eq_left hT,C,z] using h
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hq.eventually hBase.1,hEnd] with T hI hEq
    simpa only [hEq] using hI
  · apply (hBase.2.1.comp hq).congr'
    filter_upwards [hEnd] with T hEq
    simp only [Function.comp_def,hEq,K]
  · apply (hBase.2.2.comp hq).congr'
    filter_upwards [hEnd] with T hEq
    simp only [Function.comp_def,hEq,K]

end
end AggarwalHuang
