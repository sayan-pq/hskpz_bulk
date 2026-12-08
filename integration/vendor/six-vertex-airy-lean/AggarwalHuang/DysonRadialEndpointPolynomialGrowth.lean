import AggarwalHuang.DysonRadialRemoteEndpointParameter
import AggarwalHuang.DysonAscentMovingEndpointTail

/-! # The actual common radial cutoff is polynomially controlled by a remote endpoint's real part -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000

theorem dyson_radial_endpoint_real_growth_controls_parameter {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (A : ℝ) (hSource : ∀ i,|x i| ≤ A)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (left : Bool) :
    let Z := fun T => S (if left then -T else T)
    ∃ C : ℝ,0 < C ∧ Tendsto (fun T => |(Z T).re|) atTop atTop ∧
      Tendsto (fun T => (Z T).im) atTop (𝓝 0) ∧
      ∀ᶠ T in atTop,T^2 ≤ C*|(Z T).re|^2 := by
  intro Z
  obtain ⟨W,q,hWU,hWP,hq,hEq⟩ := dyson_radial_remote_endpoint_ascent_reparametrization x hv S hS hUpper hPhase left
  let E := dysonGraphEdge t x u v
  let offset := finiteDysonPhase t E x (stieltjesSpectralPoint u v)
  let κ := ‖dysonSaddleHessian x u v‖
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  obtain ⟨K,hK,hBound⟩ := eventually_dyson_ascent_phase_le_real_sq x ht E A hSource offset W hWU hWP
  have hReal : Tendsto (fun T => |(Z T).re|) atTop atTop := by
    apply ((tendsto_abs_re_shifted_ascent_atTop x ht E offset W hWU hWP).comp hq).congr'
    filter_upwards [hEq] with T hT
    simp only [Function.comp_apply,hT,Z]
  have hHeight : Tendsto (fun T => (Z T).im) atTop (𝓝 0) := by
    apply ((tendsto_shifted_dyson_ascent_height_zero x ht E offset W hWU hWP).comp hq).congr'
    filter_upwards [hEq] with T hT
    simp only [Function.comp_apply,hT,Z]
  refine ⟨2*K/κ,by positivity,hReal,hHeight,?_⟩
  filter_upwards [hq.eventually hBound,hEq] with T hT hEnd
  have hP := congrArg Complex.re (hWP (q T))
  rw [hEnd,hPhase] at hP
  simp only [Complex.add_re,Complex.ofReal_re] at hP
  have hSq : (if left then -T else T)^2=T^2 := by cases left <;> simp
  rw [hSq] at hP
  have hQ : (q T).val=κ*T^2/2 := by change _=κ*T^2/2;linarith only [hP]
  rw [hEnd,hQ] at hT
  have hMain : κ*T^2 ≤ 2*K*|(Z T).re|^2 := by
    change κ*T^2/2 ≤ K*|(Z T).re|^2 at hT
    linarith only [hT]
  calc
    T^2 = (κ*T^2)/κ := by field_simp
    _ ≤ (2*K*|(Z T).re|^2)/κ := div_le_div_of_nonneg_right hMain hκ.le
    _ = _ := by ring

end
end AggarwalHuang
