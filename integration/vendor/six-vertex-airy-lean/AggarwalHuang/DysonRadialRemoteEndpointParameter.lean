import AggarwalHuang.DysonRadialGraphEndpointLogCapLimit

/-! # Both actual radial endpoints have cofinal positive ascent parameters -/
namespace AggarwalHuang
open Complex Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000

theorem dyson_radial_remote_endpoint_ascent_reparametrization {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v : ℝ} (hv : 0 < v)
    (S : ℝ → ℂ) (hS : Continuous S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) (left : Bool) :
    ∃ (Z : C(Ioi (0:ℝ),ℂ)) (q : ℝ → Ioi (0:ℝ)),
      (∀ p,0 < (Z p).im) ∧
      (∀ p,finiteDysonPhase t (dysonGraphEdge t x u v) x (Z p)=
        finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(p.val:ℂ)) ∧
      Tendsto q atTop atTop ∧
      ∀ᶠ T in atTop,Z (q T)=S (if left then -T else T) := by
  let C := fun r => S (if left then -r else r)
  have hC : Continuous C := by
    cases left
    · exact hS
    · exact hS.comp continuous_neg
  have hCU (r : ℝ) : 0 < (C r).im := hUpper _
  have hCP (r : ℝ) : finiteDysonPhase t (dysonGraphEdge t x u v) x (C r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ) := by
    cases left
    · exact hPhase r
    · simpa only [C,ite_true,neg_sq] using hPhase (-r)
  let κ := ‖dysonSaddleHessian x u v‖
  have hκ : 0 < κ := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  let Z := dysonRadialPhaseBranch C hC κ
  have hZ := dysonRadialPhaseBranch_properties x hv C hC hCU hCP
  let q : ℝ → Ioi (0:ℝ) := fun T => ⟨κ*(max T 1)^2/2,by
    have hMax : 0 < max T 1 := zero_lt_one.trans_le (le_max_right _ _)
    change 0 < κ*(max T 1)^2/2
    positivity⟩
  have hqVal : Tendsto (fun T => (q T).val) atTop atTop := by
    apply (tendsto_dysonRadialPhaseParameter_atTop hκ).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    simp only [q,max_eq_left hT,dysonRadialPhaseParameter]
  refine ⟨Z,q,hZ.1,hZ.2,tendsto_Ioi_atTop.mpr hqVal,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have h := dysonRadialPhaseBranch_at_quadratic C hC hκ hT0
  simpa only [Z,q,max_eq_left hT,C] using h

end
end AggarwalHuang
