import AggarwalHuang.DysonRadialPhaseBranch

/-! # Exact native substitution from radial to affine phase coordinates -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

set_option maxHeartbeats 900000

theorem dysonRadial_positive_integral_eq_phase {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hDeriv : Continuous (deriv S))
    (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    let H := ‖dysonSaddleHessian x u v‖
    let Z := dysonRadialPhaseBranch S hDiff.continuous H
    let hZ := dysonRadialPhaseBranch_properties x hv S hDiff.continuous hUpper hPhase
    let c := H*a^2/2
    let d := H*b^2/2
    ∀ hc : 0 < c,∀ hcd : c ≤ d,∀ f : ℂ → ℂ,
      ContinuousOn f ((dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hc hcd).path '' Icc c d) →
      (c1DysonContourArc S hDiff hDeriv a b).integral f=
        (dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hc hcd).integral f := by
  intro H Z hZ c d hc hcd f hf
  let s := stieltjesSpectralPoint u v
  let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
  let U := dysonGlobalAscentArc x ht hv hMass Z hZ.1 hZ.2 hc hcd
  let ρ (r : ℝ) := H*r^2/2
  let ρ' (r : ℝ) := H*r
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hVel : ContinuousOn U.velocity (Icc c d) := by
    have h := continuousOn_positiveCurveExtension_steep_velocity x ht hv hMass
      (σ := 1) (by norm_num) Z hZ.1 (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZ.2 q)
    exact h.mono (fun r hr => hc.trans_le hr.1)
  have hPathDeriv : ∀ q ∈ Icc c d,HasDerivAt U.path (U.velocity q) q := by
    intro q hq
    exact hasDerivAt_positiveCurveExtension_of_steepPhase x ht hv hMass
      (σ := 1) (by norm_num) Z hZ.1 (fun q => by simpa only [Complex.ofReal_one,mul_one] using hZ.2 q)
      (hc.trans_le hq.1)
  have hρ : ContinuousOn ρ (Icc a b) := by fun_prop
  have hρ' : ContinuousOn ρ' (Icc a b) := by fun_prop
  have hDρ : ∀ r ∈ Icc a b,HasDerivAt ρ (ρ' r) r := by
    intro r _
    convert (((hasDerivAt_id r).pow 2).const_mul H).div_const 2 using 1
    · rfl
    · norm_num [ρ', id_eq] <;> ring
  have hMaps : MapsTo ρ (Icc a b) (Icc c d) := by
    intro r hr
    have hAR : a^2 ≤ r^2 := sq_le_sq₀ ha.le (ha.le.trans hr.1) |>.2 hr.1
    have hRB : r^2 ≤ b^2 := sq_le_sq₀ (ha.le.trans hr.1) (ha.le.trans hab) |>.2 hr.2
    dsimp only [ρ,c,d]
    exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAR hH.le) (by norm_num),
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRB hH.le) (by norm_num)⟩
  let V := U.reparametrize hab hVel hPathDeriv ρ ρ' hρ hρ' hDρ hMaps
  have hEq : EqOn (c1DysonContourArc S hDiff hDeriv a b).path V.path (Icc a b) := by
    intro r hr
    have hRP : 0 < r := ha.trans_le hr.1
    have hρP : 0 < ρ r := by dsimp only [ρ];positivity
    change S r=positiveCurveExtension Z s (ρ r)
    rw [positiveCurveExtension_of_pos Z s hρP]
    exact (dysonRadialPhaseBranch_at_quadratic S hDiff.continuous hH hRP).symm
  calc
    (c1DysonContourArc S hDiff hDeriv a b).integral f=V.integral f :=
      V.integral_eq_of_path_eqOn hab _ hEq f
    _=U.integral f := U.integral_reparametrize_of_endpoints hab hVel hPathDeriv ρ ρ'
      hρ hρ' hDρ hMaps rfl rfl hf

end
end AggarwalHuang
