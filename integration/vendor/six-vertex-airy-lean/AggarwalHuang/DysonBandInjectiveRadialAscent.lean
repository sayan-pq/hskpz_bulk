import AggarwalHuang.DysonBandGlobalRadialAscent
import AggarwalHuang.DysonSignedRadialInjective

/-! # The actual band radial ascent retains global injectivity -/
namespace AggarwalHuang
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000

theorem exists_dyson_band_global_radial_ascent_injective {m : ℕ} (x : Fin (m+1) → ℝ)
    {t u v : ℝ} (ht : 0 < t) (hv : 0 < v) (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2) :
    let Φ := finiteDysonPhase t (dysonGraphEdge t x u v) x
    let s := stieltjesSpectralPoint u v
    ∃ S : ℝ → ℂ,Function.Injective S ∧ Differentiable ℝ S ∧ Continuous (deriv S) ∧ S 0=s ∧
      (∀ r,0 < (S r).im) ∧
      (∀ r,Φ (S r)=Φ s+((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) ∧
      ((Tendsto (fun r => (S r).re) atTop atTop ∧ Tendsto (fun r => (S r).re) atBot atBot) ∨
        (Tendsto (fun r => (S r).re) atTop atBot ∧ Tendsto (fun r => (S r).re) atBot atTop)) ∧
      ∀ a b : ℝ,∃ γ : DysonContourArc a b,γ.path=S ∧ γ.velocity=deriv S := by
  intro Φ s
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨b,d,hb,hd,hDes,hAsc,hOrth⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  have hDirection : dysonSaddleHessian x u v*d^2=((1*‖dysonSaddleHessian x u v‖:ℝ):ℂ) := by
    simpa only [one_mul] using hAsc
  obtain ⟨W,Z,hWU,hZU,hWP,hZP,hWI,hZI,hWNear,hZNear,hWEnd,hZEnd,hDisjoint⟩ :=
    exists_dyson_band_disjoint_global_steep_branch_pair_from_morse x ht hv hMass k hBand
      (σ := 1) (Or.inl rfl) hG hSrc hTarget d hd hDirection
  have hWPhase : ∀ q,Φ (W q)=Φ s+(q.val:ℂ) := by simpa only [Complex.ofReal_one,mul_one] using hWP
  have hZPhase : ∀ q,Φ (Z q)=Φ s+(q.val:ℂ) := by simpa only [Complex.ofReal_one,mul_one] using hZP
  let S := dysonSignedRadialCurve W Z s ‖dysonSaddleHessian x u v‖
  have hDiff := differentiable_dysonSignedRadialCurve x ht hv hMass hG hSrc hTarget d hd
    W Z hWU hZU hWPhase hZPhase hWNear hZNear
  have hDeriv := continuous_deriv_dysonSignedRadialCurve x ht hv hMass hG hSrc hTarget d hd
    W Z hWU hZU hWPhase hZPhase hWNear hZNear
  have hH : 0 < ‖dysonSaddleHessian x u v‖ :=
    (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hWOff (q : Ioi (0:ℝ)) : W q ≠ s := by
    intro he
    have hp := congrArg Complex.re (hWPhase q)
    rw [he] at hp
    simp only [Complex.add_re,Complex.ofReal_re] at hp
    have hq : 0 < (q:ℝ) := q.property
    linarith only [hp,hq]
  have hZOff (q : Ioi (0:ℝ)) : Z q ≠ s := by
    intro he
    have hp := congrArg Complex.re (hZPhase q)
    rw [he] at hp
    simp only [Complex.add_re,Complex.ofReal_re] at hp
    have hq : 0 < (q:ℝ) := q.property
    linarith only [hp,hq]
  have hSInj : Function.Injective S := injective_dysonSignedRadialCurve W Z s hH hWI hZI hWOff hZOff hDisjoint
  have hBranchEnds := dyson_distinct_ascent_branches_have_opposite_ends x ht (dysonGraphEdge t x u v)
    (Φ s) W Z hWU hZU hWPhase hZPhase (fun q => hDisjoint q q)
  have hEnds := dysonSignedRadialCurve_real_ends_of_branch_ends W Z s hH hBranchEnds
  refine ⟨S,hSInj,hDiff,hDeriv,dysonSignedRadialCurve_zero W Z s _,?_,?_,hEnds,?_⟩
  · exact dysonSignedRadialCurve_upper W Z (by simpa only [s,stieltjesSpectralPoint_im] using hv) hH hWU hZU
  · exact dysonSignedRadialCurve_phase x t (dysonGraphEdge t x u v) W Z s hH hWPhase hZPhase
  · intro a b
    exact ⟨c1DysonContourArc S hDiff hDeriv a b,rfl,rfl⟩


end
end AggarwalHuang
