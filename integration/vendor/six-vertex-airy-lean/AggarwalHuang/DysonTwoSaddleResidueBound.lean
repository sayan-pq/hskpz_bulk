import AggarwalHuang.DysonTwoSaddlePhaseGauge
import AggarwalHuang.DysonTwoSaddleCrossingResidue

/-!
# Inverse-distance control of the complete two-saddle crossing residue
-/

namespace AggarwalHuang

open Complex Set MeasureTheory
open scoped ComplexConjugate

noncomputable section

theorem finiteDysonPhase_sub_observations {n : ℕ} (x : Fin n → ℝ) {t : ℝ}
    (ht : t≠0) (y z : ℝ) (w : ℂ) :
    finiteDysonPhase t y x w-finiteDysonPhase t z x w=
      (((z-y)/t:ℝ):ℂ)*w+(((y^2-z^2)/(2*t):ℝ):ℂ) := by
  unfold finiteDysonPhase
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht]
  ring

theorem smallSupport_dysonTwoSaddle_crossing_sign
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹) :
    (dysonGraphEdge t x u₂ v₂-dysonGraphEdge t x u₁ v₁)*
      ((u₁+u₂)/2+(v₂-v₁)/4-u₁)≤0 := by
  have hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂ := hMass₁.trans hMass₂.symm
  by_cases hu : u₁≤u₂
  · have hDrop := smallSupport_dysonHeight_drop_of_equal_mass hx hu₁ hu₂ hu hv₁ hv₂ hv₁' hv₂' hMass
    have hY := dysonGraphEdge_le_of_two_positiveSaddles x ht hv₁ hv₂ hMass₁ hMass₂ hu
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hY) (by linarith only [hDrop,hu])
  · have hu' : u₂≤u₁ := (lt_of_not_ge hu).le
    have hDrop := smallSupport_dysonHeight_drop_of_equal_mass hx hu₂ hu₁ hu' hv₂ hv₁ hv₂' hv₁' hMass.symm
    have hY := dysonGraphEdge_le_of_two_positiveSaddles x ht hv₂ hv₁ hMass₂ hMass₁ hu'
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hY) (by linarith only [hDrop,hu'])

/-- The complete crossed-pole contribution, with the true saddle gauge,
is bounded by inverse observation distance for actual near-edge saddles. -/
theorem norm_smallSupport_dysonTwoSaddle_phase_residue_le
    {m : ℕ} {x : Fin (m+1) → ℝ} (hx : ∀ i, |x i|≤(1/100:ℝ))
    {a t u₁ v₁ u₂ v₂ : ℝ} (ht : 0<t) (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁<(1/16:ℝ)) (hv₂' : v₂<(1/16:ℝ))
    (hMass₁ : dysonHeightMass x u₁ v₁=t⁻¹) (hMass₂ : dysonHeightMass x u₂ v₂=t⁻¹)
    (hY : dysonGraphEdge t x u₁ v₁≠dysonGraphEdge t x u₂ v₂)
    (ha : a<u₂-1/16+v₂/2) (Γ : DysonEnclosingContour a (u₂+v₂/2))
    (hLeft : ∀ q∈Icc a (u₂-1/16+v₂/2), (Γ.upper.path q).re≤u₂-1/16+v₂/2)
    (hRight : ∀ q∈Icc (u₂-1/16+v₂/2) (u₂+v₂/2),
      Γ.upper.path q=(q:ℂ)+((2*(u₂+v₂/2-q):ℝ):ℂ)*I)
    (hConj : ∀ q, Γ.lower.path q=conj (Γ.upper.path q)) :
    let y₁ := dysonGraphEdge t x u₁ v₁
    let y₂ := dysonGraphEdge t x u₂ v₂
    let s₁ := stieltjesSpectralPoint u₁ v₁
    let s₂ := stieltjesSpectralPoint u₂ v₂
    ‖Complex.exp (-finiteDysonPhase t y₁ x s₁+finiteDysonPhase t y₂ x s₂)*
      Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then
        Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w) else 0)‖≤
      2*t/|y₂-y₁| := by
  intro y₁ y₂ s₁ s₂
  let β := (y₂-y₁)/t
  let κ := (y₁^2-y₂^2)/(2*t)
  let U := (u₁+u₂)/2+(v₂-v₁)/4
  let V := (v₁+v₂)/2+(u₂-u₁)
  let G := Complex.exp (-finiteDysonPhase t y₁ x s₁+finiteDysonPhase t y₂ x s₂)
  let P (w : ℂ) := Complex.exp ((β:ℂ)*w+(κ:ℂ))
  let H (w : ℂ) := P w/(β:ℂ)
  have hβ : β≠0 := div_ne_zero (sub_ne_zero.mpr hY.symm) ht.ne'
  have hH (w : ℂ) : HasDerivAt H (P w) w := by
    have h := ((((hasDerivAt_id w).const_mul (β:ℂ)).add_const (κ:ℂ)).cexp).div_const (β:ℂ)
    convert h using 1 <;>
      simp only [H,P,id_eq,mul_one,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hβ)]
  have hPhase (w : ℂ) : Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w)=P w := by
    rw [finiteDysonPhase_sub_observations x ht.ne']
  have hR := smallSupport_dysonTwoSaddle_crossing_integral_of_primitive hx hu₁ hu₂ hv₁ hv₂ hv₁' hv₂'
    (hMass₁.trans hMass₂.symm) ha Γ hLeft hRight hConj (P:=P) (H:=H) (by unfold P; fun_prop) hH
  dsimp only at hR
  change Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then P w else 0)=
    H ((U:ℂ)+(V:ℂ)*I)-H ((U:ℂ)-(V:ℂ)*I) at hR
  have hSign := smallSupport_dysonTwoSaddle_crossing_sign hx ht hu₁ hu₂ hv₁ hv₂ hv₁'.le hv₂'.le hMass₁ hMass₂
  have hNorm (w : ℂ) (hw : w.re=U) : ‖G*H w‖≤1/|β| := by
    have hN := norm_exp_twoSaddle_phase_gauge_le_one x ht hv₁ hv₂ hMass₁ hMass₂ w
      (by rw [hw]; exact hSign)
    dsimp only at hN
    have hEq : G*P w=Complex.exp (finiteDysonPhase t y₁ x w-finiteDysonPhase t y₂ x w-
        finiteDysonPhase t y₁ x s₁+finiteDysonPhase t y₂ x s₂) := by
      rw [← hPhase w]
      unfold G
      rw [← Complex.exp_add]
      congr 1
      ring
    change ‖G*(P w/(β:ℂ))‖≤1/|β|
    rw [← mul_div_assoc,norm_div,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (by rw [hEq]; exact hN) (abs_nonneg β)
  have hUpper := hNorm ((U:ℂ)+(V:ℂ)*I) (by simp [Complex.add_re,Complex.mul_re])
  have hLower := hNorm ((U:ℂ)-(V:ℂ)*I) (by simp [Complex.sub_re,Complex.mul_re])
  simp_rw [hPhase]
  change ‖G*Γ.integral (fun w => if dysonPairDescentReal u₁ v₁ w.im<w.re then P w else 0)‖≤_
  rw [hR,mul_sub]
  refine (norm_sub_le _ _).trans ((add_le_add hUpper hLower).trans_eq ?_)
  dsimp only [β]
  rw [abs_div,abs_of_pos ht]
  field_simp [ht.ne',abs_ne_zero.mpr (sub_ne_zero.mpr hY.symm)]
  ring

end
end AggarwalHuang
