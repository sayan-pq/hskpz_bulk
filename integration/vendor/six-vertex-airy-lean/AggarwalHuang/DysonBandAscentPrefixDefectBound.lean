import AggarwalHuang.DysonMorsePrefixDefectBound
import AggarwalHuang.DysonBandPhaseBranchMorseCoordinate
import AggarwalHuang.DysonGlobalSteepArcs
import AggarwalHuang.DysonGeneralSaddleDirections
import AggarwalHuang.DysonBandMorseScale

/-! # Source-only control of the small-phase prefix of an actual ascent branch -/
namespace AggarwalHuang
open Complex Set Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000

theorem dyson_band_ascent_prefix_reflected_defect_le_four_pi {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v P a b : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| ≤ 1/4)
    (hP : 1000000 ≤ P)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,finiteDysonPhase t (dysonGraphEdge t x u v) x (W q)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+(q.val:ℂ))
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 256*(P^2)⁻¹)
    {z : ℂ} (hzUpper : 0 < z.im)
    (hNo : z ∉ positiveCurveExtension W (stieltjesSpectralPoint u v) '' Icc a b) :
    ‖nativeReflectedSimplePoleLogDefect
      (dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab) z‖ ≤ 4*Real.pi := by
  let H := ‖dysonSaddleHessian x u v‖
  let ρ := v/6400
  let Q := H*ρ^2/2
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hρ : 0 < ρ := by dsimp only [ρ];positivity
  have hQ : 0 < Q := by dsimp only [Q];positivity
  have hBand' : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2 := lt_of_le_of_lt hBand (by norm_num)
  have hMorse := one_le_five_sq_height_mul_norm_dysonSaddleHessian_of_phaseBand x ht hv k hBand'.le
  have hQLower : 1/(10*(6400:ℝ)^2) ≤ Q := by
    dsimp only [Q,ρ,H]
    nlinarith only [hMorse]
  have hP0 : 0 < P := by linarith only [hP]
  have hBudget : 256*(P^2)⁻¹ ≤ 1/(10*(6400:ℝ)^2) := by
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (sq_pos_of_pos hP0)).mpr
    nlinarith only [sq_nonneg (P-1000000),hP]
  have hbQ : b ≤ Q := hb.trans (hBudget.trans hQLower)
  obtain ⟨G,hG,hSrc,hTarget,-,-⟩ := exists_dysonSaddleMorse_inverse x ht hv hMass
  obtain ⟨_d,c,_hd,hc,_hDes,hAsc,_hOrth⟩ := exists_unit_opposite_phase_directions (dysonSaddleHessian x u v)
  have hDirection : dysonSaddleHessian x u v*c^2=((1*H:ℝ):ℂ) := by simpa only [one_mul,H] using hAsc
  obtain ⟨ε,hε,hRay⟩ := exists_dyson_band_phase_branch_morse_coordinate x ht hv hMass k hBand'
    (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ)= -1) hG hSrc hTarget hH hDirection
    (by rw [hc];norm_num) hρ.le le_rfl hQ le_rfl W hUpper
    (fun q => by simpa only [Complex.ofReal_one,mul_one] using hPhase q)
  let r := fun q : ℝ => ε*Real.sqrt (2*q/H)
  let U := dysonGlobalAscentArc x ht hv hMass W hUpper hPhase ha hab
  have hMap (q : ℝ) (hq : q ∈ Icc a b) : (r q:ℂ)*c ∈ closedBall 0 (v/1600) := by
    have hq0 : 0 < q := ha.trans_le hq.1
    have hqQ : q ≤ Q := hq.2.trans hbQ
    have hRoot : Real.sqrt (2*q/H) ≤ ρ := by
      apply (Real.sqrt_le_left hρ.le).mpr
      apply (div_le_iff₀ hH).mpr
      dsimp only [Q] at hqQ
      nlinarith only [hqQ]
    have hεAbs : |ε|=1 := by rcases hε with h|h <;> rw [h] <;> norm_num
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,hc,mul_one]
    dsimp only [r]
    rw [abs_mul,hεAbs,one_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hRoot.trans (by dsimp only [ρ];linarith only [hv])
  have hURay (q : ℝ) (hq : q ∈ Icc a b) : U.path q=G.symm ((r q:ℂ)*c) := by
    have hq0 : 0 < q := ha.trans_le hq.1
    change positiveCurveExtension W (stieltjesSpectralPoint u v) q=G.symm ((r q:ℂ)*c)
    rw [positiveCurveExtension_of_pos W _ hq0]
    exact hRay ⟨q,hq0⟩ (hq.2.trans hbQ)
  apply norm_nativeReflectedSimplePoleLogDefect_le_of_dysonMorse_phase_prefix x ht hv hMass hG hSrc hTarget
    hab U r (norm_ne_zero_iff.mp (by rw [hc];norm_num)) hMap hURay
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v))
    (fun q hq => by
      have hq0 : 0 < q := ha.trans_le hq.1
      change finiteDysonPhase t (dysonGraphEdge t x u v) x
        (positiveCurveExtension W (stieltjesSpectralPoint u v) q)=_
      rw [positiveCurveExtension_of_pos W _ hq0]
      exact hPhase ⟨q,hq0⟩) hzUpper hNo

end
end AggarwalHuang
