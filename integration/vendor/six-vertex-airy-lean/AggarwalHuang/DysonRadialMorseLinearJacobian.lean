import AggarwalHuang.DysonRadialMorseArmTransfer
import AggarwalHuang.DysonMorseRayPhaseJacobian
import AggarwalHuang.RadialFarCountTransfer

/-! # A true radial arm has its exact signed linear physical Morse Jacobian -/
namespace AggarwalHuang
open Complex Set Metric
noncomputable section
set_option maxHeartbeats 2600000

theorem exists_dyson_band_radial_arm_morse_linear_jacobian {m : ℕ}
    (x : Fin (m+1) → ℝ) {t u v κ ρ Q α : ℝ} (ht : 0 < t) (hv : 0 < v)
    (hMass : dysonHeightMass x u v=t⁻¹) (k : ℕ)
    (hBand : |(finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)).im-
      Real.pi*((k:ℝ)+1/2)| < 1/2)
    (G : OpenPartialHomeomorph ℂ ℂ)
    (hG : (G : ℂ → ℂ)=dysonSaddleMorseCoordinate x t u v)
    (hSrc : G.source=ball (stieltjesSpectralPoint u v) (v/400))
    (hTarget : closedBall 0 (v/1600) ⊆ G.target) {d : ℂ}
    (hκ : 0 < κ) (hDirection : dysonSaddleHessian x u v*d^2=(κ:ℂ))
    (hd : ‖d‖ ≤ (8/7:ℝ)) (hρ : 0 ≤ ρ) (hSmall : ρ ≤ v/6400)
    (hQ : 0 < Q) (hQMax : Q ≤ κ*ρ^2/2) (hα : α=1 ∨ α= -1)
    (S : ℝ → ℂ) (hDiff : Differentiable ℝ S) (hUpper : ∀ r,0 < (S r).im)
    (hPhase : ∀ r,finiteDysonPhase t (dysonGraphEdge t x u v) x (S r)=
      finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)+
        ((‖dysonSaddleHessian x u v‖*r^2/2:ℝ):ℂ)) :
    ∃ c : ℝ,c ≠ 0 ∧ |c|=‖d‖ ∧ ∀ p : ℝ,0 < α*(c*p) →
      ‖dysonSaddleHessian x u v‖*(c*p)^2/2 ≤ Q →
      S (c*p)=dysonMorseRay G d p ∧ |p| ≤ ρ ∧
        |c| * ‖deriv S (c*p)‖=‖deriv (dysonMorseRay G d) p‖ := by
  let H := ‖dysonSaddleHessian x u v‖
  let η := ‖d‖
  have hH : 0 < H := (dysonSaddleHessian_re_pos x u hv).trans_le (Complex.re_le_norm _)
  have hRel : H*η^2=κ := dysonHessian_norm_mul_direction_norm_sq hκ.le hDirection
  have hη : 0 < η := by
    by_contra h
    have hz : η=0 := le_antisymm (le_of_not_gt h) (norm_nonneg d)
    rw [hz] at hRel
    nlinarith only [hRel,hκ]
  obtain ⟨ε,hε,hRay⟩ := exists_dyson_band_radial_arm_morse_coordinate x ht hv hMass k hBand hG hSrc hTarget
    hκ hDirection hd hρ hSmall hQ hQMax hα S hDiff.continuous hUpper hPhase
  let c := α*ε*η
  have hαSq : α^2=1 := by rcases hα with rfl|rfl <;> norm_num
  have hεSq : ε^2=1 := by rcases hε with rfl|rfl <;> norm_num
  have hcAbs : |c|=η := by
    have hαAbs : |α|=1 := by rcases hα with rfl|rfl <;> norm_num
    have hεAbs : |ε|=1 := by rcases hε with rfl|rfl <;> norm_num
    dsimp only [c]
    rw [abs_mul,abs_mul,hαAbs,hεAbs,one_mul,one_mul,abs_of_pos hη]
  have hc : c ≠ 0 := fun h => by rw [h,abs_zero] at hcAbs;exact hη.ne' hcAbs.symm
  refine ⟨c,hc,hcAbs,fun p hPos hBound => ?_⟩
  have hcSq : c^2=η^2 := by rw [←sq_abs c,hcAbs]
  have hScale (p : ℝ) : H*(c*p)^2/2=κ*p^2/2 := by
    calc
      _ = (H*c^2)*p^2/2 := by ring
      _ = _ := by rw [hcSq,hRel]
  have hpAbs : |p| ≤ ρ := by
    have h := hBound.trans hQMax
    change H*(c*p)^2/2 ≤ κ*ρ^2/2 at h
    rw [hScale] at h
    apply (sq_le_sq₀ (abs_nonneg p) hρ).mp
    rw [sq_abs]
    nlinarith only [h,hκ]
  have hpNe : p ≠ 0 := by intro hp;rw [hp,mul_zero,mul_zero] at hPos;exact (lt_irrefl _ hPos)
  have hNativeNe : c*p ≠ 0 := mul_ne_zero hc hpNe
  have hArgEq : α*(α*(c*p))=c*p := by
    calc
      _ = α^2*(c*p) := by ring
      _ = c*p := by rw [hαSq,one_mul]
  have hPhaseBound : H*(α*(c*p))^2/2 ≤ Q := by simpa only [mul_pow,hαSq,one_mul] using hBound
  have hCoordEq : ε*(α*(c*p))/η=p := by
    have hNum : ε*(α*(c*p))=η*p := by
      calc
        _ = (α^2*ε^2)*(η*p) := by dsimp only [c];ring
        _ = η*p := by rw [hαSq,hεSq,one_mul,one_mul]
    rw [hNum]
    field_simp
  have hPoint := hRay (α*(c*p)) hPos hPhaseBound
  rw [hArgEq,hCoordEq] at hPoint
  have hActual := deriv_quadratic_ascent_eq_inverse_phase x ht hH (dysonGraphEdge t x u v)
    (finiteDysonPhase t (dysonGraphEdge t x u v) x (stieltjesSpectralPoint u v)) S hDiff hUpper hPhase hNativeNe
  have hMorse := norm_dysonMorseRay_deriv_eq_phaseInverseGradient x ht hv hMass G hG hSrc hTarget hd hSmall hpAbs
    hκ (Or.inl rfl) (by simpa only [one_mul] using hDirection) hpNe
  refine ⟨hPoint,hpAbs,?_⟩
  rw [hcAbs,hActual,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hNormProduct : |H*(c*p)|=H*(η*|p|) := by
    calc
      _ = |H| * |c*p| := abs_mul _ _
      _ = _ := by rw [abs_of_pos hH,abs_mul,hcAbs]
  rw [hNormProduct,hPoint,hMorse]
  change η*(H*(η*|p|)*‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (dysonMorseRay G d p))⁻¹‖)=_
  calc
    _ = (H*η^2)*|p| * ‖(deriv (finiteDysonPhase t (dysonGraphEdge t x u v) x) (dysonMorseRay G d p))⁻¹‖ := by ring
    _ = _ := by rw [hRel]

end
end AggarwalHuang
