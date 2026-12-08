import AggarwalHuang.DysonSourceDirectionLimit
import AggarwalHuang.ImaginaryLevelGeneralDirection
import AggarwalHuang.DysonComplexPhaseBand

/-!
# The actual limiting source direction for phases in a half-integer band

Rotating the fixed phase makes the Gaussian-polynomial factor purely
imaginary. The limiting rotated coefficient has nonzero real part,
which selects a strictly upper limiting direction at repeated sources.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_band_source_direction_limit {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) (k : ℕ) (θ : ℝ)
    (hBand : |θ-Real.pi*((k:ℝ)+1/2)| ≤ 1/2)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,(finiteDysonPhase t E x (W q)).im=θ)
    (hEnd : Tendsto W atTop (𝓝 (x i:ℂ))) :
    ∃ ζ : ℂ,0 < ζ.im ∧ ‖ζ‖=1 ∧
      Tendsto (fun q => (W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ)) atTop (𝓝 ζ) := by
  classical
  let d := (Finset.univ.filter (fun j => x j=x i)).card
  have hd : 0 < d := Finset.card_pos.mpr ⟨i,by simp⟩
  let R : ℂ := (Real.sin θ:ℂ)+(Real.cos θ:ℂ)*I
  have hRre : R.re=Real.sin θ := by
    simp only [R,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  have hRim : R.im=Real.cos θ := by
    simp only [R,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_add]
  have hSin : Real.sin θ ≠ 0 := by
    have h := half_le_abs_sin_of_near_half_integer hBand
    intro he
    rw [he,abs_zero] at h
    norm_num at h
  have hR : R ≠ 0 := by intro he;have h := congrArg Complex.re he;rw [hRre] at h;exact hSin h
  have hNZ (q : Ioi (0:ℝ)) : W q-(x i:ℂ) ≠ 0 := by
    intro he
    have hEq := sub_eq_zero.mp he
    exact (hUpper q).ne' (by rw [hEq];simp)
  let Z : C(Ioi (0:ℝ),ℂ) := ⟨fun q => (W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ),
    (W.continuous.sub continuous_const).div
      (Complex.continuous_ofReal.comp ((W.continuous.sub continuous_const).norm))
      (fun q => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hNZ q)))⟩
  let G : C(Ioi (0:ℝ),ℂ) := ⟨fun q => R*dysonSourceGaussianFactor x t E i (W q),
    continuous_const.mul ((continuous_dysonSourceGaussianFactor x t E i).comp W.continuous)⟩
  let g₀ := R*dysonSourceGaussianFactor x t E i (x i:ℂ)
  have hGEnd : Tendsto G atTop (𝓝 g₀) :=
    ((continuous_dysonSourceGaussianFactor x t E i).continuousAt.tendsto.comp hEnd).const_mul R
  have hg₀ : g₀ ≠ 0 := mul_ne_zero hR (dysonSourceGaussianFactor_at_source_ne_zero x t E i)
  have hgRe : g₀.re ≠ 0 := by
    have hFactorRe : (dysonSourceGaussianFactor x t E i (x i:ℂ)).re ≠ 0 := by
      intro he
      exact (dysonSourceGaussianFactor_at_source_ne_zero x t E i)
        (Complex.ext he (dysonSourceGaussianFactor_at_source_im x t E i))
    dsimp only [g₀]
    rw [Complex.mul_re,hRre,dysonSourceGaussianFactor_at_source_im,mul_zero,sub_zero]
    exact mul_ne_zero hSin hFactorRe
  have hUnit (q : Ioi (0:ℝ)) : ‖Z q‖=1 := by
    change ‖(W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ)‖=1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hNZ q))]
  have hZUpper (q : Ioi (0:ℝ)) : 0 < (Z q).im := by
    change 0 < ((W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ)).im
    rw [Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
    exact div_pos (hUpper q) (norm_pos_iff.mpr (hNZ q))
  have hNonzero (q : Ioi (0:ℝ)) : G q ≠ 0 := by
    apply mul_ne_zero hR
    intro he
    have hF := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E (W q) (fun j hEq =>
      (hUpper q).ne' (by rw [hEq];simp))
    apply hF
    rw [gaussianInverseHeatIntegrand_eq_source_factor x t E i (W q),he,mul_zero]
  have hRotated (q : Ioi (0:ℝ)) :
      (R*gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (W q)).re=0 := by
    have hNode (j : Fin n) : W q ≠ (x j:ℂ) := by
      intro he
      exact (hUpper q).ne' (by rw [he];simp)
    have hExp : Complex.exp (finiteDysonPhase t E x (W q))=
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (W q) := by
      rw [exp_finiteDysonPhase_eq x t E (W q) hNode]
      unfold gaussianInverseHeatIntegrand
      ring
    rw [←hExp,Complex.mul_re,hRre,hRim,Complex.exp_re,Complex.exp_im,hPhase q]
    ring
  have hImag (q : Ioi (0:ℝ)) : ((Z q)^d*G q).re=0 := by
    have hEq : (Z q)^d*G q=R*
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (W q)/
          ((‖W q-(x i:ℂ)‖^d:ℝ):ℂ) := by
      rw [gaussianInverseHeatIntegrand_eq_source_factor x t E i (W q)]
      change ((W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ))^d*(R*dysonSourceGaussianFactor x t E i (W q))=_
      rw [div_pow,Complex.ofReal_pow]
      ring
    rw [hEq,Complex.div_ofReal_re,hRotated q,zero_div]
  exact exists_positive_direction_limit_of_unit_imaginary_level Z G d hd g₀ hGEnd hg₀ hgRe hUnit hZUpper hNonzero hImag

end
end AggarwalHuang
