import AggarwalHuang.DysonSourceHeightVelocity
import AggarwalHuang.ImaginaryLevelDirection

/-!
# The actual limiting direction at a repeated source endpoint

The Gaussian-polynomial factor fixes an even power of the unit direction.
Connectedness selects one of its finite roots. The verified cone estimate
keeps that limiting direction strictly in the upper half-plane.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

theorem exists_dyson_source_direction_limit {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) (k : ℕ)
    (W : C(Ioi (0:ℝ),ℂ)) (hUpper : ∀ q,0 < (W q).im)
    (hPhase : ∀ q,(finiteDysonPhase t E x (W q)).im=Real.pi*((k:ℝ)+1/2))
    (hEnd : Tendsto W atTop (𝓝 (x i:ℂ))) :
    ∃ ζ : ℂ,0 < ζ.im ∧ ‖ζ‖=1 ∧
      ζ^(2*(Finset.univ.filter (fun j => x j=x i)).card)= -1 ∧
      Tendsto (fun q => (W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ)) atTop (𝓝 ζ) := by
  classical
  let d := (Finset.univ.filter (fun j => x j=x i)).card
  have hd : 0 < d := Finset.card_pos.mpr ⟨i,by simp⟩
  have hNZ (q : Ioi (0:ℝ)) : W q-(x i:ℂ) ≠ 0 := by
    intro he
    have hEq := sub_eq_zero.mp he
    exact (hUpper q).ne' (by rw [hEq]; simp)
  let Z : C(Ioi (0:ℝ),ℂ) := ⟨fun q => (W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ),
    (W.continuous.sub continuous_const).div
      (Complex.continuous_ofReal.comp ((W.continuous.sub continuous_const).norm))
      (fun q => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hNZ q)))⟩
  let G : C(Ioi (0:ℝ),ℂ) := ⟨fun q => dysonSourceGaussianFactor x t E i (W q),
    (continuous_dysonSourceGaussianFactor x t E i).comp W.continuous⟩
  have hUnit (q : Ioi (0:ℝ)) : ‖Z q‖=1 := by
    change ‖(W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ)‖=1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hNZ q))]
  have hGNonzero (q : Ioi (0:ℝ)) : G q ≠ 0 := by
    intro he
    have hF := gaussianInverseHeatIntegrand_ne_zero_of_not_start x t E (W q) (fun j hEq =>
      (hUpper q).ne' (by rw [hEq]; simp))
    apply hF
    rw [gaussianInverseHeatIntegrand_eq_source_factor x t E i (W q)]
    change _*G q=0
    rw [he,mul_zero]
  have hImag (q : Ioi (0:ℝ)) : ((Z q)^d*G q).re=0 := by
    have hEq : (Z q)^d*G q=
        gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E (W q)/
          ((‖W q-(x i:ℂ)‖^d:ℝ):ℂ) := by
      rw [gaussianInverseHeatIntegrand_eq_source_factor x t E i (W q)]
      change ((W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ))^d*G q=
        (W q-(x i:ℂ))^d*G q/((‖W q-(x i:ℂ)‖^d:ℝ):ℂ)
      rw [div_pow,Complex.ofReal_pow]
      ring
    rw [hEq,Complex.div_ofReal_re,
      re_gaussianInverseHeatIntegrand_eq_zero_of_halfPhase x t E k (hUpper q) (hPhase q),zero_div]
  obtain ⟨ζ,hRoot,hNorm,hDirection⟩ := exists_direction_limit_of_unit_imaginary_level Z G d hd
    (dysonSourceGaussianFactor x t E i (x i:ℂ))
    ((continuous_dysonSourceGaussianFactor x t E i).continuousAt.tendsto.comp hEnd)
    (dysonSourceGaussianFactor_at_source_ne_zero x t E i)
    (dysonSourceGaussianFactor_at_source_im x t E i) hUnit hGNonzero hImag
  obtain ⟨K,hK,hCone⟩ := eventually_dysonSource_halfPhase_cone x t E i k W
    (Eventually.of_forall hUpper) (Eventually.of_forall hPhase) hEnd
  have hOne : ∀ᶠ q in atTop,(1:ℝ) ≤ K*(Z q).im := hCone.mono fun q hq => by
    have hR : 0 < ‖W q-(x i:ℂ)‖ := norm_pos_iff.mpr (hNZ q)
    change 1 ≤ K*((W q-(x i:ℂ))/(‖W q-(x i:ℂ)‖:ℂ)).im
    rw [Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,sub_zero]
    rw [←mul_div_assoc]
    exact (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hq)
  have hLimit : Tendsto (fun q : Ioi (0:ℝ) => K*(Z q).im) atTop (𝓝 (K*ζ.im)) :=
    (Complex.continuous_im.continuousAt.tendsto.comp hDirection).const_mul K
  have hLower : 1 ≤ K*ζ.im := ge_of_tendsto (x := (atTop : Filter (Ioi (0:ℝ)))) hLimit hOne
  have hPos : 0 < ζ.im := by
    by_contra hNot
    have hProd := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hK) (le_of_not_gt hNot)
    linarith only [hLower,hProd]
  exact ⟨ζ,hPos,hNorm,hRoot,hDirection⟩

end
end AggarwalHuang
