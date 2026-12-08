import AggarwalHuang.ImaginaryLevelDirection

/-!
# Limiting directions for a general nonreal constant phase

A nonzero limiting coefficient fixes an even power of every cluster
direction. Its nonzero real part excludes real limiting directions.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology ComplexConjugate

noncomputable section

theorem finite_even_power_constant_roots {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : c ≠ 0) :
    {z : ℂ | z^(2*d)-c=0}.Finite := by
  let p : Polynomial ℂ := Polynomial.X^(2*d)-Polynomial.C c
  have hp : p ≠ 0 := by
    intro he
    have h := congrArg (fun q : Polynomial ℂ => q.eval 0) he
    have hExp : 2*d ≠ 0 := by omega
    simp only [p,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,zero_pow hExp,
      Polynomial.eval_C,zero_sub,Polynomial.eval_zero,neg_eq_zero] at h
    exact hc h
  exact (Polynomial.finite_setOf_isRoot hp).subset (by
    intro z hz
    simpa only [Polynomial.IsRoot,p,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C] using hz)

theorem exists_positive_direction_limit_of_unit_imaginary_level
    (Z G : C(Ioi (0:ℝ),ℂ)) (d : ℕ) (hd : 0 < d) (g₀ : ℂ)
    (hGEnd : Tendsto G atTop (𝓝 g₀)) (hg₀ : g₀ ≠ 0) (hgRe : g₀.re ≠ 0)
    (hUnit : ∀ q,‖Z q‖=1) (hUpper : ∀ q,0 < (Z q).im)
    (hNonzero : ∀ q,G q ≠ 0) (hImag : ∀ q,((Z q)^d*G q).re=0) :
    ∃ ζ : ℂ,0 < ζ.im ∧ ‖ζ‖=1 ∧ Tendsto Z atTop (𝓝 ζ) := by
  let c := -(conj g₀)/g₀
  have hConj0 : conj g₀ ≠ 0 := by
    intro he
    apply hg₀
    have h := congrArg conj he
    simpa only [Complex.conj_conj,map_zero] using h
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hConj0) hg₀
  have hRoot : Tendsto (fun q => (Z q)^(2*d)-c) atTop (𝓝 0) := by
    have hRatio := ((Complex.continuous_conj.continuousAt.tendsto.comp hGEnd).neg.div hGEnd hg₀).sub_const c
    change Tendsto (fun q => -(conj (G q))/G q-c) atTop (𝓝 (c-c)) at hRatio
    rw [sub_self] at hRatio
    exact hRatio.congr' (Eventually.of_forall fun q => by
      change -(conj (G q))/G q-c=(Z q)^(2*d)-c
      rw [even_pow_unit_direction_of_imaginary_level (hUnit q) (hNonzero q) d (hImag q)])
  have hBound : Bornology.IsBounded (Set.range Z) := by
    apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset
    rintro z ⟨q,rfl⟩
    simp only [Metric.mem_closedBall,dist_zero_right,hUnit q,le_refl]
  obtain ⟨ζ,-,hEnd⟩ := exists_tendsto_zero_of_bounded_curve_image_zero
    (fun z : ℂ => z^(2*d)-c) (by fun_prop) (finite_even_power_constant_roots hd hc) Z hBound hRoot
  have hNorm : ‖ζ‖=1 := tendsto_nhds_unique
    (continuous_norm.continuousAt.tendsto.comp hEnd)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun q => (hUnit q).symm)))
  have hImagLimit := Complex.continuous_re.continuousAt.tendsto.comp ((hEnd.pow d).mul hGEnd)
  have hZero : (ζ^d*g₀).re=0 := tendsto_nhds_unique hImagLimit
    (tendsto_const_nhds.congr' (Eventually.of_forall fun q => (hImag q).symm))
  have hImLimit := Complex.continuous_im.continuousAt.tendsto.comp hEnd
  have hNonneg : 0 ≤ ζ.im := ge_of_tendsto hImLimit (Eventually.of_forall fun q => (hUpper q).le)
  have hImNe : ζ.im ≠ 0 := by
    intro hReal
    have hRealEq : ζ=(ζ.re:ℂ) := by apply Complex.ext <;> simp [hReal]
    have hPowIm : (ζ^d).im=0 := by
      rw [hRealEq]
      exact (congrArg Complex.im (Complex.ofReal_pow ζ.re d)).symm
    have hPow : ζ^d ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hNorm];norm_num))
    have hPowRe : (ζ^d).re ≠ 0 := by
      intro he
      exact hPow (Complex.ext he hPowIm)
    rw [Complex.mul_re,hPowIm,zero_mul,sub_zero] at hZero
    exact (mul_ne_zero hPowRe hgRe) hZero
  exact ⟨ζ,lt_of_le_of_ne hNonneg (Ne.symm hImNe),hNorm,hEnd⟩

end
end AggarwalHuang
