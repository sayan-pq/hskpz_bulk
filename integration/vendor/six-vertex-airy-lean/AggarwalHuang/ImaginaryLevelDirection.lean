import AggarwalHuang.FiniteZeroCurveEndpoint
import Mathlib.Algebra.Polynomial.Roots

/-!
# A finite limiting direction at a real zero on an imaginary level

For a unit direction, a purely imaginary power times a nonzero
coefficient fixes an even power of that direction. A continuous curve
with a real limiting coefficient therefore converges to one of the
finitely many roots of minus one.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology ComplexConjugate

noncomputable section

theorem even_pow_unit_direction_of_imaginary_level {z g : ℂ} (hz : ‖z‖=1)
    (hg : g ≠ 0) (d : ℕ) (hIm : (z^d*g).re=0) :
    z^(2*d)= -(conj g)/g := by
  have hPure : z^d*g= -(conj (z^d*g)) := by
    apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,hIm,neg_zero,neg_neg]
  have hUnit : z*conj z=1 := by
    rw [Complex.mul_conj]
    have h := Complex.sq_norm z
    rw [hz,one_pow] at h
    rw [←h,Complex.ofReal_one]
  apply (eq_div_iff hg).mpr
  calc
    z^(2*d)*g = z^d*(z^d*g) := by rw [show 2*d=d+d by omega,pow_add]; ring
    _ = z^d*(-conj (z^d*g)) := congrArg (fun a => z^d*a) hPure
    _ = -((z*conj z)^d*conj g) := by rw [map_mul,map_pow,mul_pow]; ring
    _ = -conj g := by rw [hUnit,one_pow,one_mul]

theorem finite_even_power_minus_one_roots {d : ℕ} (hd : 0 < d) :
    {z : ℂ | z^(2*d)+1=0}.Finite := by
  let p : Polynomial ℂ := Polynomial.X^(2*d)+Polynomial.C 1
  have hp : p ≠ 0 := by
    intro he
    have h := congrArg (fun q : Polynomial ℂ => q.eval 0) he
    have hExp : 2*d ≠ 0 := by omega
    simp only [p,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,zero_pow hExp,
      Polynomial.eval_C,zero_add,Polynomial.eval_zero] at h
    exact one_ne_zero h
  exact (Polynomial.finite_setOf_isRoot hp).subset (by
    intro z hz
    simpa only [Polynomial.IsRoot,p,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C] using hz)

theorem exists_direction_limit_of_unit_imaginary_level
    (Z G : C(Ioi (0:ℝ),ℂ)) (d : ℕ) (hd : 0 < d) (g₀ : ℂ)
    (hGEnd : Tendsto G atTop (𝓝 g₀)) (hg₀ : g₀ ≠ 0) (hgReal : g₀.im=0)
    (hUnit : ∀ q,‖Z q‖=1) (hNonzero : ∀ q,G q ≠ 0)
    (hImag : ∀ q,((Z q)^d*G q).re=0) :
    ∃ ζ : ℂ,ζ^(2*d)= -1 ∧ ‖ζ‖=1 ∧ Tendsto Z atTop (𝓝 ζ) := by
  have hRoot : Tendsto (fun q => (Z q)^(2*d)+1) atTop (𝓝 0) := by
    have hRatio := ((Complex.continuous_conj.continuousAt.tendsto.comp hGEnd).neg.div hGEnd hg₀).add_const 1
    have hConj : conj g₀=g₀ := by
      apply Complex.ext <;> simp only [Complex.conj_re,Complex.conj_im,hgReal,neg_zero]
    simp only [hConj,neg_div,div_self hg₀,neg_add_cancel] at hRatio
    exact hRatio.congr' (Eventually.of_forall fun q => by
      change -(conj (G q))/(G q)+1=(Z q)^(2*d)+1
      rw [even_pow_unit_direction_of_imaginary_level (hUnit q) (hNonzero q) d (hImag q)])
  have hBound : Bornology.IsBounded (Set.range Z) := by
    apply (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset
    rintro z ⟨q,rfl⟩
    simp only [Metric.mem_closedBall,dist_zero_right,hUnit q,le_refl]
  obtain ⟨ζ,hζ,hEnd⟩ := exists_tendsto_zero_of_bounded_curve_image_zero
    (fun z : ℂ => z^(2*d)+1) (by fun_prop) (finite_even_power_minus_one_roots hd) Z hBound hRoot
  have hNorm : ‖ζ‖=1 := tendsto_nhds_unique
    (continuous_norm.continuousAt.tendsto.comp hEnd)
    (tendsto_const_nhds.congr' (Eventually.of_forall (fun q => (hUnit q).symm)))
  exact ⟨ζ,eq_neg_of_add_eq_zero_left hζ,hNorm,hEnd⟩

end
end AggarwalHuang
