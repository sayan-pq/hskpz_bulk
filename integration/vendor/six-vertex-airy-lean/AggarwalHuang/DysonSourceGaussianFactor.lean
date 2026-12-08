import AggarwalHuang.DysonMorseComplementGradientNodes

/-!
# The actual Gaussian-polynomial factor at a repeated source

The repeated source contributes its exact positive integer multiplicity.
The remaining entire factor is continuous and real nonzero at the source.
-/

namespace AggarwalHuang

open Complex Set Filter
open scoped Topology

noncomputable section

def dysonSourceGaussianFactor {n : ℕ} (x : Fin n → ℝ) (t E : ℝ)
    (i : Fin n) (w : ℂ) : ℂ := by
  classical
  exact (Finset.univ.filter (fun j => x j ≠ x i)).prod (fun j => w-(x j:ℂ))*
    Complex.exp ((w-(E:ℂ))^2/((2*t:ℝ):ℂ))

theorem gaussianInverseHeatIntegrand_eq_source_factor {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) (w : ℂ) :
    gaussianInverseHeatIntegrand (dysonStartingPolynomial x) t E w=
      (w-(x i:ℂ))^(Finset.univ.filter (fun j => x j=x i)).card*
        dysonSourceGaussianFactor x t E i w := by
  classical
  have hEqual : ((Finset.univ.filter (fun j => x j=x i)).prod (fun j => w-(x j:ℂ)))=
      (w-(x i:ℂ))^(Finset.univ.filter (fun j => x j=x i)).card := by
    calc
      _ = (Finset.univ.filter (fun j => x j=x i)).prod (fun _j => w-(x i:ℂ)) := by
        apply Finset.prod_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = _ := Finset.prod_const _
  unfold gaussianInverseHeatIntegrand dysonStartingPolynomial
  rw [Lagrange.eval_nodal]
  change Finset.univ.prod (fun j : Fin n => w-(x j:ℂ))*_=_
  rw [←Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun j => x j=x i),hEqual]
  unfold dysonSourceGaussianFactor
  ring

theorem continuous_dysonSourceGaussianFactor {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) :
    Continuous (dysonSourceGaussianFactor x t E i) := by
  unfold dysonSourceGaussianFactor
  fun_prop

theorem dysonSourceGaussianFactor_at_source_eq_real {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) :
    dysonSourceGaussianFactor x t E i (x i:ℂ)=
      (((Finset.univ.filter (fun j : Fin n => x j ≠ x i)).prod (fun j => x i-x j))*
        Real.exp ((x i-E)^2/(2*t)):ℝ) := by
  unfold dysonSourceGaussianFactor
  push_cast
  rfl

theorem dysonSourceGaussianFactor_at_source_im {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) :
    (dysonSourceGaussianFactor x t E i (x i:ℂ)).im=0 := by
  rw [dysonSourceGaussianFactor_at_source_eq_real,Complex.ofReal_im]

theorem dysonSourceGaussianFactor_at_source_ne_zero {n : ℕ}
    (x : Fin n → ℝ) (t E : ℝ) (i : Fin n) :
    dysonSourceGaussianFactor x t E i (x i:ℂ) ≠ 0 := by
  classical
  unfold dysonSourceGaussianFactor
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro hEq
  exact (Finset.mem_filter.mp hj).2 (Complex.ofReal_injective hEq.symm)

end
end AggarwalHuang
