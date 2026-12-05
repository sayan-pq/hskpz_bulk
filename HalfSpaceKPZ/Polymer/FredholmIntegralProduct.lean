module

public import HalfSpaceKPZ.Polymer.FredholmFiniteAndreief
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Interchanging two factors of a Fredholm determinant kernel -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

/-- At each order of a Fredholm series the two orders of kernel composition
give equal integrated determinants, subject to absolute Fubini. The theorem
also applies to complex contour integrands in real contour coordinates. -/
theorem integral_det_comp_right_eq_integral_det_comp_left
    {X Y ι 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] (A : X → Y → 𝕜) (B : Y → X → 𝕜)
    (hy : ∀ x x', Integrable (fun y ↦ B y x*A x' y) ν)
    (hx : ∀ y y', Integrable (fun x ↦ A x y*B y' x) μ)
    (hJoint : Integrable
      (fun p : (ι → X) × (ι → Y) ↦ (Matrix.of fun i j ↦ A (p.1 i) (p.2 j)).det *
        (Matrix.of fun i j ↦ B (p.2 j) (p.1 i)).det)
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ ν))) :
    (∫ x : ι → X, (Matrix.of fun i j ↦ ∫ y, A (x i) y*B y (x j) ∂ν).det ∂(Measure.pi fun _ ↦ μ)) =
      ∫ y : ι → Y, (Matrix.of fun i j ↦ ∫ x, B (y i) x*A x (y j) ∂μ).det ∂(Measure.pi fun _ ↦ ν) := by
  let ρ : Measure (ι → X) := Measure.pi fun _ ↦ μ
  let η : Measure (ι → Y) := Measure.pi fun _ ↦ ν
  let c := (Nat.factorial (Fintype.card ι):𝕜)
  let L (x : ι → X) := (Matrix.of fun i j ↦ ∫ y, A (x i) y*B y (x j) ∂ν).det
  let R (y : ι → Y) := (Matrix.of fun i j ↦ ∫ x, B (y i) x*A x (y j) ∂μ).det
  let F (p : (ι → X) × (ι → Y)) := (Matrix.of fun i j ↦ A (p.1 i) (p.2 j)).det *
    (Matrix.of fun i j ↦ B (p.2 j) (p.1 i)).det
  have hL x : (∫ y, F (x,y) ∂η) = c*L x := by
    calc
      _ = ∫ y, (Matrix.of fun i j ↦ B (y j) (x i)).det*(Matrix.of fun i j ↦ A (x i) (y j)).det ∂η := by
        apply integral_congr_ae
        exact ae_of_all _ fun y ↦ mul_comm _ _
      _ = _ := integral_det_mul_det_pi ν (fun i y ↦ B y (x i)) (fun i y ↦ A (x i) y)
        (fun i j ↦ hy (x i) (x j))
  have hR y : (∫ x, F (x,y) ∂ρ) = c*R y := by
    have hEq (x : ι → X) : F (x,y) = (Matrix.of fun i j ↦ A (x j) (y i)).det *
        (Matrix.of fun i j ↦ B (y i) (x j)).det := by
      unfold F
      congr 1
      · exact (Matrix.det_transpose (Matrix.of fun i j ↦ A (x i) (y j))).symm
      · exact (Matrix.det_transpose (Matrix.of fun i j ↦ B (y j) (x i))).symm
    simp only [hEq]
    exact integral_det_mul_det_pi μ (fun i x ↦ A x (y i)) (fun i x ↦ B (y i) x)
      (fun i j ↦ hx (y i) (y j))
  have hIF : Integrable F (ρ.prod η) := hJoint
  have hLeft := integral_prod F hIF
  have hRight := integral_prod_symm F hIF
  simp_rw [hL,integral_const_mul] at hLeft
  simp_rw [hR,integral_const_mul] at hRight
  have hC : c ≠ 0 := by unfold c; exact_mod_cast Nat.factorial_ne_zero (Fintype.card ι)
  exact mul_left_cancel₀ hC (hLeft.symm.trans hRight)

end HalfSpaceKPZ.Polymer
