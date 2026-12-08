import Mathlib.MeasureTheory.Integral.Prod

/-! # Genuine outer integrability of products of phase integrals -/
namespace AggarwalHuang
open MeasureTheory
noncomputable section

section
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) [SFinite μ] [SFinite ν] [SFinite ρ]
  (C : X → ℂ) (A : X → Y → ℂ) (B : X → Z → ℂ)

theorem integrable_outer_product_of_phase_integrals
    (hK : Integrable (fun p : X×(Y×Z) => C p.1*A p.1 p.2.1*B p.1 p.2.2) (μ.prod (ν.prod ρ))) :
    Integrable (fun x => C x*(∫ y,A x y ∂ν)*(∫ z,B x z ∂ρ)) μ ∧
    (∫ x,‖C x*(∫ y,A x y ∂ν)*(∫ z,B x z ∂ρ)‖ ∂μ) ≤
      ∫ p : X×(Y×Z),‖C p.1*A p.1 p.2.1*B p.1 p.2.2‖ ∂μ.prod (ν.prod ρ) := by
  let K := fun p : X×(Y×Z) => C p.1*A p.1 p.2.1*B p.1 p.2.2
  have hInner (x : X) : (∫ q : Y×Z,K (x,q) ∂ν.prod ρ)=C x*(∫ y,A x y ∂ν)*(∫ z,B x z ∂ρ) := by
    have hEq : (fun q : Y×Z => K (x,q))=(fun q => C x*(A x q.1*B x q.2)) := funext fun _ => by ring
    rw [hEq,integral_const_mul,integral_prod_mul]
    ring
  have hI := hK.integral_prod_left
  change Integrable (fun x => ∫ q : Y×Z,K (x,q) ∂ν.prod ρ) μ at hI
  simp_rw [hInner] at hI
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ x,(∫ q : Y×Z,‖K (x,q)‖ ∂ν.prod ρ) ∂μ :=
      integral_mono_ae hI.norm hK.norm.integral_prod_left (Filter.Eventually.of_forall fun x => by
        change ‖C x*(∫ y,A x y ∂ν)*(∫ z,B x z ∂ρ)‖ ≤ ∫ q : Y×Z,‖K (x,q)‖ ∂ν.prod ρ
        rw [←hInner]
        exact norm_integral_le_integral_norm _)
    _=_ := (integral_prod _ hK.norm).symm

theorem integral_outer_product_of_phase_integrals_eq
    (hK : Integrable (fun p : X×(Y×Z) => C p.1*A p.1 p.2.1*B p.1 p.2.2) (μ.prod (ν.prod ρ))) :
    (∫ x,C x*(∫ y,A x y ∂ν)*(∫ z,B x z ∂ρ) ∂μ)=
      ∫ p : X×(Y×Z),C p.1*A p.1 p.2.1*B p.1 p.2.2 ∂μ.prod (ν.prod ρ) := by
  rw [integral_prod _ hK]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    have hEq : (fun q : Y×Z => C x*A x q.1*B x q.2)=
        (fun q => C x*(A x q.1*B x q.2)) := funext fun _ => by ring
    change C x*(∫ y,A x y ∂ν)*(∫ z,B x z ∂ρ)=∫ q : Y×Z,C x*A x q.1*B x q.2 ∂ν.prod ρ
    rw [hEq,integral_const_mul,integral_prod_mul]
    ring

end

section
variable {X Y Z ι κ : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [Fintype ι] [Fintype κ]
  (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) [SFinite μ] [SFinite ν] [SFinite ρ]
  (C : X → ℂ) (A : ι → X → Y → ℂ) (B : κ → X → Z → ℂ)

theorem finite_phase_product_integrable_integral_norm_le
    (hK : ∀ i j,Integrable (fun p : X×(Y×Z) => C p.1*A i p.1 p.2.1*B j p.1 p.2.2)
      (μ.prod (ν.prod ρ))) :
    Integrable (fun x => C x*(∑ i,∫ y,A i x y ∂ν)*(∑ j,∫ z,B j x z ∂ρ)) μ ∧
    (∫ x,‖C x*(∑ i,∫ y,A i x y ∂ν)*(∑ j,∫ z,B j x z ∂ρ)‖ ∂μ) ≤
      ∑ i,∑ j,∫ p : X×(Y×Z),‖C p.1*A i p.1 p.2.1*B j p.1 p.2.2‖ ∂μ.prod (ν.prod ρ) := by
  let F := fun (ij : ι×κ) x => C x*(∫ y,A ij.1 x y ∂ν)*(∫ z,B ij.2 x z ∂ρ)
  have hI (ij : ι×κ) : Integrable (F ij) μ :=
    (integrable_outer_product_of_phase_integrals μ ν ρ C (A ij.1) (B ij.2) (hK ij.1 ij.2)).1
  have hSumI : Integrable (fun x => ∑ ij : ι×κ,F ij x) μ := integrable_finsetSum _ (fun ij _ => hI ij)
  have hNormI : Integrable (fun x => ∑ ij : ι×κ,‖F ij x‖) μ :=
    integrable_finsetSum _ (fun ij _ => (hI ij).norm)
  have hEq : (fun x => C x*(∑ i,∫ y,A i x y ∂ν)*(∑ j,∫ z,B j x z ∂ρ))=
      (fun x => ∑ ij : ι×κ,F ij x) := by
    funext x
    simp only [F,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact hSumI
  calc
    _ = (∫ x,‖∑ ij : ι×κ,F ij x‖ ∂μ) := integral_congr_ae (Filter.Eventually.of_forall
      fun x => congrArg norm (congrFun hEq x))
    _ ≤ ∫ x,(∑ ij : ι×κ,‖F ij x‖) ∂μ :=
      integral_mono hSumI.norm hNormI (fun x => norm_sum_le _ _)
    _ = ∑ ij : ι×κ,∫ x,‖F ij x‖ ∂μ := integral_finsetSum _ (fun ij _ => (hI ij).norm)
    _ ≤ ∑ ij : ι×κ,∫ p : X×(Y×Z),‖C p.1*A ij.1 p.1 p.2.1*B ij.2 p.1 p.2.2‖ ∂μ.prod (ν.prod ρ) := by
      exact Finset.sum_le_sum fun ij _ =>
        (integrable_outer_product_of_phase_integrals μ ν ρ C (A ij.1) (B ij.2) (hK ij.1 ij.2)).2
    _=_ := Fintype.sum_prod_type _

end
end
end AggarwalHuang
