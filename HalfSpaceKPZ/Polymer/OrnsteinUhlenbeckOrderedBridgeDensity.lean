module

public import HalfSpaceKPZ.Polymer.OrnsteinUhlenbeckBridge
public import HalfSpaceKPZ.Polymer.HermiteOUPathDensity

/-! # Telescoping the OU h-transform on finite bridge grids -/

noncomputable section

public section

open Finset Real

namespace HalfSpaceKPZ.Polymer

/-- The determinant of the scalar OU transitions on the labelled coordinates. -/
@[expose] def ouDeterminantTransition {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j ↦ ouElapsedKernel t (x i) (y j)).det

/-- Transition density on one ordering chamber, with the factorial used
to normalize over labelled configurations restored. -/
@[expose] def ouOrderedTransitionDensity {n : ℕ} (t : ℝ) (x y : Fin n → ℝ) : ℝ :=
  (n.factorial : ℝ)*noncollidingOUTransitionDensity (exp (-t)) x y

private def ouVandermondeTimeFactor {n : ℕ} (t : ℝ) (x : Fin n → ℝ) : ℝ :=
  exp (t * ∑ j : Fin n, (j.val:ℝ)) * (Matrix.vandermonde x).det

private theorem ouVandermondeTimeFactor_ne_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : Function.Injective x) (t : ℝ) : ouVandermondeTimeFactor t x ≠ 0 :=
  mul_ne_zero (exp_ne_zero _) (Matrix.det_vandermonde_ne_zero_iff.mpr hx)

private theorem ouOrderedTransitionDensity_eq_ratio {n : ℕ} (s t : ℝ) {x : Fin n → ℝ}
    (y : Fin n → ℝ) (hx : Function.Injective x) :
    ouOrderedTransitionDensity (t-s) x y =
      (ouVandermondeTimeFactor t y/ouVandermondeTimeFactor s x) * ouDeterminantTransition (t-s) x y := by
  let totalDegree := ∑ j : Fin n, (j.val:ℝ)
  have hV := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hF : (n.factorial:ℝ) ≠ 0 := by positivity
  have hE : (∏ j : Fin n, (exp (-(t-s)))^j.val) = exp (s*totalDegree)/exp (t*totalDegree) := by
    simp_rw [← exp_natCast_mul,mul_comm (_:ℝ) (-(t-s))]
    rw [← exp_sum,← Finset.mul_sum,← exp_sub]
    change exp (-(t-s)*totalDegree) = exp (s*totalDegree-t*totalDegree)
    congr 1
    ring
  unfold ouOrderedTransitionDensity noncollidingOUTransitionDensity ouVandermondeTimeFactor
    ouDeterminantTransition ouElapsedKernel
  rw [hE]
  field_simp [hV,hF,exp_ne_zero]
  ring

private theorem prod_fin_consecutive_ratios {m : ℕ} (u : Fin (m+1) → ℝ)
    (hu : ∀ j, u j ≠ 0) :
    (∏ j : Fin m, u j.succ/u j.castSucc) = u (Fin.last m)/u 0 := by
  induction m with
  | zero => simp [show Fin.last 0 = (0 : Fin 1) from rfl,hu]
  | succ m ih =>
    have h := ih (fun i : Fin (m+1) ↦ u i.castSucc) (fun j ↦ hu j.castSucc)
    rw [Fin.prod_univ_castSucc,Fin.succ_last]
    simp only [← Fin.castSucc_succ]
    rw [h]
    simp only [Fin.castSucc_zero]
    field_simp [hu]

private theorem prod_ouOrderedTransitionDensity_eq_endpoint_ratio {n m : ℕ}
    (t : Fin (m+1) → ℝ) (x : Fin (m+1) → Fin n → ℝ)
    (hx : ∀ i, Function.Injective (x i)) :
    (∏ i : Fin m, ouOrderedTransitionDensity (t i.succ-t i.castSucc) (x i.castSucc) (x i.succ)) =
      (ouVandermondeTimeFactor (t (Fin.last m)) (x (Fin.last m))/ouVandermondeTimeFactor (t 0) (x 0)) *
        ∏ i : Fin m, ouDeterminantTransition (t i.succ-t i.castSucc) (x i.castSucc) (x i.succ) := by
  simp_rw [ouOrderedTransitionDensity_eq_ratio _ _ _ (hx _),Finset.prod_mul_distrib]
  rw [prod_fin_consecutive_ratios (fun i ↦ ouVandermondeTimeFactor (t i) (x i))
    (fun i ↦ ouVandermondeTimeFactor_ne_zero (hx i) (t i))]

/-- On every finite grid with distinct coordinates at each observation,
the normalized noncolliding OU bridge density is the product of consecutive
OU determinants divided by the endpoint determinant. All Vandermonde
factors and exponential h-transform factors cancel exactly. -/
theorem ouOrderedBridge_gridDensity_eq_det {n m : ℕ}
    (t : Fin (m+1) → ℝ) (x : Fin (m+1) → Fin n → ℝ)
    (hx : ∀ i, Function.Injective (x i)) :
    (∏ i : Fin m, ouOrderedTransitionDensity (t i.succ-t i.castSucc) (x i.castSucc) (x i.succ)) /
      ouOrderedTransitionDensity (t (Fin.last m)-t 0) (x 0) (x (Fin.last m)) =
    (∏ i : Fin m, ouDeterminantTransition (t i.succ-t i.castSucc) (x i.castSucc) (x i.succ)) /
      ouDeterminantTransition (t (Fin.last m)-t 0) (x 0) (x (Fin.last m)) := by
  rw [prod_ouOrderedTransitionDensity_eq_endpoint_ratio t x hx,
    ouOrderedTransitionDensity_eq_ratio _ _ _ (hx 0)]
  exact mul_div_mul_left _ _ (div_ne_zero
    (ouVandermondeTimeFactor_ne_zero (hx _) _) (ouVandermondeTimeFactor_ne_zero (hx _) _))

end HalfSpaceKPZ.Polymer
