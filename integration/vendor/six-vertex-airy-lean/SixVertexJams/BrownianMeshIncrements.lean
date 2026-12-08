import AHPortCompat
import SixVertexJams.BrownianLaw
import SixVertexJams.DyadicBrownianJointLaw

/-!
# Independent Brownian increments on an arbitrary finite mesh
-/

namespace SixVertexJams.Brownian

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators NNReal

noncomputable section

/-- Successive increments evaluated at a mesh of unit times. -/
def meshIncrements {m : ℕ} (u : Fin (m + 1) → UnitTime) (f : UnitPath) (i : Fin m) : ℝ :=
  f (u i.succ) - f (u i.castSucc)

theorem continuous_meshIncrements {m : ℕ} (u : Fin (m + 1) → UnitTime) :
    Continuous (meshIncrements u) :=
  continuous_pi fun i => (continuous_eval_const (x := u i.succ)).sub
    (continuous_eval_const (x := u i.castSucc))

private theorem meshIncrement_covariance {m : ℕ} (u : Fin (m + 1) → UnitTime)
    (hu : Monotone (fun j => (u j : ℝ))) (i j : Fin m) :
    min (u i.succ : ℝ) (u j.succ : ℝ) - min (u i.succ : ℝ) (u j.castSucc : ℝ) -
      min (u i.castSucc : ℝ) (u j.succ : ℝ) + min (u i.castSucc : ℝ) (u j.castSucc : ℝ) =
      if i = j then (u i.succ : ℝ) - (u i.castSucc : ℝ) else 0 := by
  have hS (k : Fin m) : (u k.castSucc : ℝ) ≤ (u k.succ : ℝ) := hu (by
    change k.val ≤ k.val + 1
    omega)
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hC : (u i.succ : ℝ) ≤ (u j.castSucc : ℝ) := hu (by
      change i.val + 1 ≤ j.val
      omega)
    rw [min_eq_left (hC.trans (hS j)), min_eq_left hC,
      min_eq_left ((hS i).trans (hC.trans (hS j))), min_eq_left ((hS i).trans hC), if_neg hij.ne]
    ring
  · rw [if_pos rfl, min_self, min_eq_right (hS i), min_eq_left (hS i), min_self]
    ring
  · have hC : (u j.succ : ℝ) ≤ (u i.castSucc : ℝ) := hu (by
      change j.val + 1 ≤ i.val
      omega)
    rw [min_eq_right (hC.trans (hS i)), min_eq_right ((hS j).trans (hC.trans (hS i))),
      min_eq_right hC, min_eq_right ((hS j).trans hC), if_neg hji.ne']
    ring

/-- The mesh increments are independent centered Gaussians, with
variances equal to the corresponding consecutive time differences. -/
theorem brownianUnitMeasure_meshIncrements {m : ℕ} (u : Fin (m + 1) → UnitTime)
    (hu : Monotone (fun j => (u j : ℝ))) :
    brownianUnitMeasure.map (meshIncrements u) =
      Measure.pi (fun i : Fin m => gaussianReal 0 ((u i.succ : ℝ) - u i.castSucc).toNNReal) := by
  let D (i : Fin m) : ℝ := (u i.succ : ℝ) - u i.castSucc
  have hD (i : Fin m) : 0 ≤ D i := sub_nonneg.mpr (hu (by change i.val ≤ i.val + 1; omega))
  let ν := Measure.pi (fun i : Fin m => gaussianReal 0 (D i).toNNReal)
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hX := (continuous_meshIncrements u).measurable
  haveI : IsProbabilityMeasure (brownianUnitMeasure.map (meshIncrements u)) :=
    Measure.isProbabilityMeasure_map hX.aemeasurable
  change brownianUnitMeasure.map (meshIncrements u) = ν
  apply finiteRealMeasure_ext_of_linear_combinations
  intro a
  let L (v : Fin m → ℝ) := ∑ i, a i * v i
  have hL : Measurable L := (continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (continuous_apply i))).measurable
  let U (i : Fin m × Bool) := if i.2 then u i.1.succ else u i.1.castSucc
  let A (i : Fin m × Bool) := if i.2 then a i.1 else -a i.1
  have hEq : L ∘ meshIncrements u = fun p => ∑ i, A i * p (U i) := by
    funext p
    unfold L
    rw [Function.comp_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    simp only [U, A, if_true, Bool.false_eq_true, if_false, meshIncrements]
    ring
  have hIndep : iIndepFun (fun i (v : Fin m → ℝ) => v i) ν :=
    iIndepFun_pi (X := fun _ : Fin m => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  have hMarg (i : Fin m) : ν.map (fun v : Fin m → ℝ => v i) = gaussianReal 0 (D i).toNNReal :=
    (measurePreserving_eval (fun i : Fin m => gaussianReal 0 (D i).toNNReal) i).map_eq
  have hν : ν.map L = gaussianReal 0 (∑ i, (a i ^ 2).toNNReal * (D i).toNNReal) :=
    gaussianReal_sum_independent_centered hIndep (fun _ => measurable_pi_apply _) _ hMarg a Finset.univ
  change (brownianUnitMeasure.map (meshIncrements u)).map L = ν.map L
  rw [Measure.map_map hL hX, hEq, brownianUnitMeasure_linearCombination_gaussian, hν]
  congr 1
  have hV : (∑ i, ∑ j, (A i * A j) * min (U i : ℝ) (U j : ℝ)) =
      ∑ i, a i ^ 2 * D i := by
    let C (i j : Fin m) :=
      min (u i.succ : ℝ) (u j.succ : ℝ) - min (u i.succ : ℝ) (u j.castSucc : ℝ) -
        min (u i.castSucc : ℝ) (u j.succ : ℝ) + min (u i.castSucc : ℝ) (u j.castSucc : ℝ)
    calc
      _ = ∑ i : Fin m, ∑ j : Fin m, a i * a j * C i j := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [A, U, C, if_true, Bool.false_eq_true, if_false]
        ring
      _ = _ := by
        have hC (i j : Fin m) : C i j = if i = j then D i else 0 := meshIncrement_covariance u hu i j
        simp_rw [hC, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, pow_two]
  apply NNReal.eq
  rw [hV, Real.coe_toNNReal _ (Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hD i)))]
  simp only [NNReal.coe_sum, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ (hD _)]

end

end SixVertexJams.Brownian
