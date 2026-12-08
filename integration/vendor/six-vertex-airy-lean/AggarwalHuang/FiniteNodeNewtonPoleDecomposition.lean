import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Algebra.BigOperators.Fin

/-! # Finite Newton pole terms with repeated nodes retained explicitly -/
namespace AggarwalHuang
open Complex Set
noncomputable section
set_option maxHeartbeats 1800000

def finiteNodeDenominator (nodes : List ℂ) (z : ℂ) : ℂ :=
  (nodes.map (fun a => z-a)).prod

def finiteNodeNewtonRemainder : List ℂ → (ℂ → ℂ) → (ℂ → ℂ)
  | [],f => f
  | a::as,f => finiteNodeNewtonRemainder as (dslope f a)

def finiteNodeNewtonPolePart : List ℂ → (ℂ → ℂ) → (ℂ → ℂ)
  | [],_ => 0
  | a::as,f => fun z => f a/finiteNodeDenominator (a::as) z+
      finiteNodeNewtonPolePart as (dslope f a) z

@[simp] theorem finiteNodeDenominator_nil (z : ℂ) : finiteNodeDenominator [] z=1 := rfl
@[simp] theorem finiteNodeDenominator_cons (a : ℂ) (nodes : List ℂ) (z : ℂ) :
    finiteNodeDenominator (a::nodes) z=(z-a)*finiteNodeDenominator nodes z := by
  simp only [finiteNodeDenominator,List.map_cons,List.prod_cons]

theorem finiteNodeDenominator_ne_zero (nodes : List ℂ) {z : ℂ}
    (hNo : ∀ a ∈ nodes,z ≠ a) : finiteNodeDenominator nodes z ≠ 0 := by
  induction nodes with
  | nil => simp
  | cons a as ih =>
    rw [finiteNodeDenominator_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (hNo a List.mem_cons_self))
      (ih (fun b hb => hNo b (List.mem_cons_of_mem a hb)))

theorem finiteNode_newton_pole_decomposition (nodes : List ℂ) (f : ℂ → ℂ) {z : ℂ}
    (hNo : ∀ a ∈ nodes,z ≠ a) :
    f z/finiteNodeDenominator nodes z=
      finiteNodeNewtonRemainder nodes f z+finiteNodeNewtonPolePart nodes f z := by
  induction nodes generalizing f with
  | nil => simp [finiteNodeNewtonRemainder,finiteNodeNewtonPolePart]
  | cons a as ih =>
    have hza : z-a ≠ 0 := sub_ne_zero.mpr (hNo a List.mem_cons_self)
    have hTail : ∀ b ∈ as,z ≠ b := fun b hb => hNo b (List.mem_cons_of_mem a hb)
    have hD := finiteNodeDenominator_ne_zero as hTail
    have hSlope := sub_smul_dslope f a z
    simp only [smul_eq_mul] at hSlope
    calc
      f z/finiteNodeDenominator (a::as) z=
          dslope f a z/finiteNodeDenominator as z+f a/finiteNodeDenominator (a::as) z := by
        rw [finiteNodeDenominator_cons]
        field_simp [hza,hD]
        linear_combination -hSlope
      _ = finiteNodeNewtonRemainder (a::as) f z+finiteNodeNewtonPolePart (a::as) f z := by
        rw [ih (dslope f a) hTail]
        dsimp only [finiteNodeNewtonRemainder,finiteNodeNewtonPolePart]
        ring

theorem differentiable_finiteNodeDenominator (nodes : List ℂ) :
    Differentiable ℂ (finiteNodeDenominator nodes) := by
  induction nodes with
  | nil => exact differentiable_const 1
  | cons a as ih =>
    have h := (differentiable_id.sub_const a).mul ih
    simpa only [finiteNodeDenominator_cons, id_eq, Pi.mul_apply] using! h

theorem differentiableOn_finiteNodeNewtonRemainder (nodes : List ℂ) {f : ℂ → ℂ} {S : Set ℂ}
    (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) (hNodes : ∀ a ∈ nodes,a ∈ S) :
    DifferentiableOn ℂ (finiteNodeNewtonRemainder nodes f) S := by
  induction nodes generalizing f with
  | nil => exact hf
  | cons a as ih =>
    have hA := hNodes a List.mem_cons_self
    have hF := (Complex.differentiableOn_dslope (hS.mem_nhds hA)).mpr hf
    exact ih hF (fun b hb => hNodes b (List.mem_cons_of_mem a hb))

theorem differentiableAt_finiteNodeNewtonPolePart (nodes : List ℂ) (f : ℂ → ℂ) {z : ℂ}
    (hNo : ∀ a ∈ nodes,z ≠ a) : DifferentiableAt ℂ (finiteNodeNewtonPolePart nodes f) z := by
  induction nodes generalizing f with
  | nil => exact differentiableAt_const 0
  | cons a as ih =>
    exact ((differentiableAt_const (f a)).div (differentiable_finiteNodeDenominator (a::as) z)
      (finiteNodeDenominator_ne_zero (a::as) hNo)).add
        (ih (dslope f a) (fun b hb => hNo b (List.mem_cons_of_mem a hb)))

end
end AggarwalHuang
