import AggarwalHuang.FiniteNodeNewtonPoleDecomposition
import Mathlib.LinearAlgebra.Lagrange

/-! # Newton pole terms are the explicit Lagrange residues at distinct nodes -/
namespace AggarwalHuang
open Complex Set Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def finiteNodeNewtonInterpolant : List ℂ → (ℂ → ℂ) → Polynomial ℂ
  | [],_ => 0
  | a::as,f => Polynomial.C (f a)+(Polynomial.X-Polynomial.C a)*finiteNodeNewtonInterpolant as (dslope f a)

theorem finiteNodeNewton_interpolation_remainder (nodes : List ℂ) (f : ℂ → ℂ) (z : ℂ) :
    f z=(finiteNodeNewtonInterpolant nodes f).eval z+
      finiteNodeDenominator nodes z*finiteNodeNewtonRemainder nodes f z := by
  induction nodes generalizing f with
  | nil => simp [finiteNodeNewtonInterpolant,finiteNodeNewtonRemainder]
  | cons a as ih =>
    have hSlope := sub_smul_dslope f a z
    simp only [smul_eq_mul] at hSlope
    have hTail := ih (dslope f a)
    simp only [finiteNodeNewtonInterpolant,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,
      Polynomial.eval_sub,Polynomial.eval_X,finiteNodeDenominator_cons,finiteNodeNewtonRemainder]
    linear_combination -hSlope+(z-a)*hTail

theorem finiteNodeNewtonPolePart_eq_interpolant_div (nodes : List ℂ) (f : ℂ → ℂ) {z : ℂ}
    (hNo : ∀ a ∈ nodes,z ≠ a) :
    finiteNodeNewtonPolePart nodes f z=(finiteNodeNewtonInterpolant nodes f).eval z/finiteNodeDenominator nodes z := by
  have hD := finiteNodeDenominator_ne_zero nodes hNo
  have hDec := finiteNode_newton_pole_decomposition nodes f hNo
  have hId := finiteNodeNewton_interpolation_remainder nodes f z
  calc
    finiteNodeNewtonPolePart nodes f z=f z/finiteNodeDenominator nodes z-finiteNodeNewtonRemainder nodes f z := by
      linear_combination -hDec
    _ = _ := by rw [hId];field_simp [hD];ring

theorem finiteNodeDenominator_eq_zero_of_mem {nodes : List ℂ} {a : ℂ} (ha : a ∈ nodes) :
    finiteNodeDenominator nodes a=0 := by
  induction nodes with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b bs ih =>
    rw [finiteNodeDenominator_cons]
    rcases List.mem_cons.mp ha with he|he
    · rw [he,sub_self,zero_mul]
    · rw [ih he,mul_zero]

theorem finiteNodeNewtonInterpolant_eval_node {nodes : List ℂ} (f : ℂ → ℂ) {a : ℂ} (ha : a ∈ nodes) :
    (finiteNodeNewtonInterpolant nodes f).eval a=f a := by
  have h := finiteNodeNewton_interpolation_remainder nodes f a
  rw [finiteNodeDenominator_eq_zero_of_mem ha,zero_mul,add_zero] at h
  exact h.symm

theorem natDegree_finiteNodeNewtonInterpolant_le (nodes : List ℂ) (f : ℂ → ℂ) :
    (finiteNodeNewtonInterpolant nodes f).natDegree ≤ nodes.length-1 := by
  induction nodes generalizing f with
  | nil => simp [finiteNodeNewtonInterpolant]
  | cons a as ih =>
    cases as with
    | nil => simp [finiteNodeNewtonInterpolant]
    | cons b bs =>
      have hTail := ih (dslope f a)
      simp only [List.length_cons,Nat.add_sub_cancel] at hTail ⊢
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simp only [Polynomial.natDegree_C]
        omega
      · apply (Polynomial.natDegree_mul_le).trans
        rw [Polynomial.natDegree_X_sub_C]
        omega

theorem finiteNodeNewtonPolePart_ofFn_eq_sum_simplePoles {n : ℕ} [Nonempty (Fin n)]
    (nodes : Fin n → ℂ) (hNodes : Function.Injective nodes) (f : ℂ → ℂ) {z : ℂ}
    (hNo : ∀ i,z ≠ nodes i) :
    finiteNodeNewtonPolePart (List.ofFn nodes) f z=
      ∑ i : Fin n,(f (nodes i)*Lagrange.nodalWeight Finset.univ nodes i)/(z-nodes i) := by
  let I := finiteNodeNewtonInterpolant (List.ofFn nodes) f
  have hIdeg : I.degree < Finset.univ.card (α:=Fin n) := by
    have hNat := natDegree_finiteNodeNewtonInterpolant_le (List.ofFn nodes) f
    simp only [List.length_ofFn] at hNat
    have hn : 0 < n := by simpa using Fintype.card_pos (α:=Fin n)
    have hNat' : I.natDegree < n := by dsimp only [I];omega
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    simpa only [Finset.card_univ,Fintype.card_fin] using! (WithBot.coe_lt_coe.mpr hNat')
  have hIeq : I=Lagrange.interpolate Finset.univ nodes (fun i => f (nodes i)) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hNodes.injOn hIdeg
    intro i _
    exact finiteNodeNewtonInterpolant_eval_node f (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hD : finiteNodeDenominator (List.ofFn nodes) z=(Lagrange.nodal Finset.univ nodes).eval z := by
    simp only [finiteNodeDenominator,List.map_ofFn,Lagrange.eval_nodal]
    simpa only [Function.comp_def] using Fin.prod_ofFn (fun i => z-nodes i)
  have hNZ := Lagrange.eval_nodal_not_at_node (s:=Finset.univ) (fun i _ => hNo i)
  rw [finiteNodeNewtonPolePart_eq_interpolant_div _ _ (by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hNo i),hD,show finiteNodeNewtonInterpolant (List.ofFn nodes) f=I from rfl,hIeq]
  simp only [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ i) (hNo i)]
  field_simp [hNZ,sub_ne_zero.mpr (hNo i)]

end
end AggarwalHuang
