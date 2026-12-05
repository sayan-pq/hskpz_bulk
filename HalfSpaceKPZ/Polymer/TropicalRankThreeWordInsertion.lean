module

public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # One-letter routing on a rank-three integral interlacing array -/

public section

namespace HalfSpaceKPZ.Polymer

/-- Descending rows of an integral Gelfand–Tsetlin array of rank three. -/
structure RankThreeIntegralArray where
  x₀ : ℤ
  x₁ : ℤ
  x₂ : ℤ
  u : ℤ
  v : ℤ
  w : ℤ
  deriving DecidableEq

@[expose] def RankThreeIntegralArray.Interlaces (x : RankThreeIntegralArray) : Prop :=
  x.x₂ ≤ x.v ∧ x.v ≤ x.x₁ ∧ x.x₁ ≤ x.u ∧ x.u ≤ x.x₀ ∧ x.v ≤ x.w ∧ x.w ≤ x.u

/-- The upper row remains ordered after subtracting a box at `j`. -/
@[expose] def RankThreeIntegralArray.CanRemove (x : RankThreeIntegralArray) (j : Fin 3) : Prop :=
  if j=0 then x.x₁ < x.x₀ else if j=1 then x.x₂ < x.x₁ else True

/-- Route a unit input over the three adjacent Pitman stages. Each
saturated wall routes the unit to the upper coordinate of its pair.
The second output records the coordinate of the visible increment. -/
@[expose] def RankThreeIntegralArray.insert (x : RankThreeIntegralArray) (i : Fin 3) :
    RankThreeIntegralArray × Fin 3 :=
  if i=0 then ({x with x₀ := x.x₀+1},0)
  else if i=1 then
    if x.x₀=x.u then ({x with x₀ := x.x₀+1, u := x.u+1},0)
    else ({x with x₁ := x.x₁+1, u := x.u+1},1)
  else if x.u=x.w then
    if x.x₀=x.u then ({x with x₀ := x.x₀+1, u := x.u+1, w := x.w+1},0)
    else ({x with x₁ := x.x₁+1, u := x.u+1, w := x.w+1},1)
  else if x.x₁=x.v then ({x with x₁ := x.x₁+1, v := x.v+1, w := x.w+1},1)
  else ({x with x₂ := x.x₂+1, v := x.v+1, w := x.w+1},2)

/-- Recover both the old array and the input letter from the new array and
which upper coordinate was incremented. -/
@[expose] def RankThreeIntegralArray.remove (x : RankThreeIntegralArray) (j : Fin 3) :
    RankThreeIntegralArray × Fin 3 :=
  if j=0 then
    if x.x₀≠x.u then ({x with x₀ := x.x₀-1},0)
    else if x.u=x.w then ({x with x₀ := x.x₀-1, u := x.u-1, w := x.w-1},2)
    else ({x with x₀ := x.x₀-1, u := x.u-1},1)
  else if j=1 then
    if x.x₁=x.v then ({x with x₁ := x.x₁-1, v := x.v-1, w := x.w-1},2)
    else if x.u=x.w then ({x with x₁ := x.x₁-1, u := x.u-1, w := x.w-1},2)
    else ({x with x₁ := x.x₁-1, u := x.u-1},1)
  else ({x with x₂ := x.x₂-1, v := x.v-1, w := x.w-1},2)

namespace RankThreeIntegralArray

@[expose] def upper (x : RankThreeIntegralArray) (j : Fin 3) : ℤ :=
  if j=0 then x.x₀ else if j=1 then x.x₁ else x.x₂

theorem insert_interlaces (x : RankThreeIntegralArray) (i : Fin 3) (hx : x.Interlaces) :
    (x.insert i).1.Interlaces := by
  simp only [Interlaces] at hx ⊢
  unfold insert
  split_ifs <;> dsimp <;> omega

theorem remove_interlaces (x : RankThreeIntegralArray) (j : Fin 3)
    (hx : x.Interlaces) (hj : x.CanRemove j) : (x.remove j).1.Interlaces := by
  simp only [Interlaces,CanRemove] at hx hj ⊢
  unfold remove
  split_ifs at * <;> dsimp at * <;> omega

theorem remove_insert (x : RankThreeIntegralArray) (i : Fin 3) (hx : x.Interlaces) :
    (x.insert i).1.remove (x.insert i).2 = (x,i) := by
  rcases x with ⟨a,b,c,u,v,w⟩
  rcases hx with ⟨hcv,hvb,hbu,hua,hvw,hwu⟩
  fin_cases i <;> norm_num [insert,remove] <;> split_ifs <;> dsimp at * <;>
    congr 2 <;> omega

theorem insert_remove (x : RankThreeIntegralArray) (j : Fin 3)
    (hx : x.Interlaces) (hj : x.CanRemove j) :
    (x.remove j).1.insert (x.remove j).2 = (x,j) := by
  rcases x with ⟨a,b,c,u,v,w⟩
  rcases hx with ⟨hcv,hvb,hbu,hua,hvw,hwu⟩
  fin_cases j <;> norm_num [insert,remove,CanRemove] at hj ⊢ <;> split_ifs <;> dsimp at * <;>
    congr 2 <;> omega

theorem insert_upper (x : RankThreeIntegralArray) (i k : Fin 3) :
    (x.insert i).1.upper k = x.upper k+(if k=(x.insert i).2 then 1 else 0) := by
  unfold insert
  split_ifs <;> fin_cases k <;> norm_num [upper] at *

theorem remove_upper (x : RankThreeIntegralArray) (j k : Fin 3) :
    (x.remove j).1.upper k = x.upper k-(if k=j then 1 else 0) := by
  fin_cases k <;> fin_cases j <;> norm_num [remove,upper] <;> split_ifs <;> rfl

/-- At a fixed upper-row transition, pairs of an old hidden array and a
letter routed to the prescribed upper coordinate are in bijection with
the entire new hidden fiber. Thus uniform counting of old array-letter
pairs gives uniform counting of the new hidden state on that transition. -/
def insertionFiberEquiv (z : RankThreeIntegralArray) (j : Fin 3) (hj : z.CanRemove j) :
    {p : RankThreeIntegralArray × Fin 3 // p.1.Interlaces ∧
      (∀ k, p.1.upper k = z.upper k-(if k=j then 1 else 0)) ∧ (p.1.insert p.2).2=j} ≃
    {y : RankThreeIntegralArray // y.Interlaces ∧ y.upper=z.upper} where
  toFun p := ⟨(p.val.1.insert p.val.2).1,insert_interlaces _ _ p.property.1,by
    funext k
    rw [insert_upper,p.property.2.2,p.property.2.1 k,sub_add_cancel]⟩
  invFun y := by
    have hy₀ : y.val.x₀=z.x₀ := congrFun y.property.2 0
    have hy₁ : y.val.x₁=z.x₁ := congrFun y.property.2 1
    have hy₂ : y.val.x₂=z.x₂ := congrFun y.property.2 2
    have hr : y.val.CanRemove j := by simpa only [CanRemove,hy₀,hy₁,hy₂] using hj
    refine ⟨y.val.remove j,remove_interlaces _ _ y.property.1 hr,?_,?_⟩
    · intro k
      rw [remove_upper,y.property.2]
    · rw [insert_remove _ _ y.property.1 hr]
  left_inv p := by
    apply Subtype.ext
    change (p.val.1.insert p.val.2).1.remove j = p.val
    calc
      _ = (p.val.1.insert p.val.2).1.remove (p.val.1.insert p.val.2).2 :=
        congrArg _ p.property.2.2.symm
      _ = p.val := remove_insert _ _ p.property.1
  right_inv y := by
    apply Subtype.ext
    have hy₀ : y.val.x₀=z.x₀ := congrFun y.property.2 0
    have hy₁ : y.val.x₁=z.x₁ := congrFun y.property.2 1
    have hy₂ : y.val.x₂=z.x₂ := congrFun y.property.2 2
    have hr : y.val.CanRemove j := by simpa only [CanRemove,hy₀,hy₁,hy₂] using hj
    change ((y.val.remove j).1.insert (y.val.remove j).2).1 = y.val
    rw [insert_remove _ _ y.property.1 hr]

theorem insertionFiberEquiv_apply_val (z : RankThreeIntegralArray) (j : Fin 3) (hj : z.CanRemove j)
    (p : {p : RankThreeIntegralArray × Fin 3 // p.1.Interlaces ∧
      (∀ k, p.1.upper k = z.upper k-(if k=j then 1 else 0)) ∧ (p.1.insert p.2).2=j}) :
    (insertionFiberEquiv z j hj p).val = (p.val.1.insert p.val.2).1 := by
  unfold insertionFiberEquiv
  rfl

end RankThreeIntegralArray
end HalfSpaceKPZ.Polymer
