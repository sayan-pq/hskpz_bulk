module

public import HalfSpaceKPZ.Polymer.BarraquandWangTrapezoidDensity

/-! # Line indices in the symmetric log-gamma triangle -/

public section

namespace HalfSpaceKPZ.Polymer

theorem mem_grskReflectedTriangle_iff {T : ℕ}
    (q : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1)) :
    q ∈ grskReflectedTrapezoid (T := (T:ℤ)) 0 ↔ q.1.val+q.2.val ≤ 2*T := by
  simp only [grskReflectedTrapezoid,Finset.mem_filter,Finset.mem_univ,true_and,sub_zero]
  omega

/-- `d` is the distance from the diagonal. The line index `k` counts
back from the last cell of that diagonal in the triangle. -/
abbrev HalfSpaceZigzagIndex (T : ℕ) := {z : ℕ × ℕ // z.1+2*z.2 ≤ 2*T}

private def zigzagLowerRow (T : ℕ) (z : ℕ × ℕ) : ℕ := (2*T-z.1)/2-z.2

private def zigzagLowerCoordinate (T : ℕ) (z : HalfSpaceZigzagIndex T) :
    GRSKTrapezoidLowerIndex (T:ℤ) 0 := by
  let j := zigzagLowerRow T z.val
  have hz := z.property
  have hm : (2*(T:ℤ)).toNat = 2*T := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.toNat_natCast (2*T)
  have hj : j+j+z.val.1 ≤ 2*T := by dsimp [j,zigzagLowerRow]; omega
  let p : Fin ((2*(T:ℤ)).toNat+1) × Fin ((2*(T:ℤ)).toNat+1) :=
    (⟨j+z.val.1,by omega⟩,⟨j,by omega⟩)
  exact ⟨⟨p,by change j ≤ j+z.val.1; omega⟩,(mem_grskReflectedTriangle_iff p).mpr
    (by change j+z.val.1+j ≤ 2*T; omega)⟩

private def zigzagIndexOfLower (T : ℕ) (p : GRSKTrapezoidLowerIndex (T:ℤ) 0) : HalfSpaceZigzagIndex T := by
  let i := p.val.val.1.val
  let j := p.val.val.2.val
  have hLower : j ≤ i := p.val.property
  have hTriangle : i+j ≤ 2*T := (mem_grskReflectedTriangle_iff p.val.val).mp p.property
  refine ⟨(i-j,(2*T-(i-j))/2-j),?_⟩
  dsimp only
  omega

/-- The entire symmetric triangular array in offset and line coordinates. -/
def halfSpaceZigzagEquiv (T : ℕ) : HalfSpaceZigzagIndex T ≃ GRSKTrapezoidLowerIndex (T:ℤ) 0 where
  toFun := zigzagLowerCoordinate T
  invFun := zigzagIndexOfLower T
  left_inv z := by
    have hz := z.property
    apply Subtype.ext
    apply Prod.ext
    · change zigzagLowerRow T z.val+z.val.1-zigzagLowerRow T z.val = z.val.1
      omega
    · change (2*T-(zigzagLowerRow T z.val+z.val.1-zigzagLowerRow T z.val))/2-
        zigzagLowerRow T z.val = z.val.2
      dsimp [zigzagLowerRow]
      omega
  right_inv p := by
    have hLower : p.val.val.2.val ≤ p.val.val.1.val := p.val.property
    have hTriangle := (mem_grskReflectedTriangle_iff p.val.val).mp p.property
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · change (2*T-(p.val.val.1.val-p.val.val.2.val))/2-
        ((2*T-(p.val.val.1.val-p.val.val.2.val))/2-p.val.val.2.val)+
        (p.val.val.1.val-p.val.val.2.val) = p.val.val.1.val
      omega
    · change (2*T-(p.val.val.1.val-p.val.val.2.val))/2-
        ((2*T-(p.val.val.1.val-p.val.val.2.val))/2-p.val.val.2.val) = p.val.val.2.val
      omega

noncomputable instance instFintypeHalfSpaceZigzagIndex (T : ℕ) : Fintype (HalfSpaceZigzagIndex T) :=
  Fintype.ofEquiv (GRSKTrapezoidLowerIndex (T:ℤ) 0) (halfSpaceZigzagEquiv T).symm

theorem halfSpaceZigzagEquiv_cell (T : ℕ) (z : HalfSpaceZigzagIndex T) :
    let q := (halfSpaceZigzagEquiv T z).val.val
    q.1.val = (2*T-z.val.1)/2-z.val.2+z.val.1 ∧ q.2.val = (2*T-z.val.1)/2-z.val.2 := ⟨rfl,rfl⟩

/-- At even offset the top line is exactly at the specified even-time
terminal point; odd offsets fill the intervening grid. -/
theorem halfSpaceZigzag_top_even (T j : ℕ) (hj : j ≤ T) :
    let z : HalfSpaceZigzagIndex T := ⟨(2*j,0),by dsimp; omega⟩
    let p := (halfSpaceZigzagEquiv T z).val.val
    p.1.val = T+j ∧ p.2.val = T-j := by
  intro z p
  obtain ⟨h₁,h₂⟩ := halfSpaceZigzagEquiv_cell T z
  dsimp only [z,p] at h₁ h₂ ⊢
  omega

/-- The two incoming edges switch between the same line number and the
next line number as the offset parity changes. -/
theorem halfSpaceZigzag_incoming {T : ℕ} (z : HalfSpaceZigzagIndex T) :
    let d := z.val.1
    let k := z.val.2
    let p := (halfSpaceZigzagEquiv T z).val.val
    (0 < d → ∃ z' : HalfSpaceZigzagIndex T,
      z'.val = (d-1,k+d%2) ∧ (halfSpaceZigzagEquiv T z').val.val = (previousIndex p.1,p.2)) ∧
    (0 < p.2.val → ∃ z' : HalfSpaceZigzagIndex T,
      z'.val = (d+1,k+d%2) ∧ (halfSpaceZigzagEquiv T z').val.val = (p.1,previousIndex p.2)) := by
  intro d k p
  have hZ : d+2*k ≤ 2*T := z.property
  obtain ⟨hP₁,hP₂⟩ := halfSpaceZigzagEquiv_cell T z
  change p.1.val = (2*T-d)/2-k+d at hP₁
  change p.2.val = (2*T-d)/2-k at hP₂
  constructor
  · intro hd
    let z' : HalfSpaceZigzagIndex T := ⟨(d-1,k+d%2),by dsimp; omega⟩
    refine ⟨z',rfl,?_⟩
    obtain ⟨h₁,h₂⟩ := halfSpaceZigzagEquiv_cell T z'
    dsimp only [z'] at h₁ h₂
    apply Prod.ext <;> apply Fin.ext
    · rw [h₁]
      change _ = p.1.val-1
      omega
    · rw [h₂]
      change _ = p.2.val
      omega
  · intro hj
    let z' : HalfSpaceZigzagIndex T := ⟨(d+1,k+d%2),by dsimp; omega⟩
    refine ⟨z',rfl,?_⟩
    obtain ⟨h₁,h₂⟩ := halfSpaceZigzagEquiv_cell T z'
    dsimp only [z'] at h₁ h₂
    apply Prod.ext <;> apply Fin.ext
    · rw [h₁]
      change _ = p.1.val
      omega
    · rw [h₂]
      change _ = p.2.val-1
      omega

end HalfSpaceKPZ.Polymer
