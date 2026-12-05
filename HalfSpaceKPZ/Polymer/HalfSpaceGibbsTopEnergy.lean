module

public import HalfSpaceKPZ.Polymer.HalfSpaceGibbsBridgeDensity

/-! # Free edge and lower-neighbor energies of the top log-gamma line -/

public section

open Real

namespace HalfSpaceKPZ.Polymer

/-- The odd sites of the top line interact with the adjacent even sites
of the second line. At the tip, only the predecessor in the triangle
contributes. -/
@[expose] noncomputable def halfSpaceTopNeighborEnergyAt (T : ℕ)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (d : ℕ) : ℝ :=
  if d%2 = 0 then 0 else
    exp (triangularLogLineValue T x (d-1) 1-triangularLogLineValue T x d 0)+
    (if d+1 < 2*T then exp (triangularLogLineValue T x (d+1) 1-triangularLogLineValue T x d 0) else 0)

private noncomputable def topFreeLeft (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (d : ℕ) : ℝ :=
  if d%2 = 0 ∧ d ≠ 0 then exp (zigzagIncrement (fun i ↦ triangularLogLineValue T x i 0) (d-1)) else 0

private noncomputable def topFreeRight (T : ℕ) (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (d : ℕ) : ℝ :=
  if d%2 = 0 ∧ d < 2*T then exp (zigzagIncrement (fun i ↦ triangularLogLineValue T x i 0) d) else 0

private theorem halfSpaceTopEnergyAt_eq {T : ℕ} (hT : 0 < T)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) (d : Fin (2*T+1)) :
    halfSpaceZigzagEnergyTerm T x (halfSpaceTopAt T d) = topFreeLeft T x d.val+topFreeRight T x d.val+
      halfSpaceTopNeighborEnergyAt T x d.val := by
  let i := d.val
  let r := (2*T-i)/2
  let u (j : ℕ) := triangularLogLineValue T x j 0
  simp only [halfSpaceZigzagEnergyTerm,halfSpaceTopAt,Nat.sub_zero,zero_add]
  change (if i = 0 ∧ r = 0 then exp (-u i)/2 else 0)+
    (if i = 0 then 0 else exp (triangularLogLineValue T x (i-1) (i%2)-u i))+
    (if r = 0 then 0 else exp (triangularLogLineValue T x (i+1) (i%2)-u i)) = _
  have hNone : ¬ (i = 0 ∧ r = 0) := by
    rintro ⟨hi,hr⟩
    dsimp [r] at hr
    omega
  rw [ite_eq_right hNone,zero_add]
  by_cases hi : i%2 = 0
  · have hρ : r = 0 ↔ ¬ i < 2*T := by
      have hd := d.isLt
      dsimp [r,i] at *
      omega
    have hR : zigzagIncrement u i = u (i+1)-u i := by unfold zigzagIncrement; simp [zigzagSign,hi]
    have hL (h0 : i ≠ 0) : zigzagIncrement u (i-1) = u (i-1)-u i := by
      unfold zigzagIncrement zigzagSign
      rw [ite_eq_right (by omega : ¬ (i-1)%2 = 0),show i-1+1 = i by omega]
      ring
    dsimp only [topFreeLeft,topFreeRight,halfSpaceTopNeighborEnergyAt]
    change _ = (if i%2 = 0 ∧ i ≠ 0 then exp (zigzagIncrement u (i-1)) else 0)+
      (if i%2 = 0 ∧ i < 2*T then exp (zigzagIncrement u i) else 0)+(if i%2 = 0 then 0 else _)
    simp only [hi,true_and,ite_true,add_zero,hR]
    simp only [hρ,ite_not]
    by_cases h0 : i = 0
    · simp [h0,u]
    · simp [h0,hL h0,u]
  · have h0 : i ≠ 0 := by omega
    have hOdd : i%2 = 1 := by omega
    have hρ : r = 0 ↔ ¬ i+1 < 2*T := by dsimp [r]; omega
    simp only [topFreeLeft,topFreeRight,halfSpaceTopNeighborEnergyAt,show d.val = i from rfl,h0,hOdd,
      Nat.one_ne_zero,false_and,ite_false,zero_add,hρ,ite_not,u]

/-- The reciprocal energy on the top line is the free zigzag energy plus
the soft lower-neighbor contribution. -/
theorem halfSpaceTopEnergy_eq_free_add_neighbor {T : ℕ} (hT : 0 < T)
    (x : GRSKTrapezoidLowerIndex (T:ℤ) 0 → ℝ) :
    (∑ d : Fin (2*T+1), halfSpaceZigzagEnergyTerm T x (halfSpaceTopAt T d)) =
      (∑ i ∈ Finset.range (2*T), exp (zigzagIncrement (fun j ↦ triangularLogLineValue T x j 0) i))+
      (∑ d ∈ Finset.range (2*T+1), halfSpaceTopNeighborEnergyAt T x d) := by
  let u (j : ℕ) := triangularLogLineValue T x j 0
  let L := topFreeLeft T x
  let R := topFreeRight T x
  let Q := halfSpaceTopNeighborEnergyAt T x
  have hL : (∑ i ∈ Finset.range (2*T+1), L i) =
      ∑ i ∈ Finset.range (2*T), if i%2 = 0 then 0 else exp (zigzagIncrement u i) := by
    rw [Finset.sum_range_succ' L,show L 0 = 0 by simp [L,topFreeLeft],add_zero]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i%2 = 0
    · simp [L,topFreeLeft,hi,show (i+1)%2 ≠ 0 by omega]
    · simp [L,topFreeLeft,hi,show (i+1)%2 = 0 by omega,u]
  have hR : (∑ i ∈ Finset.range (2*T+1), R i) =
      ∑ i ∈ Finset.range (2*T), if i%2 = 0 then exp (zigzagIncrement u i) else 0 := by
    rw [Finset.sum_range_succ R,show R (2*T) = 0 by simp [R,topFreeRight],add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    exact if_congr (and_iff_left (Finset.mem_range.mp hi)) rfl rfl
  simp_rw [halfSpaceTopEnergyAt_eq hT]
  change (∑ d : Fin (2*T+1), (L d.val+R d.val+Q d.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ L d+R d+Q d),Finset.sum_add_distrib,Finset.sum_add_distrib,hL,hR,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [u]

end HalfSpaceKPZ.Polymer
