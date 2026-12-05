module

public import HalfSpaceKPZ.Polymer.TowerLatticeBox

/-! # Alternating rectangle stages in the anchored tower -/

public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- At stage `2*k` this is the `k`-th rectangle. At stage `2*k+1` it has
the columns of the next rectangle and the rows of the current rectangle. -/
@[expose] def towerAnchorStage (family : TowerFamily) (P : ℤ) (n i : ℕ) : TowerBox :=
  let k := i/2
  let l := (i+1)/2
  match family with
  | .U => ⟨P+l,P-k,n+2*k,n-2*l⟩
  | .V => ⟨P,P,n+2*k,n-2*l⟩

theorem towerAnchorStage_size (P : ℤ) (n i : ℕ) :
    (towerAnchorStage .U P n i).height = (towerAnchorStage .V P n i).height ∧
    (towerAnchorStage .U P n i).width = (towerAnchorStage .V P n i).width :=
  ⟨rfl,rfl⟩

theorem towerAnchorStage_zero (family : TowerFamily) (P : ℤ) (n : ℕ) :
    towerAnchorStage family P n 0 = ⟨P,P,n,n⟩ := by
  cases family <;> simp [towerAnchorStage]

theorem towerAnchorStage_columns (P : ℤ) {n i : ℕ} (hi : i ≤ 2*(n/2)) :
    (towerAnchorStage .U P n i).columns = Icc (P+((i+1)/2 : ℕ)) (P+n-((i+1)/2 : ℕ)) ∧
    (towerAnchorStage .V P n i).columns = Icc P (P+n-2*((i+1)/2 : ℕ)) := by
  have h : 2*((i+1)/2) ≤ n := by omega
  have hCast : ((n-2*((i+1)/2) : ℕ) : ℤ) = (n : ℤ)-2*((i+1)/2 : ℕ) := by omega
  constructor <;> simp only [TowerBox.columns,TowerBox.right,towerAnchorStage,hCast]
  · congr 1
    omega
  · congr 1
    omega

theorem towerAnchorStage_rows (P : ℤ) (n i : ℕ) :
    (towerAnchorStage .U P n i).rows = Icc (P-(i/2 : ℕ)) (P+n+(i/2 : ℕ)) ∧
    (towerAnchorStage .V P n i).rows = Icc P (P+n+2*(i/2 : ℕ)) := by
  constructor <;> simp only [TowerBox.rows,TowerBox.top,towerAnchorStage,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  · congr 1
    omega
  · congr 1
    omega

theorem towerAnchorStage_crosses (family : TowerFamily) (P : ℤ) {n i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ 2*(n/2)) :
    (towerAnchorStage family P n i).CrossesHorizontally (towerAnchorStage family P n j) := by
  obtain ⟨hUi,hVi⟩ := towerAnchorStage_columns P (hij.trans hj)
  obtain ⟨hUj,hVj⟩ := towerAnchorStage_columns P hj
  obtain ⟨hRi,hSi⟩ := towerAnchorStage_rows P n i
  obtain ⟨hRj,hSj⟩ := towerAnchorStage_rows P n j
  have hCol : (i+1)/2 ≤ (j+1)/2 := by omega
  have hRow : i/2 ≤ j/2 := by omega
  cases family
  · unfold TowerBox.CrossesHorizontally
    rw [hUi,hUj,hRi,hRj]
    exact ⟨Icc_subset_Icc (by omega) (by omega),Icc_subset_Icc (by omega) (by omega)⟩
  · unfold TowerBox.CrossesHorizontally
    rw [hVi,hVj,hSi,hSj]
    exact ⟨Icc_subset_Icc le_rfl (by omega),Icc_subset_Icc le_rfl (by omega)⟩

theorem towerAnchorStage_adjacent (family : TowerFamily) (P : ℤ) {n i : ℕ}
    (hi : i+1 ≤ 2*(n/2)) :
    (towerAnchorStage family P n i).rows = (towerAnchorStage family P n (i+1)).rows ∨
    (towerAnchorStage family P n i).columns = (towerAnchorStage family P n (i+1)).columns := by
  by_cases h : i%2 = 0
  · have he : i/2 = (i+1)/2 := by omega
    obtain ⟨hUi,hVi⟩ := towerAnchorStage_rows P n i
    obtain ⟨hUj,hVj⟩ := towerAnchorStage_rows P n (i+1)
    cases family
    · exact Or.inl (by rw [hUi,hUj,he])
    · exact Or.inl (by rw [hVi,hVj,he])
  · have he : (i+1)/2 = (i+1+1)/2 := by omega
    obtain ⟨hUi,hVi⟩ := towerAnchorStage_columns P (show i ≤ 2*(n/2) by omega)
    obtain ⟨hUj,hVj⟩ := towerAnchorStage_columns P hi
    cases family
    · exact Or.inr (by rw [hUi,hUj,he])
    · exact Or.inr (by rw [hVi,hVj,he])

theorem towerAnchorStage_even (P : ℤ) (n k : ℕ) :
    towerAnchorStage .U P n (2*k) = ⟨P+k,P-k,n+2*k,n-2*k⟩ ∧
    towerAnchorStage .V P n (2*k) = ⟨P,P,n+2*k,n-2*k⟩ := by
  have h : (2*k+1)/2 = k := by omega
  have h' : (2*k)/2 = k := by omega
  simp only [towerAnchorStage,h,h',and_self]

theorem towerAnchorStage_even_sites (P : ℤ) {n k : ℕ} (hk : 2*k ≤ n) :
    (towerAnchorStage .U P n (2*k)).sites = anchorRectU P (P+n) k ∧
    (towerAnchorStage .V P n (2*k)).sites = anchorRectV P (P+n) k := by
  have hIdx : 2*k ≤ 2*(n/2) := by omega
  obtain ⟨hU,hV⟩ := towerAnchorStage_columns P hIdx
  obtain ⟨hR,hS⟩ := towerAnchorStage_rows P n (2*k)
  have h₁ : (2*k+1)/2 = k := by omega
  have h₂ : (2*k)/2 = k := by omega
  simp only [TowerBox.sites,hU,hV,hR,hS,h₁,h₂,anchorRectU,anchorRectV,and_self]

end HalfSpaceKPZ.Polymer
