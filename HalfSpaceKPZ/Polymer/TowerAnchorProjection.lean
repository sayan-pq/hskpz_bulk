module

public import HalfSpaceKPZ.Polymer.TowerAnchorStages

/-! # Extracting the anchored partition observations from the shape sequence -/

public section

open MeasureTheory

namespace HalfSpaceKPZ.Polymer

theorem towerBox_exp_shape_zero_eq_partition (B : TowerBox) (z : Site → ℝ) :
    Real.exp (B.shape z 0) = partition (fun p ↦ Real.exp (z p)) (B.left,B.bottom) (B.right,B.top) := by
  let W := expArray (B.logs z)
  let m := B.height
  let n := B.width
  have hpad : B.shape z 0 = towerRectangleShape W ⟨(Fin.last m,Fin.last n),by
      change n+m = m+n
      omega⟩ := by
    unfold TowerBox.shape TowerBox.towerPadShape
    simp only [Nat.zero_le,dite_true,Nat.sub_zero]
    rfl
  rw [hpad,towerRectangleShape,towerRectangleCoordinates_diagonal]
  change Real.exp (Real.log (geometricRSKRectangle _ _ W (Fin.last m,Fin.last n)).val) = _
  rw [Real.exp_log (geometricRSKRectangle _ _ W (Fin.last m,Fin.last n)).property]
  have h := grskPrefixProduct_one_eq_stripFlagMinor W (Fin.last m) (Fin.last n)
  rw [grskPrefixProduct,grskPrefix_last] at h
  change grskDiagonalProduct _ _ _ 1 = stripFlagMinor (grskRows W le_rfl) 1 (n+1) at h
  have hcorner : grskDiagonalProduct (geometricRSKRectangle (m+1) (n+1) W) (Fin.last m) (Fin.last n) 1 =
      (geometricRSKRectangle (m+1) (n+1) W (Fin.last m,Fin.last n)).val := by
    simp [grskDiagonalProduct,grskDiagonalCell]
    rfl
  rw [hcorner,B.grskRows_expArray_logs,stripFlagMinor_one _ (by omega) le_rfl] at h
  have hi : (⟨n+1-1,by omega⟩ : Fin (n+1)) = Fin.last n := Fin.ext (by simp)
  rw [hi,verticalStripTransfer_corner_eq_partition] at h
  exact h

theorem towerAnchorStage_exp_shape_eq_partition (family : TowerFamily) (P : ℤ) {n k : ℕ}
    (hk : 2*k ≤ n) {ω : Environment} (hω : ∀ p, 0 < bulkWeight ω p) :
    Real.exp ((towerAnchorStage family P n (2*k)).shape (towerBulkLogs ω) 0) =
      towerFamilyPartition family (bulkWeight ω) P n k := by
  rw [towerBox_exp_shape_zero_eq_partition]
  simp_rw [towerBulkLogs,Real.exp_log (hω _)]
  obtain ⟨hU,hV⟩ := towerAnchorStage_even P n k
  have hCast : ((n-2*k : ℕ) : ℤ) = n-2*(k : ℤ) := by omega
  cases family
  · rw [hU]
    simp only [TowerBox.right,TowerBox.top,towerFamilyPartition,hCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    congr 2 <;> omega
  · rw [hV]
    simp only [TowerBox.right,TowerBox.top,towerFamilyPartition,hCast,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    congr 2 <;> omega

theorem towerAnchorStage_shape_zero_eq_diagonal (family : TowerFamily) (P : ℤ) (n : ℕ)
    (ω : Environment) (i : Fin (n+1)) :
    (towerAnchorStage family P n 0).shape (towerBulkLogs ω) (n-i.val) = fullTowerAnchorDiagonal P n ω i := by
  rw [towerAnchorStage_zero]
  unfold TowerBox.shape TowerBox.towerPadShape
  have hle : n-i.val ≤ min n n := by omega
  rw [dite_eq_left hle]
  unfold fullTowerAnchorDiagonal fullAnchorPatternFromLogs
  rw [grskFullAnchorCoordinates_diagonal,towerRectangleShape,towerRectangleCoordinates_diagonal]
  have he : (⟨n-(n-i.val),by omega⟩ : Fin (n+1)) = i := Fin.ext (by
    change n-(n-i.val) = i.val
    omega)
  change logArray (geometricRSKRectangle _ _ (expArray ((⟨P,P,n,n⟩ : TowerBox).logs (towerBulkLogs ω))))
    ((⟨n-(n-i.val),by omega⟩ : Fin (n+1)),(⟨n-(n-i.val),by omega⟩ : Fin (n+1))) = _
  rw [he]
  rfl

/-- Equality of the finite stage vectors gives the anchored full-space law
on any chosen collection of rectangle indices. -/
theorem fullTowerAnchoredJoint_of_stage_law {J : Type*} (P : ℤ) (n : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (k : J → ℕ) (hk : ∀ j, 2*k j ≤ n)
    (h : (environmentLaw θ).map (fun ω (i : Fin (2*(n/2)+1)) ↦
      (towerAnchorStage .U P n i.val).shape (towerBulkLogs ω)) =
      (environmentLaw θ).map (fun ω (i : Fin (2*(n/2)+1)) ↦
      (towerAnchorStage .V P n i.val).shape (towerBulkLogs ω))) : FullTowerAnchoredJoint P n θ k := by
  let q := 2*(n/2)
  let S (family : TowerFamily) (ω : Environment) (i : Fin (q+1)) :=
    (towerAnchorStage family P n i.val).shape (towerBulkLogs ω)
  let O (f : Fin (q+1) → ℕ → ℝ) : GRSKAnchorDiag (n+1) × (J → ℝ) :=
    (fun i ↦ f 0 (n-i.val),fun j ↦ Real.exp (f ⟨2*k j,by have := hk j; dsimp [q]; omega⟩ 0))
  have mS (family : TowerFamily) : Measurable (S family) := Measurable.of_eval fun i ↦
    (towerAnchorStage family P n i.val).measurable_shape.comp measurable_towerBulkLogs
  have mO : Measurable O :=
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (n-i.val)).comp (measurable_pi_apply 0)).prodMk
      (Measurable.of_eval fun j ↦ ((measurable_pi_apply 0).comp (measurable_pi_apply
        (⟨2*k j,by have := hk j; dsimp [q]; omega⟩ : Fin (q+1)))).exp)
  have hObs (family : TowerFamily) : O ∘ S family =ᵐ[environmentLaw θ]
      (fun ω ↦ (fullTowerAnchorDiagonal P n ω,fun j ↦ towerFamilyPartition family (bulkWeight ω) P n (k j))) := by
    filter_upwards [ae_bulkWeight_pos hθ] with ω hω
    exact Prod.ext (funext (towerAnchorStage_shape_zero_eq_diagonal family P n ω))
      (funext fun j ↦ towerAnchorStage_exp_shape_eq_partition family P (hk j) hω)
  unfold FullTowerAnchoredJoint
  change (environmentLaw θ).map (S .U) = (environmentLaw θ).map (S .V) at h
  have hh := congrArg (Measure.map O) h
  rw [Measure.map_map mO (mS .U),Measure.map_map mO (mS .V),Measure.map_congr (hObs .U),
    Measure.map_congr (hObs .V)] at hh
  exact hh

end HalfSpaceKPZ.Polymer
