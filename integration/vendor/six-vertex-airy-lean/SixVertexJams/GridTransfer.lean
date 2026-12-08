import SixVertexJams.RowTransfer

open scoped BigOperators

namespace SixVertexJams.Transfer

noncomputable section

abbrev RawGrid (N : ℕ) := (Fin N → RowBits N) × (Fin N → RowBits N)

/-- The row cuts at the start and after all subsequent rows. -/
def verticalCuts {N : ℕ} (v : Fin N → RowBits N) : Fin (N + 1) → RowBits N :=
  Fin.cons (fun _ => false) v

/-- Restore the fixed west and south edges to the two arrays of outgoing bits. -/
def rawEdges {N : ℕ} (p : RawGrid N) : Edges N :=
  (fun r => horizontalCuts (p.1 r), verticalCuts p.2)

def eastGate {N : ℕ} (h : Fin N → RowBits N) : Prop :=
  ∀ r, horizontalCuts (h r) (Fin.last N) = false

def northGate {N : ℕ} (v : Fin N → RowBits N) : Prop :=
  verticalCuts v (Fin.last N) = fun _ => true

private instance eastGate_decidable {N : ℕ} (h : Fin N → RowBits N) : Decidable (eastGate h) := by
  unfold eastGate
  infer_instance

private instance northGate_decidable {N : ℕ} (v : Fin N → RowBits N) : Decidable (northGate v) := by
  unfold northGate
  infer_instance

def rawProduct {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) (p : RawGrid N) : ℝ :=
  ∏ r : Fin N, rowProduct P (xi r) zeta (verticalCuts p.2 r.castSucc) (p.2 r) (p.1 r)

def gridTerm {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) (p : RawGrid N) : ℝ := by
  classical
  exact if eastGate p.1 ∧ northGate p.2 then rawProduct P xi zeta p else 0

private theorem product_gate {N : ℕ} (h : Fin N → RowBits N) (f : Fin N → ℝ) :
    (∏ r : Fin N, if horizontalCuts (h r) (Fin.last N) = false then f r else 0) =
      if eastGate h then ∏ r : Fin N, f r else 0 := by
  classical
  by_cases he : eastGate h
  · simp only [if_pos he, if_pos (he _)]
  · rw [if_neg he]
    obtain ⟨r, hr⟩ := not_forall.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

theorem chain_rowKernel_eq_gridSum {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) :
    chain (fun r => rowKernel P (xi r) zeta) (fun _ => false) (fun _ => true) =
      ∑ p : RawGrid N, gridTerm P xi zeta p := by
  classical
  rw [chain_eq_pathSum]
  unfold pathSum
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  change (if northGate v then
    ∏ r : Fin N, rowKernel P (xi r) zeta (verticalCuts v r.castSucc) (v r)
    else 0) = _
  by_cases hn : northGate v
  · simp only [if_pos hn, rowKernel_eq_sum]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro h _
    simpa only [gridTerm, hn, and_true, rawProduct] using product_gate h
      (fun r => rowProduct P (xi r) zeta (verticalCuts v r.castSucc) (v r) (h r))
  · simp [gridTerm, hn]

private theorem ice_weight {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (p : RawGrid N) (hp : (rawEdges p).DomainWall) :
    rawProduct P xi zeta p = Inhomogeneous.weight P xi zeta ⟨rawEdges p, hp⟩ := by
  unfold rawProduct Inhomogeneous.weight
  refine Finset.prod_congr rfl (fun r _ => Finset.prod_congr rfl (fun c _ => ?_))
  rw [YangBaxter.transition_eq_occupation]
  change (if ((rawEdges p).occupation r c).Ice then
    Deletion.spectralWeight P (xi r + zeta c) ((rawEdges p).occupation r c)
    else 0) = _
  rw [if_pos (hp.ice r c)]

private theorem rawProduct_eq_zero_of_not_ice {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (p : RawGrid N) (h : ¬ ∀ r c, ((rawEdges p).occupation r c).Ice) :
    rawProduct P xi zeta p = 0 := by
  classical
  obtain ⟨r, hr⟩ := not_forall.mp h
  obtain ⟨c, hc⟩ := not_forall.mp hr
  unfold rawProduct
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  unfold rowProduct
  refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
  rw [YangBaxter.transition_eq_occupation]
  exact if_neg hc

theorem gridTerm_eq_weight {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (p : RawGrid N) (hp : (rawEdges p).DomainWall) :
    gridTerm P xi zeta p = Inhomogeneous.weight P xi zeta ⟨rawEdges p, hp⟩ := by
  have he : eastGate p.1 := hp.east
  have hn : northGate p.2 := funext hp.north
  unfold gridTerm
  rw [if_pos ⟨he, hn⟩]
  exact ice_weight P xi zeta p hp

theorem gridTerm_eq_zero {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ)
    (p : RawGrid N) (hp : ¬ (rawEdges p).DomainWall) :
    gridTerm P xi zeta p = 0 := by
  by_cases hEnds : eastGate p.1 ∧ northGate p.2
  · unfold gridTerm
    rw [if_pos hEnds]
    apply rawProduct_eq_zero_of_not_ice
    intro hIce
    exact hp ⟨hIce, fun _ => rfl, fun _ => rfl, hEnds.1, fun c => congrFun hEnds.2 c⟩
  · unfold gridTerm
    exact if_neg hEnds

abbrev RawConfiguration (N : ℕ) := { p : RawGrid N // (rawEdges p).DomainWall }

def outgoing {N : ℕ} (σ : Configuration N) : RawGrid N :=
  (fun r c => σ.val.horizontal r c.succ, fun r c => σ.val.vertical r.succ c)

theorem rawEdges_outgoing {N : ℕ} (σ : Configuration N) :
    rawEdges (outgoing σ) = σ.val := by
  apply Prod.ext
  · funext row cut
    refine Fin.cases ?_ (fun c => ?_) cut
    · exact (σ.property.west row).symm
    · rfl
  · funext cut col
    refine Fin.cases ?_ (fun r => ?_) cut
    · exact (σ.property.south col).symm
    · rfl

/-- Ice-legal outgoing-bit arrays are exactly the configurations. -/
def rawConfigurationEquiv (N : ℕ) : RawConfiguration N ≃ Configuration N where
  toFun p := ⟨rawEdges p.val, p.property⟩
  invFun σ := ⟨outgoing σ, rawEdges_outgoing σ ▸ σ.property⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv σ := Subtype.ext (rawEdges_outgoing σ)

/-- Equality of the transfer-matrix chain with the inhomogeneous domain-wall
partition sum, including all legal configurations and their original weights. -/
theorem chain_rowKernel_eq_partition {N : ℕ} (P : Spectral.Parameters) (xi zeta : Fin N → ℝ) :
    chain (fun r => rowKernel P (xi r) zeta) (fun _ => false) (fun _ => true) =
      Inhomogeneous.partition P xi zeta := by
  classical
  rw [chain_rowKernel_eq_gridSum]
  let legal : Finset (RawGrid N) := Finset.univ.filter fun p => (rawEdges p).DomainWall
  have hSum : (∑ p ∈ legal, gridTerm P xi zeta p) = ∑ p : RawGrid N, gridTerm P xi zeta p := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p _ hp
    exact gridTerm_eq_zero P xi zeta p (fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [← hSum]
  rw [Finset.sum_subtype (p := fun p => (rawEdges p).DomainWall) legal (fun p => by simp [legal])]
  unfold Inhomogeneous.partition
  apply Fintype.sum_equiv (rawConfigurationEquiv N)
  intro p
  exact gridTerm_eq_weight P xi zeta p.val p.property

end

end SixVertexJams.Transfer
