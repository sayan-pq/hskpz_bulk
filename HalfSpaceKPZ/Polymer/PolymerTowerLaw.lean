module

public import HalfSpaceKPZ.Polymer.TowerAnchorProjection
public import HalfSpaceKPZ.Polymer.TowerLatticeChain

/-! # The anchored full-space log-gamma tower law -/

public section

namespace HalfSpaceKPZ.Polymer

/-- The two log-gamma tower families have the same joint corner law with
the common square's entire gRSK diagonal included. -/
theorem fullTowerAnchoredJoint {J : Type*} (P : ℤ) (n : ℕ) {θ : ℝ}
    (hθ : 0 < θ) (k : J → ℕ) (hk : ∀ j, 2*k j ≤ n) : FullTowerAnchoredJoint P n θ k := by
  apply fullTowerAnchoredJoint_of_stage_law P n hθ k hk
  exact towerLatticeChain_eq hθ (towerAnchorStage .U P n) (towerAnchorStage .V P n) (2*(n/2))
    ((towerAnchorStage_zero .U P n).trans (towerAnchorStage_zero .V P n).symm)
    (fun i _ ↦ towerAnchorStage_size P n i)
    (fun _ _ ↦ towerAnchorStage_crosses .U P)
    (fun _ _ ↦ towerAnchorStage_crosses .V P)
    (fun _ hi ↦ towerAnchorStage_adjacent .U P hi)

end HalfSpaceKPZ.Polymer
