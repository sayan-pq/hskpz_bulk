module

public import HalfSpaceKPZ.Polymer.PolymerTowerLaw
public import HalfSpaceKPZ.Polymer.PolymerShiftProcess

/-! # The continuum shift invariance and positivity of the touching mass -/

public section

open Filter MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- The folded finite shift (5.5) in the original intermediate-disorder normalization. -/
theorem map_normalizedLogGammaPartition_towerShift {J : Type*} [Fintype J] (N : ℕ) (α : ℝ)
    (P : ℤ) (n : ℕ) (k : J → ℕ) (hk : ∀ j, 2*k j ≤ n) (hα : 0 < latticeTheta N + α) :
    (environmentLaw (latticeTheta N)).map
      (fun ω j ↦ normalizedLogGammaPartition N .reflected α (towerEvenSite P (k j))
          (towerEvenSite (P+n) (k j)) ω -
        normalizedLogGammaPartition N .killed α (towerEvenSite P (k j))
          (towerEvenSite (P+n) (k j)) ω) =
    (environmentLaw (latticeTheta N)).map
      (fun ω j ↦ normalizedLogGammaPartition N .reflected α (towerEvenSite P 0)
        (towerEvenSite (P+n) (2*k j)) ω) := by
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  exact map_normalizedLogGammaPartition_shift N α P n k hk hα (fullTowerAnchoredJoint P n hθ k hk)

/-- The two finite tower laws agree at the parity-correct lattice
approximations of any fixed finite set of continuum endpoints. -/
theorem eventually_fullTowerAnchoredJoint_shift {J : Type*} [Fintype J] {s t : ℝ}
    (hst : s < t) (r : J → Ici (0 : ℝ)) :
    ∀ᶠ N : ℕ in atTop, FullTowerAnchoredJoint (shiftTimeIndex N s) (shiftTimeSpan N s t) (latticeTheta N)
      (fun j ↦ shiftSpaceIndex N (r j).val) := by
  have hWidth : ∀ᶠ N : ℕ in atTop, ∀ j, 2*shiftSpaceIndex N (r j).val ≤ shiftTimeSpan N s t :=
    Filter.eventually_all.mpr fun j ↦ (eventually_shiftTimeSpan_ge hst (r j).property).mono fun _ h ↦ h.2
  filter_upwards [hWidth] with N hN
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  exact fullTowerAnchoredJoint _ _ hθ _ hN

/-- The finite-dimensional joint law in Proposition 5.1. -/
theorem map_robin_sub_dirichlet_shift {J : Type*} [Fintype J] (α : ℝ) {s t : ℝ}
    (hst : s < t) (r : J → Ici (0 : ℝ)) :
    whiteNoiseLaw.map (fun ω j ↦
      robinSHEKernel α s t (r j) (r j) hst ω - dirichletSHEKernel s t (r j) (r j) hst ω) =
    whiteNoiseLaw.map (fun ω j ↦
      robinSHEKernel α s t ⟨0,le_rfl⟩ ⟨2*(r j).val,mul_nonneg two_pos.le (r j).property⟩ hst ω) :=
  map_robin_sub_dirichlet_shift_of_fullTower α hst r (eventually_fullTowerAnchoredJoint_shift hst r)

/-- Proposition 5.1 as equality of laws of continuously indexed paths. -/
theorem exists_continuousSHE_shift (α : ℝ) {s t : ℝ} (hst : s < t) :
    ∃ U V : (NoiseTests → ℝ) → C(Ici (0 : ℝ),ℝ),
      Measurable U ∧ Measurable V ∧ whiteNoiseLaw.map U = whiteNoiseLaw.map V ∧
      (∀ r, (fun ω ↦ U ω r) =ᵐ[whiteNoiseLaw] fun ω ↦
        robinSHEKernel α s t r r hst ω - dirichletSHEKernel s t r r hst ω) ∧
      (∀ r, (fun ω ↦ V ω r) =ᵐ[whiteNoiseLaw] fun ω ↦
        robinSHEKernel α s t ⟨0,le_rfl⟩ ⟨2*r.val,mul_nonneg two_pos.le r.property⟩ hst ω) :=
  exists_continuousSHE_shift_of_fullTower α hst fun _ _ r ↦ eventually_fullTowerAnchoredJoint_shift hst r

/-- The diagonal touching mass has the law of the indicated wall-start mass. -/
theorem map_robin_sub_dirichlet_shift_point (α : ℝ) {s t : ℝ}
    (hst : s < t) (r : Ici (0 : ℝ)) :
    whiteNoiseLaw.map (fun ω ↦ robinSHEKernel α s t r r hst ω - dirichletSHEKernel s t r r hst ω) =
    whiteNoiseLaw.map (robinSHEKernel α s t ⟨0,le_rfl⟩
      ⟨2*r.val,mul_nonneg two_pos.le r.property⟩ hst) :=
  map_robin_sub_dirichlet_shift_point_of_fullTower α hst r
    (eventually_fullTowerAnchoredJoint_shift hst (fun _ : Unit ↦ r))

/-- The touching mass is strictly positive almost surely at each fixed
endpoint pair of the shift law. -/
theorem ae_robin_sub_dirichlet_pos (α : ℝ) {s t : ℝ} (hst : s < t) (r : Ici (0 : ℝ)) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 < robinSHEKernel α s t r r hst ω - dirichletSHEKernel s t r r hst ω :=
  ae_robin_sub_dirichlet_pos_of_fullTower α hst r
    (eventually_fullTowerAnchoredJoint_shift hst (fun _ : Unit ↦ r))

end HalfSpaceKPZ.Polymer
