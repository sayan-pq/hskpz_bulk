module

public import HalfSpaceKPZ.Polymer.OConnellYorAffinePartition
public import HalfSpaceKPZ.Polymer.OConnellYorFixedPinRankedCoupling

/-! # Fixed-pin entrance brackets after the centering of the ranked curves -/

noncomputable section
public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- The arbitrary affine observation chart and the deterministic sheet
normalization cancel exactly in the fixed-pin increment comparison. The
only slack is the logarithmic loss of the favorable entrance masses. -/
theorem ae_oyFixedPinWickTest_centered_entrance_brackets {N : ℕ} (hN : 0 < N) (b k l : ℕ)
    {a u τ s r₁ r₂ y z γ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ u+τ*s) (hs : s < r₁) (hr : r₁ ≤ r₂) (hy : r₂ < y) (hz : y ≤ z)
    (c : ℕ → ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      let p (v : ℝ) := u+τ*v
      let f := oyFixedPinRankedLines N b (k+1+l) ha ω
      let g := lineEnsembleAffineRescale f u τ γ⁻¹ (-((N:ℝ)+(oyDiffusiveTemperature N)^2/2)*τ/γ) c
      let H (v : ℝ) := log (oyFixedPinWickTest N b (k+1+l) (a+p s) (a+p v) ω)
      let S (v : ℝ) := (log (oyPartition γ g 0 k v z)-log (oyPartition γ g 0 k v y))/γ
      ∀ q : ℝ, 0 < q →
        q ≤ oyLineEntranceMass 1 f 0 k l (p s) (p y) (Ici (p r₁)) →
        q ≤ oyLineEntranceMass 1 f 0 k l (p s) (p z) (Iic (p r₂)) →
        S r₁+log q/γ ≤ (H z-H y)/γ ∧ (H z-H y)/γ ≤ S r₂-log q/γ := by
  let p (v : ℝ) := u+τ*v
  let D := (N:ℝ)+(oyDiffusiveTemperature N)^2/2
  let e := -D*τ/γ
  have hp : StrictMono p := fun _ _ h ↦ add_lt_add_right (mul_lt_mul_of_pos_left h hτ) u
  filter_upwards [ae_oyFixedPinWickTest_lineEntrance_freeEnergy_bounds hN b k l ha hγ hs₀
    (hp hs) (hp.monotone hr) (hp hy) (hp.monotone hz)] with ω hω
  let f := oyFixedPinRankedLines N b (k+1+l) ha ω
  let g := lineEnsembleAffineRescale f u τ γ⁻¹ e c
  let H (v : ℝ) := log (oyFixedPinWickTest N b (k+1+l) (a+p s) (a+p v) ω)
  let S (v : ℝ) := (log (oyPartition γ g 0 k v z)-log (oyPartition γ g 0 k v y))/γ
  change ∀ q : ℝ, 0 < q → _ → _ → S r₁+log q/γ ≤ (H z-H y)/γ ∧
    (H z-H y)/γ ≤ S r₂-log q/γ
  intro q hq hL hU
  have hCut := hω q hq hL hU
  have hAt (v : ℝ) (hv : v < y) : S v =
      (log (oyPartition 1 f 0 k (p v) (p z))-log (oyPartition 1 f 0 k (p v) (p y)))/γ + e*(z-y) := by
    unfold S
    have h := log_oyPartition_affineRescale_increment γ f u hτ γ⁻¹ e c 0 k hv (hv.trans_le hz)
    rw [mul_inv_cancel₀ hγ.ne'] at h
    change log (oyPartition γ g 0 k v z)-log (oyPartition γ g 0 k v y) = _ at h
    rw [h,add_div]
    congr 1
    field_simp
  have hShift : D*(p z-p y)/γ = -e*(z-y) := by
    unfold e p
    field_simp
    ring
  have hD : (H z-H y+D*(p z-p y))/γ = (H z-H y)/γ-e*(z-y) := by
    rw [add_div,hShift,neg_mul]
    ring
  change ((log (oyPartition 1 f 0 k (p r₁) (p z))-log (oyPartition 1 f 0 k (p r₁) (p y)))/γ + log q/γ ≤
      (H z-H y+D*(p z-p y))/γ) ∧
    ((H z-H y+D*(p z-p y))/γ ≤
      (log (oyPartition 1 f 0 k (p r₂) (p z))-log (oyPartition 1 f 0 k (p r₂) (p y)))/γ-log q/γ) at hCut
  rw [hAt r₁ (hr.trans_lt hy),hAt r₂ hy]
  rw [hD] at hCut
  exact ⟨by linarith only [hCut.1],by linarith only [hCut.2]⟩

end HalfSpaceKPZ.Polymer
