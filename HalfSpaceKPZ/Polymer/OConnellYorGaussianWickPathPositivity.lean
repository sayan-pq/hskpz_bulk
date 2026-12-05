module

public import HalfSpaceKPZ.Polymer.OConnellYorMovingInverseMoments
public import HalfSpaceKPZ.Probability.SpatialInverseMomentPositivity

/-! # Strict positivity of locally Hölder Gaussian bridge partition paths -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Any locally Hölder version of the fixed-duration partition field is
strictly positive at every physical endpoint on one event. -/
theorem ae_forall_pos_oyGaussianCoalescingWick_of_locally_holder
    (m : ℕ) {t α : ℝ} (ht : 0 < t) (hα : 0 < α)
    (Y : ℝ → (NoiseTests → ℝ) → ℝ)
    (hY : ∀ x, ⇑(oyGaussianCoalescingWickLimit m t (-x) ht) =ᵐ[whiteNoiseLaw] Y x)
    (hHolder : ∀ᵐ ω ∂whiteNoiseLaw, ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u v : ℝ, u ∈ Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) → v ∈ Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) →
      dist u v ≤ 1 → dist (Y u ω) (Y v ω) ≤ C * dist u v ^ α) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ x, 0 < Y x ω := by
  have hPos (n : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ x : Icc (-(n:ℝ)) (n:ℝ), 0 < Y x.val ω := by
    let U := Icc (-(n:ℝ)) (n:ℝ)
    have hI (x : U) : x.val ∈ Ioo (-((n:ℝ)+1)) ((n:ℝ)+1) :=
      ⟨by linarith only [x.property.1],by linarith only [x.property.2]⟩
    have hMeas (x : U) : AEMeasurable (Y x.val) whiteNoiseLaw :=
      (Lp.stronglyMeasurable _).measurable.aemeasurable.congr (hY x.val)
    have hInv (q : ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x : U,
        inversePowerMoment whiteNoiseLaw (q:ℝ) (Y x.val) ≤ C := by
      obtain ⟨E,_,hE⟩ := exists_uniform_inversePowerMoment_oyGaussianCoalescingWickLimit_le
        m (R := (n:ℝ)) ht
      refine ⟨wickInverseMomentBound (E+1) (E+1) q,ENNReal.ofReal_ne_top,fun x ↦ ?_⟩
      have hx : |-x.val| ≤ (n:ℝ) := by rw [abs_neg]; exact abs_le.mpr x.property
      have he := (hY x.val).mono fun _ hw ↦ congrArg (fun v : ℝ ↦ (ENNReal.ofReal v)⁻¹^(q:ℝ)) hw
      unfold inversePowerMoment
      rw [← lintegral_congr_ae he]
      exact hE (-x.val) hx q
    apply ae_forall_pos_on_Icc_of_holder_of_inversePowerMoments (neg_le_self (Nat.cast_nonneg n)) hα
      (fun x : U ↦ Y x.val) hMeas hInv
    filter_upwards [hHolder] with ω hω
    obtain ⟨C,hC,h⟩ := hω n
    refine ⟨C,hC,fun u v huv ↦ ?_⟩
    rw [← Real.dist_eq]
    exact h u.val v.val (hI u) (hI v) huv
  filter_upwards [ae_all_iff.mpr hPos] with ω hω x
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact hω n ⟨x,abs_le.mp hn.le⟩

end HalfSpaceKPZ.Polymer
