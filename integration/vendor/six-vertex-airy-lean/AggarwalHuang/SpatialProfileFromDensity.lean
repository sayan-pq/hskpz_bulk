import AggarwalHuang.QuantileDerivativeBounds
import AggarwalHuang.SpatialFixedTimeReduction

/-!
# Smooth spatial profile approximation from a positive density
-/

namespace AggarwalHuang

open Set

noncomputable section

/-- The bounds required for a smooth spatial profile follow uniformly
from positive lower density and fifty bounded derivatives. -/
theorem exists_spatialQuantileApproximation_of_density {B η : ℝ}
    (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C > 1, ∀ {m : ℕ} {w e δ : ℝ} {x y : Fin (m+1) → ℝ}
      {ρ F γ : ℝ → ℝ} {a b : ℝ},
      HasBoundedDerivatives 50 B ρ (Ioo a b) →
      (∀ z ∈ Ioo a b, η ≤ ρ z) →
      (∀ z ∈ Ioo a b, HasDerivAt F (-ρ z) z) →
      MapsTo γ (Ioo (1/3:ℝ) 3) (Ioo a b) →
      (∀ z ∈ Ioo (1/3:ℝ) 3, F (γ z) = z) →
      (∀ i, |x i-y i| ≤ δ) →
      (∀ i, γ (1+((i.val:ℝ)+1)/((m:ℝ)+1)+w)-e ≤ y i) →
      (∀ i, y i ≤ γ (1+((i.val:ℝ)+1)/((m:ℝ)+1)-w)+e) →
      HasSpatialQuantileApproximation C w e δ x := by
  obtain ⟨C,hC,hUnif⟩ := exists_uniform_quantile_derivative_bound 50 hB hη
  refine ⟨2*C+2,by linarith only [hC],?_⟩
  intro m w e δ x y ρ F γ a b hρ hLower hD hImage hInverse hCouple hLeft hRight
  obtain ⟨hγ,hBounds⟩ := hUnif hρ hLower hD hImage hInverse
  refine ⟨y,γ,hγ.of_le (by norm_num),?_,?_,hCouple,hLeft,hRight⟩
  · have hS : Icc (1:ℝ) 2 ⊆ Ioo (1/3:ℝ) 3 := by
      intro t ht
      exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    intro j hj z hz
    refine (abs_centered_iteratedDeriv_le hC.le hS
      (left_mem_Icc.mpr (by norm_num)) hγ hBounds j (hj.trans (Nat.le_succ _)) z hz).trans ?_
    ring_nf
    linarith only
  · intro z hz
    have ho : z ∈ Ioo (1/3:ℝ) 3 := ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    have h := hBounds 0 (Nat.zero_le _) z ho
    simp only [Nat.zero_add,iteratedDeriv_one] at h
    exact h.trans (by linarith only [hC])

end

end AggarwalHuang
