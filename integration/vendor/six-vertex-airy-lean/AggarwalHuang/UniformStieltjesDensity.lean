import AggarwalHuang.StieltjesDensityDerivatives
import AggarwalHuang.SpatialProfileFromDensity

/-!
# Uniform density and quantile smoothness on a regular characteristic band
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

theorem exists_uniform_stieltjes_density_derivatives
    (n : ℕ) {β δ α M : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hα : 0 < α) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (τ : ℝ), β ≤ τ →
      ∀ (w : ℝ → ℂ) (U : Set ℝ), IsOpen U → ContinuousOn w U →
        (∀ x ∈ U, (w x).im ∈ Icc δ M) →
        (∀ x ∈ U, stieltjesCharacteristic μ τ (w x) = (x:ℂ)) →
        (∀ x ∈ U, α*((w x).im)^2 ≤ ‖1-(τ:ℂ)*stieltjesInverseSquareIntegral μ (w x)‖) →
        HasBoundedDerivatives n C (fun x => (w x).im/(Real.pi*τ)) U := by
  let r := min (δ/2) (α*δ^3/32)
  let S := α*δ^2*r/4
  let B (k : ℕ) := ((k.factorial:ℝ)*r*S⁻¹^k)/(Real.pi*β)
  let C := 1+M/(Real.pi*β)+∑ k ∈ Finset.range (n+1), B k
  have hr : 0 < r := lt_min (half_pos hδ) (by positivity)
  have hS : 0 < S := by dsimp only [S]; positivity
  have hB (k : ℕ) : 0 ≤ B k := by dsimp only [B]; positivity
  have hZ : 0 ≤ M/(Real.pi*β) := by positivity
  have hSum : 0 ≤ ∑ k ∈ Finset.range (n+1), B k := Finset.sum_nonneg fun k _ => hB k
  refine ⟨C,by dsimp only [C]; linarith only [hZ,hSum],?_⟩
  intro μ _ τ hβτ w U hU hCont hBand hEq hStable
  let ρ (x : ℝ) := (w x).im/(Real.pi*τ)
  have hτ := hβ.trans_le hβτ
  have hD := fun (k : ℕ) (x : ℝ) (hx : x ∈ U) =>
    stieltjes_density_smoothAt_and_derivative_le μ hτ hδ hα
      ((hCont x hx).continuousAt (hU.mem_nhds hx)) (hBand x hx).1
      (show ∀ᶠ y : ℝ in 𝓝 x, stieltjesCharacteristic μ τ (w y) = (y:ℂ) from
        (show ∀ᶠ y : ℝ in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono hEq)
      (hStable x hx) k
  refine ⟨fun x hx => (hD n x hx).1.contDiffWithinAt,?_⟩
  intro k hk x hx
  by_cases hk₀ : k = 0
  · subst k
    rw [iteratedDeriv_zero]
    have h₀ : 0 ≤ ρ x := div_nonneg (hδ.le.trans (hBand x hx).1) (by positivity)
    rw [abs_of_nonneg h₀]
    have h : ρ x ≤ M/(Real.pi*β) := by
      exact (div_le_div_of_nonneg_right (hBand x hx).2 (by positivity)).trans
        (div_le_div_of_nonneg_left hM (by positivity)
          (mul_le_mul_of_nonneg_left hβτ Real.pi_pos.le))
    exact h.trans (by dsimp only [C]; linarith only [hSum])
  · have hRate := (hD k x hx).2 (Nat.pos_of_ne_zero hk₀)
    have hBnd : ((k.factorial:ℝ)*r*S⁻¹^k)/(Real.pi*τ) ≤ B k :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hβτ Real.pi_pos.le)
    have hTerm : B k ≤ ∑ j ∈ Finset.range (n+1), B j :=
      Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    exact (hRate.trans hBnd).trans (hTerm.trans (by dsimp only [C]; linarith only [hZ]))

end

end AggarwalHuang
