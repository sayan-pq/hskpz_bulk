import AggarwalHuang.TallHolderScaleBounds

/-!
# Brownian normalization of the initial coupling event
-/

namespace AggarwalHuang

open Set Filter SixVertexJams.LineEnsemble
open scoped Topology

noncomputable section

theorem tallPathLocationEvent_brownian_rescale
    {q A B : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B) {k n : ℕ} {X : Ensemble}
    (hX : X ∈ tallPathLocationEvent k n (q^2*A) B) :
    parabolicRescale q X ∈ tallPathLocationEvent k n A (q*B) := by
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hqi : q⁻¹ ≤ q := (inv_le_one_of_one_le₀ hq).trans hq
  have hCoeff := mul_le_mul_of_nonneg_right hqi hB
  intro i hi s hs
  have hs' : q^2*s ∈ onScaleInterval k (q^2*A) := by
    have h₁ := mul_le_mul_of_nonneg_left hs.1 (sq_nonneg q)
    have h₂ := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg q)
    constructor <;> dsimp only [onScaleInterval] at * <;> nlinarith only [h₁,h₂]
  obtain ⟨hLo,hHi⟩ := hX i hi _ hs'
  have hLo' := mul_le_mul_of_nonneg_left hLo (inv_pos.mpr hqp).le
  have hHi' := mul_le_mul_of_nonneg_left hHi (inv_pos.mpr hqp).le
  have hRank := mul_le_mul_of_nonneg_right hCoeff
    (Real.rpow_nonneg (by positivity : (0:ℝ)≤(i:ℝ)+1) (2/3:ℝ))
  have hTime := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg (onScaleTime k))
  change q⁻¹*X i (q^2*s) ∈ Icc _ _
  dsimp only [tallRectangleLocation,onScaleRankHeight] at hLo' hHi' ⊢
  rw [mul_inv_rev]
  constructor <;> nlinarith only [hLo',hHi',hRank,hTime]

/-- A bounded Brownian rescaling preserves the full ICE input after
changing its numerical constants and its auxiliary aspect parameters. -/
theorem tallInitialCouplingEvent_brownian_rescale
    {q A B L V D β R S U : ℝ} (hq : 1 ≤ q) (hq' : q ≤ 2)
    (hA : A ≤ 2) (hB : 0 ≤ B) (hR : 4 ≤ R)
    (hLinear : q*L^tallRectangleChi ≤ V^tallRectangleChi)
    (hThreshold : V^(3*U*tallRectangleChi/2:ℝ)=L^(3*S*tallRectangleChi/2:ℝ))
    {k n : ℕ} {X : Ensemble}
    (hX : X ∈ tallInitialCouplingEvent k n L D (q^2*A) B β R S) :
    parabolicRescale q X ∈ tallInitialCouplingEvent k n V D A (q*B) β (16*R^2) U := by
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hqInv : 0 ≤ q⁻¹ := (inv_pos.mpr hqp).le
  refine ⟨?_,tallPathLocationEvent_brownian_rescale hq hB hX.2⟩
  intro i hi s hs t ht
  have hs' : q^2*s ∈ Icc (-(q^2*A)) (q^2*A) := by
    have h₁ := mul_le_mul_of_nonneg_left hs.1 (sq_nonneg q)
    have h₂ := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg q)
    constructor <;> nlinarith only [h₁,h₂]
  have ht' : q^2*t ∈ Icc (-(q^2*A)) (q^2*A) := by
    have h₁ := mul_le_mul_of_nonneg_left ht.1 (sq_nonneg q)
    have h₂ := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg q)
    constructor <;> nlinarith only [h₁,h₂]
  have hDt : |t-s| ≤ 4 := abs_le.mpr ⟨by linarith only [ht.1,hs.2,hA],by linarith only [ht.2,hs.1,hA]⟩
  have hFirst := tallFirstHolderBound_brownian_rescale (D := D) (t := t-s) hq hLinear k i
  have hSecond := tallSecondHolderBound_brownian_rescale (β := β) (D := D) (t := t-s) hq hq' hR hDt k i
  have hAllowance : q⁻¹*tallImprovedHolderAllowance k i L D β R S (q^2*(t-s)) ≤
      tallImprovedHolderAllowance k i V D β (16*R^2) U (t-s) := by
    unfold tallImprovedHolderAllowance
    rw [hThreshold]
    split
    · exact le_min
        ((mul_le_mul_of_nonneg_left (min_le_left ..) hqInv).trans hFirst)
        ((mul_le_mul_of_nonneg_left (min_le_right ..) hqInv).trans hSecond)
    · exact hFirst
  have h := hX.1 i hi _ hs' _ ht'
  rw [show q^2*t-q^2*s=q^2*(t-s) by ring] at h
  calc
    _ = q⁻¹*|X i ((q^2*t)*onScaleTime k)-X i ((q^2*s)*onScaleTime k)| := by
      simp only [parabolicRescale_apply]
      rw [← mul_sub,abs_mul,abs_of_nonneg hqInv]
      congr 2 <;> ring
    _ ≤ q⁻¹*(onScaleTime k^2*tallImprovedHolderAllowance k i L D β R S (q^2*(t-s))) :=
      mul_le_mul_of_nonneg_left h hqInv
    _ = onScaleTime k^2*(q⁻¹*tallImprovedHolderAllowance k i L D β R S (q^2*(t-s))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hAllowance (sq_nonneg (onScaleTime k))

/-- The new aspect and cutoff parameter can be chosen as `(L²,S/2)`
with a uniform large-`L` threshold throughout the bounded time scaling. -/
theorem eventually_tallInitialCouplingEvent_brownian_rescale :
    ∀ᶠ L : ℝ in atTop, ∀ q A B D β R S : ℝ,
      1 ≤ q → q ≤ 2 → A ≤ 2 → 0 ≤ B → 4 ≤ R →
      ∀ (k n : ℕ) (X : Ensemble),
      X ∈ tallInitialCouplingEvent k n L D (q^2*A) B β R S →
      parabolicRescale q X ∈ tallInitialCouplingEvent k n (L^2) D A (q*B) β (16*R^2) (S/2) := by
  have hChi : 0 < tallRectangleChi := by unfold tallRectangleChi; positivity
  filter_upwards [(tendsto_rpow_atTop hChi).eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (1:ℝ)] with L hLarge hL
  intro q A B D β R S hq hq' hA hB hR k n X hX
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hLinear : q*L^tallRectangleChi ≤ (L^2)^tallRectangleChi := by
    have h₁ := mul_le_mul_of_nonneg_right hq' (Real.rpow_nonneg hL₀ tallRectangleChi)
    have h₂ := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hL₀ tallRectangleChi)
    have hEq : (L^tallRectangleChi)^2=(L^2)^tallRectangleChi := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hL₀,← Real.rpow_natCast,← Real.rpow_mul hL₀]
      congr 1
      ring
    nlinarith only [h₁,h₂,hEq]
  have hThreshold : (L^2)^(3*(S/2)*tallRectangleChi/2:ℝ)=L^(3*S*tallRectangleChi/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hL₀]
    congr 1
    ring
  exact tallInitialCouplingEvent_brownian_rescale hq hq' hA hB hR hLinear hThreshold hX

end
end AggarwalHuang
