module

public import HalfSpaceKPZ.Probability.SHEInitialIncrements
public import HalfSpaceKPZ.Probability.LpIncrementTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Four-parameter increment bounds for the coupled SHE -/

noncomputable section

public section

open MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

/-- Terminal spatial and temporal estimates give an Lp bound for a change of
all four endpoints. The intermediate changes use the later terminal time to
keep every time gap away from zero. -/
theorem exists_lp_sheChaosKernel_jointIncrement_le {p : ℝ → ℝ → ℝ → ℝ} {ε T θ M₁ M₂ : ℝ}
    (H : ∀ d, GaussianKernelBound p d) (hSymm : ∀ d x y, p d x y = p d y x)
    (hε : 0 < ε) (hεT : ε ≤ T) (hθ : 0 < θ) (hθ₁ : θ < 1/4)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (S : Set ℝ)
    (hSpace : ∀ y v, y ∈ S → v ∈ S → ∀ t,
      TerminalIncrementBound p T (M₁ * |v-y|^θ) (-θ/2) (y,t) (v,t))
    (hTime : ∀ y, y ∈ S → ∀ t u, t ≤ u →
      TerminalIncrementBound p T (M₂ * (u-t)^θ) (-θ) (y,t) (y,u))
    (m : ℕ) (hm : m ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a b c d : SpaceTime,
      ∀ hab : a.2 < b.2, ∀ hcd : c.2 < d.2,
      a.1 ∈ S → b.1 ∈ S → c.1 ∈ S → d.1 ∈ S →
      ε ≤ b.2-a.2 → ε ≤ d.2-c.2 → max b.2 d.2 - min a.2 c.2 ≤ T →
      HasLpIncrement whiteNoiseLaw ((2*m : ℕ) : ℝ≥0∞)
        (sheChaosKernel (H (d.2-c.2)) hcd) (sheChaosKernel (H (b.2-a.2)) hab)
        (B * dist (a,b) (c,d)^θ) := by
  have ht₀ : 0 < 2*(-θ)+1/2 := by linarith only [hθ₁]
  have ht₁ : 2*(-θ)+1/2 ≤ 1 := by linarith only [hθ]
  have hs₀ : 0 < 2*(-θ/2)+1/2 := by linarith only [hθ₁]
  have hs₁ : 2*(-θ/2)+1/2 ≤ 1 := by linarith only [hθ]
  obtain ⟨B₁,hB₁,hEndSpace⟩ := exists_lp_sheChaosKernel_sub_le (H T) hε hεT hs₀ hs₁ m hm
  obtain ⟨B₂,hB₂,hEndTime⟩ := exists_lp_sheChaosKernel_sub_le (H T) hε hεT ht₀ ht₁ m hm
  obtain ⟨B₃,hB₃,hStartSpace⟩ := exists_lp_sheChaosKernel_sub_initial_le H hSymm hε hεT hs₀ hs₁ m hm
  obtain ⟨B₄,hB₄,hStartTime⟩ := exists_lp_sheChaosKernel_sub_initial_le H hSymm hε hεT ht₀ ht₁ m hm
  let B := B₂*M₂ + B₃*M₁ + B₄*M₂ + B₁*M₁ + B₂*M₂
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B,hB,fun a b c d hab hcd ha hb hc hd hab₀ hcd₀ hT ↦ ?_⟩
  have hp : (1 : ℝ≥0∞) ≤ ((2*m : ℕ) : ℝ≥0∞) := by
    have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    exact_mod_cast (by omega : 1 ≤ 2*m)
  let _ : Fact (1 ≤ ((2*m : ℕ) : ℝ≥0∞)) := ⟨hp⟩
  let u := max b.2 d.2
  let b' : SpaceTime := (b.1,u)
  let a' : SpaceTime := (c.1,a.2)
  let d' : SpaceTime := (d.1,u)
  have hT_a : u-a.2 ≤ T :=
    (sub_le_sub_left (min_le_left a.2 c.2) u).trans hT
  have hT_c : u-c.2 ≤ T :=
    (sub_le_sub_left (min_le_right a.2 c.2) u).trans hT
  have hbu : b.2 ≤ u := le_max_left ..
  have hdu : d.2 ≤ u := le_max_right ..
  have hab' : a.2 < b'.2 := hab.trans_le hbu
  have hcb' : c.2 < b'.2 := hcd.trans_le hdu
  have hab'₀ : ε ≤ b'.2-a.2 := hab₀.trans (sub_le_sub_right hbu _)
  have hcb'₀ : ε ≤ b'.2-c.2 := hcd₀.trans (sub_le_sub_right hdu _)
  let X (e f : SpaceTime) (h : e.2 < f.2) := sheChaosKernel (H (f.2-e.2)) h
  let r := dist (a,b) (c,d)
  have hax : |c.1-a.1| ≤ r := by
    rw [← Real.dist_eq, dist_comm]
    simpa only [r, Prod.dist_eq] using (le_max_left (dist a.1 c.1) (dist a.2 c.2)).trans (le_max_left _ (dist b d))
  have hat : |c.2-a.2| ≤ r := by
    rw [← Real.dist_eq, dist_comm]
    simpa only [r, Prod.dist_eq] using (le_max_right (dist a.1 c.1) (dist a.2 c.2)).trans (le_max_left _ (dist b d))
  have hbx : |d.1-b.1| ≤ r := by
    rw [← Real.dist_eq, dist_comm]
    simpa only [r, Prod.dist_eq] using (le_max_left (dist b.1 d.1) (dist b.2 d.2)).trans (le_max_right (dist a c) _)
  have hbt : |d.2-b.2| ≤ r := by
    rw [← Real.dist_eq, dist_comm]
    simpa only [r, Prod.dist_eq] using (le_max_right (dist b.1 d.1) (dist b.2 d.2)).trans (le_max_right (dist a c) _)
  have hub : u-b.2 ≤ r := by
    rcases le_total b.2 d.2 with h | h
    · rw [show u = d.2 from max_eq_right h]
      exact (le_abs_self _).trans hbt
    · rw [show u = b.2 from max_eq_left h, sub_self]
      exact dist_nonneg
  have hud : u-d.2 ≤ r := by
    rcases le_total b.2 d.2 with h | h
    · rw [show u = d.2 from max_eq_right h, sub_self]
      exact dist_nonneg
    · rw [show u = b.2 from max_eq_left h, ← abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
      exact hbt
  have hAxis₁ : HasLpIncrement whiteNoiseLaw ((2*m:ℕ):ℝ≥0∞) (X a b' hab') (X a b hab) (B₂*M₂*r^θ) := by
    have h := hEndTime (mul_nonneg hM₂ (Real.rpow_nonneg (sub_nonneg.mpr hbu) θ)) a b b'
      hab hab' hab₀ hab'₀ ((sub_le_sub_right hbu _).trans hT_a) hT_a (hTime b.1 hb b.2 u hbu) (H _) (H _)
    refine HasLpIncrement.mono (B := B₂ * (M₂ * (u-b.2)^θ)) ?_ ?_
    · obtain ⟨F,hF,hN⟩ := h
      exact ⟨F,hF.trans (Lp.coeFn_sub _ _),hN⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hbu) hub hθ.le) (by positivity)
  have hAxis₂ : HasLpIncrement whiteNoiseLaw ((2*m:ℕ):ℝ≥0∞) (X a' b' hab') (X a b' hab') (B₃*M₁*r^θ) := by
    have h := hStartSpace (mul_nonneg hM₁ (Real.rpow_nonneg (abs_nonneg _) θ)) a a' b'
      hab' hab' hab'₀ hab'₀ hT_a hT_a (hSpace a.1 c.1 ha hc (-a.2))
    refine HasLpIncrement.mono (B := B₃ * (M₁ * |c.1-a.1|^θ)) ?_ ?_
    · obtain ⟨F,hF,hN⟩ := h
      exact ⟨F,hF.trans (Lp.coeFn_sub _ _),hN⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hax hθ.le) (by positivity)
  have hAxis₃ : HasLpIncrement whiteNoiseLaw ((2*m:ℕ):ℝ≥0∞) (X c b' hcb') (X a' b' hab') (B₄*M₂*r^θ) := by
    rcases le_total c.2 a.2 with hs | hs
    · have hδ : 0 ≤ a.2-c.2 := sub_nonneg.mpr hs
      have hOne := hTime c.1 hc (-a.2) (-c.2) (neg_le_neg hs)
      rw [neg_sub_neg] at hOne
      have h := hStartTime (mul_nonneg hM₂ (Real.rpow_nonneg hδ θ)) a' c b'
        hab' hcb' hab'₀ hcb'₀ hT_a hT_c hOne
      refine HasLpIncrement.mono (B := B₄ * (M₂ * (a.2-c.2)^θ)) ?_ ?_
      · obtain ⟨F,hF,hN⟩ := h
        exact ⟨F,hF.trans (Lp.coeFn_sub _ _),hN⟩
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ
          ((le_abs_self _).trans (by rwa [abs_sub_comm])) hθ.le) (by positivity)
    · have hδ : 0 ≤ c.2-a.2 := sub_nonneg.mpr hs
      have hOne := hTime c.1 hc (-c.2) (-a.2) (neg_le_neg hs)
      rw [neg_sub_neg] at hOne
      have h := hStartTime (mul_nonneg hM₂ (Real.rpow_nonneg hδ θ)) c a' b'
        hcb' hab' hcb'₀ hab'₀ hT_c hT_a hOne
      apply HasLpIncrement.symm
      refine HasLpIncrement.mono (B := B₄ * (M₂ * (c.2-a.2)^θ)) ?_ ?_
      · obtain ⟨F,hF,hN⟩ := h
        exact ⟨F,hF.trans (Lp.coeFn_sub _ _),hN⟩
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ ((le_abs_self _).trans hat) hθ.le) (by positivity)
  have hAxis₄ : HasLpIncrement whiteNoiseLaw ((2*m:ℕ):ℝ≥0∞) (X c d' hcb') (X c b' hcb') (B₁*M₁*r^θ) := by
    have h := hEndSpace (mul_nonneg hM₁ (Real.rpow_nonneg (abs_nonneg _) θ)) c b' d'
      hcb' hcb' hcb'₀ hcb'₀ hT_c hT_c (hSpace b.1 d.1 hb hd u) (H _) (H _)
    refine HasLpIncrement.mono (B := B₁ * (M₁ * |d.1-b.1|^θ)) ?_ ?_
    · obtain ⟨F,hF,hN⟩ := h
      exact ⟨F,hF.trans (Lp.coeFn_sub _ _),hN⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hbx hθ.le) (by positivity)
  have hAxis₅ : HasLpIncrement whiteNoiseLaw ((2*m:ℕ):ℝ≥0∞) (X c d hcd) (X c d' hcb') (B₂*M₂*r^θ) := by
    have h := hEndTime (mul_nonneg hM₂ (Real.rpow_nonneg (sub_nonneg.mpr hdu) θ)) c d d'
      hcd hcb' hcd₀ hcb'₀ ((sub_le_sub_right hdu _).trans hT_c) hT_c (hTime d.1 hd d.2 u hdu) (H _) (H _)
    apply HasLpIncrement.symm
    refine HasLpIncrement.mono (B := B₂ * (M₂ * (u-d.2)^θ)) ?_ ?_
    · obtain ⟨F,hF,hN⟩ := h
      exact ⟨F,hF.trans (Lp.coeFn_sub _ _),hN⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hdu) hud hθ.le) (by positivity)
  have h := (((hAxis₅.trans hAxis₄).trans hAxis₃).trans hAxis₂).trans hAxis₁
  exact h.mono (le_of_eq (by dsimp only [B,r]; ring))

end HalfSpaceKPZ
