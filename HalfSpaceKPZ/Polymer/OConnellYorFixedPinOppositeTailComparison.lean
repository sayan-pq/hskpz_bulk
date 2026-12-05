module

public import HalfSpaceKPZ.Polymer.OConnellYorFixedPinCenteredBracket

/-! # Comparing bad entrance mass to actual centered sheet increments -/

noncomputable section
public section

open MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- With the exact same centered environment as the fixed-pin bracket,
each bad entrance tail is bounded by a single difference of centered
endpoint increments. Adjacent endpoint pairs can test the two tails
needed in the bracket without introducing an auxiliary noise. -/
theorem ae_oyFixedPinWickTest_centered_entrance_tails {N : ℕ} (hN : 0 < N) (b k l : ℕ)
    {a u τ s r y z γ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ u+τ*s) (hs : s < r) (hy : r < y) (hz : y ≤ z) (c : ℕ → ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      let p (v : ℝ) := u+τ*v
      let f := oyFixedPinRankedLines N b (k+1+l) ha ω
      let g := lineEnsembleAffineRescale f u τ γ⁻¹ (-((N:ℝ)+(oyDiffusiveTemperature N)^2/2)*τ/γ) c
      let H (v : ℝ) := log (oyFixedPinWickTest N b (k+1+l) (a+p s) (a+p v) ω)
      let D := (H z-H y)/γ
      let S := (log (oyPartition γ g 0 k r z)-log (oyPartition γ g 0 k r y))/γ
      oyLineEntranceMass 1 f 0 k l (p s) (p y) (Ici (p r)) ≤ exp (γ*(D-S)) ∧
        oyLineEntranceMass 1 f 0 k l (p s) (p z) (Iic (p r)) ≤ exp (γ*(S-D)) := by
  let p (v : ℝ) := u+τ*v
  let B := (N:ℝ)+(oyDiffusiveTemperature N)^2/2
  let e := -B*τ/γ
  have hp : StrictMono p := fun _ _ h ↦ add_lt_add_right (mul_lt_mul_of_pos_left h hτ) u
  filter_upwards [ae_oyFixedPinWickTest_logIncrement_ranked hN b (k+1+l) ha hs₀
    (hp (hs.trans hy)) (hp.monotone hz)] with ω hω
  let f := oyFixedPinRankedLines N b (k+1+l) ha ω
  let g := lineEnsembleAffineRescale f u τ γ⁻¹ e c
  let H (v : ℝ) := log (oyFixedPinWickTest N b (k+1+l) (a+p s) (a+p v) ω)
  let D := (H z-H y)/γ
  let S := (log (oyPartition γ g 0 k r z)-log (oyPartition γ g 0 k r y))/γ
  let X (v : ℝ) := oyPartition 1 f 0 (k+1+l) (p s) (p v)
  let Y (v : ℝ) := oyPartition 1 f 0 k (p r) (p v)
  have hXy : 0 < X y := oyPartition_pos 1 f 0 _ (hp (hs.trans hy))
  have hXz : 0 < X z := oyPartition_pos 1 f 0 _ (hp ((hs.trans hy).trans_le hz))
  have hYy : 0 < Y y := oyPartition_pos 1 f 0 _ (hp hy)
  have hYz : 0 < Y z := oyPartition_pos 1 f 0 _ (hp (hy.trans_le hz))
  let R := X z/X y
  let Q := Y z/Y y
  have hR : 0 < R := div_pos hXz hXy
  have hQ : 0 < Q := div_pos hYz hYy
  have hH : H z-H y = log (X z)-log (X y)-B*(p z-p y) := hω
  have hS : log (oyPartition γ g 0 k r z)-log (oyPartition γ g 0 k r y) =
      log (Y z)-log (Y y)-B*(p z-p y) := by
    have h := log_oyPartition_affineRescale_increment γ f u hτ γ⁻¹ e c 0 k hy (hy.trans_le hz)
    rw [mul_inv_cancel₀ hγ.ne'] at h
    change _ = log (Y z)-log (Y y)+γ*e*(z-y) at h
    have hB : γ*e*(z-y) = -(B*(p z-p y)) := by
      unfold e p
      field_simp
      ring
    rw [h,hB,←sub_eq_add_neg]
  have hDQ : γ*(D-S) = log R-log Q := by
    unfold D S R Q
    rw [log_div hXz.ne' hXy.ne',log_div hYz.ne' hYy.ne',hH,hS]
    field_simp
    ring
  have hQD : γ*(S-D) = log Q-log R := by
    rw [show S-D = -(D-S) by ring,mul_neg,hDQ]
    ring
  have h := oyPartition_lineEntrance_ratio_bounds 1 f 0 k l (hp hs) (le_refl (p r)) (hp hy) (hp.monotone hz)
  change Q*oyLineEntranceMass 1 f 0 k l (p s) (p y) (Ici (p r)) ≤ R ∧
    R*oyLineEntranceMass 1 f 0 k l (p s) (p z) (Iic (p r)) ≤ Q at h
  change _ ≤ exp (γ*(D-S)) ∧ _ ≤ exp (γ*(S-D))
  rw [hDQ,hQD,←log_div hR.ne' hQ.ne',←log_div hQ.ne' hR.ne',
    exp_log (div_pos hR hQ),exp_log (div_pos hQ hR)]
  exact ⟨(le_div_iff₀ hQ).mpr (by rw [mul_comm]; exact h.1),
    (le_div_iff₀ hR).mpr (by rw [mul_comm]; exact h.2)⟩

/-- Strict increment gaps on neighboring target pairs imply the desired
central increment bracket with an explicit exponential correction. -/
theorem ae_oyFixedPinWickTest_centered_brackets_of_neighbor_gaps {N : ℕ} (hN : 0 < N) (b k l : ℕ)
    {a u τ s r₁ r₂ w y z v γ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (hγ : 0 < γ)
    (hs₀ : 0 ≤ u+τ*s) (hs : s < r₁) (hr : r₁ ≤ r₂) (h₁ : r₁ < w) (h₂ : r₂ < y)
    (hwy : w ≤ y) (hyz : y ≤ z) (hzv : z ≤ v) (c : ℕ → ℝ) :
    ∀ᵐ ω ∂whiteNoiseLaw,
      let p (x : ℝ) := u+τ*x
      let f := oyFixedPinRankedLines N b (k+1+l) ha ω
      let g := lineEnsembleAffineRescale f u τ γ⁻¹ (-((N:ℝ)+(oyDiffusiveTemperature N)^2/2)*τ/γ) c
      let H (x : ℝ) := log (oyFixedPinWickTest N b (k+1+l) (a+p s) (a+p x) ω)
      let D (x x' : ℝ) := (H x'-H x)/γ
      let S (r x x' : ℝ) := (log (oyPartition γ g 0 k r x')-log (oyPartition γ g 0 k r x))/γ
      ∀ δ : ℝ, 0 < δ →
        S r₁ w y ≤ D w y-δ → D z v ≤ S r₂ z v-δ →
        S r₁ y z+log (1-exp (-γ*δ))/γ ≤ D y z ∧
          D y z ≤ S r₂ y z-log (1-exp (-γ*δ))/γ := by
  let p (x : ℝ) := u+τ*x
  have hp : StrictMono p := fun _ _ h ↦ add_lt_add_right (mul_lt_mul_of_pos_left h hτ) u
  filter_upwards [ae_oyFixedPinWickTest_centered_entrance_tails hN b k l ha hτ hγ hs₀ hs h₁ hwy c,
    ae_oyFixedPinWickTest_centered_entrance_tails hN b k l ha hτ hγ hs₀ (hs.trans_le hr) (h₂.trans_le hyz) hzv c,
    ae_oyFixedPinWickTest_centered_entrance_brackets hN b k l ha hτ hγ hs₀ hs hr h₂ hyz c]
    with ω hL hU hMain
  let f := oyFixedPinRankedLines N b (k+1+l) ha ω
  let g := lineEnsembleAffineRescale f u τ γ⁻¹ (-((N:ℝ)+(oyDiffusiveTemperature N)^2/2)*τ/γ) c
  let H (x : ℝ) := log (oyFixedPinWickTest N b (k+1+l) (a+p s) (a+p x) ω)
  let D (x x' : ℝ) := (H x'-H x)/γ
  let S (r x x' : ℝ) := (log (oyPartition γ g 0 k r x')-log (oyPartition γ g 0 k r x))/γ
  change ∀ δ : ℝ, 0 < δ → S r₁ w y ≤ D w y-δ → D z v ≤ S r₂ z v-δ → _
  intro δ hδ hGapL hGapU
  have hL' : oyLineEntranceMass 1 f 0 k l (p s) (p y) (Iic (p r₁)) ≤ exp (γ*(S r₁ w y-D w y)) := hL.2
  have hU' : oyLineEntranceMass 1 f 0 k l (p s) (p z) (Ici (p r₂)) ≤ exp (γ*(D z v-S r₂ z v)) := hU.1
  let q := 1-exp (-γ*δ)
  have hq : 0 < q := by
    refine sub_pos.mpr ?_
    rw [←exp_zero]
    exact exp_lt_exp.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) hδ)
  have hq' : 1-q = exp (-γ*δ) := by unfold q; ring
  have hLow : S r₁ w y-D w y ≤ -δ := by linarith only [hGapL]
  have hHigh : D z v-S r₂ z v ≤ -δ := by linarith only [hGapU]
  have hLow' : γ*(S r₁ w y-D w y) ≤ -γ*δ := by
    simpa only [mul_neg,neg_mul] using mul_le_mul_of_nonneg_left hLow hγ.le
  have hHigh' : γ*(D z v-S r₂ z v) ≤ -γ*δ := by
    simpa only [mul_neg,neg_mul] using mul_le_mul_of_nonneg_left hHigh hγ.le
  have hTailL := hL'.trans (exp_le_exp.mpr hLow')
  have hTailU := hU'.trans (exp_le_exp.mpr hHigh')
  rw [←hq'] at hTailL hTailU
  have hGood := oyLineEntranceMass_pair_lower_of_tailUpper 1 f 0 k l (hp ((hs.trans_le hr).trans h₂))
    (hp.monotone hyz) (p r₁) (p r₂) q hTailL hTailU
  exact hMain q hq hGood.1 hGood.2

end HalfSpaceKPZ.Polymer
