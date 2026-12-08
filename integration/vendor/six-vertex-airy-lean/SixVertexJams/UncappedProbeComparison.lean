import SixVertexJams.ProbeAnchorTilt

/-!
# Restricted transforms of the uncapped probe

The full transform is invariant under clipping. Restricted transforms
are compared in the uncapped law to retain the actual walk outside the window.
-/

namespace SixVertexJams.Probe

open Set MeasureTheory
open scoped ENNReal

noncomputable section

theorem uncappedMaximumTransform_le_one {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    {u k : ℝ} (hu : 0 < u) (hk : 0 ≤ k) (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    uncappedMaximumTransform σ W hu k S hS ≤ 1 := by
  unfold uncappedMaximumTransform
  refine (lintegral_mono (g := fun _ => 1) fun x => ?_).trans (by simp)
  have hv := (firstContact_bounds σ (Walk.ofSteps x)).1.trans (restrictedContact_ge_firstContact σ _ S hS)
  have hv' : 0 ≤ (restrictedContact σ (Walk.ofSteps x) S hS : ℝ) := by exact_mod_cast hv
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hv'))

theorem uncappedMaximumTransform_le_univ {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    {u k : ℝ} (hu : 0 < u) (hk : 0 ≤ k) (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    uncappedMaximumTransform σ W hu k S hS ≤ uncappedMaximumTransform σ W hu k Finset.univ Finset.univ_nonempty := by
  have he (w : Walk (n + 1)) : restrictedContact σ w Finset.univ Finset.univ_nonempty = firstContact σ w := by
    apply le_antisymm _ (restrictedContact_ge_firstContact _ _ _ _)
    have h : ∃ r, firstContact σ w = ((n + 1 : ℕ) : ℤ) - exitPosition σ r + w.displacement r.castSucc :=
      firstContactOffset_attained _ _ _
    obtain ⟨r, hr⟩ := h
    rw [hr, restrictedContact]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [he]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hk)
  exact_mod_cast restrictedContact_ge_firstContact σ (Walk.ofSteps x) S hS

/-- Lemma 2.6(ii) for an arbitrary nonempty set of cuts of the uncapped probe. -/
theorem abs_rejection_sub_uncappedMaximum {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    (hW : W.admissible) {u k : ℝ} (hu : 0 < u) (hk : 0 ≤ k)
    (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    let Q := (uncappedMaximumTransform σ W hu k Finset.univ Finset.univ_nonempty).toReal
    let Q₀ := (uncappedMaximumTransform σ W hu k S hS).toReal
    |expRejectionTransform σ W u k - Q₀| ≤ (1 - Real.exp (-k)) * Q + Q - Q₀ := by
  intro Q Q₀
  have hfin : uncappedMaximumTransform σ W hu k Finset.univ Finset.univ_nonempty ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (uncappedMaximumTransform_le_one σ W hu hk _ _)
  have hMono : Q₀ ≤ Q := ENNReal.toReal_mono hfin (uncappedMaximumTransform_le_univ σ W hu hk S hS)
  have hQ : 0 ≤ Q := ENNReal.toReal_nonneg
  have hEq : Q = maximumTransform σ W u k _ Finset.univ_nonempty := by
    dsimp only [Q]
    rw [fullUncappedMaximumTransform_eq σ W hu k, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (cappedWalkMass_nonneg W hu _ x) (Real.exp_nonneg _)
  have ⟨hL, hR⟩ := expRejection_bounds_pos σ W hW hu hk
  rw [← hEq] at hL hR
  have hErr := mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hk))) hQ
  rw [abs_le]
  constructor <;> linarith only [hL, hR, hMono, hErr]

/-- The full transform is bounded by the sum of the separate transforms on
the window and its complement. -/
theorem uncappedMaximumTransform_le_split {n : ℕ} (σ : Configuration (n + 1)) (W : Weights)
    {u : ℝ} (hu : 0 < u) (k : ℝ) (S : Finset (Fin (n + 1)))
    (hS : S.Nonempty) (hT : Sᶜ.Nonempty) :
    uncappedMaximumTransform σ W hu k Finset.univ Finset.univ_nonempty ≤
      uncappedMaximumTransform σ W hu k S hS + uncappedMaximumTransform σ W hu k Sᶜ hT := by
  let f (x : Fin (n + 1) → ℕ) := ENNReal.ofReal (Real.exp (-k * (restrictedContact σ (Walk.ofSteps x) S hS : ℝ)))
  let g (x : Fin (n + 1) → ℕ) := ENNReal.ofReal (Real.exp (-k * (restrictedContact σ (Walk.ofSteps x) Sᶜ hT : ℝ)))
  change (∫⁻ x, ENNReal.ofReal (Real.exp (-k *
      (restrictedContact σ (Walk.ofSteps x) Finset.univ Finset.univ_nonempty : ℝ))) ∂probeProductMeasure W hu (n + 1)) ≤
      (∫⁻ x, f x ∂probeProductMeasure W hu (n + 1)) + ∫⁻ x, g x ∂probeProductMeasure W hu (n + 1)
  rw [← lintegral_add_left (measurable_of_countable f)]
  apply lintegral_mono
  intro x
  let w := Walk.ofSteps x
  let c (j : Fin (n + 1)) : ℤ := ((n + 1 : ℕ) : ℤ) - exitPosition σ j + w.displacement j.castSucc
  have hU : (Finset.univ.image c).min' (Finset.univ_nonempty.image c) = firstContact σ w := by
    apply le_antisymm _ (restrictedContact_ge_firstContact σ w Finset.univ Finset.univ_nonempty)
    have h : ∃ r, firstContact σ w = c r := firstContactOffset_attained _ _ _
    obtain ⟨r, hr⟩ := h
    rw [hr]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  have hA : ∃ r, firstContact σ w = c r := firstContactOffset_attained _ _ _
  obtain ⟨r, hr⟩ := hA
  change ENNReal.ofReal (Real.exp (-k * (((Finset.univ.image c).min' (Finset.univ_nonempty.image c) : ℤ) : ℝ))) ≤
    f x + g x
  rw [hU]
  by_cases h : r ∈ S
  · have hE : restrictedContact σ w S hS = firstContact σ w := by
      apply le_antisymm _ (restrictedContact_ge_firstContact σ w _ _)
      change (S.image c).min' (hS.image c) ≤ firstContact σ w
      rw [hr]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, h, rfl⟩)
    have hf : f x = ENNReal.ofReal (Real.exp (-k * (firstContact σ w : ℝ))) := by
      dsimp only [f]
      rw [hE]
    rw [← hf]
    exact le_self_add
  · have hE : restrictedContact σ w Sᶜ hT = firstContact σ w := by
      apply le_antisymm _ (restrictedContact_ge_firstContact σ w _ _)
      change (Sᶜ.image c).min' (hT.image c) ≤ firstContact σ w
      rw [hr]
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_compl.mpr h, rfl⟩)
    have hg : g x = ENNReal.ofReal (Real.exp (-k * (firstContact σ w : ℝ))) := by
      dsimp only [g]
      rw [hE]
    rw [← hg]
    exact le_add_self

end

end SixVertexJams.Probe
