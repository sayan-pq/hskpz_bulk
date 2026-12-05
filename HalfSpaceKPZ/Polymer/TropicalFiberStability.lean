module

public import HalfSpaceKPZ.Polymer.TropicalFiberGeometry

/-! # Almost-everywhere stability of hidden Gelfand–Tsetlin inequalities -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem ae_pi_ne_pi {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    ∀ᵐ y : ι → ℝ ∂volume, y i ≠ y j := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i-LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j
  have hne : L.ker ≠ ⊤ := by
    intro h
    let e (k : ι) : ℝ := if k=i then 1 else 0
    have hX : e ∈ L.ker := by
      rw [h]
      exact Submodule.mem_top
    change e i-e j = 0 at hX
    simp [e,hij.symm] at hX
  rw [ae_iff]
  have hSet : {y : ι → ℝ | ¬ y i ≠ y j} = L.ker := by
    ext y
    change (¬ y i ≠ y j) ↔ L y = 0
    change (¬ y i ≠ y j) ↔ y i-y j = 0
    simp [sub_eq_zero]
  rw [hSet]
  exact Measure.addHaar_submodule volume L.ker hne

/-- Real hidden coordinates avoid every equality face of the fiber almost
everywhere. -/
theorem ae_tropicalHiddenFiber_off_faces {n : ℕ} (x : Fin n → ℝ) :
    ∀ᵐ y : TropicalHiddenIndex n → ℝ ∂volume,
      (∀ i j, y i ≠ x j) ∧ (∀ i j, i ≠ j → y i ≠ y j) := by
  have hTop (i : TropicalHiddenIndex n) (j : Fin n) :
      ∀ᵐ y : TropicalHiddenIndex n → ℝ ∂volume, y i ≠ x j := by
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ ↦ (volume : Measure ℝ)) i (x j)
  have hHidden (i j : TropicalHiddenIndex n) :
      ∀ᵐ y : TropicalHiddenIndex n → ℝ ∂volume, i ≠ j → y i ≠ y j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn ↦ (hn h).elim
    · exact (ae_pi_ne_pi h).mono fun _ hy _ ↦ hy
  exact ((ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hTop i))).and
    (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hHidden i))

private theorem eventually_le_iff_of_tendsto_of_ne {X Y : ℕ → ℝ} {x y : ℝ}
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y)) (hxy : x ≠ y) :
    ∀ᶠ n in atTop, X n ≤ Y n ↔ x ≤ y := by
  rcases lt_or_gt_of_ne hxy with h | h
  · filter_upwards [hX.eventually_lt hY h] with n hn
    exact ⟨fun _ ↦ h.le,fun _ ↦ hn.le⟩
  · filter_upwards [hY.eventually_lt hX h] with n hn
    exact ⟨fun h' ↦ (hn.not_ge h').elim,fun h' ↦ (h.not_ge h').elim⟩

/-- Both accepted and rejected membership stabilize away from the equality
faces under coordinatewise convergence of the top and hidden rows. -/
theorem eventually_tropicalHiddenInterlaces_iff {n : ℕ}
    {x : Fin n → ℝ} {y : TropicalHiddenIndex n → ℝ}
    {X : ℕ → Fin n → ℝ} {Y : ℕ → TropicalHiddenIndex n → ℝ}
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y))
    (hTop : ∀ i j, y i ≠ x j) (hHidden : ∀ i j, i ≠ j → y i ≠ y j) :
    ∀ᶠ k in atTop, tropicalHiddenInterlaces n (X k) (Y k) ↔ tropicalHiddenInterlaces n x y := by
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ Iff.rfl
  | succ n ih =>
    have hAt (i : Fin n) : ∀ᶠ k in atTop,
        (X k i.succ ≤ Y k (.inr i) ∧ Y k (.inr i) ≤ X k i.castSucc) ↔
          (x i.succ ≤ y (.inr i) ∧ y (.inr i) ≤ x i.castSucc) := by
      have hL := eventually_le_iff_of_tendsto_of_ne
        ((continuous_apply i.succ).continuousAt.tendsto.comp hX)
        ((continuous_apply (Sum.inr i)).continuousAt.tendsto.comp hY) (hTop _ _).symm
      have hR := eventually_le_iff_of_tendsto_of_ne
        ((continuous_apply (Sum.inr i)).continuousAt.tendsto.comp hY)
        ((continuous_apply i.castSucc).continuousAt.tendsto.comp hX) (hTop _ _)
      filter_upwards [hL,hR] with k hL hR
      exact and_congr hL hR
    have hFront := Filter.eventually_all.mpr hAt
    have hBack := ih
      (tendsto_pi_nhds.mpr fun i ↦ (continuous_apply (Sum.inr i)).continuousAt.tendsto.comp hY)
      (tendsto_pi_nhds.mpr fun i ↦ (continuous_apply (Sum.inl i)).continuousAt.tendsto.comp hY)
      (fun i j ↦ hHidden (.inl i) (.inr j) (by
        change Sum.inl i ≠ (Sum.inr j : TropicalHiddenIndex n ⊕ Fin n)
        exact Sum.inl_ne_inr))
      (fun i j hij ↦ hHidden (.inl i) (.inl j) (by
        change Sum.inl i ≠ (Sum.inl j : TropicalHiddenIndex n ⊕ Fin n)
        exact fun he ↦ hij (Sum.inl.inj he)))
    filter_upwards [hFront,hBack] with k hF hB
    exact and_congr (forall_congr' hF) hB

end HalfSpaceKPZ.Polymer
