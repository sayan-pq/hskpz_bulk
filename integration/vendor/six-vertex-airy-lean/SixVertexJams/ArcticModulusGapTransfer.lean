import SixVertexJams.ArcticFreeMiddleTransfer

namespace SixVertexJams.WindowLowerTail

open Set Filter Spectral Probe Brownian LineEnsemble
open scoped Topology

noncomputable section

theorem exists_physicalTime_eq_of_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    ∃ s : UnitTime, physicalTime a b s = t := by
  let s : UnitTime := ⟨(t - a) / (b - a), div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
    (div_le_iff₀ (sub_pos.mpr hab)).mpr (by simpa only [one_mul] using sub_le_sub_right ht.2 a)⟩
  refine ⟨s, ?_⟩
  rw [physicalTime_apply]
  change a + (b - a) * ((t - a) / (b - a)) = t
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  ring

/-- The modulus event in a fixed physical window, on a unit-time bridge. -/
def arcticFreeModulusBad {m : ℕ} (j : Fin (m + 1)) (T ρ δ a b : ℝ) (L : Block m) : Prop :=
  ∃ s t : UnitTime, physicalTime a b s ∈ Icc (-T) T ∧ physicalTime a b t ∈ Icc (-T) T ∧
    dist (physicalTime a b s) (physicalTime a b t) < δ ∧ ρ < dist (L j s) (L j t)

/-- The adjacent gap event in a fixed physical window, on a unit-time block. -/
def arcticFreeGapBad {m : ℕ} (j k : Fin (m + 1)) (T δ a b : ℝ) (L : Block m) : Prop :=
  ∃ t : UnitTime, physicalTime a b t ∈ Icc (-T) T ∧ L j t - L k t < δ

/-- Modulus bounds for the free bridges transfer to the actual arctic process. -/
theorem exists_arcticModulus_bound_of_free (P : Parameters) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) {v : ℝ}
    (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v)) (j T : ℕ) {ρ ε : ℝ}
    (hε : 0 < ε)
    (hFree : ArcticFreeMiddleBound P j ((T : ℝ) + 2) (arcticFreeModulusBad (Fin.last j) T ρ)) :
    ∃ δ > 0, ∀ᶠ i in atTop, probabilityOnConfigurations P.weights (fun σ : Configuration (N i + 1) =>
      windowRestriction (T : ℝ) (arcticEnsemble P σ (u i) j) ∈ modulusBad δ ρ) ≤ ε := by
  apply exists_eventually_arctic_event_bound_of_free_middle P hN hu hv hU (by positivity)
    (show (T : ℝ) < (T : ℝ) + 2 by linarith) (arcticFreeModulusBad (Fin.last j) T ρ)
    (fun δ L => windowRestriction (T : ℝ) (L j) ∈ modulusBad δ ρ) ?_ hFree hε
  intro δ l r hl hr hlr L h
  obtain ⟨s, t, hd, hv⟩ := h
  obtain ⟨s', hs'⟩ := exists_physicalTime_eq_of_mem_Icc hlr
    (show (s : ℝ) ∈ Icc l r from ⟨hl.trans s.property.1, s.property.2.trans hr⟩)
  obtain ⟨t', ht'⟩ := exists_physicalTime_eq_of_mem_Icc hlr
    (show (t : ℝ) ∈ Icc l r from ⟨hl.trans t.property.1, t.property.2.trans hr⟩)
  refine ⟨s', t', ?_, ?_, ?_, ?_⟩
  · simpa only [hs'] using s.property
  · simpa only [ht'] using t.property
  · simpa only [hs', ht'] using hd
  · simpa only [extractBlock, ContinuousMap.comp_apply, windowRestriction, ContinuousMap.restrict_apply,
      Fin.val_last, Nat.zero_add, hs', ht'] using hv

/-- Gap bounds for the free bridges transfer to the actual arctic process. -/
theorem exists_arcticGap_bound_of_free (P : Parameters) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) {v : ℝ}
    (hv : 0 < v) (hU : Tendsto u atTop (𝓝 v)) (j T : ℕ) {ε : ℝ}
    (hε : 0 < ε)
    (hFree : ArcticFreeMiddleBound P (j + 1) ((T : ℝ) + 2)
      (arcticFreeGapBad (Fin.last j).castSucc (Fin.last (j + 1)) T)) :
    ∃ δ > 0, ∀ᶠ i in atTop, probabilityOnConfigurations P.weights (fun σ : Configuration (N i + 1) =>
      arcticEnsemble P σ (u i) ∈ smallAdjacentGap j T δ) ≤ ε := by
  apply exists_eventually_arctic_event_bound_of_free_middle P hN hu hv hU (by positivity)
    (show (T : ℝ) < (T : ℝ) + 2 by linarith)
    (arcticFreeGapBad (Fin.last j).castSucc (Fin.last (j + 1)) T)
    (fun δ L => L ∈ smallAdjacentGap j T δ) ?_ hFree hε
  intro δ l r hl hr hlr L h
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨s, hs⟩ := exists_physicalTime_eq_of_mem_Icc hlr
    (show t ∈ Icc l r from ⟨hl.trans ht.1, ht.2.trans hr⟩)
  refine ⟨s, by simpa only [hs] using ht, ?_⟩
  simpa only [extractBlock, ContinuousMap.comp_apply, Fin.val_last,
    Fin.coe_castSucc, Nat.zero_add, hs] using he

end

end SixVertexJams.WindowLowerTail
