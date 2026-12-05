module

public import HalfSpaceKPZ.Polymer.PolymerOrder
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exact parity-mesh sums on spatial windows -/

public section

open Filter MeasureTheory Set Real

namespace HalfSpaceKPZ.Polymer

/-- The spatial cell of the lattice point with position `2k`. -/
@[expose] noncomputable def polymerEvenCell (N : ℕ) (k : ℤ) : Set ℝ :=
  Ico (2 * (k : ℝ) / sqrt (N : ℝ)) (2 * ((k : ℝ) + 1) / sqrt (N : ℝ))

theorem mem_polymerEvenCell_iff_floor {N : ℕ} (hN : 0 < N) (k : ℤ) (x : ℝ) :
    x ∈ polymerEvenCell N k ↔ ⌊x * sqrt (N : ℝ) / 2⌋ = k := by
  have hs : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  rw [polymerEvenCell, mem_Ico, Int.floor_eq_iff, div_le_iff₀ hs, lt_div_iff₀ hs,
    le_div_iff₀ (show (0 : ℝ) < 2 by norm_num), div_lt_iff₀ (show (0 : ℝ) < 2 by norm_num)]
  rw [mul_comm (2 : ℝ), mul_comm (2 : ℝ)]

theorem volume_polymerEvenCell {N : ℕ} (hN : 0 < N) (k : ℤ) :
    volume.real (polymerEvenCell N k) = 2 / sqrt (N : ℝ) := by
  have hs : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  rw [polymerEvenCell, volume_real_Ico_of_le (by gcongr; linarith)]
  ring

/-- Integrating a parity-mesh interpolation over a finite interval gives the
sum with the exact overlap length of each cell, including both cut cells. -/
theorem integral_polymerEvenCell_window {N : ℕ} (hN : 0 < N) (a b : ℝ) (f : ℤ → ℝ) :
    (∫ x in Ico a b, f ⌊x * sqrt (N : ℝ) / 2⌋) =
    ∑ k ∈ Finset.Icc ⌊a * sqrt (N : ℝ) / 2⌋ ⌊b * sqrt (N : ℝ) / 2⌋,
      volume.real (Ico a b ∩ polymerEvenCell N k) * f k := by
  classical
  let S := Finset.Icc ⌊a * sqrt (N : ℝ) / 2⌋ ⌊b * sqrt (N : ℝ) / 2⌋
  let g (k : ℤ) := (polymerEvenCell N k).indicator (fun _ ↦ f k)
  have hcell (k : ℤ) : MeasurableSet (polymerEvenCell N k) := measurableSet_Ico
  have hs : 0 ≤ sqrt (N : ℝ) := sqrt_nonneg _
  have hS (x : ℝ) (hx : x ∈ Ico a b) : ⌊x * sqrt (N : ℝ) / 2⌋ ∈ S := by
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (by gcongr; exact hx.1),
      Int.floor_mono (by gcongr; exact hx.2.le)⟩
  have he : (fun x : ℝ ↦ f ⌊x * sqrt (N : ℝ) / 2⌋) =ᵐ[volume.restrict (Ico a b)]
      fun x ↦ ∑ k ∈ S, g k x := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [Finset.sum_eq_single ⌊x * sqrt (N : ℝ) / 2⌋]
    · rw [show g ⌊x * sqrt (N : ℝ) / 2⌋ x = f ⌊x * sqrt (N : ℝ) / 2⌋ from
        indicator_of_mem ((mem_polymerEvenCell_iff_floor hN _ _).mpr rfl) _]
    · intro k _ hk
      exact indicator_of_notMem (fun h ↦ hk ((mem_polymerEvenCell_iff_floor hN k x).mp h).symm) _
    · exact fun h ↦ (h (hS x hx)).elim
  rw [integral_congr_ae he, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_indicator (hcell k), Measure.restrict_restrict (hcell k), setIntegral_const,
      smul_eq_mul, inter_comm]
  · intro k _
    have : IsFiniteMeasure (volume.restrict (Ico a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_Ico]; exact ENNReal.ofReal_lt_top⟩
    exact (integrable_const (f k)).indicator (hcell k)

/-- Evaluating the even rounding anywhere in one spatial cell gives the
same lattice endpoint. -/
theorem approximateEvenSite_eq_cell {N : ℕ} (hN : 0 < N) (t : ℝ) {x : ℝ} {k : ℤ}
    (hx : x ∈ polymerEvenCell N k) :
    approximateEvenSite N (x,t) = approximateEvenSite N (2 * (k : ℝ) / sqrt (N : ℝ),t) := by
  have ha := (mem_polymerEvenCell_iff_floor hN k x).mp hx
  have hb := (mem_polymerEvenCell_iff_floor hN k _).mp
    (show 2 * (k : ℝ) / sqrt (N : ℝ) ∈ polymerEvenCell N k from
      ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (sqrt_pos.2 (by exact_mod_cast hN))⟩)
  apply Subtype.val_injective
  change (⌊t * (N : ℝ) / 2⌋ + ⌊x * sqrt (N : ℝ) / 2⌋,
    ⌊t * (N : ℝ) / 2⌋ - ⌊x * sqrt (N : ℝ) / 2⌋) =
      (⌊t * (N : ℝ) / 2⌋ + ⌊(2 * (k : ℝ) / sqrt (N : ℝ)) * sqrt (N : ℝ) / 2⌋,
        ⌊t * (N : ℝ) / 2⌋ - ⌊(2 * (k : ℝ) / sqrt (N : ℝ)) * sqrt (N : ℝ) / 2⌋)
  rw [ha,hb]

/-- The integrated rounded observable is the weighted endpoint sum on the
original even lattice. Taking the observable to be a partition gives the
same formula for a varying start or a varying end. -/
theorem integral_approximateEvenSite_window {N : ℕ} (hN : 0 < N) (a b t : ℝ) (F : EvenSite → ℝ) :
    (∫ x in Ico a b, F (approximateEvenSite N (x,t))) =
    ∑ k ∈ Finset.Icc ⌊a * sqrt (N : ℝ) / 2⌋ ⌊b * sqrt (N : ℝ) / 2⌋,
      volume.real (Ico a b ∩ polymerEvenCell N k) *
        F (approximateEvenSite N (2 * (k : ℝ) / sqrt (N : ℝ),t)) := by
  let f (k : ℤ) := F (approximateEvenSite N (2 * (k : ℝ) / sqrt (N : ℝ),t))
  rw [← integral_polymerEvenCell_window hN a b f]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  exact congrArg F (approximateEvenSite_eq_cell hN t
    ((mem_polymerEvenCell_iff_floor hN _ _).mpr rfl))

/-- A finitely supported mesh interpolation on the half-line integrates to
the sum with the exact full-cell width. -/
theorem integral_polymerEvenCell_finite_sum {N : ℕ} (hN : 0 < N) (M : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n > M, f n = 0) :
    (∫ x in Ioi (0 : ℝ), f ⌊x * sqrt (N : ℝ) / 2⌋₊) =
      (2 / sqrt (N : ℝ)) * ∑ n ∈ Finset.range (M+1), f n := by
  let g (n : ℕ) := (polymerEvenCell N n).indicator (fun _ ↦ f n)
  have hsub (n : ℕ) : polymerEvenCell N n ⊆ Ici (0 : ℝ) := fun x hx ↦
    (by positivity : 0 ≤ 2 * (n : ℤ) / sqrt (N : ℝ)).trans hx.1
  have hmeas (n : ℕ) : MeasurableSet (polymerEvenCell N n) := measurableSet_Ico
  have he : (fun x : ℝ ↦ f ⌊x * sqrt (N : ℝ) / 2⌋₊) =ᵐ[volume.restrict (Ici (0 : ℝ))]
      fun x ↦ ∑ n ∈ Finset.range (M+1), g n x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    let k : ℕ := ⌊x * sqrt (N : ℝ) / 2⌋₊
    have hk : (k : ℤ) = ⌊x * sqrt (N : ℝ) / 2⌋ := by
      dsimp only [k]
      rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by
        have hx₀ : 0 ≤ x := hx
        positivity))]
    have hcell (n : ℕ) : x ∈ polymerEvenCell N n ↔ n = k := by
      rw [mem_polymerEvenCell_iff_floor hN, ← hk]
      exact ⟨fun h ↦ Int.ofNat.inj h.symm, fun h ↦ by rw [h]⟩
    change f k = _
    rw [Finset.sum_eq_single k]
    · exact (indicator_of_mem ((hcell k).mpr rfl) (fun _ ↦ f k)).symm
    · intro n _ hn
      exact indicator_of_notMem (fun h ↦ hn ((hcell n).mp h)) _
    · intro hk'
      rw [show g k x = f k from indicator_of_mem ((hcell k).mpr rfl) (fun _ ↦ f k)]
      exact hf k (by simpa using hk')
  rw [← integral_Ici_eq_integral_Ioi, integral_congr_ae he, integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [integral_indicator (hmeas n), Measure.restrict_restrict (hmeas n), inter_eq_left.mpr (hsub n),
      setIntegral_const, volume_polymerEvenCell hN, smul_eq_mul]
  · intro n _
    apply Integrable.mono_measure _ Measure.restrict_le_self
    rw [integrable_indicator_iff (hmeas n)]
    exact integrableOn_const (hs := by rw [polymerEvenCell, volume_Ico]; exact ENNReal.ofReal_ne_top)

end HalfSpaceKPZ.Polymer
