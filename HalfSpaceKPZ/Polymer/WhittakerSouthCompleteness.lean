module

public import HalfSpaceKPZ.Polymer.WhittakerSouthSlice
public import HalfSpaceKPZ.Polymer.WhittakerCappedRank

/-! # Completeness of the positive real South profiles -/

public section

open Finset MeasureTheory Set Filter

namespace HalfSpaceKPZ.Polymer

private theorem ae_eq_zero_of_capped_grskSouthProfilesAnnihilate {n : ℕ}
    (hPl : GRSKWhittakerPlancherel n) {A : ℝ} (hA : 0 ≤ A)
    {H : GRSKAnchorDiag (n+2) → ℂ} (mH : Measurable H) (hH : MemLp H 2 volume)
    (hCap : ∀ d, H d ≠ 0 → -A ≤ ∑ i, d i) (hZero : GrskSouthProfilesAnnihilate H) :
    H =ᵐ[volume] 0 := by
  let e := whittakerSouthSliceCoordinates (n+1)
  have hE := measurePreserving_whittakerSouthSliceCoordinates (n+1)
  have hFull : ∀ᵐ s ∂(volume : Measure ℝ), (fun x ↦ H (whittakerCappedDiag s x)) =ᵐ[volume] 0 := by
    filter_upwards [ae_whittakerSouthSlice_orthogonal_real hA mH hH hCap hZero] with s hs
    let B := A+|s|
    have hB : 0 ≤ B := add_nonneg hA (abs_nonneg s)
    have hSB : s ≤ B := by unfold B; linarith [le_abs_self s]
    have hCapB (x : Fin (n+1) → ℝ) (hx : H (whittakerCappedDiag s x) ≠ 0) :
        -B ≤ ∑ i, (whittakerCappedDiag s x) i := by
      have hh := hCap _ hx
      unfold B
      linarith [abs_nonneg s]
    exact ae_eq_zero_of_whittakerCappedSlice_orthogonal hPl hB hSB
      (mH.comp (measurable_whittakerCappedDiag s)) hs.1 hCapB hs.2
  have hMeas : MeasurableSet {p : ℝ × (Fin (n+1) → ℝ) | H (e.symm p) = 0} :=
    (mH.comp e.symm.measurable) (measurableSet_singleton 0)
  have hProd : ∀ᵐ p ∂(volume : Measure ℝ).prod (volume : Measure (Fin (n+1) → ℝ)), H (e.symm p) = 0 :=
    (Measure.ae_prod_iff_ae_ae hMeas).mpr (by
      simpa only [e,whittakerSouthSliceCoordinates_symm,Filter.EventuallyEq,Pi.zero_apply] using hFull)
  rw [← hE.map_eq, ae_map_iff hE.measurable.aemeasurable hMeas] at hProd
  filter_upwards [hProd] with d hd
  simpa only [e,MeasurableEquiv.symm_apply_apply,Pi.zero_apply] using hd

/-- South profiles of positive real shape span physical (L²) at the
next rank, in the sense that their only orthogonal density is zero. -/
theorem ae_eq_zero_of_grskSouthProfilesAnnihilate {n : ℕ} (hPl : GRSKWhittakerPlancherel n)
    {H : GRSKAnchorDiag (n+2) → ℂ} (mH : Measurable H) (hH : MemLp H 2 volume)
    (hZero : GrskSouthProfilesAnnihilate H) : H =ᵐ[volume] 0 := by
  let X (d : GRSKAnchorDiag (n+2)) : ℝ := ∑ i, d i
  have mX : Measurable X := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  let Hc (m : ℕ) := (X ⁻¹' Ici (-(m:ℝ))).indicator H
  have hC (m : ℕ) : Hc m =ᵐ[volume] 0 := by
    have hS : MeasurableSet (X ⁻¹' Ici (-(m:ℝ))) := mX measurableSet_Ici
    apply ae_eq_zero_of_capped_grskSouthProfilesAnnihilate hPl (Nat.cast_nonneg m)
      (mH.indicator hS) (hH.indicator hS.nullMeasurableSet)
    · intro d hd
      by_contra! hh
      exact hd (indicator_of_notMem (show d ∉ X ⁻¹' Ici (-(m:ℝ)) from not_le.mpr hh) _)
    · exact grskSouthProfilesAnnihilate_indicator_sum mH hH hZero measurableSet_Ici
  filter_upwards [ae_all_iff.mpr hC] with d hd
  obtain ⟨m, hm⟩ := exists_nat_ge (-X d)
  have hMem : d ∈ X ⁻¹' Ici (-(m:ℝ)) := by
    change -(m:ℝ) ≤ X d
    linarith
  simpa only [Hc,indicator_of_mem hMem,Pi.zero_apply] using hd m

end HalfSpaceKPZ.Polymer
