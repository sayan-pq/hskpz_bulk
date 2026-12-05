module

public import HalfSpaceKPZ.Polymer.WhittakerSouthCapping
public import HalfSpaceKPZ.Polymer.WhittakerCappedSlice

/-! # Slicing South-profile orthogonality by the terminal coordinate -/

public section

open Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

/-- Splitting off the terminal coordinate preserves the product Lebesgue measure. -/
abbrev whittakerSouthSliceCoordinates (n : ℕ) :
    GRSKAnchorDiag (n+1) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last n)

theorem measurePreserving_whittakerSouthSliceCoordinates (n : ℕ) :
    MeasurePreserving (whittakerSouthSliceCoordinates n) volume (volume.prod volume) :=
  volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) (Fin.last n)

@[simp] theorem whittakerSouthSliceCoordinates_symm {n : ℕ} (s : ℝ) (x : Fin n → ℝ) :
    (whittakerSouthSliceCoordinates n).symm (s,x) = whittakerCappedDiag s x := by
  change Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last n) s x = whittakerCappedDiag s x
  rw [Fin.insertNth_last]
  rfl

private theorem ae_memLp_whittakerSouthSlice {n : ℕ} {H : GRSKAnchorDiag (n+1) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume) :
    ∀ᵐ s ∂(volume : Measure ℝ), MemLp (fun x ↦ H (whittakerCappedDiag s x)) 2 volume := by
  let e := whittakerSouthSliceCoordinates n
  have hV := (measurePreserving_whittakerSouthSliceCoordinates n).symm e
  have hSq := (memLp_two_iff_integrable_sq_norm mH.aestronglyMeasurable).mp hH
  have hProd := hV.integrable_comp_of_integrable hSq
  filter_upwards [hProd.prod_right_ae] with s hs
  apply (memLp_two_iff_integrable_sq_norm
    (mH.comp (measurable_whittakerCappedDiag s)).aestronglyMeasurable).mpr
  simpa only [Function.comp_apply,e,whittakerSouthSliceCoordinates_symm] using hs

private theorem ae_whittakerSouthSlice_orthogonal_at {n : ℕ} {H : GRSKAnchorDiag (n+1) → ℂ}
    (mH : Measurable H) (hH : MemLp H 2 volume) (hZero : GrskSouthProfilesAnnihilate H)
    (b : Fin (n+1) → ℝ) (hb : ∀ i, 0 < b i) :
    ∀ᵐ s ∂(volume : Measure ℝ),
      (∫ x, H (whittakerCappedDiag s x) *
        grskComplexWhittakerIntegral (fun i ↦ -(b i:ℂ)) (whittakerCappedDiag s x)) = 0 := by
  let e := whittakerSouthSliceCoordinates n
  have hE := (measurePreserving_whittakerSouthSliceCoordinates n).symm e
  let profile := grskWhittakerSouthProfile (fun i ↦ -(b i:ℂ)) 1
  let F (d : GRSKAnchorDiag (n+1)) := H d * profile d
  let P : ℝ × (Fin n → ℝ) → ℂ := F ∘ e.symm
  have hQ : MemLp profile 2 volume := memLp_grskWhittakerSouthProfile _
    (fun i ↦ by simpa only [Complex.neg_re,Complex.ofReal_re] using neg_lt_zero.mpr (hb i)) zero_lt_one
  have hI : Integrable F := hH.integrable_mul hQ
  have hP : Integrable P (volume.prod volume) := hE.integrable_comp_of_integrable hI
  have hP0 : (fun s ↦ ∫ x, P (s,x)) =ᵐ[volume] (0 : ℝ → ℂ) := by
    apply hP.integral_prod_left.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro S hS _
    have hL := grskSouthProfilesAnnihilate_indicator_corner_exp mH hH hZero (measurable_log hS)
      b hb 1 zero_lt_one
    have hLast : Measurable (fun d : GRSKAnchorDiag (n+1) ↦ d (Fin.last n)) :=
      measurable_pi_apply _
    have hL' : (∫ d in (fun d : GRSKAnchorDiag (n+1) ↦ d (Fin.last n)) ⁻¹' S, F d) = 0 := by
      rw [← integral_indicator (hLast hS)]
      refine (integral_congr_ae (ae_of_all _ fun d ↦ ?_)).trans hL
      by_cases hd : d (Fin.last n) ∈ S <;>
        simp [F,profile,hd,Real.log_exp]
    have hInd : MeasurableSet ((fun d : GRSKAnchorDiag (n+1) ↦ d (Fin.last n)) ⁻¹' S) :=
      hLast hS
    rw [← integral_indicator hInd, ← hE.integral_comp'] at hL'
    have hFub := setIntegral_prod P (s := S) (t := univ) hP.integrableOn
    simp only [Measure.restrict_univ] at hFub
    rw [← hFub]
    rw [← integral_indicator (hS.prod MeasurableSet.univ)]
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans hL'
    rcases z with ⟨s,x⟩
    by_cases hz : s ∈ S <;>
      simp [P,e,whittakerSouthSliceCoordinates_symm,whittakerCappedDiag, hz]
  filter_upwards [hP0] with s hs
  have hForm (x : Fin n → ℝ) : P (s,x) =
      (H (whittakerCappedDiag s x) *
          grskComplexWhittakerIntegral (fun i ↦ -(b i:ℂ)) (whittakerCappedDiag s x)) *
        (exp (-exp s):ℂ) := by
    simp only [P,F,profile,e,Function.comp_apply,whittakerSouthSliceCoordinates_symm,
      grskWhittakerSouthProfile,whittakerCappedDiag,Fin.snoc_last,neg_mul,one_mul]
    ring
  simp_rw [hForm] at hs
  rw [integral_mul_const] at hs
  exact (mul_eq_zero.mp hs).resolve_right (Complex.ofReal_ne_zero.mpr (exp_ne_zero _))

/-- On almost every terminal slice, a capped physical density orthogonal
to the South profiles is orthogonal to every real spectrum in the box.
The same full-measure set works for all spectral arguments. -/
theorem ae_whittakerSouthSlice_orthogonal_real {n : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {H : GRSKAnchorDiag (n+1) → ℂ} (mH : Measurable H) (hH : MemLp H 2 volume)
    (hCap : ∀ d, H d ≠ 0 → -A ≤ ∑ i, d i) (hZero : GrskSouthProfilesAnnihilate H) :
    ∀ᵐ s ∂(volume : Measure ℝ),
      MemLp (fun x ↦ H (whittakerCappedDiag s x)) 2 volume ∧
      ∀ b : WhittakerRealSliceBox n,
        (∫ x, H (whittakerCappedDiag s x) *
          grskComplexWhittakerIntegral (fun i ↦ -(b.val i:ℂ)) (whittakerCappedDiag s x)) = 0 := by
  obtain ⟨D,hDC,hDense⟩ := TopologicalSpace.exists_countable_dense (WhittakerRealSliceBox n)
  have hD := (ae_ball_iff hDC).mpr fun b _ ↦
    ae_whittakerSouthSlice_orthogonal_at mH hH hZero b.val (fun i ↦ (b.property i).1)
  filter_upwards [ae_memLp_whittakerSouthSlice mH hH,hD] with s hLp hs
  refine ⟨hLp,?_⟩
  let h (b : WhittakerRealSliceBox n) := ∫ x, H (whittakerCappedDiag s x) *
    grskComplexWhittakerIntegral (fun i ↦ -(b.val i:ℂ)) (whittakerCappedDiag s x)
  let B := A+|s|
  have hB : 0 ≤ B := add_nonneg hA (abs_nonneg _)
  have hSB : s ≤ B := by unfold B; linarith [le_abs_self s]
  have hCapB (x : Fin n → ℝ) (hx : H (whittakerCappedDiag s x) ≠ 0) :
      -B ≤ ∑ i, (whittakerCappedDiag s x) i := by
    have hh := hCap _ hx
    unfold B
    linarith [abs_nonneg s]
  have ht : Continuous h := continuous_whittakerCappedSlice_real hB hSB
    (mH.comp (measurable_whittakerCappedDiag s)) hLp hCapB
  have hClosed : IsClosed {b | h b = 0} := isClosed_eq ht continuous_const
  intro b
  have hb : b ∈ closure D := hDense b
  exact (hClosed.closure_subset_iff.mpr hs) hb

end HalfSpaceKPZ.Polymer
