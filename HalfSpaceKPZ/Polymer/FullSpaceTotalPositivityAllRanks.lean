module

public import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveNonintersecting
import HalfSpaceKPZ.Probability.SHEContinuousSymmetry
import HalfSpaceKPZ.Polymer.PolymerOrder
import Mathlib.Topology.Instances.Matrix

/-! # Nonnegativity of all ordered determinants of the full-space SHE -/

noncomputable section

public section

open Filter MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- The all-rank ordered determinant is almost surely nonnegative at every
fixed pair of strictly ordered endpoint configurations and fixed times. -/
theorem ae_det_continuousSHEVersion_full_nonneg {m : ℕ} (F : ContinuousSHEVersion fullSHEKernelBound univ)
    {s t : ℝ} (hst : s < t) (x y : Fin m → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) :
    ∀ᵐ ω ∂whiteNoiseLaw, 0 ≤ (Matrix.of fun i j ↦
      F.kernel ⟨((x i,s),(y j,t)),mem_univ _,mem_univ _,hst⟩ ω).det := by
  let η := reindexWhiteNoise (measurePreserving_shiftTime (-s))
  have hη := measurePreserving_reindexWhiteNoise (measurePreserving_shiftTime (-s))
  have hPos := ae_det_continuousSHEVersion_full_nonneg_at_zero F (sub_pos.mpr hst) x y hx hy
  filter_upwards [hη.quasiMeasurePreserving.ae hPos,F.ae_shiftTime (-s)] with ω hZ hShift
  have hEq : (Matrix.of fun i j ↦ F.kernel ⟨((x i,s),(y j,t)),mem_univ _,mem_univ _,hst⟩ ω) =
    (Matrix.of fun i j ↦ F.kernel ⟨((x i,0),(y j,t-s)),mem_univ _,mem_univ _,sub_pos.mpr hst⟩ (η ω)) := by
    ext i j
    simpa [η,shiftSHEEndpointTime,shiftTime,sub_eq_add_neg] using
      (hShift ⟨((x i,s),(y j,t)),mem_univ _,mem_univ _,hst⟩).symm
  rw [hEq]
  exact hZ

private abbrev OYSHEOrderedEndpoints (m : ℕ) :=
  {d : ((Fin m → ℝ) × (Fin m → ℝ)) × (ℝ × ℝ) //
    StrictAnti d.1.1 ∧ StrictAnti d.1.2 ∧ d.2.1 < d.2.2}

private def oySHEOrderedEndpoint {m : ℕ} (i j : Fin m) (d : OYSHEOrderedEndpoints m) :
    SHEEndpointDomain univ :=
  ⟨((d.val.1.1 i,d.val.2.1),(d.val.1.2 j,d.val.2.2)),mem_univ _,mem_univ _,d.property.2.2⟩

private theorem continuous_oySHEOrderedEndpoint {m : ℕ} (i j : Fin m) :
    Continuous (oySHEOrderedEndpoint i j) := by
  unfold oySHEOrderedEndpoint
  apply Continuous.subtype_mk
  fun_prop

/-- For a continuous full-space SHE version, all minors formed by two
ordered spatial configurations at common initial and terminal times are
nonnegative on a single event of probability one. -/
theorem ae_continuousSHEVersion_full_totalNonnegative (F : ContinuousSHEVersion fullSHEKernelBound univ) :
    ∀ᵐ ω ∂whiteNoiseLaw, ∀ (m : ℕ) (s t : ℝ) (hst : s < t) (x y : Fin m → ℝ)
      (_hx : Antitone x) (_hy : Antitone y), 0 ≤ (Matrix.of fun i j ↦
        F.kernel ⟨((x i,s),(y j,t)),mem_univ _,mem_univ _,hst⟩ ω).det := by
  have hAll (m : ℕ) : ∀ᵐ ω ∂whiteNoiseLaw, ∀ d : OYSHEOrderedEndpoints m,
      0 ≤ (Matrix.of fun i j ↦ F.kernel (oySHEOrderedEndpoint i j d) ω).det := by
    apply ae_forall_le_of_ae_continuous (ae_of_all _ fun _ ↦ continuous_const)
    · filter_upwards [F.ae_continuous_and_holder] with ω hω
      exact (continuous_matrix fun i j ↦ hω.1.comp (continuous_oySHEOrderedEndpoint i j)).matrix_det
    · intro d
      exact ae_det_continuousSHEVersion_full_nonneg F d.property.2.2 d.val.1.1 d.val.1.2
        d.property.1 d.property.2.1
  filter_upwards [ae_all_iff.mpr hAll] with ω hω m s t hst x y hx hy
  by_cases hX : StrictAnti x
  · by_cases hY : StrictAnti y
    · exact hω m ⟨((x,y),(s,t)),hX,hY,hst⟩
    · obtain ⟨i,j,hij,hord⟩ : ∃ i j, i < j ∧ y i ≤ y j := by
        simpa [StrictAnti] using hY
      have he := le_antisymm hord (hy hij.le)
      rw [Matrix.det_zero_of_column_eq hij.ne (fun k ↦ by simp [he])]
  · obtain ⟨i,j,hij,hord⟩ : ∃ i j, i < j ∧ x i ≤ x j := by
      simpa [StrictAnti] using hX
    have he := le_antisymm hord (hx hij.le)
    rw [Matrix.det_zero_of_row_eq hij.ne (funext fun k ↦ by simp [he])]

end HalfSpaceKPZ.Polymer
