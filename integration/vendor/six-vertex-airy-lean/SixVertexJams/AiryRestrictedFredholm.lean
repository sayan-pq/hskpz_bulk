import SixVertexJams.AiryTracyWidom
import SixVertexJams.FredholmConvergence

/-!
# The one-time Fredholm series on the real line
-/

namespace SixVertexJams.Airy

open Set MeasureTheory

noncomputable section

def restrictedSingleTimeKernel (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  if s ≤ z.1 ∧ s ≤ z.2 then extendedKernel 0 z.1 0 z.2 else 0

theorem kernelDeterminant_restrictedSingleTime (s : ℝ) (n : ℕ) (z : Fin n → ℝ) :
    kernelDeterminant (restrictedSingleTimeKernel s) n z =
      (univ.pi (fun _ : Fin n => Ici s)).indicator (airyDeterminant n) z := by
  classical
  by_cases h : z ∈ univ.pi (fun _ : Fin n => Ici s)
  · rw [Set.indicator_of_mem h]
    have hz (i : Fin n) : s ≤ z i := h i (mem_univ i)
    unfold kernelDeterminant airyDeterminant
    congr 1
    ext i j
    simp [restrictedSingleTimeKernel, hz i, hz j]
  · rw [Set.indicator_of_notMem h]
    have h' : ¬∀ i : Fin n, s ≤ z i := fun hz => h (fun i _ => hz i)
    simp only [not_forall, not_le] at h'
    obtain ⟨i, hi⟩ := h'

    unfold kernelDeterminant
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by
      simp [restrictedSingleTimeKernel, not_le_of_gt hi]

/-- The GUE Tracy–Widom probability is the Fredholm series of the
single-time Airy kernel restricted to the upper half line. -/
theorem fredholmSeries_restrictedSingleTimeKernel (s : ℝ) :
    fredholmSeries volume (restrictedSingleTimeKernel s) = tracyWidomGUECDF s := by
  unfold fredholmSeries tracyWidomGUECDF
  congr 1
  funext n
  simp_rw [kernelDeterminant_restrictedSingleTime]
  rw [integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ici)]
  have h : (univ.pi fun _ : Fin n => Ioi s) =ᵐ[Measure.pi (fun _ : Fin n => (volume : Measure ℝ))]
      (univ.pi fun _ : Fin n => Ici s) :=
    Measure.ae_eq_set_pi (μ := fun _ : Fin n => (volume : Measure ℝ))
      (fun _ _ => Ioi_ae_eq_Ici)
  rw [Measure.restrict_congr_set h]

end

end SixVertexJams.Airy
