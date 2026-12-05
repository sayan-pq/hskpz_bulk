module

public import HalfSpaceKPZ.Polymer.CutoffExtendedKernel
public import HalfSpaceKPZ.Polymer.FredholmRegionLimit

/-! # Exhausting-window Fredholm limits with moving kernels -/

noncomputable section

public section

open Filter MeasureTheory Matrix Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem gramFredholmDet_restrict_eq_indicator {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {A : Set X} (mA : MeasurableSet A) (K : X → X → ℝ) :
    gramFredholmDet (μ.restrict A) K = gramFredholmDet μ (fun x y ↦ A.indicator (fun x ↦ K x y) x) := by
  classical
  unfold gramFredholmDet
  refine tsum_congr fun n ↦ ?_
  let U : Set (Fin n → X) := univ.pi (fun _ ↦ A)
  let D (x : Fin n → X) := (Matrix.of fun i j ↦ K (x i) (x j)).det
  have hm : MeasurableSet U := MeasurableSet.univ_pi (fun _ ↦ mA)
  unfold fredholmTerm
  rw [← Measure.restrict_pi_pi (μ := fun _ : Fin n ↦ μ) (fun _ : Fin n ↦ A), ← integral_indicator hm]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  change U.indicator D x = (Matrix.of fun i j ↦ A.indicator (fun z ↦ K z (x j)) (x i)).det
  by_cases hx : ∀ i, x i ∈ A
  · rw [indicator_of_mem (by simpa [U,Set.mem_pi] using hx)]
    simp only [D,indicator_of_mem (hx _)]
  · rw [indicator_of_notMem (by simpa [U,Set.mem_pi] using hx)]
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    exact (Matrix.det_eq_zero_of_row_eq_zero i (fun j ↦ by
      simp only [Matrix.of_apply,indicator_of_notMem hi])).symm

/-- A common row envelope permits simultaneous removal of exhausting windows
and convergence of the kernels inside those windows. -/
theorem tendsto_gramFredholmDet_restrict_of_kernel_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (A : ℕ → Set X) (mA : ∀ n, MeasurableSet (A n))
    (hA : ∀ x, ∀ᶠ n in atTop, x ∈ A n) (Kn : ℕ → X → X → ℝ) (K : X → X → ℝ)
    (mK : ∀ n, Measurable (Function.uncurry (Kn n))) (g : X → ℝ)
    (hi : Integrable g μ) (hg : ∀ x, 0 ≤ g x)
    (hB : ∀ᶠ n in atTop, ∀ x y, ‖Kn n x y‖ ≤ g x)
    (hK : ∀ x y, Tendsto (fun n ↦ Kn n x y) atTop (𝓝 (K x y))) :
    Tendsto (fun n ↦ gramFredholmDet (μ.restrict (A n)) (Kn n)) atTop (𝓝 (gramFredholmDet μ K)) := by
  simp_rw [gramFredholmDet_restrict_eq_indicator μ (mA _)]
  refine tendsto_fredholmDet_of_rowEnvelope μ _ K
    (Eventually.of_forall fun n ↦ Measurable.ite ((mA n).preimage measurable_fst) (mK n) measurable_const)
    hi hg (S := univ) (Eventually.of_forall fun _ ↦ mem_univ _) ?_ ?_
  · filter_upwards [hB] with n hn x _ y _
    by_cases hx : x ∈ A n
    · rw [indicator_of_mem hx]
      exact hn x y
    · rw [indicator_of_notMem hx,norm_zero]
      exact hg x
  · intro x _ y _
    exact (hK x y).congr' ((hA x).mono fun n hn ↦ (indicator_of_mem hn _).symm)

end HalfSpaceKPZ.Polymer
