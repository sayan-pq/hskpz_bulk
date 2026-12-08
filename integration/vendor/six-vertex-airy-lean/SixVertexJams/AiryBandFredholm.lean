import SixVertexJams.FredholmConvergence
import SixVertexJams.AiryFredholmGap

/-! # The tagged Airy upper-threshold Fredholm series -/

namespace SixVertexJams.Airy

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def conjugateKernel {E : Type*} (g : E → ℝ) (K : E × E → ℝ) (z : E × E) : ℝ :=
  g z.1 * (g z.2)⁻¹ * K z

theorem kernelDeterminant_conjugateKernel {E : Type*} (g : E → ℝ) (K : E × E → ℝ)
    (hg : ∀ x, g x ≠ 0) (n : ℕ) (z : Fin n → E) :
    kernelDeterminant (conjugateKernel g K) n z = kernelDeterminant K n z := by
  unfold kernelDeterminant conjugateKernel
  simp_rw [mul_assoc]
  rw [Matrix.det_mul_column]
  change (∏ i, g (z i)) * (Matrix.of (fun i j => (g (z j))⁻¹ * K (z i,z j))).det = _
  have hh := Matrix.det_mul_row (fun j => (g (z j))⁻¹) (Matrix.of fun i j => K (z i,z j))
  simp only [Matrix.of_apply] at hh
  rw [hh]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  simp [hg]

/-- A diagonal conjugation also preserves the finite gap determinant. -/
theorem det_one_sub_conjugateKernel {E : Type*} [Fintype E] [DecidableEq E]
    (g : E → ℝ) (K : Matrix E E ℝ) (hg : ∀ x, g x ≠ 0) :
    (1 - Matrix.of (fun i j => conjugateKernel g (fun z => K z.1 z.2) (i,j))).det =
      (1 - K).det := by
  have h : 1 - Matrix.of (fun i j => conjugateKernel g (fun z => K z.1 z.2) (i,j)) =
      Matrix.of (fun i j => g i * ((g j)⁻¹ * (1 - K) i j)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [conjugateKernel, inv_mul_eq_div, hg]
      field_simp [hg i]
    · simp [conjugateKernel, Matrix.sub_apply, Matrix.one_apply, hij, mul_assoc]
  rw [h, Matrix.det_mul_column]
  change (∏ i, g i) * (Matrix.of (fun i j => (g j)⁻¹*(1-K) i j)).det = _
  rw [Matrix.det_mul_row (fun j => (g j)⁻¹) (1-K), ← mul_assoc, ← Finset.prod_mul_distrib]
  simp [hg]

def thresholdConjugatedAiryKernel (T : Finset ℝ) (a g : T × ℝ → ℝ) (z : (T × ℝ) × (T × ℝ)) : ℝ :=
  if a z.1 < z.1.2 ∧ a z.2 < z.2.2 then
    conjugateKernel g (fun z => extendedKernel (z.1.1 : ℝ) z.1.2 (z.2.1 : ℝ) z.2.2) z
  else 0

theorem kernelDeterminant_thresholdConjugatedAiryKernel (T : Finset ℝ) (a : T → ℝ)
    (g : T × ℝ → ℝ) (hg : ∀ z, g z ≠ 0) (n : ℕ) (z : Fin n → T × ℝ) :
    kernelDeterminant (thresholdConjugatedAiryKernel T (a ∘ Prod.fst) g) n z =
      (Set.univ.pi (fun _ : Fin n => upperRegion T a)).indicator (correlationDensity T n) z := by
  by_cases hi : z ∈ Set.univ.pi (fun _ : Fin n => upperRegion T a)
  · rw [indicator_of_mem hi]
    have h (i : Fin n) : a (z i).1 < (z i).2 := hi i (Set.mem_univ _)
    have hK := kernelDeterminant_conjugateKernel g
      (fun z => extendedKernel (z.1.1 : ℝ) z.1.2 (z.2.1 : ℝ) z.2.2) hg n z
    let A (u : (T × ℝ) × (T × ℝ)) := extendedKernel u.1.1.val u.1.2 u.2.1.val u.2.2
    have hM : Matrix.of (fun i j : Fin n => thresholdConjugatedAiryKernel T (a ∘ Prod.fst) g (z i,z j)) =
        Matrix.of (fun i j : Fin n => conjugateKernel g A (z i,z j)) := by
      ext i j
      change thresholdConjugatedAiryKernel T (a ∘ Prod.fst) g (z i,z j) = _
      have hp : a (z i).1 < (z i).2 ∧ a (z j).1 < (z j).2 := ⟨h i,h j⟩
      exact if_pos hp
    unfold kernelDeterminant
    rw [hM]
    exact hK
  · rw [indicator_of_notMem hi]
    have h' : ¬∀ i : Fin n, a (z i).1 < (z i).2 := fun h => hi (fun i _ => h i)
    push_neg at h'
    obtain ⟨i,hi⟩ := h'
    unfold kernelDeterminant
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [thresholdConjugatedAiryKernel, not_lt_of_ge hi]

/-- The tagged upper-threshold Fredholm series gives the actual Airy
top-line probability, with any nonvanishing diagonal gauge. -/
theorem fredholmSeries_thresholdConjugatedAiryKernel {μ : Measure LineEnsemble.Ensemble}
    (hμ : IsStationaryAiryLaw μ) (T : Finset ℝ) (a : T → ℝ)
    (g : T × ℝ → ℝ) (hg : ∀ z, g z ≠ 0) (L : ℝ) (hL : ∀ t, L ≤ a t) :
    fredholmSeries (Measure.count.prod ((volume : Measure ℝ).restrict (Ioi L)))
      (thresholdConjugatedAiryKernel T (a ∘ Prod.fst) g) =
      (μ {P | ∀ t : T, P 0 t.val ≤ a t}).toReal := by
  let S : Set (T × ℝ) := Set.univ ×ˢ Ioi L
  let A := upperRegion T a
  let μ₀ := finiteTimeIntensity T
  letI : SigmaFinite μ₀ := by unfold μ₀ finiteTimeIntensity; infer_instance
  have hA : MeasurableSet A := measurableSet_lt ((measurable_of_countable a).comp measurable_fst) measurable_snd
  have hSub : A ⊆ S := fun z hz => ⟨Set.mem_univ _, (hL z.1).trans_lt hz⟩
  have hν : Measure.count.prod ((volume : Measure ℝ).restrict (Ioi L)) = μ₀.restrict S := by
    unfold μ₀ finiteTimeIntensity S
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hI (n : ℕ) :
      (∫ z : Fin n → T × ℝ, kernelDeterminant (thresholdConjugatedAiryKernel T (a ∘ Prod.fst) g) n z
        ∂Measure.pi (fun _ : Fin n => Measure.count.prod ((volume : Measure ℝ).restrict (Ioi L)))) =
      regionCorrelationIntegral T (upperRegion T a) n := by
    have hPi : Measure.pi (fun _ : Fin n => Measure.count.prod ((volume : Measure ℝ).restrict (Ioi L))) =
        (Measure.pi fun _ : Fin n => μ₀).restrict (Set.univ.pi fun _ : Fin n => S) := by
      simp_rw [hν]
      exact (Measure.restrict_pi_pi _ _).symm
    rw [hPi]
    simp_rw [kernelDeterminant_thresholdConjugatedAiryKernel T a g hg]
    rw [integral_indicator (MeasurableSet.univ_pi fun _ => hA)]
    rw [Measure.restrict_restrict (MeasurableSet.univ_pi fun _ => hA)]
    have hSet : (Set.univ.pi fun _ : Fin n => A) ∩ (Set.univ.pi fun _ : Fin n => S) =
        Set.univ.pi fun _ : Fin n => A :=
      Set.inter_eq_left.mpr (fun _ h j hj => hSub (h j hj))
    rw [hSet]
    rfl
  unfold fredholmSeries
  simp_rw [hI]
  exact (airy_top_jointCDF_hasSum hμ T a).tsum_eq

end

end SixVertexJams.Airy
