module

public import HalfSpaceKPZ.Polymer.TropicalPoissonWords
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Summing independent chronological Poisson words -/

noncomputable section
public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Classical NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

variable {d : ℕ}

/-- Concatenation retains the order both within and between the two words. -/
@[expose] def TropicalWord.append (u v : TropicalWord d) : TropicalWord d :=
  ⟨u.length+v.length, Fin.append u.letters v.letters⟩

theorem TropicalWord.ofFn_append (u v : TropicalWord d) :
    List.ofFn (u.append v).letters = List.ofFn u.letters ++ List.ofFn v.letters := by
  apply List.ext_getElem
  · simp [TropicalWord.append]
  intro i hi hj
  by_cases h : i < u.length
  · rw [List.getElem_append_left (by simpa using h)]
    simp only [List.getElem_ofFn]
    exact Fin.append_left _ _ ⟨i,h⟩
  · rw [List.getElem_append_right (by simpa using le_of_not_gt h)]
    simp only [List.getElem_ofFn]
    have hi' : i < u.length+v.length := by simpa [TropicalWord.append] using hi
    have hsub : i-u.length < v.length := Nat.sub_lt_left_of_lt_add (le_of_not_gt h) hi'
    let j : Fin v.length := ⟨i-u.length,hsub⟩
    have he : (⟨i,hi'⟩ : Fin (u.length+v.length)) = Fin.natAdd u.length j :=
      Fin.ext (Nat.add_sub_of_le (le_of_not_gt h)).symm
    simpa only [TropicalWord.append,List.length_ofFn,j] using
      (congrArg (Fin.append u.letters v.letters) he).trans (Fin.append_right _ _ j)

private def tropicalUniformWordMean (F : TropicalWord d → ℝ) (n : ℕ) : ℝ :=
  (∑ w : Fin n → Fin (d+1), F ⟨n,w⟩)/((d+1:ℕ):ℝ)^n

private theorem tropicalUniformWordMean_unit {F : TropicalWord d → ℝ} (hF : ∀ w, F w ∈ Icc (0:ℝ) 1)
    (n : ℕ) : tropicalUniformWordMean F n ∈ Icc (0:ℝ) 1 := by
  unfold tropicalUniformWordMean
  refine ⟨div_nonneg (sum_nonneg fun w _ ↦ (hF _).1) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity : 0 < ((d+1:ℕ):ℝ)^n),one_mul]
  exact (sum_le_sum (g := fun _ ↦ 1) fun w _ ↦ (hF ⟨n,w⟩).2).trans_eq (by simp)

private theorem tropicalUniformWordMean_append (F : TropicalWord d → ℝ) (n k : ℕ) :
    tropicalUniformWordMean (fun u ↦ tropicalUniformWordMean (fun v ↦ F (u.append v)) k) n =
      tropicalUniformWordMean F (n+k) := by
  unfold tropicalUniformWordMean
  rw [← sum_div,div_div,pow_add,mul_comm (((d+1:ℕ):ℝ)^k),← (Fin.appendEquiv n k).sum_comp,
    Fintype.sum_prod_type]
  rfl

private theorem integrate_unit_word_mean (r : ℝ≥0) (F : TropicalWord d → ℝ)
    (hF : ∀ w, F w ∈ Icc (0:ℝ) 1) :
    (∫ w, F w ∂tropicalPoissonWordLaw d r) = ∫ n, tropicalUniformWordMean F n ∂poissonMeasure r := by
  rw [integral_tropicalPoissonWordLaw _ _ hF,integral_poissonMeasure]
  congr with n
  rw [measureReal_def,poissonMeasure_singleton,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  rfl

private theorem integrable_discrete_unit {Z : Type*} [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    {μ : Measure Z} [IsProbabilityMeasure μ] {f : Z → ℝ} (hf : ∀ z, f z ∈ Icc (0:ℝ) 1) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun z ↦ (Real.norm_of_nonneg (hf z).1).trans_le (hf z).2)

private theorem integral_append_tropicalPoissonWordLaw (r s : ℝ≥0) (F : TropicalWord d → ℝ)
    (hF : ∀ w, F w ∈ Icc (0:ℝ) 1) :
    (∫ p : TropicalWord d × TropicalWord d, F (p.1.append p.2)
      ∂(tropicalPoissonWordLaw d r).prod (tropicalPoissonWordLaw d s)) =
      ∫ w, F w ∂tropicalPoissonWordLaw d (r+s) := by
  rw [integral_prod _ (integrable_discrete_unit (fun p : TropicalWord d × TropicalWord d ↦ hF (p.1.append p.2)))]
  have hOuter (u : TropicalWord d) : (∫ v, F (u.append v) ∂tropicalPoissonWordLaw d s) ∈ Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun _ ↦ (hF _).1),?_⟩
    exact (integral_mono_ae (integrable_discrete_unit (fun v ↦ hF (u.append v))) (integrable_const 1)
      (ae_of_all _ fun _ ↦ (hF _).2)).trans_eq (by simp)
  rw [integrate_unit_word_mean r _ hOuter,integrate_unit_word_mean (r+s) F hF]
  have hSwap (n : ℕ) : tropicalUniformWordMean (fun u ↦ ∫ v, F (u.append v) ∂tropicalPoissonWordLaw d s) n =
      ∫ k, tropicalUniformWordMean F (n+k) ∂poissonMeasure s := by
    have hW (u : TropicalWord d) := integrate_unit_word_mean s (fun v ↦ F (u.append v)) (fun v ↦ hF _)
    simp_rw [hW,← tropicalUniformWordMean_append]
    change ((∑ w : Fin n → Fin (d+1), ∫ k, tropicalUniformWordMean
        (fun v ↦ F ((⟨n,w⟩ : TropicalWord d).append v)) k ∂poissonMeasure s)/((d+1:ℕ):ℝ)^n) =
      ∫ k, (∑ w : Fin n → Fin (d+1), tropicalUniformWordMean
        (fun v ↦ F ((⟨n,w⟩ : TropicalWord d).append v)) k)/((d+1:ℕ):ℝ)^n ∂poissonMeasure s
    rw [integral_div,integral_finsetSum _ (fun w _ ↦ integrable_discrete_unit
      (tropicalUniformWordMean_unit (fun v ↦ hF (TropicalWord.append ⟨n,w⟩ v))))]
  simp_rw [hSwap]
  rw [← integral_prod _ (integrable_discrete_unit (fun p : ℕ × ℕ ↦ tropicalUniformWordMean_unit hF (p.1+p.2)))]
  have hAdd : (Measure.map (fun p : ℕ × ℕ ↦ p.1+p.2) ((poissonMeasure r).prod (poissonMeasure s))) =
      poissonMeasure (r+s) := poissonMeasure_conv_poissonMeasure r s
  change (∫ p, (tropicalUniformWordMean F ∘ fun p : ℕ × ℕ ↦ p.1+p.2) p ∂_) = _
  have he := integral_map (μ := (poissonMeasure r).prod (poissonMeasure s))
    (φ := fun p : ℕ × ℕ ↦ p.1+p.2) Measurable.of_discrete.aemeasurable
    (f := tropicalUniformWordMean F) Measurable.of_discrete.aestronglyMeasurable
  rw [hAdd] at he
  exact he.symm

/-- Concatenating independent Poisson words yields the Poisson word law
with the sum of the intensities, preserving the ordered letter law. -/
theorem map_tropicalPoissonWordLaw_append (d : ℕ) (r s : ℝ≥0) :
    ((tropicalPoissonWordLaw d r).prod (tropicalPoissonWordLaw d s)).map
      (fun p : TropicalWord d × TropicalWord d ↦ p.1.append p.2) = tropicalPoissonWordLaw d (r+s) := by
  let f (p : TropicalWord d × TropicalWord d) := p.1.append p.2
  let P := (tropicalPoissonWordLaw d r).prod (tropicalPoissonWordLaw d s)
  have mf : Measurable f := Measurable.of_discrete
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).mpr inferInstance
  ext S mS : 1
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let F : TropicalWord d → ℝ := S.indicator fun _ ↦ 1
  have hF (w : TropicalWord d) : F w ∈ Icc (0:ℝ) 1 := by by_cases h : w ∈ S <;> simp [F,h]
  have h := integral_append_tropicalPoissonWordLaw r s F hF
  change (∫ p, F (f p) ∂P) = _ at h
  rw [← integral_map mf.aemeasurable Measurable.of_discrete.aestronglyMeasurable] at h
  simpa [F,integral_indicator mS,measureReal_def] using h

end HalfSpaceKPZ.Polymer
