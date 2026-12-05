module

public import HalfSpaceKPZ.Polymer.AiryTopLineProcess
public import HalfSpaceKPZ.Polymer.AiryTwoTimeDecoupling
public import HalfSpaceKPZ.Polymer.EmpiricalAverageVariance

/-! # Empirical threshold frequencies of the stationary Airy top line -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace HalfSpaceKPZ.Polymer

@[expose] def airyTopLineBelow (t b : ℝ) : Set (ℝ → ℝ) := {f | f t ≤ b}

private theorem measurableSet_topLineBelow (t b : ℝ) : MeasurableSet (airyTopLineBelow t b) :=
  measurableSet_le (measurable_pi_apply t) measurable_const

private theorem airyTopLineProcessLaw_real_below (t b : ℝ) :
    airyTopLineProcessLaw.real (airyTopLineBelow t b) = cdf gueTracyWidomMeasure b := by
  let v (_ : Fin 1) := t
  let a (_ : Fin 1) := b
  have h : Function.Injective v := fun _ _ _ ↦ Subsingleton.elim _ _
  have he : (fun f : ℝ → ℝ ↦ f ∘ v) ⁻¹' Iic a = airyTopLineBelow t b := by
    ext f
    change (∀ j : Fin 1, f t ≤ b) ↔ f t ≤ b
    exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  rw [← he,airyTopLineProcessLaw_real_eval_Iic v a h,extendedAiryGapFunction_one_eq_cdf]

private theorem airyTwoTimeLabels_injective {s t : ℝ} (hst : s ≠ t) :
    Function.Injective (airyTwoTimeLabels s t) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (hst hij)
  · exact False.elim (hst hij.symm)
  · rfl

private theorem airyTopLineProcessLaw_real_below_two {s t : ℝ} (hst : s < t) (b : ℝ) :
    airyTopLineProcessLaw.real (airyTopLineBelow s b ∩ airyTopLineBelow t b) =
      extendedAiryGapFunction (airyTwoTimeLabels 0 (t-s)) (airyTwoTimeLabels b b) := by
  let v := airyTwoTimeLabels s t
  let a := airyTwoTimeLabels b b
  have he : (fun f : ℝ → ℝ ↦ f ∘ v) ⁻¹' Iic a = airyTopLineBelow s b ∩ airyTopLineBelow t b := by
    ext f
    change (∀ j : Fin 2, f (v j) ≤ a j) ↔ f s ≤ b ∧ f t ≤ b
    constructor
    · exact fun h ↦ ⟨h 0,h 1⟩
    · intro h j
      fin_cases j
      · exact h.1
      · exact h.2
  rw [← he,airyTopLineProcessLaw_real_eval_Iic _ _ (airyTwoTimeLabels_injective hst.ne)]
  let v₀ := airyTwoTimeLabels 0 (t-s)
  have hv : v = fun i ↦ v₀ i+s := by
    funext i
    fin_cases i
    · change s=0+s
      rw [zero_add]
    · change t=t-s+s
      rw [sub_add_cancel]
  change extendedAiryGapFunction v a = extendedAiryGapFunction v₀ a
  rw [hv]
  simp only [extendedAiryGapFunction,extendedAiryKernel_add_times]

@[expose] noncomputable def airyTopLineBelowIndicator (b : ℝ) (j : ℕ) (f : ℝ → ℝ) : ℝ :=
  (airyTopLineBelow (j:ℝ) b).indicator (fun _ ↦ 1) f

private theorem measurable_airyTopLineBelowIndicator (b : ℝ) (j : ℕ) :
    Measurable (airyTopLineBelowIndicator b j) :=
  measurable_const.indicator (measurableSet_topLineBelow _ _)

/-- The empirical frequencies at a fixed threshold converge in mean square
when the one-point probabilities are constant and the two-point probabilities
depend on separation and tend to the square of the one-point probability. -/
theorem tendsto_topLineEmpiricalCDF_meanSquare_of_pairDecay
    (ν : Measure (ℝ → ℝ)) [IsProbabilityMeasure ν] (b p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (S : ℝ → ℝ)
    (hOne : ∀ i : ℕ, ν.real (airyTopLineBelow (i:ℝ) b) = p)
    (hTwo : ∀ i j : ℕ, i < j →
      ν.real (airyTopLineBelow (i:ℝ) b ∩ airyTopLineBelow (j:ℝ) b) = S ((j:ℝ)-i))
    (hLim : Tendsto S atTop (𝓝 (p^2))) :
    Tendsto (fun n : ℕ ↦ ∫ f,
      ((∑ j ∈ Finset.range n, (airyTopLineBelowIndicator b j f-p))/(n:ℝ))^2 ∂ν)
      atTop (𝓝 0) := by
  let Y := airyTopLineBelowIndicator b
  let X (j : ℕ) (f : ℝ → ℝ) := Y j f-p
  have mi (j : ℕ) : Measurable (X j) := (measurable_airyTopLineBelowIndicator b j).sub_const _
  have hBound (j : ℕ) (f : ℝ → ℝ) : |X j f| ≤ 1 := by
    change |(airyTopLineBelow (j:ℝ) b).indicator (fun _ ↦ (1:ℝ)) f-p| ≤ 1
    by_cases hf : f ∈ airyTopLineBelow (j:ℝ) b
    · rw [indicator_of_mem hf,abs_of_nonneg (sub_nonneg.mpr hp₁)]
      linarith
    · rw [indicator_of_notMem hf,zero_sub,abs_neg,abs_of_nonneg hp₀]
      exact hp₁
  have hIntegral (j : ℕ) : ∫ f, Y j f ∂ν = p := by
    exact (integral_indicator_one (measurableSet_topLineBelow _ _)).trans (hOne j)
  have hCov {i j : ℕ} (hij : i < j) :
      (∫ f, X i f*X j f ∂ν) =
        S ((j:ℝ)-i)-p^2 := by
    let E := airyTopLineBelow (i:ℝ) b ∩ airyTopLineBelow (j:ℝ) b
    let H := E.indicator (fun _ ↦ (1:ℝ))
    have mE : MeasurableSet E := (measurableSet_topLineBelow _ _).inter (measurableSet_topLineBelow _ _)
    have hY (f : ℝ → ℝ) : Y i f*Y j f = H f := by
      by_cases hi : f ∈ airyTopLineBelow (i:ℝ) b <;> by_cases hj : f ∈ airyTopLineBelow (j:ℝ) b <;>
        simp [Y,H,E,airyTopLineBelowIndicator,hi,hj]
    have hX (f : ℝ → ℝ) : X i f*X j f = (H f-p*Y i f)-p*Y j f+p^2 := by
      rw [← hY]
      unfold X
      ring
    have hH : Integrable H ν := (integrable_const _).indicator mE
    have iY (k : ℕ) : Integrable (fun f ↦ p*Y k f) ν :=
      ((integrable_const _).indicator (measurableSet_topLineBelow _ _)).const_mul _
    simp_rw [hX]
    change (∫ f, (H-(fun f ↦ p*Y i f)-(fun f ↦ p*Y j f)) f+p^2 ∂ν) = _
    rw [integral_add ((hH.sub (iY i)).sub (iY j)) (integrable_const _)]
    have hJ : (∫ f, (H-(fun f ↦ p*Y i f)-(fun f ↦ p*Y j f)) f ∂ν) =
        (∫ f, (H-(fun f ↦ p*Y i f)) f ∂ν)-(∫ f, p*Y j f ∂ν) :=
      integral_sub (hH.sub (iY i)) (iY j)
    have hI : (∫ f, (H-(fun f ↦ p*Y i f)) f ∂ν) =
        (∫ f, H f ∂ν)-(∫ f, p*Y i f ∂ν) :=
      integral_sub hH (iY i)
    rw [hJ,hI,
      integral_const_mul,integral_const_mul,hIntegral,hIntegral,integral_const,
      show (∫ f, H f ∂ν) = ν.real E from integral_indicator_one mE,
      show ν.real E = _ from hTwo i j hij]
    simp only [probReal_univ,one_smul]
    ring
  have hPair (ε : ℝ) (hε : 0 < ε) : ∃ m : ℕ, ∀ i j : ℕ, m < i-j+(j-i) →
      |∫ f, X i f*X j f ∂ν| ≤ ε := by
    have h := (Metric.tendsto_nhds.mp hLim) ε hε
    obtain ⟨D,hD⟩ := eventually_atTop.mp h
    obtain ⟨m,hm⟩ := exists_nat_gt D
    have hOrdered (i j : ℕ) (hij : i < j) (hd : m < i-j+(j-i)) :
        |∫ f, X i f*X j f ∂ν| ≤ ε := by
      rw [hCov hij]
      have hMd : (m:ℝ) < (j:ℝ)-i := by
        rw [← Nat.cast_sub hij.le]
        exact_mod_cast (show m < j-i by omega)
      exact (show |S ((j:ℝ)-i)-p^2| < ε by
        simpa only [Real.dist_eq,pow_two] using hD _ (hm.trans hMd).le).le
    refine ⟨m,fun i j hd ↦ ?_⟩
    rcases lt_or_gt_of_ne (show i ≠ j by omega) with hij | hij
    · exact hOrdered i j hij hd
    · simp_rw [mul_comm (X i _)]
      exact hOrdered j i hij (by omega)
  exact tendsto_integral_sq_empiricalAverage_of_pairDecay _ X mi hBound hPair

/-- The empirical CDF at one fixed threshold converges in mean square
to the GUE Tracy–Widom CDF. -/
theorem tendsto_airyTopLineEmpiricalCDF_meanSquare (b : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ f,
      ((∑ j ∈ Finset.range n, (airyTopLineBelowIndicator b j f-cdf gueTracyWidomMeasure b))/(n:ℝ))^2
        ∂airyTopLineProcessLaw) atTop (𝓝 0) := by
  exact tendsto_topLineEmpiricalCDF_meanSquare_of_pairDecay airyTopLineProcessLaw b
    (cdf gueTracyWidomMeasure b) (cdf_nonneg _ _) (cdf_le_one _ _)
    (fun t ↦ extendedAiryGapFunction (airyTwoTimeLabels 0 t) (airyTwoTimeLabels b b))
    (fun i ↦ airyTopLineProcessLaw_real_below i b)
    (fun i j hij ↦ airyTopLineProcessLaw_real_below_two (by exact_mod_cast hij) b)
    (by simpa only [pow_two] using tendsto_extendedAiryGapFunction_two_atTop b b)

end HalfSpaceKPZ.Polymer
