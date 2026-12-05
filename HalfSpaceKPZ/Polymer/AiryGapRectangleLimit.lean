module

public import HalfSpaceKPZ.Polymer.AiryExtendedFredholm

import Mathlib.Algebra.BigOperators.Pi

/-! # Rectangle positivity from finite-dimensional gap limits -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- At each corner choose the lower endpoint when the Boolean label is true. -/
@[expose] def gapRectangleCorner {k : ℕ} (a b : Fin k → ℝ) (e : Fin k → Bool) : Fin k → ℝ :=
  fun i ↦ if e i then a i else b i

/-- The alternating sum over all corners of a coordinate rectangle. -/
@[expose] def gapRectangleIncrement {k : ℕ} (F : (Fin k → ℝ) → ℝ) (a b : Fin k → ℝ) : ℝ :=
  ∑ e : Fin k → Bool, (∏ i, if e i then (-1:ℝ) else 1) * F (gapRectangleCorner a b e)

private theorem measurableSet_orthant {k : ℕ} (b : Fin k → ℝ) : MeasurableSet (Iic b) := by
  have h : Iic b = ⋂ i, {x : Fin k → ℝ | x i ≤ b i} := by ext x; simp [Pi.le_def]
  rw [h]
  exact MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply _) measurable_const

private theorem prod_indicator_orthant {k : ℕ} (b x : Fin k → ℝ) :
    (∏ i, if x i ≤ b i then (1:ℝ) else 0) = (Iic b).indicator (fun _ ↦ 1) x := by
  by_cases h : x ≤ b
  · simp [h, Pi.le_def.mp h]
  · have h' : ∃ i, ¬ x i ≤ b i := by simpa only [Pi.le_def, not_forall] using h
    obtain ⟨i,hi⟩ := h'
    have hzero : (if x i ≤ b i then (1:ℝ) else 0) = 0 := by simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    rw [indicator_of_notMem h]

/-- Inclusion–exclusion for the law of a finite vector. -/
theorem gapRectangleIncrement_measure {k : ℕ} (μ : Measure (Fin k → ℝ)) [IsFiniteMeasure μ]
    (a b : Fin k → ℝ) (hab : a ≤ b) :
    gapRectangleIncrement (fun d ↦ μ.real (Iic d)) a b =
      μ.real (Set.pi univ fun i ↦ Ioc (a i) (b i)) := by
  classical
  let U : Set (Fin k → ℝ) := Set.pi univ fun i ↦ Ioc (a i) (b i)
  have mU : MeasurableSet U := MeasurableSet.pi (countable_univ) fun _ _ ↦ measurableSet_Ioc
  let F (x : Fin k → ℝ) (i : Fin k) (e : Bool) :=
    (if e then (-1:ℝ) else 1) * if x i ≤ gapRectangleCorner a b (fun _ ↦ e) i then 1 else 0
  let Z (e : Fin k → Bool) (x : Fin k → ℝ) :=
    (∏ i, if e i then (-1:ℝ) else 1) * (Iic (gapRectangleCorner a b e)).indicator (fun _ ↦ 1) x
  have hZ (e : Fin k → Bool) (x : Fin k → ℝ) : Z e x = ∏ i, F x i (e i) := by
    rw [show Z e x = _ * _ from rfl, ← prod_indicator_orthant, ← Finset.prod_mul_distrib]
    rfl
  have hSum (x : Fin k → ℝ) : ∑ e : Fin k → Bool, Z e x = U.indicator (fun _ ↦ 1) x := by
    simp_rw [hZ, ← Fintype.prod_sum]
    have hterm (i : Fin k) : (∑ e : Bool, F x i e) =
          if x i ∈ Ioc (a i) (b i) then 1 else 0 := by
      simp only [Fintype.sum_bool, F, gapRectangleCorner, Bool.false_eq_true, ↓reduceIte, one_mul,
        neg_one_mul, mem_Ioc]
      by_cases ha : x i ≤ a i
      · simp [ha, ha.trans (hab i), not_lt.mpr ha]
      · simp [ha, lt_of_not_ge ha]
    simp_rw [hterm]
    by_cases h : x ∈ U
    · have h' (i : Fin k) : x i ∈ Ioc (a i) (b i) := h i (mem_univ _)
      simp [h, h']
    · have h' : ∃ i, x i ∉ Ioc (a i) (b i) := by simpa [U, Set.mem_pi, not_forall] using h
      obtain ⟨i,hi⟩ := h'
      have hzero : (if x i ∈ Ioc (a i) (b i) then (1:ℝ) else 0) = 0 := by simp [hi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, indicator_of_notMem h]
  have hZint (e : Fin k → Bool) : Integrable (Z e) μ :=
    ((integrable_const (1:ℝ)).indicator (measurableSet_orthant _)).const_mul _
  calc
    gapRectangleIncrement (fun d ↦ μ.real (Iic d)) a b =
        ∑ e : Fin k → Bool, ∫ x, Z e x ∂μ := by
      simp only [gapRectangleIncrement, Z, integral_const_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [integral_indicator_const 1 (measurableSet_orthant _), smul_eq_mul, mul_one]
    _ = ∫ x, U.indicator (fun _ ↦ (1:ℝ)) x ∂μ := by
      rw [← integral_finsetSum _ (fun e _ ↦ hZint e)]
      exact integral_congr_ae (Eventually.of_forall hSum)
    _ = _ := integral_indicator_one mU

/-- Pointwise limits of finite-dimensional distribution functions have nonnegative rectangle increments. -/
theorem gapRectangleIncrement_nonneg_of_tendsto_cdf {k : ℕ} (μ : ℕ → Measure (Fin k → ℝ))
    [∀ n, IsFiniteMeasure (μ n)] (F : (Fin k → ℝ) → ℝ)
    (hF : ∀ b, Tendsto (fun n ↦ (μ n).real (Iic b)) atTop (𝓝 (F b)))
    (a b : Fin k → ℝ) (hab : a ≤ b) : 0 ≤ gapRectangleIncrement F a b := by
  have hLim : Tendsto (fun n ↦ gapRectangleIncrement (fun d ↦ (μ n).real (Iic d)) a b) atTop
      (𝓝 (gapRectangleIncrement F a b)) := by
    unfold gapRectangleIncrement
    exact tendsto_finsetSum _ fun e _ ↦ (hF _).const_mul _
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hLim
  intro n
  rw [gapRectangleIncrement_measure _ _ _ hab]
  exact ENNReal.toReal_nonneg

/-- Finite laws identified by Fredholm series and a common integrable row envelope
suffice for rectangle positivity of the exact extended Airy gap function. -/
theorem extendedAiryGapFunction_rectangle_nonneg_of_approximation {k : ℕ} (t : Fin k → ℝ)
    (K : ℕ → (Fin k × ℝ) → (Fin k × ℝ) → ℝ)
    (μ : ℕ → Measure (Fin k → ℝ)) [∀ n, IsFiniteMeasure (μ n)]
    (hCDF : ∀ d, ∀ᶠ n in atTop,
      (μ n).real (Iic d) = gramFredholmDet (extendedAiryGapRegion d) (K n))
    (hMeas : ∀ᶠ n in atTop, Measurable (Function.uncurry (K n)))
    (hEnvelope : ∀ d, ∃ g : Fin k × ℝ → ℝ,
      Integrable g (extendedAiryGapRegion d) ∧ (∀ p, 0 ≤ g p) ∧
      (∀ᶠ n in atTop, ∀ p, d p.1 < p.2 → ∀ q, d q.1 < q.2 → ‖K n p q‖ ≤ g p))
    (hEdge : ∀ p q, Tendsto (fun n ↦ K n p q) atTop
      (𝓝 (extendedAiryKernel (t p.1) p.2 (t q.1) q.2)))
    (a b : Fin k → ℝ) (hab : a ≤ b) : 0 ≤ gapRectangleIncrement (extendedAiryGapFunction t) a b := by
  apply gapRectangleIncrement_nonneg_of_tendsto_cdf μ _ _ a b hab
  intro d
  obtain ⟨g,hi,hg,hK⟩ := hEnvelope d
  have mU : MeasurableSet {p : Fin k × ℝ | d p.1 < p.2} :=
    measurableSet_lt ((measurable_of_countable d).comp measurable_fst) measurable_snd
  have : SigmaFinite (extendedAiryGapRegion d) := by
    unfold extendedAiryGapRegion
    infer_instance
  have h := tendsto_fredholmDet_of_rowEnvelope (extendedAiryGapRegion d) K
    (fun p q ↦ extendedAiryKernel (t p.1) p.2 (t q.1) q.2) hMeas hi hg
    (ae_restrict_mem mU) hK (fun p _ q _ ↦ hEdge p q)
  exact h.congr' ((hCDF d).mono fun _ hn ↦ hn.symm)

end HalfSpaceKPZ.Polymer
