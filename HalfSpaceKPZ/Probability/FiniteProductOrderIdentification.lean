module

public import HalfSpaceKPZ.Probability.FiniteOrthantMeasureExt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Ordered finite real laws with the same coordinate marginals -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ

/-- One-sided comparison against bounded continuous increasing functions
determines a finite real product law once all coordinate laws agree. -/
theorem eq_of_coordinateLaws_and_monotone_integral_le
    {ι : Type*} [Fintype ι] (μ ν : Measure (ι → ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hMarg : ∀ i : ι, μ.map (fun x ↦ x i) = ν.map (fun x ↦ x i))
    (hOrder : ∀ f : (ι → ℝ) → ℝ, Monotone f → Continuous f →
      (∃ C : ℝ, ∀ x, |f x| ≤ C) → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν) :
    μ = ν := by
  classical
  apply measure_eq_of_finset_lowerOrthants
  intro r
  let φ (j : ℕ) (i : ι) (x : ℝ) := min 1 (max 0 (1+((j:ℝ)+1)*(x-r i)))
  let S (j : ℕ) (x : ι → ℝ) := ∑ i, φ j i (x i)
  let H (j : ℕ) (x : ι → ℝ) := max 0 (1-S j x)
  have hφ₀ (j : ℕ) (i : ι) (x : ℝ) : 0 ≤ φ j i x := le_min zero_le_one (le_max_left _ _)
  have hφ₁ (j : ℕ) (i : ι) (x : ℝ) : φ j i x ≤ 1 := min_le_left _ _
  have cφ (j : ℕ) (i : ι) : Continuous (φ j i) := by
    unfold φ
    fun_prop
  have mφ (j : ℕ) (i : ι) : Monotone (φ j i) := by
    intro x y hxy
    unfold φ
    exact min_le_min_left _ (max_le_max_left _ (by
      gcongr))
  have cS (j : ℕ) : Continuous (S j) :=
    continuous_finsetSum _ (fun i _ ↦ (cφ j i).comp (continuous_apply i))
  have cH (j : ℕ) : Continuous (H j) := continuous_const.max (continuous_const.sub (cS j))
  have mS (j : ℕ) : Monotone (S j) :=
    fun _ _ h ↦ Finset.sum_le_sum (fun i _ ↦ mφ j i (h i))
  have S₀ (j : ℕ) (x : ι → ℝ) : 0 ≤ S j x := Finset.sum_nonneg fun i _ ↦ hφ₀ j i (x i)
  have S₁ (j : ℕ) (x : ι → ℝ) : S j x ≤ Fintype.card ι := by
    calc
      _ ≤ ∑ _i : ι, (1:ℝ) := Finset.sum_le_sum fun i _ ↦ hφ₁ j i (x i)
      _ = _ := by simp
  have H₀ (j : ℕ) (x : ι → ℝ) : 0 ≤ H j x := le_max_left _ _
  have H₁ (j : ℕ) (x : ι → ℝ) : H j x ≤ 1 := max_le zero_le_one (sub_le_self _ (S₀ j x))
  have iBound (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ]
      (f : (ι → ℝ) → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
      Integrable f ρ := (integrable_const C).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)
  have hS (j : ℕ) : (∫ x, S j x ∂μ) = ∫ x, S j x ∂ν := by
    have hI (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] (i : ι) :
        Integrable (fun x ↦ φ j i (x i)) ρ :=
      iBound ρ _ ((cφ j i).comp (continuous_apply i)) 1
        (fun x ↦ (abs_of_nonneg (hφ₀ j i _)).symm ▸ hφ₁ j i _)
    unfold S
    rw [integral_finsetSum _ (fun i _ ↦ hI μ i),integral_finsetSum _ (fun i _ ↦ hI ν i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_map (measurable_pi_apply i).aemeasurable (cφ j i).measurable.aestronglyMeasurable,
      hMarg i,integral_map (measurable_pi_apply i).aemeasurable (cφ j i).measurable.aestronglyMeasurable]
  have hH (j : ℕ) : (∫ x, H j x ∂μ) = ∫ x, H j x ∂ν := by
    have hPlus : Monotone (fun x ↦ S j x+H j x) := by
      have he (x : ι → ℝ) : S j x+H j x = max (S j x) 1 := by
        change S j x+max 0 (1-S j x) = _
        by_cases h : S j x ≤ 1
        · rw [max_eq_right (sub_nonneg.mpr h),max_eq_right h]
          ring
        · have hh := le_of_not_ge h
          rw [max_eq_left (sub_nonpos.mpr hh),max_eq_left hh,add_zero]
      simp_rw [he]
      exact fun _ _ h ↦ max_le_max_right _ (mS j h)
    have hMinus : Monotone (fun x ↦ S j x-H j x) := by
      intro x y hxy
      exact sub_le_sub (mS j hxy) (max_le_max_left _ (sub_le_sub_left (mS j hxy) _))
    have hBoundPlus (x : ι → ℝ) : |S j x+H j x| ≤ (Fintype.card ι:ℝ)+1 := by
      rw [abs_of_nonneg (add_nonneg (S₀ j x) (H₀ j x))]
      exact add_le_add (S₁ j x) (H₁ j x)
    have hBoundMinus (x : ι → ℝ) : |S j x-H j x| ≤ (Fintype.card ι:ℝ)+1 := by
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (S₀ j x),abs_of_nonneg (H₀ j x)]
      exact add_le_add (S₁ j x) (H₁ j x)
    have hp := hOrder _ hPlus ((cS j).add (cH j)) ⟨_,hBoundPlus⟩
    have hm := hOrder _ hMinus ((cS j).sub (cH j)) ⟨_,hBoundMinus⟩
    have iS (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] := iBound ρ _ (cS j) _
      (fun x ↦ (abs_of_nonneg (S₀ j x)).symm ▸ S₁ j x)
    have iH (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] := iBound ρ _ (cH j) _
      (fun x ↦ (abs_of_nonneg (H₀ j x)).symm ▸ H₁ j x)
    simp only [integral_add (iS μ) (iH μ),integral_add (iS ν) (iH ν),
      integral_sub (iS μ) (iH μ),integral_sub (iS ν) (iH ν),hS j] at hp hm
    linarith only [hp,hm]
  let E : Set (ι → ℝ) := {x | ∀ i, x i < r i}
  have mE : MeasurableSet E := by
    rw [show E = ⋂ i, {x : ι → ℝ | x i < r i} from by ext x; simp [E]]
    exact .iInter fun i ↦ measurableSet_lt (measurable_pi_apply i) measurable_const
  let I := E.indicator (fun _ ↦ (1:ℝ))
  have hLim (x : ι → ℝ) : Tendsto (fun j ↦ H j x) atTop (𝓝 (I x)) := by
    by_cases hx : x ∈ E
    · have hEach (i : ι) : ∀ᶠ j in atTop, φ j i (x i) = 0 := by
        have hPos : 0 < r i-x i := sub_pos.mpr (hx i)
        have hInf : Tendsto (fun j : ℕ ↦ ((j:ℝ)+1)*(r i-x i)) atTop atTop :=
          (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const hPos
        filter_upwards [hInf.eventually_ge_atTop 1] with j hj
        unfold φ
        rw [max_eq_left (by linarith only [hj]),min_eq_right zero_le_one]
      rw [show I x = 1 from indicator_of_mem hx _]
      have he : (fun j ↦ H j x) =ᶠ[atTop] fun _ ↦ 1 := by
        filter_upwards [eventually_all.mpr hEach] with j hj
        simp [H,S,hj]
      exact tendsto_const_nhds.congr' he.symm
    · rw [show I x = 0 from indicator_of_notMem hx _]
      change ¬∀ i, x i < r i at hx
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      have he (j : ℕ) : H j x = 0 := by
        have hφ : φ j i (x i) = 1 := by
          have h := mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (sub_nonneg.mpr hi)
          unfold φ
          rw [max_eq_right (by linarith only [h]),min_eq_left (by linarith only [h])]
        have h := Finset.single_le_sum (f := fun i ↦ φ j i (x i))
          (fun j _ ↦ hφ₀ _ _ _) (Finset.mem_univ i)
        rw [hφ] at h
        exact max_eq_left (sub_nonpos.mpr h)
      exact tendsto_const_nhds.congr fun j ↦ (he j).symm
  have hMean (ρ : Measure (ι → ℝ)) [IsProbabilityMeasure ρ] :
      Tendsto (fun j ↦ ∫ x, H j x ∂ρ) atTop (𝓝 (ρ.real E)) := by
    rw [← integral_indicator_one mE]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun j ↦ (cH j).measurable.aestronglyMeasurable) (integrable_const _)
      (fun j ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (H₀ j x)]; exact H₁ j x)
      (ae_of_all _ hLim)
  have hMass := tendsto_nhds_unique ((hMean μ).congr hH) (hMean ν)
  have hμ := measure_ne_top μ E
  have hν := measure_ne_top ν E
  exact (ENNReal.toReal_eq_toReal_iff' hμ hν).mp hMass

end HalfSpaceKPZ
