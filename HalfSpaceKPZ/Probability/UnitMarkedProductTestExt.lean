module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! # Unit-valued product tests for marked grid measures -/

noncomputable section
public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace HalfSpaceKPZ

private theorem exists_unitTest_scale {X : Type*} [TopologicalSpace X] (f : X →ᵇ ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧ ∃ g : X →ᵇ ℝ, (∀ x, g x ∈ Icc (0:ℝ) 1) ∧
      ∀ x, (f x:ℝ) = c*g x := by
  let F : X →ᵇ ℝ := ⟨⟨fun x ↦ (f x:ℝ),NNReal.continuous_coe.comp f.continuous⟩,f.map_bounded'⟩
  let c : ℝ := max 1 ‖F‖
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let v (x : X) := (f x:ℝ)/c
  have hv (x : X) : v x ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg NNReal.zero_le_coe hc.le,(div_le_one hc).mpr ?_⟩
    have h := F.norm_coe_le_norm x
    change ‖(f x:ℝ)‖ ≤ ‖F‖ at h
    rw [Real.norm_of_nonneg NNReal.zero_le_coe] at h
    exact h.trans (le_max_right _ _)
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨v,(NNReal.continuous_coe.comp f.continuous).div_const _⟩ 1
    (fun x y ↦ by
      change dist (v x) (v y) ≤ 1
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [(hv x).1,(hv y).2],by linarith [(hv x).2,(hv y).1]⟩)
  exact ⟨c,hc,g,hv,fun x ↦ (mul_div_cancel₀ _ hc.ne').symm⟩

/-- Product tests with values in the unit interval determine a joint law on
finite product coordinates and a second finite product mark. -/
theorem measure_eq_of_integral_unit_markedProductTests {ι κ X : Type*}
    [Fintype ι] [Fintype κ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] (μ ν : Measure ((ι → X) × (κ → ℝ)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (G : ι → X →ᵇ ℝ) (F : (κ → ℝ) →ᵇ ℝ),
      (∀ i x, G i x ∈ Icc (0:ℝ) 1) → (∀ z, F z ∈ Icc (0:ℝ) 1) →
      (∫ z, (∏ i, G i (z.1 i))*F z.2 ∂μ) =
        ∫ z, (∏ i, G i (z.1 i))*F z.2 ∂ν) :
    μ = ν := by
  classical
  apply Measure.ext_of_lintegral_prod_mul_prod_boundedContinuousFunction
  intro f g
  let F (i : κ) : (κ → ℝ) →ᵇ ℝ≥0 := (g i).compContinuous ⟨fun x ↦ x i,continuous_apply i⟩
  let H := ∏ i, F i
  have hH (x : κ → ℝ) : H x = ∏ i, g i (x i) := by simp [H,F]
  choose c hc G hG heG using fun i ↦ exists_unitTest_scale (f i)
  obtain ⟨cH,hcH,J,hJ,heJ⟩ := exists_unitTest_scale H
  let C := (∏ i, c i)*cH
  let U (z : (ι → X) × (κ → ℝ)) := (∏ i, G i (z.1 i))*J z.2
  let A (z : (ι → X) × (κ → ℝ)) := (∏ i, (f i (z.1 i):ℝ)) * (H z.2:ℝ)
  have hA (z : (ι → X) × (κ → ℝ)) : A z = C*U z := by
    simp only [A,C,U,heG,heJ,Finset.prod_mul_distrib]
    ring
  have hUnit (z : (ι → X) × (κ → ℝ)) : U z ∈ Icc (0:ℝ) 1 := by
    have hP : 0 ≤ ∏ i, G i (z.1 i) := Finset.prod_nonneg fun i _ ↦ (hG i _).1
    exact ⟨mul_nonneg hP (hJ _).1,(mul_le_of_le_one_right hP (hJ _).2).trans
      (Finset.prod_le_one₀ (fun i _ ↦ (hG i _).1) (fun i _ ↦ (hG i _).2))⟩
  have mU : Measurable U := (Finset.measurable_prod _ fun i _ ↦
    (G i).measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
      (J.measurable.comp measurable_snd)
  have hL (ρ : Measure ((ι → X) × (κ → ℝ))) [IsFiniteMeasure ρ] :
      (∫⁻ z, (∏ i, (f i (z.1 i) : ℝ≥0∞))*∏ j, (g j (z.2 j) : ℝ≥0∞) ∂ρ) =
        ENNReal.ofReal (C*(∫ z, U z ∂ρ)) := by
    have hI : Integrable U ρ := (integrable_const (1:ℝ)).mono' mU.aestronglyMeasurable
      (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (hUnit z).1]; exact (hUnit z).2)
    have hIA : Integrable A ρ := (hI.const_mul C).congr (ae_of_all _ fun z ↦ (hA z).symm)
    have hNN : ∀ᵐ z ∂ρ, 0 ≤ A z := ae_of_all _ fun z ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ NNReal.zero_le_coe) NNReal.zero_le_coe
    rw [← integral_const_mul,show (fun z ↦ C*U z) = A from (funext hA).symm,
      ofReal_integral_eq_lintegral_ofReal hIA hNN]
    apply lintegral_congr
    intro z
    change _ = ENNReal.ofReal ((∏ i, (f i (z.1 i):ℝ))*(H z.2:ℝ))
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ NNReal.zero_le_coe),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ NNReal.zero_le_coe),hH]
    simp only [ENNReal.ofReal_coe_nnreal,ENNReal.ofNNReal_finsetProd]
  simp only [ENNReal.ofNNReal_finsetProd]
  rw [hL μ,hL ν,show (∫ z, U z ∂μ) = (∫ z, U z ∂ν) from h G J hG hJ]

end HalfSpaceKPZ
