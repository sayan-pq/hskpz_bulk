module

public import HalfSpaceKPZ.Probability.PositiveAssociation
public import HalfSpaceKPZ.Probability.BoundedDensityLimit

/-! # Increasing weights improve upper-event probabilities -/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal

namespace HalfSpaceKPZ

/-- A positive increasing weight of size at most one raises the
probability of every measurable upper event under an associated law. -/
theorem IsPositivelyAssociated.measure_le_probabilityTilt {S : Type*}
    [Preorder S] [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {μ : ProbabilityMeasure S} (hμ : IsPositivelyAssociated (μ : Measure S))
    (w : S →ᵇ ℝ) (hw : ∀ x, 0 < w x) (hBound : ∀ x, w x ≤ 1) (hMon : Monotone w)
    {A : Set S} (mA : MeasurableSet A) (hA : IsUpperSet A) :
    (μ : Measure S) A ≤ (probabilityTilt μ w hw : Measure S) A := by
  classical
  let ν := (μ : Measure S)
  let u := A.indicator (fun _ ↦ (1:ℝ))
  let D := ∫ x, w x ∂ν
  have hu : Monotone u := by
    intro x y hxy
    by_cases hx : x ∈ A
    · simp only [u,indicator_of_mem hx,indicator_of_mem (hA hxy hx),le_rfl]
    · by_cases hy : y ∈ A <;> simp [u,hx,hy]
  have hUnit (x : S) : u x ∈ Icc 0 1 := by by_cases hx : x ∈ A <;> simp [u,hx]
  have hCov := hμ w u w.measurable (measurable_const.indicator mA) hMon hu (fun x ↦ ⟨(hw x).le,hBound x⟩) hUnit
  have hU : (∫ x, u x ∂ν) = ν.real A := by
    rw [show u = A.indicator (fun _ ↦ (1:ℝ)) from rfl,integral_indicator mA,setIntegral_const,smul_eq_mul,mul_one]
  have hProd (x : S) : w x*u x = A.indicator w x := by by_cases hx : x ∈ A <;> simp [u,hx]
  rw [hU] at hCov
  simp_rw [hProd] at hCov
  rw [integral_indicator mA] at hCov
  have hD : 0 < D := integral_boundedWeight_pos μ w hw
  have hTilt : ((probabilityTilt μ w hw : Measure S) A).toReal = (∫ x in A, w x ∂ν)/D := by
    change (((ENNReal.ofReal D)⁻¹ • ν.withDensity (fun x ↦ ENNReal.ofReal (w x))) A).toReal = _
    rw [smul_apply,smul_eq_mul,withDensity_apply _ mA,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hD.le,
      ← ofReal_integral_eq_lintegral_ofReal (w.integrable ν).integrableOn
        (Eventually.of_forall fun x ↦ (hw x).le),ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (hw x).le),
      div_eq_mul_inv,mul_comm]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [hTilt]
  apply (le_div_iff₀ hD).mpr
  change ν.real A*D ≤ _
  rw [mul_comm]
  exact hCov

end HalfSpaceKPZ
