import AggarwalHuang.BridgeDyadicModulus

/-!
# A quantitative one-third modulus for the actual Brownian unit path

Every Brownian path is its pinned bridge plus its linear endpoint
displacement.  The bridge modulus and the Gaussian endpoint tail
give a bound for the full path on the unit interval.
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian
open scoped ENNReal

noncomputable section

theorem brownianUnitMeasure_map_eval_one :
    brownianUnitMeasure.map (fun p : UnitPath => p unitTimeOne) = gaussianReal 0 1 := by
  simpa [unitTimeOne] using brownianUnitMeasure_linearCombination_gaussian
    (ι := Unit) (fun _ => unitTimeOne) (fun _ => (1:ℝ))

theorem brownianUnitMeasure_holder_oneThird_tail {Q : ℝ} (hQ : 5 ≤ Q) :
    brownianUnitMeasure {p : UnitPath | ∃ s t : UnitTime,
      19*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|} ≤
      ENNReal.ofReal (10*Real.exp (-Q^2/2)) := by
  let A : Set UnitPath := {p | ∃ s t : UnitTime,
    19*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|}
  let B : Set UnitPath := {p | ∃ s t : UnitTime,
    18*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|}
  let E : Set UnitPath := {p | Q < |p unitTimeOne|}
  have hQ0 : 0 ≤ Q := (by norm_num : (0:ℝ) ≤ 5).trans hQ
  have hB : MeasurableSet B := by
    have hEq : B=⋃ s : UnitTime,⋃ t : UnitTime,
        {p : UnitPath | 18*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) < |p t-p s|} := by
      ext p
      simp only [B,mem_setOf_eq,mem_iUnion]
    rw [hEq]
    exact (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hBridge : brownianUnitMeasure (bridgeFromBrownian ⁻¹' B) ≤
      ENNReal.ofReal (8*Real.exp (-Q^2/2)) := by
    rw [← Measure.map_apply continuous_bridgeFromBrownian.measurable hB]
    exact brownianUnitBridgeMeasure_holder_oneThird_tail hQ
  have hEnd : brownianUnitMeasure E ≤ ENNReal.ofReal (2*Real.exp (-Q^2/2)) := by
    have hER : MeasurableSet {x : ℝ | Q < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    change brownianUnitMeasure ((fun p : UnitPath => p unitTimeOne) ⁻¹' {x : ℝ | Q < |x|}) ≤ _
    rw [← Measure.map_apply (continuous_eval_const unitTimeOne).measurable hER,brownianUnitMeasure_map_eval_one]
    have h := gaussianReal_standard_abs_tail Q Q hQ0
    rw [show Q^2/2-Q*Q = -Q^2/2 by ring] at h
    exact h
  have hSub : A ⊆ (bridgeFromBrownian ⁻¹' B) ∪ E := by
    intro p hp
    by_contra hBad
    have hNotBridge : p ∉ bridgeFromBrownian ⁻¹' B := fun h => hBad (Or.inl h)
    have hEndpoint : |p unitTimeOne| ≤ Q := not_lt.mp (fun h => hBad (Or.inr h))
    obtain ⟨s,t,hFail⟩ := hp
    have hBr : |bridgeFromBrownian p t-bridgeFromBrownian p s| ≤
        18*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) := not_lt.mp (fun h => hNotBridge ⟨s,t,h⟩)
    have hDistance : |(t:ℝ)-(s:ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [s.property.1,s.property.2,t.property.1,t.property.2]
    have hPower : |(t:ℝ)-(s:ℝ)| ≤ |(t:ℝ)-(s:ℝ)|^(1/3:ℝ) :=
      Real.self_le_rpow_of_le_one (abs_nonneg _) hDistance (by norm_num)
    have hChord : |((t:ℝ)-(s:ℝ))*p unitTimeOne| ≤ Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hEndpoint (abs_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right hPower hQ0).trans_eq (by ring))
    have hDecomp : p t-p s=(bridgeFromBrownian p t-bridgeFromBrownian p s)+
        ((t:ℝ)-(s:ℝ))*p unitTimeOne := by
      rw [bridgeFromBrownian_apply,bridgeFromBrownian_apply]
      ring
    have hBound : |p t-p s| ≤ 19*Q*|(t:ℝ)-(s:ℝ)|^(1/3:ℝ) := by
      rw [hDecomp]
      exact (abs_add_le _ _).trans ((add_le_add hBr hChord).trans_eq (by ring))
    exact (not_lt_of_ge hBound) hFail
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ((add_le_add hBridge hEnd).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end
end AggarwalHuang
