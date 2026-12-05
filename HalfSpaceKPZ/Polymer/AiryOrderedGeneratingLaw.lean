module

public import HalfSpaceKPZ.Polymer.AiryOrderedCountLaw
public import HalfSpaceKPZ.Polymer.FiniteCountGeneratingLaw
public import HalfSpaceKPZ.Polymer.FiniteRealOrthantLaw

/-! # Joint ordered line laws from generating functions -/

noncomputable section
public section

open Finset MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- Equal generating functions of the joint upper-ray counts imply the
same law for the selected ordered line heights. The two configurations
may have different numbers of particles. -/
theorem orderedConfiguration_map_eq_of_countGenerating_eq
    {Ω Ξ T U : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {n m k : ℕ} (X : Ω → T → Fin n → ℝ) (Y : Ξ → U → Fin m → ℝ)
    (mX : ∀ t, Measurable (fun ω ↦ X ω t)) (mY : ∀ u, Measurable (fun ω ↦ Y ω u))
    (t : Fin k → T) (u : Fin k → U) (i : Fin k → Fin n) (j : Fin k → Fin m)
    (hij : ∀ q, (i q).val = (j q).val)
    (h : ∀ (b z : Fin k → ℝ), (∀ q, z q ∈ Set.Ioo (0:ℝ) 1) →
      (∫ ω, ∏ q, (z q)^(configurationAboveCount (X ω (t q)) (b q)) ∂μ) =
        ∫ ω, ∏ q, (z q)^(configurationAboveCount (Y ω (u q)) (b q)) ∂ν) :
    μ.map (fun ω q ↦ orderedConfiguration (X ω (t q)) (i q)) =
      ν.map (fun ω q ↦ orderedConfiguration (Y ω (u q)) (j q)) := by
  apply measure_realPi_eq_of_real_Iic
  intro b
  rw [orderedConfiguration_joint_orthant μ X mX t i b,
    orderedConfiguration_joint_orthant ν Y mY u j b]
  let C (ω : Ω) (q : Fin k) := configurationAboveCount (X ω (t q)) (b q)
  let D (ω : Ξ) (q : Fin k) := configurationAboveCount (Y ω (u q)) (b q)
  let c (q : Fin k) := (i q).val
  have mc : Measurable C := Measurable.of_eval fun q ↦ (measurable_configurationAboveCount (b q)).comp (mX (t q))
  have md : Measurable D := Measurable.of_eval fun q ↦ (measurable_configurationAboveCount (b q)).comp (mY (u q))
  have mO : MeasurableSet (Set.Iic c) := by
    rw [show Set.Iic c = ⋂ q, {x : Fin k → ℕ | x q ≤ c q} by ext x; simp [Pi.le_def]]
    exact MeasurableSet.iInter fun q ↦ measurableSet_le (measurable_pi_apply q) measurable_const
  have he := map_eq_of_jointCountGenerating_eq mc md (h b)
  have hh := congrArg (fun ρ : Measure (Fin k → ℕ) ↦ ρ.real (Iic c)) he
  simp only [Measure.real,Measure.map_apply mc mO,Measure.map_apply md mO] at hh
  simpa only [Measure.real,C,D,c,Set.preimage_ofPred_eq,Set.Iic,Pi.le_def,hij] using hh

end HalfSpaceKPZ.Polymer
