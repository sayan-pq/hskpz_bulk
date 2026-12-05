module

public import HalfSpaceKPZ.Polymer.CompactEynardMehta
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Weighted compact Eynard–Mehta via two marks -/

noncomputable section
public section

open MeasureTheory Set Matrix
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

set_option maxHeartbeats 700000 in
/-- A measurable deletion probability in `[0,1]` weights the Fredholm
measure by the deletion probability and the endpoint pairing by the
retention probability. -/
theorem gramFredholmDet_compactExtendedKernel_weighted {X ι : Type*}
    [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [LinearOrder X] [Fintype ι] [DecidableEq ι]
    (μ : Measure X) [IsFiniteMeasure μ] (d : X → ℝ) (md : Measurable d)
    (hd₀ : ∀ x, 0 ≤ d x) (hd₁ : ∀ x, d x ≤ 1)
    (B : X → X → ℝ) (cB : Continuous (Function.uncurry B)) (k : ℕ)
    (ℓ : X → ℕ) (hℓ : ∀ x, ℓ x ≤ k) (hOrder : ∀ x y, ℓ x < ℓ y → x < y)
    (hB : ∀ x y, ℓ y ≠ ℓ x+1 → B x y = 0)
    (F G : ι → X → ℝ) (cF : ∀ i, Continuous (F i)) (cG : ∀ i, Continuous (G i))
    (hNZ : (propagationPairing μ B k F G).det ≠ 0) :
    gramFredholmDet (μ.withDensity (fun x ↦ ENNReal.ofReal (d x))) (compactExtendedKernel μ B k F G) =
      (propagationPairing (μ.withDensity (fun x ↦ ENNReal.ofReal (1-d x))) B k F G).det /
        (propagationPairing μ B k F G).det := by
  let μD := μ.withDensity (fun x ↦ ENNReal.ofReal (d x))
  let μR := μ.withDensity (fun x ↦ ENNReal.ofReal (1-d x))
  let _ : IsFiniteMeasure μD := isFiniteMeasure_of_le μ (by
    calc
      μD ≤ μ.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun x ↦ by
        simpa using ENNReal.ofReal_le_ofReal (hd₁ x))
      _ = μ := withDensity_one)
  let _ : IsFiniteMeasure μR := isFiniteMeasure_of_le μ (by
    calc
      μR ≤ μ.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun x ↦ by
        simpa using ENNReal.ofReal_le_ofReal (sub_le_self (1:ℝ) (hd₀ x)))
      _ = μ := withDensity_one)
  have hSum : μD+μR = μ := by
    unfold μD μR
    rw [← withDensity_add_left md.ennreal_ofReal]
    have hOne : (fun x ↦ ENNReal.ofReal (d x))+(fun x ↦ ENNReal.ofReal (1-d x)) = (1 : X → ℝ≥0∞) := by
      funext x
      change ENNReal.ofReal (d x)+ENNReal.ofReal (1-d x) = 1
      rw [← ENNReal.ofReal_add (hd₀ x) (sub_nonneg.mpr (hd₁ x))]
      rw [show d x+(1-d x) = 1 by ring,ENNReal.ofReal_one]
    rw [hOne,withDensity_one]
  let _ : MetricSpace (X × Fin 2) := TopologicalSpace.metrizableSpaceMetric _
  let Y := X × Fin 2
  let _ : LinearOrder Y := LinearOrder.lift' (toLex : Y ≃ Lex Y) toLex.injective
  let mark (a : Fin 2) (x : X) : Y := (x,a)
  let p : Y → X := Prod.fst
  let D : Set Y := {y | y.2 = 1}
  let ν := μD.map (mark 1)+μR.map (mark 0)
  have mMark (a : Fin 2) : Measurable (mark a) := measurable_id.prodMk measurable_const
  have mp : Measurable p := measurable_fst
  have mD : MeasurableSet D := measurable_snd (measurableSet_singleton _)
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hMap (ρ : Measure X) (a : Fin 2) : (ρ.map (mark a)).map p = ρ := by
    rw [Measure.map_map mp (mMark a)]
    change ρ.map id = ρ
    exact Measure.map_id
  have hFull : MeasurePreserving p ν μ := by
    refine ⟨mp,?_⟩
    unfold ν
    rw [Measure.map_add _ _ mp,hMap,hMap,hSum]
  have hRestrict : ν.restrict D = μD.map (mark 1) := by
    unfold ν
    rw [Measure.restrict_add,Measure.restrict_map (mMark 1) mD,Measure.restrict_map (mMark 0) mD]
    have hOne : mark 1 ⁻¹' D = univ := by ext x; simp [D,mark]
    have hZero : mark 0 ⁻¹' D = ∅ := by ext x; simp [D,mark]
    rw [hOne,hZero,Measure.restrict_univ,Measure.restrict_empty,Measure.map_zero,add_zero]
  have hCompl : ν.restrict Dᶜ = μR.map (mark 0) := by
    unfold ν
    rw [Measure.restrict_add,Measure.restrict_map (mMark 1) mD.compl,Measure.restrict_map (mMark 0) mD.compl]
    have hOne : mark 1 ⁻¹' Dᶜ = ∅ := by ext x; simp [D,mark]
    have hZero : mark 0 ⁻¹' Dᶜ = univ := by ext x; simp [D,mark]
    rw [hOne,hZero,Measure.restrict_univ,Measure.restrict_empty,Measure.map_zero,zero_add]
  have hDrop : MeasurePreserving p (ν.restrict D) μD := ⟨mp,hRestrict ▸ hMap μD 1⟩
  have hKeep : MeasurePreserving p (ν.restrict Dᶜ) μR := ⟨mp,hCompl ▸ hMap μR 0⟩
  let B' (x y : Y) := B (p x) (p y)
  let F' (i : ι) := F i ∘ p
  let G' (i : ι) := G i ∘ p
  let ℓ' := ℓ ∘ p
  have cp : Continuous p := continuous_fst
  have cB' : Continuous (Function.uncurry B') := cB.comp ((cp.comp continuous_fst).prodMk (cp.comp continuous_snd))
  have hA : propagationPairing ν B' k F' G' = propagationPairing μ B k F G :=
    propagationPairing_comp_of_measurePreserving B cB.measurable k hFull F G
      (fun i ↦ (cF i).measurable) (fun i ↦ (cG i).measurable)
  have hAK : propagationPairing (ν.restrict Dᶜ) B' k F' G' = propagationPairing μR B k F G :=
    propagationPairing_comp_of_measurePreserving B cB.measurable k hKeep F G
      (fun i ↦ (cF i).measurable) (fun i ↦ (cG i).measurable)
  have hK (x y : Y) :
      compactExtendedKernel ν B' k F' G' x y = compactExtendedKernel μ B k F G (p x) (p y) :=
    compactExtendedKernel_comp_of_measurePreserving B cB.measurable k hFull F G
      (fun i ↦ (cF i).measurable) (fun i ↦ (cG i).measurable) x y
  have mK : Measurable (Function.uncurry (compactExtendedKernel μ B k F G)) :=
    measurable_compactExtendedKernel (μ := μ) B cB.measurable k F G
      (fun i ↦ (cF i).measurable) (fun i ↦ (cG i).measurable)
  have h := gramFredholmDet_compactExtendedKernel (X := X × Fin 2) ν mD B' cB' k ℓ' (fun x ↦ hℓ (p x))
    (fun x y h ↦ by
      change Prod.Lex (· < ·) (· < ·) x y
      exact Prod.Lex.left x.2 y.2 (hOrder (p x) (p y) h))
    (fun x y ↦ hB (p x) (p y)) F' G' (fun i ↦ (cF i).comp cp) (fun i ↦ (cG i).comp cp)
    (by rw [hA]; exact hNZ)
  rw [hA,hAK,funext fun x ↦ funext (hK x),gramFredholmDet_eq_of_measurePreserving hDrop _ mK] at h
  exact h

end HalfSpaceKPZ.Polymer
