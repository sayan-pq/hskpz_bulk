module

public import HalfSpaceKPZ.Polymer.LandscapeCompactRewardIdentification
public import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Probability.Distributions.Gaussian.Basic

/-! # Recovering compact sheet tests from marginal reward distributions -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- For an independent input with nonvanishing finite-dimensional
characteristic functions, the compact reward vectors determine the sheet
law even when the initial path is discarded. -/
theorem landscapeUnitSheet_law_eq_of_compactInitialMaxRewards_eq
    (ν : ProbabilityMeasure C(ℝ,ℝ)) (μ₁ μ₂ : ProbabilityMeasure C(ℝ × ℝ,ℝ))
    (hNoise : ∀ (k : ℕ) (x : Fin k → ℝ) (t : EuclideanSpace ℝ (Fin k)),
      charFun (ν.toMeasure.map (fun g ↦ WithLp.toLp 2 (fun i ↦ g (x i)))) t ≠ 0)
    (hEq : ∀ (k : ℕ) (x y : Fin k → ℝ) (n : ℕ),
      let δ := ((n:ℝ)+1)⁻¹
      let a := fun i ↦ x i-δ
      let b := fun i ↦ x i+δ
      (ν.prod μ₁).map (landscapeCompactInitialMaxRewards a b y) =
        (ν.prod μ₂).map (landscapeCompactInitialMaxRewards a b y)) : μ₁ = μ₂ := by
  apply measure_eq_of_map_landscapeVectorEval_dense_eq id denseRange_id μ₁ μ₂
  intro k w
  let P := C(ℝ,ℝ) × C(ℝ × ℝ,ℝ)
  let E := EuclideanSpace ℝ (Fin k)
  let x (i : Fin k) := (w i).1
  let y (i : Fin k) := (w i).2
  let δ (n : ℕ) := ((n:ℝ)+1)⁻¹
  let K (n : ℕ) (p : P) := landscapeCompactInitialMaxRewards (fun i ↦ x i-δ n) (fun i ↦ x i+δ n) y p
  let B (g : C(ℝ,ℝ)) : E := WithLp.toLp 2 (fun i ↦ g (x i))
  let S (F : C(ℝ × ℝ,ℝ)) : E := WithLp.toLp 2 (landscapeVectorEval (id ∘ w) F)
  let V (p : P) (i : Fin k) := p.1 (x i)+p.2 (w i)
  let L (v : Fin k → ℝ) : E := WithLp.toLp 2 v
  have cK (n : ℕ) : Continuous (K n) := continuous_landscapeCompactInitialMaxRewards _ _ _
  have cL : Continuous L := PiLp.continuous_toLp 2 _
  have cB : Continuous B := cL.comp (continuous_landscapeVectorEval x)
  have cS : Continuous S := cL.comp (continuous_landscapeVectorEval _)
  have cV : Continuous V := continuous_pi fun i ↦
    ((continuous_eval_const (x i)).comp continuous_fst).add ((continuous_eval_const (w i)).comp continuous_snd)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have hδpos : ∀ᶠ n in atTop, 0 ≤ δ n := .of_forall fun n ↦ by dsimp [δ]; positivity
  have hPoint (p : P) : Tendsto (fun n ↦ K n p) atTop (𝓝 (V p)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h := tendsto_compactRewardInterval_shrinking hδ hδpos (x i) (landscapeInitialRewardSlice (y i) p)
    change Tendsto (fun n ↦ sSup ((fun z ↦ p.1 z+p.2 (z,y i)) '' Icc (x i-δ n) (x i+δ n)))
      atTop (𝓝 (p.1 (x i)+p.2 (w i)))
    simpa only [landscapeInitialRewardSlice_apply,x,y,Prod.mk.eta] using h
  have hLimit (ρ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) :
      Tendsto (fun n ↦ (ν.prod ρ).map (K n)) atTop (𝓝 ((ν.prod ρ).map V)) := by
    have hd : TendstoInDistribution K atTop V (fun _ ↦ (ν.prod ρ).toMeasure) (ν.prod ρ).toMeasure :=
      tendstoInDistribution_of_ae_tendsto (fun n ↦ (cK n).measurable.aemeasurable) cV.measurable.aemeasurable
        (ae_of_all _ hPoint)
    exact hd.tendsto
  have hSame := tendsto_nhds_unique (hLimit μ₁) ((hLimit μ₂).congr fun n ↦ (hEq k x y n).symm)
  have hSame' := congrArg (fun m : ProbabilityMeasure (Fin k → ℝ) ↦ m.toMeasure.map L) hSame
  simp only [ProbabilityMeasure.toMeasure_map,Measure.map_map cL.measurable cV.measurable] at hSame'
  have hAdd (ρ : ProbabilityMeasure C(ℝ × ℝ,ℝ)) :
      charFun ((ν.prod ρ).toMeasure.map (L ∘ V)) = charFun (ν.toMeasure.map B)*charFun (ρ.toMeasure.map S) := by
    have hM : Measurable (fun p : E × E ↦ p.1+p.2) := measurable_fst.add measurable_snd
    have hProd := Measure.map_prod_map ν.toMeasure ρ.toMeasure cB.measurable cS.measurable
    have hComp : L ∘ V = (fun p : E × E ↦ p.1+p.2) ∘ Prod.map B S := by
      funext p
      rfl
    have : IsProbabilityMeasure (ν.toMeasure.map B) :=
      (Measure.isProbabilityMeasure_map_iff cB.measurable.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (ρ.toMeasure.map S) :=
      (Measure.isProbabilityMeasure_map_iff cS.measurable.aemeasurable).mpr inferInstance
    have mProd : Measurable (Prod.map B S) := cB.measurable.prodMap cS.measurable
    rw [hComp,← Measure.map_map hM mProd,ProbabilityMeasure.toMeasure_prod,← hProd]
    exact charFun_map_add_prod_eq_mul
  have hChar := congrArg charFun hSame'
  rw [hAdd μ₁,hAdd μ₂] at hChar
  have : IsProbabilityMeasure (μ₁.toMeasure.map S) :=
    (Measure.isProbabilityMeasure_map_iff cS.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ₂.toMeasure.map S) :=
    (Measure.isProbabilityMeasure_map_iff cS.measurable.aemeasurable).mpr inferInstance
  have hS : μ₁.toMeasure.map S = μ₂.toMeasure.map S := by
    apply Measure.ext_of_charFun
    funext t
    have ht := congrFun hChar t
    exact mul_left_cancel₀ (hNoise k x t) ht
  apply ProbabilityMeasure.toMeasure_injective
  have hOut := congrArg (fun μ : Measure E ↦ μ.map (WithLp.ofLp : E → Fin k → ℝ)) hS
  rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable cS.measurable,
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable cS.measurable] at hOut
  exact hOut

end HalfSpaceKPZ.Polymer
