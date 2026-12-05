module

public import HalfSpaceKPZ.Polymer.TropicalBrownianFiberKernel
public import HalfSpaceKPZ.Probability.UnitMarkedProductTestExt

/-! # Exact joint law of the visible Brownian grid and the hidden terminal rows -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set HalfSpaceKPZ
open scoped NNReal BoundedContinuousFunction

namespace HalfSpaceKPZ.Polymer

/-- The full native Brownian marked-grid law disintegrates over the Dyson
visible grid, with the uniform terminal interlacing fiber at its last
observed row. -/
theorem brownianMarkedReadout_eq_dysonGrid_compProd (d r : ℕ)
    (t : Fin (r+1) → ℝ≥0) (ht : StrictMono t) (hPos : ∀ j, 0 < t j) :
    ((brownianRankedDriverLaw d).map (tropicalBrownianMarkedReadout t (t (Fin.last r)))).toMeasure =
      (brownianDysonPositiveGridMeasure (fun j ↦ (t j:ℝ))).compProd
        ((tropicalBrownianTerminalFiberKernel (d+1)).comap
          (fun y : Fin (r+1) → Fin (d+1) → ℝ ↦ y (Fin.last r)) (measurable_pi_apply _)) := by
  let T := t (Fin.last r)
  let V := Fin (r+1) → Fin (d+1) → ℝ
  let Z := TropicalHiddenIndex (d+1) → ℝ
  let Q := (brownianRankedDriverLaw d).map (tropicalBrownianMarkedReadout t T)
  let D : Measure V := brownianDysonPositiveGridMeasure (fun j ↦ (t j:ℝ))
  let K : Kernel V Z := (tropicalBrownianTerminalFiberKernel (d+1)).comap
    (fun y : V ↦ y (Fin.last r)) (measurable_pi_apply _)
  have hK (y : V) : K y = tropicalBrownianTerminalFiberKernel (d+1) (y (Fin.last r)) :=
    Kernel.comap_apply _ _ _
  have : IsMarkovKernel K := inferInstance
  have : IsProbabilityMeasure D :=
    isProbabilityMeasure_brownianDysonPositiveGridMeasure d _
      (fun _ _ hij ↦ NNReal.coe_lt_coe.mpr (ht hij)) (fun j ↦ NNReal.coe_pos.mpr (hPos j))
  have hStrict : ∀ᵐ y ∂D, StrictMono (y (Fin.last r)) := by
    rw [show D = brownianDysonPositiveGridMeasure (fun j ↦ (t j:ℝ)) from rfl,
      ← map_brownianMarkedReadout_fst_eq_dysonGrid d r t ht hPos]
    exact brownianMarkedReadout_terminal_strict d r t ht hPos
  change Q.toMeasure = D.compProd K
  apply measure_eq_of_integral_unit_markedProductTests
  intro G F hG hF
  let U (y : V) := ∏ j, G j (y j)
  let J (z : V × Z) := U z.1*F z.2
  have hUnit (y : V) : U y ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg fun j _ ↦ (hG j _).1,
      Finset.prod_le_one₀ (fun j _ ↦ (hG j _).1) (fun j _ ↦ (hG j _).2)⟩
  have mJ : Measurable J := (Finset.measurable_prod _ fun j _ ↦
    (G j).measurable.comp ((measurable_pi_apply j).comp measurable_fst)).mul
    (F.measurable.comp measurable_snd)
  have hI : Integrable J (D.compProd K) := (integrable_const (1:ℝ)).mono' mJ.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      change ‖U z.1*F z.2‖ ≤ 1
      rw [Real.norm_of_nonneg (mul_nonneg (hUnit _).1 (hF _).1)]
      exact (mul_le_of_le_one_right (hUnit _).1 (hF _).2).trans (hUnit _).2)
  have h := integral_tropicalBrownianMarkedReadout_terminalFiber d r t ht hPos G hG F hF
  change (∫ z, J z ∂Q.toMeasure) = _
  rw [h,Measure.integral_compProd hI]
  apply integral_congr_ae
  filter_upwards [hStrict] with y hy
  change U y*tropicalBrownianTerminalFiberMean F (y (Fin.last r)) =
    ∫ z, U y*F z ∂K y
  rw [integral_const_mul,hK,integral_tropicalBrownianTerminalFiberKernel hy F]

end HalfSpaceKPZ.Polymer
