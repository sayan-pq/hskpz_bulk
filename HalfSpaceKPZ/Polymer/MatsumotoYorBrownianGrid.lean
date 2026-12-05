module

public import HalfSpaceKPZ.Polymer.MatsumotoYorActualOY
public import HalfSpaceKPZ.Probability.BrownianBridgeDensity
import HalfSpaceKPZ.Probability.BrownianScaling

/-! # Finite grids for the Brownian driver of the Matsumoto–Yor transform -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix

namespace HalfSpaceKPZ.Polymer

/-- The half-variance Brownian path also arises by running standard
Brownian motion on the time clock divided by two. -/
theorem map_brownianPathLaw_halfTime_eq_matsumotoYorBrownianLaw :
    brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦
      p.comp ⟨fun t ↦ t/2,continuous_id.div_const 2⟩) = matsumotoYorBrownianLaw := by
  let E (p : C(ℝ≥0,ℝ)) := p.comp ⟨fun t ↦ t/2,continuous_id.div_const 2⟩
  let c : ℝ≥0 := ⟨√2,sqrt_nonneg _⟩
  have hc : 0 < c := sqrt_pos.mpr two_pos
  have mc : Measurable (scaledBrownianPath c) := measurable_scaledBrownianPath c
  have mE : Measurable E := ContinuousMap.measurable_iff_eval.mpr
    fun _ ↦ ContinuousMap.measurable_eval _
  have hSq : c^2 = 2 := by
    apply NNReal.eq
    exact sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hEq : E ∘ scaledBrownianPath c = matsumotoYorHalfPath := by
    funext p
    ext t
    change (c:ℝ)⁻¹*p (c^2*(t/2)) = (√2)⁻¹*p t
    rw [hSq,show (2:ℝ≥0)*(t/2) = t by ring]
    rfl
  rw [matsumotoYorBrownianLaw,←hEq,←Measure.map_map mE mc,(hasLaw_scaledBrownianPath hc).map_eq]

/-- The half-variance Brownian positions after the zero anchor have the
product of the corresponding Gaussian transition densities. -/
theorem map_matsumotoYorBrownianLaw_positions {n : ℕ} (τ : Fin (n+1) → ℝ≥0)
    (hτ : StrictMono τ) (hτ₀ : τ 0 = 0) :
    let Δ (i : Fin n) := (τ i.succ - τ i.castSucc)/2
    matsumotoYorBrownianLaw.map (fun p : C(ℝ≥0,ℝ) ↦ fun i : Fin n ↦ p (τ i.succ)) =
      volume.withDensity (fun z : Fin n → ℝ ↦ ENNReal.ofReal
        (∏ i : Fin n, heatKernel (Δ i) ((firstDifferenceMatrix n).mulVec z i))) := by
  let f (p : C(ℝ≥0,ℝ)) (i : Fin n) := p (τ i.succ)
  let E (p : C(ℝ≥0,ℝ)) := p.comp ⟨fun t ↦ t/2,continuous_id.div_const 2⟩
  have mE : Measurable E := ContinuousMap.measurable_iff_eval.mpr
    fun _ ↦ ContinuousMap.measurable_eval _
  have mf : Measurable f := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  change matsumotoYorBrownianLaw.map f = _
  rw [←map_brownianPathLaw_halfTime_eq_matsumotoYorBrownianLaw,Measure.map_map mf mE]
  let η (i : Fin (n+1)) := τ i/2
  have hη : StrictMono η := fun i j hij ↦ div_lt_div_of_pos_right (hτ hij) (by norm_num)
  have hη₀ : η 0 = 0 := by simp [η,hτ₀]
  have hΔ (i : Fin n) : η i.succ - η i.castSucc = (τ i.succ - τ i.castSucc)/2 := by
    have hi : τ i.castSucc ≤ τ i.succ := (hτ Fin.castSucc_lt_succ).le
    have hi' : η i.castSucc ≤ η i.succ := (hη Fin.castSucc_lt_succ).le
    apply NNReal.eq
    simp only [NNReal.coe_sub hi,NNReal.coe_sub hi',NNReal.coe_div,NNReal.coe_ofNat]
    change (τ i.succ : ℝ)/2-(τ i.castSucc : ℝ)/2 = ((τ i.succ : ℝ)-τ i.castSucc)/2
    ring
  change brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ fun i : Fin n ↦ p (η i.succ)) = _
  rw [map_brownianPathLaw_positions η hη hη₀]
  simp only [hΔ]

end HalfSpaceKPZ.Polymer
