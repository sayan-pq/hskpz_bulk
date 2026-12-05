module

public import HalfSpaceKPZ.Polymer.MatsumotoYorBrownianGrid
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit

/-! # Gaussian finite-dimensional densities of the rank-two centre -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

/-- The centre observations are half-variance Brownian observations. -/
@[expose] def oyRankTwoCenterGridEval {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (p : C(ℝ≥0,ℝ)) (j : Fin (k+1)) : ℝ := matsumotoYorHalfPath p (t j)

theorem measurable_oyRankTwoCenterGridEval {k : ℕ} (t : Fin (k+1) → ℝ≥0) :
    Measurable (oyRankTwoCenterGridEval t) :=
  Measurable.of_eval fun _ ↦ (ContinuousMap.measurable_eval _).comp measurable_matsumotoYorHalfPath

@[expose] def oyRankTwoCenterGridDensity {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (y : Fin (k+1) → ℝ) : ℝ :=
  heatKernel (t 0/2) (y 0) *
    ∏ j : Fin k, heatKernel ((t j.succ-t j.castSucc)/2) (y j.succ-y j.castSucc)

theorem oyRankTwoCenterGridDensity_nonneg {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (y : Fin (k+1) → ℝ) : 0 ≤ oyRankTwoCenterGridDensity t y :=
  mul_nonneg (heatKernel_nonneg _ _) (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _)

theorem measurable_oyRankTwoCenterGridDensity {k : ℕ} (t : Fin (k+1) → ℝ≥0) :
    Measurable (oyRankTwoCenterGridDensity t) := by
  unfold oyRankTwoCenterGridDensity
  apply ((continuous_heatKernel _).measurable.comp (measurable_pi_apply _)).mul
  exact Finset.measurable_fun_prod _ fun _ _ ↦ (continuous_heatKernel _).measurable.comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _))

theorem map_oyRankTwoCenterGrid_eq_density {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) :
    brownianPathLaw.map (oyRankTwoCenterGridEval t) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (oyRankTwoCenterGridDensity t y)) := by
  let τ : Fin (k+2) → ℝ≥0 := Fin.cons 0 t
  have hτ : StrictMono τ := by
    intro i j
    refine Fin.cases ?_ (fun a ↦ ?_) i
    · refine Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun b _ ↦ ?_) j
      simpa only [τ,Fin.cons_zero,Fin.cons_succ] using h0.trans_le (ht.monotone (Fin.zero_le b))
    · refine Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim) (fun b h ↦ ?_) j
      simpa only [τ,Fin.cons_succ] using ht (Fin.succ_lt_succ_iff.mp h)
  let E (p : C(ℝ≥0,ℝ)) (i : Fin (k+1)) := p (τ i.succ)
  have mE : Measurable E := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have hE : E ∘ matsumotoYorHalfPath = oyRankTwoCenterGridEval t := by
    funext p j
    simp only [Function.comp_apply,E,τ,Fin.cons_succ,oyRankTwoCenterGridEval]
  rw [←hE,←Measure.map_map mE measurable_matsumotoYorHalfPath,←matsumotoYorBrownianLaw]
  change matsumotoYorBrownianLaw.map E = _
  rw [map_matsumotoYorBrownianLaw_positions τ hτ (Fin.cons_zero _ _)]
  congr 1
  funext y
  congr 1
  rw [Fin.prod_univ_succ]
  unfold oyRankTwoCenterGridDensity
  have hHead : (firstDifferenceMatrix (k+1)).mulVec y 0 = y 0 := by
    simp [firstDifferenceMatrix_mulVec_eval]
  have hTail (i : Fin k) : (firstDifferenceMatrix (k+1)).mulVec y i.succ =
      y i.succ-y i.castSucc := by
    rw [firstDifferenceMatrix_mulVec_eval]
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, dite_false,
      Nat.add_sub_cancel]
    rfl
  have h0' : τ (0 : Fin (k+1)).castSucc = 0 := Fin.cons_zero _ _
  have h' (i : Fin k) : τ i.succ.castSucc = t i.castSucc := by
    rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]
    exact Fin.cons_succ _ _ _
  simp only [hHead,hTail,h0',h',tsub_zero,τ,Fin.cons_succ]

/-- For a finite centre, the first Gaussian increment starts at that
centre and all subsequent increments have the same heat densities. -/
theorem map_oyRankTwoFiniteCenterGrid_eq_density {k : ℕ} (c : ℝ) (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) :
    brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ fun j ↦ c+(Real.sqrt 2)⁻¹*p (t j)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (heatKernel (t 0/2) (y 0-c) *
        ∏ j : Fin k, heatKernel ((t j.succ-t j.castSucc)/2) (y j.succ-y j.castSucc))) := by
  let E : (Fin (k+1) → ℝ) ≃ᵐ (Fin (k+1) → ℝ) :=
    MeasurableEquiv.piCongrRight (fun _ ↦ MeasurableEquiv.addLeft c)
  have hE : MeasurePreserving E volume volume :=
    volume_preserving_pi (fun _ ↦ measurePreserving_add_left (volume : Measure ℝ) c)
  let X (z : Fin (k+1) → ℝ) := ENNReal.ofReal (oyRankTwoCenterGridDensity t z)
  have mX : Measurable X := (measurable_oyRankTwoCenterGridDensity t).ennreal_ofReal
  change brownianPathLaw.map (E ∘ oyRankTwoCenterGridEval t) = _
  rw [←Measure.map_map E.measurable (measurable_oyRankTwoCenterGridEval t),
    map_oyRankTwoCenterGrid_eq_density t h0 ht,map_withDensity_eq_of_measurePreserving_equiv E _ _ hE X mX]
  congr 1
  funext y
  have h (j : Fin (k+1)) : E.symm y j = y j-c := by
    change -c+y j = y j-c
    ring
  have hD (j : Fin k) : E.symm y j.succ-E.symm y j.castSucc = y j.succ-y j.castSucc := by
    rw [h,h]
    ring
  simp only [Function.comp_apply,X,oyRankTwoCenterGridDensity,hD,h 0]

end HalfSpaceKPZ.Polymer
