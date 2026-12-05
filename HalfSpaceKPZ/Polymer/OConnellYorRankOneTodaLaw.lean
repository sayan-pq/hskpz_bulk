module

public import HalfSpaceKPZ.Polymer.OConnellYorTodaDynamics
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The actual one-line Toda transition law -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

theorem map_oyBrownianLaw_firstPath :
    oyBrownianLaw.map (fun p ↦ (p 0).1) = brownianPathLaw := by
  have m₀ : Measurable (fun p : OYBrownianSample ↦ p 0) := measurable_pi_apply 0
  change oyBrownianLaw.map (Prod.fst ∘ fun p ↦ p 0) = _
  rw [← Measure.map_map measurable_fst m₀,oyBrownianLaw,
    Measure.infinitePi_map_eval,brownianPathPairLaw,Measure.map_fst_prod,measure_univ,one_smul]

private theorem oyRankOne_eval {k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ)) :
    oyRankedGridEval (n := 0) t ∘ (oyRankedPath 0 1 ∘ oyBrownianLines) =
    (fun (p : C(ℝ≥0,ℝ)) (j : Fin (k+1)) (_ : Fin 1) ↦ p (t j).val.toNNReal-p 0) ∘
      (fun p : OYBrownianSample ↦ (p 0).1) := by
  funext p j i
  have hi : i = 0 := Fin.eq_zero (i : Fin 1)
  subst i
  change oyRankedLogPartition 0 1 (oyBrownianLines p) 0 (t j).val =
    (p 0).1 (t j).val.toNNReal-(p 0).1 0
  rw [oyRankedLogPartition_top 0 1 _ (t j).property.le,oyPartition_zero,log_exp,one_mul]
  change twoSidedBrownianPath (p 0) (t j).val-twoSidedBrownianPath (p 0) 0 = _
  have h := twoSidedBrownianPath_nonneg (p 0) (t j).val.toNNReal
  rw [Real.coe_toNNReal _ (t j).property.le] at h
  rw [h,twoSidedBrownianPath_zero,sub_zero]

private theorem brownianTodaTransitionDensity_rankOne (T : ℝ≥0) (x y : Fin 1 → ℝ) :
    brownianTodaTransitionDensity T oyTodaHamiltonian x y = heatKernel T (y 0-x 0) := by
  rw [brownianTodaTransitionDensity]
  have hMass : brownianTodaBridgeMass T oyTodaHamiltonian x y = 1 := by
    rw [brownianTodaBridgeMass]
    simp only [brownianTodaRealWeight,Finset.univ_eq_empty,Finset.prod_empty,integral_const,
      probReal_univ,smul_eq_mul,one_mul]
  rw [hMass,mul_one,independentHeatDensity,Fin.prod_univ_one]

/-- The finite-dimensional Toda h-transform holds for the actual one-line
polymer with constant ground state and the ordinary Gaussian entrance density. -/
theorem actualOYRankedTodaHTransform_rankOne :
    ∃ (h : (Fin 1 → ℝ) → ℝ) (α : ℝ → (Fin 1 → ℝ) → ℝ),
      Measurable h ∧ (∀ x, 0 < h x) ∧ (∀ v, Measurable (α v)) ∧ (∀ v x, 0 ≤ α v x) ∧
      ∀ (k : ℕ) (t : Fin (k+1) → Ioi (0:ℝ)), StrictMono t →
        (oyRankedPathLaw 0 1).map (oyRankedGridEval t) =
          volume.withDensity (fun x ↦ ENNReal.ofReal
            (brownianTodaHGridDensity oyTodaHamiltonian h (α (t 0).val) (fun j ↦ (t j).val) x)) := by
  refine ⟨fun _ ↦ 1,fun v x ↦ heatKernel v.toNNReal (x 0),measurable_const,fun _ ↦ zero_lt_one,
    fun v ↦ ?_,fun v x ↦ heatKernel_nonneg _ _,?_⟩
  · simp_rw [heatKernel_apply]
    fun_prop
  intro k t ht
  let X := Fin (k+1) → ℝ
  let Y := Fin (k+1) → Fin 1 → ℝ
  let e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  let E : X ≃ᵐ Y := MeasurableEquiv.piCongrRight fun _ ↦ e
  let τ : Fin (k+2) → ℝ≥0 := Fin.cons 0 fun j ↦ (t j).val.toNNReal
  have hτ : StrictMono τ := Fin.strictMono_cons.mpr
    ⟨fun j ↦ Real.toNNReal_pos.mpr (t j).property,
      fun i _ hij ↦ (Real.toNNReal_lt_toNNReal_iff_of_nonneg (t i).property.le).mpr (ht hij)⟩
  let q (p : C(ℝ≥0,ℝ)) (j : Fin (k+1)) := p (τ j.succ)
  let q₀ (p : C(ℝ≥0,ℝ)) (j : Fin (k+1)) := p (τ j.succ)-p 0
  have mq : Measurable q := Measurable.of_eval fun _ ↦ ContinuousMap.measurable_eval _
  have mq₀ : Measurable q₀ := Measurable.of_eval fun _ ↦
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have mB : Measurable oyBrownianLines := Measurable.of_eval fun i ↦
    measurable_twoSidedBrownianPath.comp (measurable_pi_apply i)
  have mP : Measurable (oyRankedPath 0 1 ∘ oyBrownianLines) := (measurable_oyRankedPath 0 1).comp mB
  have he : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hE : MeasurePreserving E volume volume := by
    refine ⟨E.measurable,?_⟩
    change (volume : Measure X).map (fun x i ↦ e (x i)) = (volume : Measure Y)
    simp only [X,Y,volume_pi]
    let _ : SigmaFinite ((volume : Measure ℝ).map e) := by rw [he.map_eq]; infer_instance
    have hm := Measure.pi_map_pi (μ := fun _ : Fin (k+1) ↦ (volume : Measure ℝ))
      (f := fun _ ↦ e) (fun _ ↦ he.measurable.aemeasurable)
    simpa only [he.map_eq,volume_pi] using hm
  have hRead : oyRankedGridEval (n := 0) t ∘ (oyRankedPath 0 1 ∘ oyBrownianLines) =
      (E ∘ q₀) ∘ (fun p : OYBrownianSample ↦ (p 0).1) := oyRankOne_eval t
  have mFirst : Measurable (fun p : OYBrownianSample ↦ (p 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  have hq : E ∘ q₀ =ᵐ[brownianPathLaw] E ∘ q := by
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp
    change E (q₀ p) = E (q p)
    congr 1
    funext j
    change p (τ j.succ)-p 0 = p (τ j.succ)
    exact sub_eq_self.mpr hp
  rw [oyRankedPathLaw,Measure.map_map (measurable_oyRankedGridEval t) mP,hRead,
    ← Measure.map_map (E.measurable.comp mq₀) mFirst,
    map_oyBrownianLaw_firstPath,Measure.map_congr hq,← Measure.map_map E.measurable mq]
  let D (z : X) := ENNReal.ofReal (∏ i : Fin (k+1), heatKernel (τ i.succ-τ i.castSucc)
    ((firstDifferenceMatrix (k+1)).mulVec z i))
  have mD : Measurable D := by
    apply Measurable.ennreal_ofReal
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    have m : Measurable (fun z : X ↦ (firstDifferenceMatrix (k+1)).mulVec z i) := by
      unfold Matrix.mulVec dotProduct
      exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    simp_rw [heatKernel_apply]
    fun_prop
  rw [show brownianPathLaw.map q = volume.withDensity D from map_brownianPathLaw_positions τ hτ rfl,
    map_withDensity_eq_of_measurePreserving_equiv E _ _ hE D mD]
  congr 1
  funext z
  have hE' (i : Fin (k+1)) : E.symm z i = z i 0 := rfl
  have hτ' (i : Fin k) : τ i.succ.succ-τ i.succ.castSucc = ((t i.succ).val-(t i.castSucc).val).toNNReal := by
    rw [Fin.castSucc_succ]
    simp only [τ,Fin.cons_succ]
    apply NNReal.eq
    rw [NNReal.coe_sub (Real.toNNReal_mono (ht Fin.castSucc_lt_succ).le),
      Real.coe_toNNReal _ (t i.succ).property.le,Real.coe_toNNReal _ (t i.castSucc).property.le,
      Real.coe_toNNReal _ (sub_nonneg.mpr (ht Fin.castSucc_lt_succ).le)]
  have hΔ (i : Fin k) : (firstDifferenceMatrix (k+1)).mulVec (E.symm z) i.succ =
      z i.succ 0-z i.castSucc 0 := by
    rw [firstDifferenceMatrix_mulVec_eval]
    have hi : i.succ.val ≠ 0 := Nat.succ_ne_zero _
    rw [dite_eq_right hi,hE',hE']
    rfl
  have hτ₀ : τ (0 : Fin (k+1)).succ-τ (0 : Fin (k+1)).castSucc = (t 0).val.toNNReal := by
    rw [Fin.castSucc_zero,show τ 0 = 0 from rfl,tsub_zero]
    rfl
  have hΔ₀ : (firstDifferenceMatrix (k+1)).mulVec (E.symm z) 0 = z 0 0 := by
    rw [firstDifferenceMatrix_mulVec_eval]
    simp only [Fin.val_zero,dite_eq_left rfl,sub_zero,hE']
  change ENNReal.ofReal (∏ i : Fin (k+1), heatKernel (τ i.succ-τ i.castSucc)
    ((firstDifferenceMatrix (k+1)).mulVec (E.symm z) i)) = _
  rw [Fin.prod_univ_succ,hτ₀,hΔ₀,brownianTodaHGridDensity]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hτ',hΔ,brownianTodaHTransition,div_self one_ne_zero,one_mul,brownianTodaTransitionDensity_rankOne]

end HalfSpaceKPZ.Polymer
