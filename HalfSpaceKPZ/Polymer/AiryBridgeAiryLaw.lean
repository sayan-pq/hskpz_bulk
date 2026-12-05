module

public import HalfSpaceKPZ.Polymer.AiryBridgeHybridMarginal
public import HalfSpaceKPZ.Polymer.AiryRankedPathStrictness
import HalfSpaceKPZ.Probability.BrownianAvoidingBridgePositivity

/-! # The exterior law for the Airy bridge representation -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The Airy paths on the slabs of an equally spaced time grid.
The paths are written in translated local time. -/
@[expose] def airyBridgeSlabPaths (n m : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : AiryBridgeSlabs n m :=
  fun r i ↦ (f i.val).comp ⟨fun s : ℝ≥0 ↦ a+r.val*(T:ℝ)+s,by fun_prop⟩

theorem continuous_airyBridgeSlabPaths (n m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (airyBridgeSlabPaths n m a T) :=
  continuous_pi fun _ ↦ continuous_pi fun i ↦
    (ContinuousMap.continuous_precomp _).comp (continuous_apply i.val)

/-- Grid values of the upper block and the next Airy line as the lower wall. -/
@[expose] def airyBridgeAiryExterior (n m : ℕ) (a : ℝ) (T : ℝ≥0)
    (f : ℕ → C(ℝ,ℝ)) : AiryBridgeExterior n m :=
  (fun j i ↦ f i.val (a+j.val*(T:ℝ)),fun r ↦ (f (n+1)).comp
    ⟨fun s : ℝ≥0 ↦ a+r.val*(T:ℝ)+s,by fun_prop⟩)

theorem continuous_airyBridgeAiryExterior (n m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Continuous (airyBridgeAiryExterior n m a T) := by
  refine (continuous_pi fun j : Fin (m+1) ↦ continuous_pi fun i : Fin (n+1) ↦
    (continuous_apply i.val).eval_const _).prodMk ?_
  exact continuous_pi fun r ↦ (ContinuousMap.continuous_precomp _).comp (continuous_apply (n+1))

/-- The distribution of the random conditioning data in DV equation (62). -/
@[expose] def airyBridgeAiryExteriorLaw (n m : ℕ) (a : ℝ) (T : ℝ≥0) :
    Measure (AiryBridgeExterior n m) :=
  parabolicAiryRankedPathLaw.map (airyBridgeAiryExterior n m a T)

instance (n m : ℕ) (a : ℝ) (T : ℝ≥0) : IsProbabilityMeasure (airyBridgeAiryExteriorLaw n m a T) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_airyBridgeAiryExterior n m a T).measurable.aemeasurable).mpr
    inferInstance

theorem ae_airyBridgeAiryExteriorLaw_strictAnti (n m : ℕ) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ z ∂airyBridgeAiryExteriorLaw n m a T, ∀ j, StrictAnti (z.1 j) := by
  have mOrder : MeasurableSet {z : AiryBridgeExterior n m | ∀ j, StrictAnti (z.1 j)} := by
    rw [show {z : AiryBridgeExterior n m | ∀ j, StrictAnti (z.1 j)} =
      ⋂ (j : Fin (m+1)) (i : Fin (n+1)) (l : Fin (n+1)), {z | i < l → z.1 j l < z.1 j i} by
        ext z; simp only [mem_iInter,mem_ofPred_eq,StrictAnti]]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro l
    by_cases hil : i < l
    · simp only [hil,true_implies]
      exact measurableSet_lt ((measurable_pi_apply l).comp ((measurable_pi_apply j).comp measurable_fst))
        ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst))
    · simp [hil]
  apply (ae_map_iff (continuous_airyBridgeAiryExterior n m a T).measurable.aemeasurable mOrder).2
  filter_upwards [ae_parabolicAiryRankedPathLaw_strict_order] with f hf
  exact fun j i l hil ↦ hf (a+j.val*(T:ℝ)) hil

theorem ae_airyBridgeAiryExteriorLaw_antitone (n m : ℕ) (a : ℝ) (T : ℝ≥0) :
    ∀ᵐ z ∂airyBridgeAiryExteriorLaw n m a T, ∀ j, Antitone (z.1 j) :=
  (ae_airyBridgeAiryExteriorLaw_strictAnti n m a T).mono fun _ h j ↦ (h j).antitone

/-- The original Airy realization supplies a witness for positive hard
bridge acceptance on every slab. -/
theorem ae_airyBridgeAiryExteriorLaw_full_ne_zero (n m : ℕ) (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ z ∂airyBridgeAiryExteriorLaw n m a T, airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeFullEvent n m T) ≠ 0 := by
  have mA : Measurable (fun z ↦ airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeFullEvent n m T)) :=
    Kernel.measurable_kernel_prodMk_left (measurableSet_airyBridgeFullEvent n m T)
  apply (ae_map_iff (continuous_airyBridgeAiryExterior n m a T).measurable.aemeasurable
    (mA (measurableSet_singleton 0)).compl).2
  filter_upwards [ae_parabolicAiryRankedPathLaw_strict_order] with f hf
  let z := airyBridgeAiryExterior n m a T f
  let p (r : Fin m) : BrownianBridgeBandParameters (n+1) 1 0 :=
    (z.1 r.castSucc,z.1 r.succ,fun _ ↦ z.2 r,Fin.elim0)
  let B (r : Fin m) : Set (BrownianBridgeFamily (n+1)) :=
    brownianBridgeBandEvent T (p r).2.2.1 (p r).2.2.2
  have hs : univ.pi B ⊆ Prod.mk z ⁻¹' airyBridgeFullEvent n m T := by
    intro g hg
    change airyBridgeFullOrder T z.2 g
    refine ⟨fun r i s hs ↦ ?_,fun r s hs ↦ ?_⟩
    · exact (mem_univ_pi.mp hg r).1 i.castSucc i.succ Fin.castSucc_lt_succ s hs
    · exact (mem_univ_pi.mp hg r).2.1 (Fin.last n) 0 s hs
  have hpos (r : Fin m) : 0 < brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hT (p r) (B r) := by
    refine brownianBridgeFamilyReferenceKernel_band_pos_of_template
      (Real.sqrt_pos.2 (by norm_num)) hT (p r) (airyBridgeSlabPaths n m a T f r) ?_ ?_ ?_
    · intro i
      change f i.val (a+r.val*(T:ℝ)+(0:ℝ)) = f i.val (a+r.val*(T:ℝ))
      rw [add_zero]
    · intro i
      simp only [airyBridgeSlabPaths,z,p,airyBridgeAiryExterior,ContinuousMap.comp_apply,
        ContinuousMap.coe_mk,Fin.val_succ,Nat.cast_succ]
      congr 1
      ring
    · refine ⟨fun i j hij s _ ↦ ?_,fun i j s _ ↦ ?_,fun _ j ↦ j.elim0⟩
      · exact hf (a+r.val*(T:ℝ)+s) hij
      · exact hf (a+r.val*(T:ℝ)+s) i.isLt
  change airyBridgeReferenceKernel n m (Real.sqrt 2) hT z _ ≠ 0
  apply (measure_pos_of_superset hs ?_).ne'
  rw [airyBridgeReferenceKernel_apply_pi,Measure.pi_pi]
  simp_rw [brownianBridgeFamilyReferenceKernel_apply_pi] at hpos ⊢
  exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hpos r).ne'

end HalfSpaceKPZ.Polymer
