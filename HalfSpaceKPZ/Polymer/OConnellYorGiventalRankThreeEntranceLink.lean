module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankThreeEntranceConcentration
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit

/-! # Explicit concentration of the normalized width-three branching law -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private abbrev HiddenTriangle := (Fin 2 → ℝ) × (Fin 1 → ℝ)

/-- Sample the two successive hidden rows from the normalized Whittaker
branching kernels. -/
@[expose] def oyRankThreeHiddenTriangle (x : Fin 3 → ℝ) : Measure ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  (oyGiventalRankHiddenKernel 1 x).compProd (oyGiventalRankHiddenKernel 0)

instance isProbability_oyRankThreeHiddenTriangle (x : Fin 3 → ℝ) :
    IsProbabilityMeasure (oyRankThreeHiddenTriangle x) := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 1
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel 0
  unfold oyRankThreeHiddenTriangle
  infer_instance

private theorem density_oyRankThreeHiddenTriangle (x : Fin 3 → ℝ) :
    oyRankThreeHiddenTriangle x = volume.withDensity (fun p : HiddenTriangle ↦ ENNReal.ofReal
      (exp (-(whittakerGiventalLogEnergy x p.1+whittakerGiventalLogEnergy p.1 p.2))/oyTodaWhittakerGroundState x)) := by
  let f (p : Fin 2 → ℝ) := oyGiventalRankLink x p*oyTodaWhittakerGroundState p/oyTodaWhittakerGroundState x
  let g (p : HiddenTriangle) := oyGiventalRankLink p.1 p.2/oyTodaWhittakerGroundState p.1
  let K := oyGiventalRankHiddenKernel 0
  let _ : IsMarkovKernel K := isMarkovKernel_oyGiventalRankHiddenKernel 0
  have mLink {n : ℕ} : Continuous (fun p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) ↦ oyGiventalRankLink p.1 p.2) := by
    unfold oyGiventalRankLink whittakerGiventalLogEnergy
    fun_prop
  have mf : Measurable (fun y ↦ ENNReal.ofReal (f y)) :=
    (((mLink.measurable.comp measurable_prodMk_left).mul measurable_oyTodaWhittakerGroundState).div
      measurable_const).ennreal_ofReal
  have mg : Measurable (fun p ↦ ENNReal.ofReal (g p)) := (mLink.measurable.div
    (measurable_oyTodaWhittakerGroundState.comp measurable_fst)).ennreal_ofReal
  have hSec (y : Fin 2 → ℝ) : K y = volume.withDensity (fun z ↦ ENNReal.ofReal (g (y,z))) := by
    rw [oyGiventalRankHiddenKernel_apply]
    simp only [oyTodaWhittakerGroundState_rankOne,mul_one,g]
  rw [oyRankThreeHiddenTriangle,oyGiventalRankHiddenKernel_apply]
  change ((volume : Measure (Fin 2 → ℝ)).withDensity (fun y ↦ ENNReal.ofReal (f y))).compProd K = _
  rw [← withDensity_prod_eq_compProd_of_ae_sections (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Fin 1 → ℝ))
    (fun y ↦ ENNReal.ofReal (f y)) (fun p ↦ ENNReal.ofReal (g p)) mf mg K (ae_of_all _ hSec)]
  congr 1
  funext p
  have hf : 0 ≤ f p.1 := by
    unfold f oyGiventalRankLink
    exact div_nonneg (mul_nonneg (exp_pos _).le (oyTodaWhittakerGroundState_pos _).le) (oyTodaWhittakerGroundState_pos _).le
  rw [← ENNReal.ofReal_mul hf]
  congr 1
  unfold f g oyGiventalRankLink
  rw [neg_add,exp_add]
  field_simp [(oyTodaWhittakerGroundState_pos p.1).ne',(oyTodaWhittakerGroundState_pos x).ne']

private def coordinateEquiv : HiddenTriangle ≃ᵐ OYRankThreeHiddenOffsets :=
  ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ)).prodCongr
    (MeasurableEquiv.funUnique (Fin 1) ℝ)).trans MeasurableEquiv.prodAssoc

private theorem measurePreserving_coordinateEquiv : MeasurePreserving coordinateEquiv volume volume :=
  (measurePreserving_prodAssoc (volume : Measure ℝ) volume volume).comp
    ((volume_preserving_finTwoArrow ℝ).prod (volume_preserving_funUnique (Fin 1) ℝ))

private def offsetEquiv (t : ℝ) : OYRankThreeHiddenOffsets ≃ᵐ OYRankThreeHiddenOffsets :=
  (MeasurableEquiv.addLeft (-log t)).prodCongr ((MeasurableEquiv.addLeft (log t)).prodCongr (MeasurableEquiv.refl ℝ))

private theorem measurePreserving_offsetEquiv (t : ℝ) : MeasurePreserving (offsetEquiv t) volume volume :=
  (measurePreserving_add_left (volume : Measure ℝ) (-log t)).prod
    ((measurePreserving_add_left (volume : Measure ℝ) (log t)).prod (MeasurePreserving.id volume))

/-- Read the two hidden coordinates relative to their deterministic
entrance scale and retain the bottom coordinate. -/
def oyRankThreeTriangleOffsets (t : ℝ) : ((Fin 2 → ℝ) × (Fin 1 → ℝ)) ≃ᵐ OYRankThreeHiddenOffsets :=
  coordinateEquiv.trans (offsetEquiv t)

theorem oyRankThreeTriangleOffsets_symm (t : ℝ) (p : OYRankThreeHiddenOffsets) :
    (oyRankThreeTriangleOffsets t).symm p = (oyRankThreeEntranceMiddle t p,fun _ : Fin 1 ↦ p.2.2) := by
  apply (oyRankThreeTriangleOffsets t).injective
  rw [MeasurableEquiv.apply_symm_apply]
  change p = ((-log t)+(log t+p.1),(log t)+(-log t+p.2.1),p.2.2)
  simp only [← add_assoc,neg_add_cancel,add_neg_cancel,zero_add]

/-- The centered law is exactly normalized by the upper Whittaker
function, with the energy divided by the entrance time. -/
theorem map_oyRankThreeHiddenTriangle_offsets {t : ℝ} (ht : 0 < t) (δ : Fin 3 → ℝ) :
    (oyRankThreeHiddenTriangle (oyRankThreeEntranceTop t δ)).map (oyRankThreeTriangleOffsets t) =
      volume.withDensity (fun p ↦ ENNReal.ofReal (exp (-(oyRankThreeEntranceEnergy δ p)/t)/
        oyTodaWhittakerGroundState (oyRankThreeEntranceTop t δ))) := by
  let x := oyRankThreeEntranceTop t δ
  let E := oyRankThreeTriangleOffsets t
  have hMP : MeasurePreserving E volume volume :=
    (measurePreserving_offsetEquiv t).comp measurePreserving_coordinateEquiv
  have mD : Measurable (fun p : HiddenTriangle ↦ ENNReal.ofReal
      (exp (-(whittakerGiventalLogEnergy x p.1+whittakerGiventalLogEnergy p.1 p.2))/oyTodaWhittakerGroundState x)) := by
    apply Measurable.ennreal_ofReal
    have hc : Continuous (fun p : HiddenTriangle ↦ exp (-(whittakerGiventalLogEnergy x p.1+
        whittakerGiventalLogEnergy p.1 p.2))/oyTodaWhittakerGroundState x) := by
      unfold whittakerGiventalLogEnergy
      fun_prop
    exact hc.measurable
  rw [density_oyRankThreeHiddenTriangle,map_withDensity_eq_of_measurePreserving_equiv E _ _ hMP _ mD]
  congr 1
  funext p
  dsimp only [Function.comp_apply]
  rw [oyRankThreeTriangleOffsets_symm]
  congr 3
  have h := oyRankThreeEntranceEnergy_eq_whittaker ht δ p
  change -(whittakerGiventalLogEnergy (oyRankThreeEntranceTop t δ) (oyRankThreeEntranceMiddle t p)+
    whittakerGiventalLogEnergy (oyRankThreeEntranceMiddle t p) (fun _ : Fin 1 ↦ p.2.2)) = _
  rw [← h]
  field_simp

/-- Exact normalized Whittaker branching puts vanishing mass outside
every fixed neighborhood of the deterministic hidden entrance shape. -/
theorem exists_oyRankThreeHiddenTriangle_tail_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ η C κ : ℝ, 0 < η ∧ 0 < C ∧ 0 < κ ∧
      ∀ t : ℝ, t ∈ Ioo 0 1 → ∀ δ : Fin 3 → ℝ, ‖δ‖ ≤ η →
        ((oyRankThreeHiddenTriangle (oyRankThreeEntranceTop t δ)).map (oyRankThreeTriangleOffsets t)).real
          {p : OYRankThreeHiddenOffsets | ε ≤ ‖p‖} ≤ C*exp (-κ/t) := by
  obtain ⟨η,C,κ,hη,hC,hκ,hLaplace⟩ := exists_oyRankThreeEntranceLaplaceBound ε hε
  refine ⟨η,C,κ,hη,hC,hκ,?_⟩
  intro t ht δ hδ
  let A : Set OYRankThreeHiddenOffsets := {p | ε ≤ ‖p‖}
  let w (p : OYRankThreeHiddenOffsets) := exp (-(oyRankThreeEntranceEnergy δ p)/t)
  let z := oyTodaWhittakerGroundState (oyRankThreeEntranceTop t δ)
  let μ := (oyRankThreeHiddenTriangle (oyRankThreeEntranceTop t δ)).map (oyRankThreeTriangleOffsets t)
  obtain ⟨hi,hpos,hBound⟩ := hLaplace t ht δ hδ
  have mA : MeasurableSet A := measurableSet_le measurable_const continuous_norm.measurable
  have hz : 0 < z := oyTodaWhittakerGroundState_pos _
  have hw (p : OYRankThreeHiddenOffsets) : 0 ≤ w p/z := div_nonneg (exp_pos _).le hz.le
  have hμ : μ = volume.withDensity (fun p ↦ ENNReal.ofReal (w p/z)) := map_oyRankThreeHiddenTriangle_offsets ht.1 δ
  have hEval (B : Set OYRankThreeHiddenOffsets) (mB : MeasurableSet B) : μ.real B = (∫ p in B,w p)/z := by
    unfold Measure.real
    rw [hμ,withDensity_apply _ mB,← ofReal_integral_eq_lintegral_ofReal
      (hi.integrableOn.div_const z) (ae_of_all _ hw),ENNReal.toReal_ofReal (integral_nonneg hw),integral_div]
  have hNorm : z = ∫ p, w p := by
    let _ : IsProbabilityMeasure μ := ⟨by
      unfold μ
      rw [Measure.map_apply (oyRankThreeTriangleOffsets t).measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
    have hEval' := hEval univ MeasurableSet.univ
    rw [probReal_univ,Measure.restrict_univ] at hEval'
    simpa only [one_mul] using (eq_div_iff hz.ne').mp hEval'
  change μ.real A ≤ _
  rw [hEval A mA,hNorm]
  exact hBound

end HalfSpaceKPZ.Polymer
