module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalEntranceConcentration
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankKernel
import HalfSpaceKPZ.Probability.WeightedProductSections
public import HalfSpaceKPZ.Probability.ConsecutiveGridSplit

/-! # The actual Whittaker branching kernel on a full triangle -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- Split the first hidden row from the rows lying below it. -/
@[expose] def oyEntranceTriangleSplit (n : ℕ) : OYEntranceTriangle (n+1) ≃ᵐ (Fin (n+1) → ℝ) × OYEntranceTriangle n where
  toFun p := (oyEntranceTriangleLast p,oyEntranceTrianglePrefix p)
  invFun q i := Fin.lastCases q.1 q.2 i
  left_inv p := by
    funext i
    refine Fin.lastCases (motive := fun i ↦ Fin.lastCases (oyEntranceTriangleLast p)
      (oyEntranceTrianglePrefix p) i = p i) ?_ (fun j ↦ ?_) i
    · rw [Fin.lastCases_last]
      rfl
    · simp only [Fin.lastCases_castSucc,oyEntranceTrianglePrefix]
  right_inv q := Prod.ext (by simp [oyEntranceTriangleLast])
    (funext fun j ↦ by simp [oyEntranceTrianglePrefix])
  measurable_toFun := (continuous_oyEntranceTriangleLast n).measurable.prodMk
    (continuous_oyEntranceTrianglePrefix n).measurable
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Equiv.coe_fn_symm_mk,Fin.lastCases_last] using
        (measurable_fst : Measurable (Prod.fst : ((Fin (n+1) → ℝ) × OYEntranceTriangle n) → _))
    · have hm : Measurable (fun p : (Fin (n+1) → ℝ) × OYEntranceTriangle n ↦ p.2 j) :=
        (measurable_pi_apply j).comp measurable_snd
      simpa only [Equiv.coe_fn_symm_mk,Fin.lastCases_castSucc] using hm

theorem measurePreserving_oyEntranceTriangleSplit (n : ℕ) :
    MeasurePreserving (oyEntranceTriangleSplit n) volume volume := by
  let E := oyEntranceTriangleSplit n
  have hMap : (volume : Measure ((Fin (n+1) → ℝ) × OYEntranceTriangle n)).map E.symm = volume := by
    rw [show (volume : Measure (OYEntranceTriangle (n+1))) = Measure.pi (fun _ ↦ volume) from volume_pi]
    symm
    apply Measure.pi_eq
    intro A mA
    let B : Set (OYEntranceTriangle n) := univ.pi fun j ↦ A j.castSucc
    have mB : MeasurableSet B := MeasurableSet.pi (to_countable _) fun j _ ↦ mA j.castSucc
    have hA : E.symm ⁻¹' (univ.pi A) = A (Fin.last n) ×ˢ B := by
      ext p
      simp only [mem_preimage,Set.mem_univ_pi,mem_prod,B]
      constructor
      · intro h
        exact ⟨by simpa [E,oyEntranceTriangleSplit] using h (Fin.last n),fun j ↦ by
          simpa [E,oyEntranceTriangleSplit] using h j.castSucc⟩
      · rintro ⟨hL,hP⟩ i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [E,oyEntranceTriangleSplit] using hL
        · simpa [E,oyEntranceTriangleSplit] using hP j
    rw [Measure.map_apply E.symm.measurable (MeasurableSet.pi (to_countable _) fun j _ ↦ mA j),hA,
      Measure.volume_eq_prod,Measure.prod_prod,volume_pi_pi,Fin.prod_univ_castSucc,mul_comm]
  exact (show MeasurePreserving E.symm volume volume from ⟨E.symm.measurable,hMap⟩).symm E.symm

/-- Unscaled exponent in the complete zero-spectral Whittaker density. -/
@[expose] def oyGiventalTriangleEnergy : (n : ℕ) → (Fin (n+1) → ℝ) → OYEntranceTriangle n → ℝ
  | 0, _, _ => 0
  | n+1, x, p => whittakerGiventalLogEnergy x (oyEntranceTriangleLast p)+
      oyGiventalTriangleEnergy n (oyEntranceTriangleLast p) (oyEntranceTrianglePrefix p)

theorem continuous_oyGiventalTriangleEnergy (n : ℕ) : Continuous (fun p :
    (Fin (n+1) → ℝ) × OYEntranceTriangle n ↦ oyGiventalTriangleEnergy n p.1 p.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hRank : Continuous (fun p : (Fin (n+2) → ℝ) × (Fin (n+1) → ℝ) ↦
          whittakerGiventalLogEnergy p.1 p.2) := by unfold whittakerGiventalLogEnergy; fun_prop
      exact (hRank.comp (continuous_fst.prodMk
        ((continuous_oyEntranceTriangleLast n).comp continuous_snd))).add
        (ih.comp (((continuous_oyEntranceTriangleLast n).comp continuous_snd).prodMk
          ((continuous_oyEntranceTrianglePrefix n).comp continuous_snd)))

/-- Given the top row, sample all hidden rows from the normalized
zero-spectral Whittaker density. -/
@[expose] def oyGiventalTriangleKernel (n : ℕ) : Kernel (Fin (n+1) → ℝ) (OYEntranceTriangle n) :=
  (Kernel.const _ volume).withDensity (fun x p ↦ ENNReal.ofReal
    (exp (-oyGiventalTriangleEnergy n x p)/oyTodaWhittakerGroundState x))

private theorem measurable_oyGiventalTriangleWeight (n : ℕ) : Measurable (fun p :
    (Fin (n+1) → ℝ) × OYEntranceTriangle n ↦ ENNReal.ofReal
      (exp (-oyGiventalTriangleEnergy n p.1 p.2)/oyTodaWhittakerGroundState p.1)) :=
  ((continuous_exp.comp (continuous_oyGiventalTriangleEnergy n).neg).measurable.div
    (measurable_oyTodaWhittakerGroundState.comp measurable_fst)).ennreal_ofReal

theorem oyGiventalTriangleKernel_apply (n : ℕ) (x : Fin (n+1) → ℝ) :
    oyGiventalTriangleKernel n x = volume.withDensity (fun p ↦ ENNReal.ofReal
      (exp (-oyGiventalTriangleEnergy n x p)/oyTodaWhittakerGroundState x)) := by
  rw [oyGiventalTriangleKernel,Kernel.withDensity_apply _ (measurable_oyGiventalTriangleWeight n),Kernel.const_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The full triangle law agrees with successive application of the
adjacent-rank Whittaker branching kernels. -/
theorem map_oyGiventalTriangleKernel_split (n : ℕ) [IsMarkovKernel (oyGiventalTriangleKernel n)]
    (x : Fin (n+2) → ℝ) : (oyGiventalTriangleKernel (n+1) x).map (oyEntranceTriangleSplit n) =
      (oyGiventalRankHiddenKernel n x).compProd (oyGiventalTriangleKernel n) := by
  let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
  let V := OYEntranceTriangle n
  let Y := Fin (n+1) → ℝ
  let f (y : Y) := oyGiventalRankLink x y*oyTodaWhittakerGroundState y/oyTodaWhittakerGroundState x
  let g (p : Y × V) := exp (-oyGiventalTriangleEnergy n p.1 p.2)/oyTodaWhittakerGroundState p.1
  let E := oyEntranceTriangleSplit n
  have mLink : Continuous (fun y : Y ↦ oyGiventalRankLink x y) := by
    unfold oyGiventalRankLink whittakerGiventalLogEnergy
    fun_prop
  have mf : Measurable (fun y ↦ ENNReal.ofReal (f y)) :=
    ((mLink.measurable.mul measurable_oyTodaWhittakerGroundState).div measurable_const).ennreal_ofReal
  have mg : Measurable (fun p ↦ ENNReal.ofReal (g p)) := measurable_oyGiventalTriangleWeight n
  have hSec (y : Y) : oyGiventalTriangleKernel n y = volume.withDensity (fun z ↦ ENNReal.ofReal (g (y,z))) :=
    oyGiventalTriangleKernel_apply n y
  let w (p : OYEntranceTriangle (n+1)) := ENNReal.ofReal
    (exp (-oyGiventalTriangleEnergy (n+1) x p)/oyTodaWhittakerGroundState x)
  have mD : Measurable w := by
    let W (p : (Fin (n+2) → ℝ) × OYEntranceTriangle (n+1)) := ENNReal.ofReal
      (exp (-oyGiventalTriangleEnergy (n+1) p.1 p.2)/oyTodaWhittakerGroundState p.1)
    have mW : Measurable W := measurable_oyGiventalTriangleWeight (n+1)
    change Measurable (W ∘ (Prod.mk x : OYEntranceTriangle (n+1) → _))
    exact mW.comp measurable_prodMk_left
  have hMap : ((volume : Measure (OYEntranceTriangle (n+1))).withDensity w).map E =
      (volume : Measure (Y × V)).withDensity (w ∘ E.symm) :=
    map_withDensity_eq_of_measurePreserving_equiv E _ _ (measurePreserving_oyEntranceTriangleSplit n) _ mD
  rw [oyGiventalTriangleKernel_apply]
  change ((volume : Measure (OYEntranceTriangle (n+1))).withDensity w).map E = _
  rw [hMap,oyGiventalRankHiddenKernel_apply]
  change (volume : Measure (Y × V)).withDensity _ =
    ((volume : Measure Y).withDensity (fun y ↦ ENNReal.ofReal (f y))).compProd (oyGiventalTriangleKernel n)
  rw [← withDensity_prod_eq_compProd_of_ae_sections (volume : Measure Y) (volume : Measure V)
    (fun y ↦ ENNReal.ofReal (f y)) (fun p ↦ ENNReal.ofReal (g p)) mf mg _ (ae_of_all _ hSec), ← Measure.volume_eq_prod]
  congr 1
  funext p
  have hp : 0 ≤ f p.1 := by
    unfold f oyGiventalRankLink
    exact div_nonneg (mul_nonneg (exp_pos _).le (oyTodaWhittakerGroundState_pos _).le) (oyTodaWhittakerGroundState_pos _).le
  rw [← ENNReal.ofReal_mul hp]
  change ENNReal.ofReal (exp (-(whittakerGiventalLogEnergy x (oyEntranceTriangleLast (E.symm p))+
    oyGiventalTriangleEnergy n (oyEntranceTriangleLast (E.symm p)) (oyEntranceTrianglePrefix (E.symm p))))/
      oyTodaWhittakerGroundState x) = ENNReal.ofReal (f p.1*g p)
  apply congrArg ENNReal.ofReal
  have h₁ : oyEntranceTriangleLast (E.symm p) = p.1 := congrArg Prod.fst (E.apply_symm_apply p)
  have h₂ : oyEntranceTrianglePrefix (E.symm p) = p.2 := congrArg Prod.snd (E.apply_symm_apply p)
  rw [h₁,h₂]
  unfold f g oyGiventalRankLink
  rw [neg_add,exp_add]
  field_simp [(oyTodaWhittakerGroundState_pos p.1).ne',(oyTodaWhittakerGroundState_pos x).ne']

instance isMarkovKernel_oyGiventalTriangleKernel (n : ℕ) : IsMarkovKernel (oyGiventalTriangleKernel n) := by
  induction n with
  | zero =>
      constructor
      intro x
      constructor
      rw [oyGiventalTriangleKernel_apply]
      simp only [oyGiventalTriangleEnergy,oyTodaWhittakerGroundState_rankOne,neg_zero,exp_zero,div_one,
        ENNReal.ofReal_one]
      rw [show (fun _ : OYEntranceTriangle 0 ↦ (1:ℝ≥0∞)) = 1 from rfl,withDensity_one,volume_pi,
        Measure.pi_empty_univ]
  | succ n ih =>
      let _ := isMarkovKernel_oyGiventalRankHiddenKernel n
      let _ := ih
      constructor
      intro x
      constructor
      have h := congrArg (fun μ : Measure ((Fin (n+1) → ℝ) × OYEntranceTriangle n) ↦ μ univ)
        (map_oyGiventalTriangleKernel_split n x)
      have hOne : (oyGiventalRankHiddenKernel n x) univ = 1 := measure_univ
      rw [Measure.map_apply (oyEntranceTriangleSplit n).measurable MeasurableSet.univ,preimage_univ,
        Measure.compProd_apply_univ,hOne] at h
      exact h

end HalfSpaceKPZ.Polymer
