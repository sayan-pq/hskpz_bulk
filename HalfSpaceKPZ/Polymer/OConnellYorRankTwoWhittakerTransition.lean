module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoBranchedTransition
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoTodaBridge
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFilter
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # The finite-start ranked two-line Whittaker transition -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

private theorem map_brownianHalfCenter_endpoint {T : ℝ≥0} (hT : 0 < T) (c : ℝ) :
    brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ c+(√2)⁻¹*p T) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (heatKernel (T/2) (y-c))) := by
  let σ : ℝ := (√2)⁻¹
  have hs : σ ≠ 0 := inv_ne_zero (sqrt_ne_zero'.mpr two_pos)
  have hVar : (σ^2).toNNReal*T = T/2 := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_div,Real.coe_toNNReal _ (sq_nonneg _)]
    unfold σ
    rw [inv_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp only [NNReal.coe_ofNat]
    ring
  let F (p : C(ℝ≥0,ℝ)) := c+σ*p T
  have mF : Measurable F := ((ContinuousMap.measurable_eval T).const_mul σ).const_add c
  apply Measure.ext
  intro S mS
  let f (z : ℝ × C(Iic T,ℝ)) : ℝ≥0∞ := S.indicator 1 z.1
  have mf : Measurable f := (measurable_const.indicator mS).comp measurable_fst
  have h := lintegral_scaledBrownianWindow_endpoint hT c σ hs f mf
  have hL : (∫⁻ p, f (F p,brownianClosedWindow T (brownianScaledTranslated c σ p)) ∂brownianPathLaw) =
      brownianPathLaw (F ⁻¹' S) := by
    have eq (p : C(ℝ≥0,ℝ)) : S.indicator (1 : ℝ → ℝ≥0∞) (F p) =
        (F ⁻¹' S).indicator (1 : C(ℝ≥0,ℝ) → ℝ≥0∞) p := rfl
    simp_rw [f,eq,lintegral_indicator_one (mF mS)]
  change (Measure.map F brownianPathLaw) S = _
  rw [Measure.map_apply mF mS,←hL,h,withDensity_apply _ mS,←lintegral_indicator mS,hVar]
  simp only [f,lintegral_const,measure_univ,mul_one]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ S
  · simp [hy]
  · simp [hy]

theorem oyRankTwoTodaGroundState_eq_whittaker (z : Fin 2 → ℝ) :
    oyRankTwoTodaGroundState z = oyTodaWhittakerGroundState z := by
  let c := brownianTodaRankTwoCenter z
  let x := brownianTodaRankTwoRelative z
  have h : oyGiventalTwoLineRow c x = z := oyRankTwoRowEquiv.apply_symm_apply z
  rw [←h,oyTodaWhittakerGroundState_twoLineRow,h]
  rfl

private theorem map_rankTwoCenter_relativeTransition {T : ℝ≥0} (hT : 0 < T) (c x : ℝ) :
    ((brownianPathLaw.map (fun p : C(ℝ≥0,ℝ) ↦ c+(√2)⁻¹*p T)).prod
      (oyRankTwoRelativeTodaKernel T x)).map oyRankTwoRowEquiv =
      volume.withDensity (fun z ↦ ENNReal.ofReal
        (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T (oyRankTwoRow c x) z)) := by
  let E := oyRankTwoRowEquiv
  let A (u : ℝ) := ENNReal.ofReal (heatKernel (T/2) (u-c))
  let B (y : ℝ) := ENNReal.ofReal (oyRankTwoRelativeHTransition T x y)
  let W (z : Fin 2 → ℝ) := A (brownianTodaRankTwoCenter z)*B (brownianTodaRankTwoRelative z)
  have mA : Measurable A := ((continuous_heatKernel _).measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
  have mS : Measurable (fun y : ℝ ↦ (x,y)) := measurable_const.prodMk measurable_id
  have mB : Measurable B := ((measurable_oyRankTwoRelativeHTransition hT).comp mS).ennreal_ofReal
  have mW : Measurable W := (mA.comp E.symm.measurable.fst).mul (mB.comp E.symm.measurable.snd)
  have hComp (p : ℝ × ℝ) : W (E p) = A p.1*B p.2 := by
    change A (E.symm (E p)).1 * B (E.symm (E p)).2 = _
    rw [E.symm_apply_apply]
  have hMap : ((volume : Measure ℝ).prod volume).map E = (2:ℝ≥0∞)⁻¹ • volume :=
    map_oyRankTwoRowEquiv_volume
  rw [map_brownianHalfCenter_endpoint hT,oyRankTwoRelativeTodaKernel_apply hT x,prod_withDensity mA mB,
    map_withDensity_comp_eq E.measurable hMap mW hComp,
    withDensity_smul_measure,←withDensity_smul _ mW]
  congr 1
  funext z
  have hG : oyTodaWhittakerGroundState (n := 1) = oyRankTwoTodaGroundState :=
    funext fun u ↦ (oyRankTwoTodaGroundState_eq_whittaker u).symm
  rw [hG,brownianTodaHTransition_rankTwo_eq hT]
  have hc : brownianTodaRankTwoCenter (oyRankTwoRow c x) = c :=
    congrArg Prod.fst (E.symm_apply_apply (c,x))
  have hx : brownianTodaRankTwoRelative (oyRankTwoRow c x) = x :=
    congrArg Prod.snd (E.symm_apply_apply (c,x))
  simp only [hc,hx]
  change (2:ℝ≥0∞)⁻¹ * W z = _
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_ofNat,div_eq_mul_inv,
    ENNReal.ofReal_mul (heatKernel_nonneg _ _),mul_comm]

/-- The ranked and hidden endpoint readout for a finite initial
two-line state in independent centre and signed gap coordinates. -/
@[expose] def oyRankTwoWhittakerStep (T : ℝ≥0) (c x : ℝ)
    (q : C(ℝ≥0,ℝ) × (ℝ × C(ℝ≥0,ℝ))) : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
  let C := c+(√2)⁻¹*q.1 T
  let p := oyRankTwoCarrierStep T x q.2.1 q.2.2
  (oyRankTwoRow C p.1,fun _ ↦ C+p.2)

/-- The exact finite-start two-line Whittaker transition with its
terminal one-line branching kernel. -/
theorem map_oyRankTwoWhittakerStep {T : ℝ≥0} (hT : 0 < T) (c x : ℝ) :
    (brownianPathLaw.prod ((oyRankTwoHiddenKernel x).prod brownianPathLaw)).map
      (oyRankTwoWhittakerStep T c x) =
      ((volume : Measure (Fin 2 → ℝ)).withDensity (fun z ↦ ENNReal.ofReal
        (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState T (oyRankTwoRow c x) z))).compProd
          (oyGiventalRankHiddenKernel 0) := by
  let C (p : C(ℝ≥0,ℝ)) := c+(√2)⁻¹*p T
  let A (q : ℝ × C(ℝ≥0,ℝ)) := oyRankTwoCarrierStep T x q.1 q.2
  let ν := brownianPathLaw.map C
  let F : ℝ × ℝ → Fin 2 → ℝ := oyRankTwoRowEquiv
  let G (z : ℝ × ℝ) (_ : Fin 1) := z.1+z.2
  have mC : Measurable C := ((ContinuousMap.measurable_eval T).const_mul _).const_add _
  have mA : Measurable A := measurable_oyRankTwoCarrierStep T x
  have mF : Measurable F := oyRankTwoRowEquiv.measurable
  have mG : Measurable G := Measurable.of_eval fun _ ↦ measurable_fst.add measurable_snd
  let H (q : ℝ × (ℝ × ℝ)) := (F (q.1,q.2.1),G (q.1,q.2.2))
  have mH : Measurable H := (mF.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (mG.comp (measurable_fst.prodMk measurable_snd.snd))
  let _ : IsMarkovKernel oyRankTwoHiddenKernel := isMarkovKernel_oyRankTwoHiddenKernel
  let _ : IsMarkovKernel (oyGiventalRankHiddenKernel 0) := isMarkovKernel_oyGiventalRankHiddenKernel 0
  let _ : IsMarkovKernel (oyRankTwoRelativeTodaKernel T) := isMarkovKernel_oyRankTwoRelativeTodaKernel hT
  have hSec (u y : ℝ) :
      (oyRankTwoHiddenKernel y).map (fun w ↦ G (u,w)) = oyGiventalRankHiddenKernel 0 (F (u,y)) :=
    map_oyRankTwoHiddenKernel_eq_givental u y
  change (brownianPathLaw.prod ((oyRankTwoHiddenKernel x).prod brownianPathLaw)).map
    (H ∘ Prod.map C A) = _
  rw [←Measure.map_map mH (mC.prodMap mA),←Measure.map_prod_map _ _ mC mA,
    show ((oyRankTwoHiddenKernel x).prod brownianPathLaw).map A = _ from map_oyRankTwoCarrierStep_branched hT x,
    map_prod_compProd_of_centered_sections ν (oyRankTwoRelativeTodaKernel T x)
      oyRankTwoHiddenKernel (oyGiventalRankHiddenKernel 0) F G mF mG hSec]
  rw [show (ν.prod (oyRankTwoRelativeTodaKernel T x)).map F = _ from map_rankTwoCenter_relativeTransition hT c x]

end HalfSpaceKPZ.Polymer
