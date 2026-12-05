module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFinitePaths
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoFiniteRelativeGrid
public import HalfSpaceKPZ.Polymer.OConnellYorGiventalRankSemigroup
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # Exact Toda grid densities of the finite-start two-line path kernel -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private def rankTwoFiniteCenterGridDensity {k : ℕ} (c : ℝ) (t : Fin (k+1) → ℝ≥0)
    (y : Fin (k+1) → ℝ) : ℝ :=
  heatKernel (t 0/2) (y 0-c)*∏ j : Fin k, heatKernel ((t j.succ-t j.castSucc)/2) (y j.succ-y j.castSucc)

private def rankTwoFiniteRelativeGridDensity {k : ℕ} (x : ℝ) (t : Fin (k+1) → ℝ≥0)
    (y : Fin (k+1) → ℝ) : ℝ :=
  oyRankTwoRelativeHTransition (t 0) x (y 0)*
    ∏ j : Fin k, oyRankTwoRelativeHTransition (t j.succ-t j.castSucc) (y j.castSucc) (y j.succ)

private theorem measurable_rankTwoFiniteCenterGridDensity {k : ℕ} (c : ℝ) (t : Fin (k+1) → ℝ≥0) :
    Measurable (rankTwoFiniteCenterGridDensity c t) := by
  unfold rankTwoFiniteCenterGridDensity
  have m0 : Measurable (fun y : Fin (k+1) → ℝ ↦ y 0) := measurable_pi_apply 0
  have m : Measurable (fun y : Fin (k+1) → ℝ ↦ y 0-c) := m0.sub_const c
  apply ((continuous_heatKernel _).measurable.comp m).mul
  exact Finset.measurable_fun_prod _ fun _ _ ↦ (continuous_heatKernel _).measurable.comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _))

private theorem measurable_rankTwoFiniteRelativeGridDensity {k : ℕ} (x : ℝ) (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) : Measurable (rankTwoFiniteRelativeGridDensity x t) := by
  have m (j : Fin (k+1)) : Measurable (fun y : Fin (k+1) → ℝ ↦ (x,y j)) :=
    measurable_const.prodMk (measurable_pi_apply j)
  unfold rankTwoFiniteRelativeGridDensity
  apply ((measurable_oyRankTwoRelativeHTransition h0).comp (m 0)).mul
  refine Finset.measurable_fun_prod _ fun j _ ↦ ?_
  have hΔ : 0 < t j.succ-t j.castSucc := tsub_pos_of_lt (ht Fin.castSucc_lt_succ)
  have m' : Measurable (fun y : Fin (k+1) → ℝ ↦ (y j.castSucc,y j.succ)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  change Measurable ((fun z : ℝ × ℝ ↦ oyRankTwoRelativeHTransition (t j.succ-t j.castSucc) z.1 z.2) ∘
    fun y : Fin (k+1) → ℝ ↦ (y j.castSucc,y j.succ))
  exact (measurable_oyRankTwoRelativeHTransition hΔ).comp m'

private theorem rankTwoFiniteTodaGridDensity_eq {k : ℕ} (c x : ℝ) (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) (z : Fin (k+1) → Fin 2 → ℝ) :
    let C (j : Fin (k+1)) := brownianTodaRankTwoCenter (z j)
    let X (j : Fin (k+1)) := brownianTodaRankTwoRelative (z j)
    brownianTodaHGridDensity oyTodaHamiltonian oyTodaWhittakerGroundState
      (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) (oyRankTwoRow c x))
        (fun j ↦ (t j:ℝ)) z =
      (2:ℝ)⁻¹^(k+1) * (rankTwoFiniteCenterGridDensity c t C * rankTwoFiniteRelativeGridDensity x t X) := by
  intro C X
  have hG : oyTodaWhittakerGroundState (n := 1) = oyRankTwoTodaGroundState :=
    funext fun w ↦ (oyRankTwoTodaGroundState_eq_whittaker w).symm
  have hc : brownianTodaRankTwoCenter (oyRankTwoRow c x) = c :=
    congrArg Prod.fst (oyRankTwoRowEquiv.symm_apply_apply (c,x))
  have hx : brownianTodaRankTwoRelative (oyRankTwoRow c x) = x :=
    congrArg Prod.snd (oyRankTwoRowEquiv.symm_apply_apply (c,x))
  have hΔ (j : Fin k) : ((t j.succ:ℝ)-(t j.castSucc:ℝ)).toNNReal = t j.succ-t j.castSucc := by
    have h : t j.castSucc ≤ t j.succ := (ht Fin.castSucc_lt_succ).le
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h)),NNReal.coe_sub h]
  have hPos (j : Fin k) : 0 < t j.succ-t j.castSucc := tsub_pos_of_lt (ht Fin.castSucc_lt_succ)
  have hStep (j : Fin k) := brownianTodaHTransition_rankTwo_eq (hPos j) (z j.castSucc) (z j.succ)
  unfold brownianTodaHGridDensity rankTwoFiniteCenterGridDensity rankTwoFiniteRelativeGridDensity
  rw [hG,brownianTodaHTransition_rankTwo_eq h0,hc,hx]
  simp_rw [hΔ,hStep,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change (heatKernel (t 0/2) (C 0-c)*oyRankTwoRelativeHTransition (t 0) x (X 0)*(2:ℝ)⁻¹) *
    ((∏ j : Fin k, heatKernel ((t j.succ-t j.castSucc)/2) (C j.succ-C j.castSucc)) *
      (∏ j : Fin k, oyRankTwoRelativeHTransition (t j.succ-t j.castSucc) (X j.castSucc) (X j.succ))*2⁻¹^k) = _
  rw [pow_succ]
  ring_nf

private theorem oyRankTwoFinitePathKernel_pins_zero (c x : ℝ) :
    ∀ᵐ w ∂oyRankTwoFinitePathKernel (oyRankTwoRow c x), ∀ i, w i 0 = oyRankTwoRow c x i := by
  rw [oyRankTwoFinitePathKernel_eq_relative_drivers]
  let Ω := C(ℝ≥0,ℝ)
  let G (p : Ω × ℝ × Ω) := oyRankTwoFinitePaths c x p.2.1 p.1 p.2.2
  have mG : Measurable G := measurable_oyRankTwoFinitePaths.comp
    ((measurable_const.prodMk (measurable_const.prodMk measurable_snd.fst)).prodMk
      (measurable_fst.prodMk measurable_snd.snd))
  have mSet : MeasurableSet {w : Fin 2 → C(ℝ,ℝ) | ∀ i, w i 0 = oyRankTwoRow c x i} := by
    rw [show {w : Fin 2 → C(ℝ,ℝ) | ∀ i, w i 0 = oyRankTwoRow c x i} =
        (⋂ i : Fin 2, {w : Fin 2 → C(ℝ,ℝ) | w i 0 = oyRankTwoRow c x i}) from by ext w; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
      ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply i)) measurable_const
  change ∀ᵐ w ∂(brownianPathLaw.prod ((oyRankTwoHiddenKernel x).prod brownianPathLaw)).map G,
    ∀ i, w i 0 = oyRankTwoRow c x i
  apply (ae_map_iff mG.aemeasurable mSet).2
  let _ := isMarkovKernel_oyRankTwoHiddenKernel
  have m₁ : Measurable (fun p : Ω × ℝ × Ω ↦ p.1 0) :=
    (ContinuousMap.measurable_eval _).comp measurable_fst
  have m₂ : Measurable (fun p : Ω × ℝ × Ω ↦ p.2.2 0) :=
    (ContinuousMap.measurable_eval _).comp measurable_snd.snd
  have hZero : ∀ᵐ p : Ω × ℝ × Ω ∂brownianPathLaw.prod ((oyRankTwoHiddenKernel x).prod brownianPathLaw),
      p.1 0 = 0 ∧ p.2.2 0 = 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((measurableSet_eq_fun m₁ measurable_const).inter (measurableSet_eq_fun m₂ measurable_const))).2
    filter_upwards [isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero] with p hp
    have hq : ∀ᵐ q : ℝ × Ω ∂(oyRankTwoHiddenKernel x).prod brownianPathLaw, q.2 0 = 0 := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        ((ContinuousMap.measurable_eval _).comp (measurable_snd : Measurable (Prod.snd : ℝ × Ω → Ω)))
        measurable_const)).2
      exact ae_of_all _ fun _ ↦ isBrownianReal_eval_brownianPathLaw.eval_zero_ae_eq_zero
    filter_upwards [hq] with q hq
    exact ⟨hp,hq⟩
  filter_upwards [hZero] with p hp i
  change oyRankTwoRow (c+(Real.sqrt 2)⁻¹*p.1 (0:ℝ).toNNReal)
    (oyRankTwoCarrierStep (0:ℝ).toNNReal x p.2.1 p.2.2).1 i = _
  simp only [Real.toNNReal_zero,hp.1,mul_zero,add_zero]
  have hX : (oyRankTwoCarrierStep 0 x p.2.1 p.2.2).1 = x := by
    unfold oyRankTwoCarrierStep
    simp only [NNReal.coe_zero,intervalIntegral.integral_same,add_zero,Real.log_exp,Real.toNNReal_zero,
      hp.2,zero_div,add_sub_cancel_right]
  rw [hX]

private theorem map_oyRankTwoFiniteTodaGrid {k : ℕ} (c x : ℝ) (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) :
    (oyRankTwoFinitePathKernel (oyRankTwoRow c x)).map (fun w j i ↦ w i (t j)) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (brownianTodaHGridDensity
        oyTodaHamiltonian oyTodaWhittakerGroundState
          (brownianTodaHTransition oyTodaHamiltonian oyTodaWhittakerGroundState (t 0) (oyRankTwoRow c x))
          (fun j ↦ (t j:ℝ)) z)) := by
  let Ω := C(ℝ≥0,ℝ)
  let P := brownianPathLaw
  let V := oyRankTwoFiniteRelativeDriverLaw x
  let G (p : Ω × ℝ × Ω) := oyRankTwoFinitePaths c x p.2.1 p.1 p.2.2
  let E := oyRankTwoGridEquiv (k+1)
  let F (p : Ω) (j : Fin (k+1)) := c+(Real.sqrt 2)⁻¹*p (t j)
  let A (p : ℝ × Ω) (j : Fin (k+1)) := oyRankTwoFiniteRelativeState x (t j) p
  let C (z : Fin (k+1) → ℝ) := ENNReal.ofReal (rankTwoFiniteCenterGridDensity c t z)
  let X (z : Fin (k+1) → ℝ) := ENNReal.ofReal (rankTwoFiniteRelativeGridDensity x t z)
  let W (z : Fin (k+1) → Fin 2 → ℝ) := C (E.symm z).1*X (E.symm z).2
  have mG : Measurable G := measurable_oyRankTwoFinitePaths.comp
    ((measurable_const.prodMk (measurable_const.prodMk measurable_snd.fst)).prodMk
      (measurable_fst.prodMk measurable_snd.snd))
  have mF : Measurable F := Measurable.of_eval fun _ ↦
    ((ContinuousMap.measurable_eval _).const_mul _).const_add _
  have mA : Measurable A := Measurable.of_eval fun _ ↦ measurable_oyRankTwoFiniteRelativeState _ _
  have mC : Measurable C := (measurable_rankTwoFiniteCenterGridDensity c t).ennreal_ofReal
  have mX : Measurable X := (measurable_rankTwoFiniteRelativeGridDensity x t h0 ht).ennreal_ofReal
  have mW : Measurable W := (mC.comp E.symm.measurable.fst).mul (mX.comp E.symm.measurable.snd)
  let L (w : Fin 2 → C(ℝ,ℝ)) (j : Fin (k+1)) (i : Fin 2) := w i (t j)
  have mL : Measurable L := Measurable.of_eval fun _ ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hRead : L ∘ G = E ∘ Prod.map F A := by
    funext p j i
    change L (G p) j i = E (F p.1,A p.2) j i
    rw [show E (F p.1,A p.2) j = _ from oyRankTwoGridEquiv_apply _ _ _]
    change oyRankTwoRow (c+(Real.sqrt 2)⁻¹*p.1 ((t j:ℝ).toNNReal))
      (oyRankTwoCarrierStep ((t j:ℝ).toNNReal) x p.2.1 p.2.2).1 i = _
    rw [Real.toNNReal_coe]
    rfl
  have hMap : ((volume : Measure (Fin (k+1) → ℝ)).prod volume).map E =
      ((2:ℝ≥0∞)⁻¹)^(k+1) • volume := map_oyRankTwoGridEquiv_volume (k+1)
  let _ : IsProbabilityMeasure V := isProbabilityMeasure_oyRankTwoFiniteRelativeDriverLaw x
  change (oyRankTwoFinitePathKernel (oyRankTwoRow c x)).map L = _
  rw [oyRankTwoFinitePathKernel_eq_relative_drivers,Measure.map_map mL mG,hRead]
  change (P.prod V).map (E ∘ Prod.map F A) = _
  rw [←Measure.map_map E.measurable (mF.prodMap mA),←Measure.map_prod_map _ _ mF mA,
    show P.map F = volume.withDensity C from map_oyRankTwoFiniteCenterGrid_eq_density c t h0 ht,
    show V.map A = volume.withDensity X from map_oyRankTwoFiniteRelativeGrid_eq_density x t h0 ht,
    prod_withDensity mC mX,map_withDensity_comp_eq E.measurable hMap mW (fun z ↦ by simp [W]),
    withDensity_smul_measure,←withDensity_smul _ mW]
  congr 1
  funext z
  rw [rankTwoFiniteTodaGridDensity_eq c x t h0 ht]
  have hTwo : ENNReal.ofReal ((2:ℝ)⁻¹) = (2:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  simp only [W,C,X,E,oyRankTwoGridEquiv_symm_apply,Pi.smul_apply]
  have hc : 0 ≤ rankTwoFiniteCenterGridDensity c t (fun j ↦ brownianTodaRankTwoCenter (z j)) :=
    mul_nonneg (heatKernel_nonneg _ _) (Finset.prod_nonneg fun _ _ ↦ heatKernel_nonneg _ _)
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2⁻¹^(k+1)),ENNReal.ofReal_pow (by norm_num),hTwo,
    ENNReal.ofReal_mul hc]
  rfl

/-- The explicit finite-start two-line kernel is a Toda path kernel
with the Whittaker Doob transform at every finite initial row. -/
theorem oyRankTwoFiniteStartTodaLaw : OYFiniteStartTodaLaw 1 oyRankTwoFinitePathKernel := by
  intro z
  let c := brownianTodaRankTwoCenter z
  let x := brownianTodaRankTwoRelative z
  have hz : oyRankTwoRow c x = z := oyRankTwoRowEquiv.apply_symm_apply z
  rw [←hz]
  exact ⟨oyRankTwoFinitePathKernel_pins_zero c x,fun _ ↦ map_oyRankTwoFiniteTodaGrid c x⟩

end HalfSpaceKPZ.Polymer
