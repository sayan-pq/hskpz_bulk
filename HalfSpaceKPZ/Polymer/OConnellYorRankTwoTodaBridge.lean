module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoRelativeGrid
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoCenterGrid
public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoGridCoordinates
public import HalfSpaceKPZ.Polymer.OConnellYorTodaDynamics
import HalfSpaceKPZ.Probability.BrownianSoftBridgeDilation

/-! # The actual two-line OY Toda dynamics and pinned bridge law -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The rank-two ground state is the normalized-link mass at the half-gap. -/
@[expose] def oyRankTwoTodaGroundState (z : Fin 2 → ℝ) : ℝ :=
  oyRankTwoHiddenGroundState (brownianTodaRankTwoRelative z)

private theorem measurable_brownianTodaRankTwoCenter :
    Measurable brownianTodaRankTwoCenter :=
  ((measurable_pi_apply 0).add (measurable_pi_apply 1)).div_const 2

private theorem measurable_brownianTodaRankTwoRelative :
    Measurable brownianTodaRankTwoRelative :=
  ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).div_const 2

theorem measurable_oyRankTwoTodaGroundState : Measurable oyRankTwoTodaGroundState :=
  measurable_oyRankTwoHiddenGroundState.comp measurable_brownianTodaRankTwoRelative

theorem oyRankTwoTodaGroundState_pos (z : Fin 2 → ℝ) : 0 < oyRankTwoTodaGroundState z :=
  oyRankTwoHiddenGroundState_pos _

/-- The first positive-time observation has density combining the
independent centre with the one-time entrance half-gap. -/
@[expose] def oyRankTwoTodaEntranceDensity (s : ℝ) : (Fin 2 → ℝ) → ℝ :=
  if 0 < s then fun z ↦ heatKernel (s.toNNReal/2) (brownianTodaRankTwoCenter z) *
    oyRankTwoRelativeEntranceDensity s.toNNReal (brownianTodaRankTwoRelative z)/2 else fun _ ↦ 0

theorem measurable_oyRankTwoTodaEntranceDensity (s : ℝ) : Measurable (oyRankTwoTodaEntranceDensity s) := by
  unfold oyRankTwoTodaEntranceDensity
  split_ifs with hs
  · exact (((continuous_heatKernel _).measurable.comp measurable_brownianTodaRankTwoCenter).mul
      ((measurable_oyRankTwoRelativeEntranceDensity (Real.toNNReal_pos.mpr hs)).comp
        measurable_brownianTodaRankTwoRelative)).div_const _
  · exact measurable_const

theorem oyRankTwoTodaEntranceDensity_nonneg (s : ℝ) (z : Fin 2 → ℝ) :
    0 ≤ oyRankTwoTodaEntranceDensity s z := by
  unfold oyRankTwoTodaEntranceDensity
  split_ifs
  · exact div_nonneg (mul_nonneg (heatKernel_nonneg _ _) (oyRankTwoRelativeEntranceDensity_nonneg _ _))
      (by norm_num)
  · exact le_rfl

theorem brownianTodaHTransition_rankTwo_eq {T : ℝ≥0} (hT : 0 < T) (x y : Fin 2 → ℝ) :
    brownianTodaHTransition oyTodaHamiltonian oyRankTwoTodaGroundState T x y =
      heatKernel (T/2) (brownianTodaRankTwoCenter y-brownianTodaRankTwoCenter x) *
        oyRankTwoRelativeHTransition T (brownianTodaRankTwoRelative x) (brownianTodaRankTwoRelative y)/2 := by
  rw [brownianTodaHTransition,brownianTodaTransitionDensity_rankTwo_eq_center_relative hT]
  unfold oyRankTwoTodaGroundState oyRankTwoRelativeHTransition
  ring

private theorem rankTwo_gridDensity_eq {k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ)) (ht : StrictMono t)
    (z : Fin (k+1) → Fin 2 → ℝ) :
    let S (j : Fin (k+1)) := (t j).val.toNNReal
    let c (j : Fin (k+1)) := brownianTodaRankTwoCenter (z j)
    let x (j : Fin (k+1)) := brownianTodaRankTwoRelative (z j)
    brownianTodaHGridDensity oyTodaHamiltonian oyRankTwoTodaGroundState
      (oyRankTwoTodaEntranceDensity (t 0).val) (fun j ↦ (t j).val) z =
      (2:ℝ)⁻¹^(k+1) * (oyRankTwoCenterGridDensity S c * oyRankTwoRelativeGridDensity S x) := by
  intro S c x
  have hS (j : Fin k) : ((t j.succ).val-(t j.castSucc).val).toNNReal = S j.succ-S j.castSucc := by
    have h : (t j.castSucc).val < (t j.succ).val := ht Fin.castSucc_lt_succ
    apply NNReal.eq
    simp only [S,NNReal.coe_sub (Real.toNNReal_mono h.le),Real.coe_toNNReal _
      ((t _).property.le),Real.coe_toNNReal _ (sub_nonneg.mpr h.le)]
  have hPos (j : Fin k) : 0 < S j.succ-S j.castSucc := by
    rw [←hS]
    exact Real.toNNReal_pos.mpr (sub_pos.mpr (ht Fin.castSucc_lt_succ))
  have hStep (j : Fin k) := brownianTodaHTransition_rankTwo_eq (hPos j) (z j.castSucc) (z j.succ)
  unfold brownianTodaHGridDensity oyRankTwoCenterGridDensity oyRankTwoRelativeGridDensity
  simp_rw [hS,hStep]
  have hFirst : oyRankTwoTodaEntranceDensity (t 0).val (z 0) =
      heatKernel (S 0/2) (c 0)*oyRankTwoRelativeEntranceDensity (S 0) (x 0)/2 := by
    unfold oyRankTwoTodaEntranceDensity
    split_ifs with h
    · rfl
    · exact (h (t 0).property).elim
  rw [hFirst]
  change (heatKernel (S 0/2) (c 0)*oyRankTwoRelativeEntranceDensity (S 0) (x 0)/2) *
    (∏ j : Fin k, heatKernel ((S j.succ-S j.castSucc)/2) (c j.succ-c j.castSucc) *
      oyRankTwoRelativeHTransition (S j.succ-S j.castSucc) (x j.castSucc) (x j.succ)/2) = _
  simp_rw [div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

private theorem map_actual_rankTwo_grid_coordinates {k : ℕ} (t : Fin (k+1) → Ioi (0:ℝ)) :
    let S (j : Fin (k+1)) := (t j).val.toNNReal
    (oyRankedPathLaw 1 1).map (oyRankedGridEval t) =
      ((brownianPathLaw.map (oyRankTwoCenterGridEval S)).prod
        (brownianPathLaw.map (oyRankTwoRelativeGridEval S))).map (oyRankTwoGridEquiv (k+1)) := by
  intro S
  let P := oyRankedPath 1 1 ∘ oyBrownianLines
  let E := oyRankTwoGridEquiv (k+1)
  let F := Prod.map (oyRankTwoCenterGridEval S) (oyRankTwoRelativeGridEval S)
  have mF : Measurable F :=
    (measurable_oyRankTwoCenterGridEval S).prodMap (measurable_oyRankTwoRelativeGridEval S)
  have mP : Measurable P := (measurable_oyRankedPath 1 1).comp
    (Measurable.of_eval fun i ↦ measurable_twoSidedBrownianPath.comp (measurable_pi_apply i))
  have mDrivers : Measurable oyRankTwoDriverPaths :=
    (measurable_normalizedBrownianCenter.prodMk measurable_normalizedBrownianDifference).comp
      ((measurable_fst.comp (measurable_pi_apply 0)).prodMk (measurable_fst.comp (measurable_pi_apply 1)))
  have hEq : oyRankedGridEval t ∘ P =ᵐ[oyBrownianLaw] E ∘ F ∘ oyRankTwoDriverPaths := by
    filter_upwards [ae_oyRankTwoCarrierEntrance_eq_coordinates,ae_oyRankTwoDriverPaths_eq_coordinates] with ω hX hC
    funext j i
    let s := S j
    have hs : 0 < s := Real.toNNReal_pos.mpr (t j).property
    have hTime : (s:ℝ) = (t j).val := Real.coe_toNNReal _ (t j).property.le
    have hCenter := (oyRankedLogPartition_rankTwo_centre_gap (oyBrownianLines ω)
      (twoSidedBrownianPath_zero _) (twoSidedBrownianPath_zero _) (t j).property).1
    have hC' := (hC s).1
    rw [hTime] at hC'
    have hHalf : matsumotoYorHalfPath (oyRankTwoDriverPaths ω).1 s =
        (oyRankTwoDriverPaths ω).1 s/Real.sqrt 2 := by
      simp only [matsumotoYorHalfPath,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    have hGap := congrArg Prod.fst (hX s hs)
    change (oyRankedLogPartition 1 1 (oyBrownianLines ω) 0 s-
      oyRankedLogPartition 1 1 (oyBrownianLines ω) 1 s)/2 =
      oyRankTwoRelativeState s (oyRankTwoDriverPaths ω).2 at hGap
    rw [hTime] at hGap
    change oyRankedLogPartition 1 1 (oyBrownianLines ω) i (t j).val =
      E (F (oyRankTwoDriverPaths ω)) j i
    rw [show E (F (oyRankTwoDriverPaths ω)) j = _ from oyRankTwoGridEquiv_apply _ _ _]
    fin_cases i
    · change oyRankedLogPartition 1 1 (oyBrownianLines ω) 0 (t j).val =
        matsumotoYorHalfPath (oyRankTwoDriverPaths ω).1 s +
          oyRankTwoRelativeState s (oyRankTwoDriverPaths ω).2
      linarith
    · change oyRankedLogPartition 1 1 (oyBrownianLines ω) 1 (t j).val =
        matsumotoYorHalfPath (oyRankTwoDriverPaths ω).1 s -
          oyRankTwoRelativeState s (oyRankTwoDriverPaths ω).2
      linarith
  change (oyBrownianLaw.map P).map (oyRankedGridEval t) = _
  rw [Measure.map_map (measurable_oyRankedGridEval t) mP,Measure.map_congr hEq,
    ←Measure.map_map E.measurable (mF.comp mDrivers),
    ←Measure.map_map mF mDrivers,map_oyBrownianLaw_rankTwoDriverPaths,
    ←Measure.map_prod_map _ _ (measurable_oyRankTwoCenterGridEval S) (measurable_oyRankTwoRelativeGridEval S)]

/-- At width two, the ranked OY process has the exact positive-time
Toda Doob-grid densities. -/
theorem actualOYRankedTodaHTransformLaw_rankTwo : ActualOYRankedTodaHTransformLawAt 1 := by
  refine ⟨oyRankTwoTodaGroundState,oyRankTwoTodaEntranceDensity,measurable_oyRankTwoTodaGroundState,
    oyRankTwoTodaGroundState_pos,measurable_oyRankTwoTodaEntranceDensity,
    oyRankTwoTodaEntranceDensity_nonneg,?_⟩
  intro k t ht
  let S (j : Fin (k+1)) := (t j).val.toNNReal
  let E := oyRankTwoGridEquiv (k+1)
  have h0 : 0 < S 0 := Real.toNNReal_pos.mpr (t 0).property
  have hS : StrictMono S := fun i j hij ↦ by
    rw [←NNReal.coe_lt_coe,Real.coe_toNNReal _ (t i).property.le,Real.coe_toNNReal _ (t j).property.le]
    exact ht hij
  let C (z : Fin (k+1) → ℝ) := ENNReal.ofReal (oyRankTwoCenterGridDensity S z)
  let X (z : Fin (k+1) → ℝ) := ENNReal.ofReal (oyRankTwoRelativeGridDensity S z)
  let W (z : Fin (k+1) → Fin 2 → ℝ) := C (E.symm z).1 * X (E.symm z).2
  have mC : Measurable C := (measurable_oyRankTwoCenterGridDensity S).ennreal_ofReal
  have mX : Measurable X := (measurable_oyRankTwoRelativeGridDensity S h0 hS).ennreal_ofReal
  have mW : Measurable W := (mC.comp E.symm.measurable.fst).mul (mX.comp E.symm.measurable.snd)
  have hMap : ((volume : Measure (Fin (k+1) → ℝ)).prod volume).map E =
      ((2:ℝ≥0∞)⁻¹)^(k+1) • volume := map_oyRankTwoGridEquiv_volume (k+1)
  rw [map_actual_rankTwo_grid_coordinates t,map_oyRankTwoCenterGrid_eq_density S h0 hS,
    map_oyRankTwoRelativeGrid_eq_density S h0 hS,prod_withDensity mC mX,
    map_withDensity_comp_eq E.measurable hMap mW (fun z ↦ by simp [W]),
    withDensity_smul_measure,←withDensity_smul _ mW]
  congr 1
  funext z
  rw [rankTwo_gridDensity_eq t ht]
  have hTwo : ENNReal.ofReal ((2:ℝ)⁻¹) = (2:ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  simp only [W,C,X,E,oyRankTwoGridEquiv_symm_apply,Pi.smul_apply]
  rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2⁻¹^(k+1)),ENNReal.ofReal_pow (by norm_num),
    hTwo,ENNReal.ofReal_mul (oyRankTwoCenterGridDensity_nonneg _ _)]
  rfl

/-- The conditional law of the actual two-line OY paths on every
compact positive-time window is the pinned Toda bridge kernel. -/
theorem actualOYRankedTodaBridgeLaw_rankTwo : ActualOYRankedTodaBridgeLawAt 1 :=
  actualOYRankedTodaBridgeLaw_at_of_hTransform 1 actualOYRankedTodaHTransformLaw_rankTwo

end HalfSpaceKPZ.Polymer
