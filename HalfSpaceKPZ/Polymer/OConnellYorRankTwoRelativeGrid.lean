module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoRelativeEntrance
import HalfSpaceKPZ.Probability.PathProductLaws
import HalfSpaceKPZ.Probability.ConsecutiveGridSplit
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Positive-time grid densities of the actual relative rank-two process -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The scalar half-gap observations at the indicated positive times. -/
@[expose] def oyRankTwoRelativeGridEval {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (p : C(ℝ≥0,ℝ)) (j : Fin (k+1)) : ℝ := oyRankTwoRelativeState (t j) p

theorem measurable_oyRankTwoRelativeGridEval {k : ℕ} (t : Fin (k+1) → ℝ≥0) :
    Measurable (oyRankTwoRelativeGridEval t) :=
  Measurable.of_eval fun j ↦ measurable_oyRankTwoRelativeState (t j)

@[expose] def oyRankTwoRelativeGridDensity {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (y : Fin (k+1) → ℝ) : ℝ :=
  oyRankTwoRelativeEntranceDensity (t 0) (y 0) *
    ∏ j : Fin k, oyRankTwoRelativeHTransition (t j.succ-t j.castSucc) (y j.castSucc) (y j.succ)

theorem oyRankTwoRelativeHTransition_nonneg (T : ℝ≥0) (x y : ℝ) :
    0 ≤ oyRankTwoRelativeHTransition T x y :=
  div_nonneg (mul_nonneg (mul_nonneg (heatKernel_nonneg _ _)
    (integral_nonneg fun _ ↦ (Real.exp_pos _).le)) (oyRankTwoHiddenGroundState_pos y).le)
    (oyRankTwoHiddenGroundState_pos x).le

theorem measurable_oyRankTwoRelativeGridDensity {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) : Measurable (oyRankTwoRelativeGridDensity t) := by
  unfold oyRankTwoRelativeGridDensity
  have m0 : Measurable (fun y : Fin (k+1) → ℝ ↦ y 0) := measurable_pi_apply 0
  apply ((measurable_oyRankTwoRelativeEntranceDensity h0).comp m0).mul
  refine Finset.measurable_fun_prod _ fun j _ ↦ ?_
  have hΔ : 0 < t j.succ-t j.castSucc := tsub_pos_of_lt (ht Fin.castSucc_lt_succ)
  have m : Measurable (fun y : Fin (k+1) → ℝ ↦ (y j.castSucc,y j.succ)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  change Measurable ((fun z : ℝ × ℝ ↦ oyRankTwoRelativeHTransition (t j.succ-t j.castSucc) z.1 z.2) ∘
    fun y : Fin (k+1) → ℝ ↦ (y j.castSucc,y j.succ))
  exact (measurable_oyRankTwoRelativeHTransition hΔ).comp m

/-- Appending an observation uses the kernel at the last observed half-gap,
even after the full history has been projected to finitely many times. -/
theorem map_oyRankTwoRelativeGrid_next {k : ℕ} (t : Fin (k+1) → ℝ≥0) (h0 : 0 < t 0)
    (ht : Monotone t) {U : ℝ≥0} (hU : 0 < U) :
    brownianPathLaw.map (fun p ↦ (oyRankTwoRelativeGridEval t p,
      oyRankTwoRelativeState (t (Fin.last k)+U) p)) =
      (brownianPathLaw.map (oyRankTwoRelativeGridEval t)).compProd
        ((oyRankTwoRelativeTodaKernel U).comap (fun y ↦ y (Fin.last k)) (measurable_pi_apply _)) := by
  let T := t (Fin.last k)
  let K := oyRankTwoRelativeTodaKernel U
  have hT : 0 < T := h0.trans_le (ht (Fin.zero_le _))
  let V := oyRankTwoCarrierHistory (T:ℝ)
  let s (j : Fin (k+1)) : Ioc (0:ℝ) (T:ℝ) :=
    ⟨t j, NNReal.coe_pos.mpr (h0.trans_le (ht (Fin.zero_le _))), NNReal.coe_le_coe.mpr (ht (Fin.le_last j))⟩
  let f (v : Ioc (0:ℝ) (T:ℝ) → ℝ) (j : Fin (k+1)) := v (s j)
  let e (v : Ioc (0:ℝ) (T:ℝ) → ℝ) := v ⟨T,show (0:ℝ) < T from hT,le_rfl⟩
  let E (y : Fin (k+1) → ℝ) := y (Fin.last k)
  have mV : Measurable V :=
    (measurable_matsumotoYorVisiblePast (T:ℝ)).comp measurable_matsumotoYorHalfPath
  have mf : Measurable f := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mE : Measurable E := measurable_pi_apply _
  have hEval : f ∘ V = oyRankTwoRelativeGridEval t := by
    funext p j
    change V p (s j) = oyRankTwoRelativeState (t j) p
    simpa only [V,s,Real.toNNReal_coe] using oyRankTwoCarrierHistory_apply p (s j)
  let D := K.comap E mE
  let _ : IsMarkovKernel K := isMarkovKernel_oyRankTwoRelativeTodaKernel hU
  let _ : IsMarkovKernel D := inferInstance
  have hD : D.comap f mf = K.comap e (measurable_pi_apply _) := by
    ext1 v
    rw [Kernel.comap_apply,Kernel.comap_apply,Kernel.comap_apply]
  have h := congrArg (Measure.map (Prod.map f (id : ℝ → ℝ)))
    (map_oyRankTwoCarrierHistory_next_toda hT hU)
  change (brownianPathLaw.map (fun p ↦ (V p,oyRankTwoRelativeState (T+U) p))).map
      (Prod.map f id) = ((brownianPathLaw.map V).compProd (K.comap e (measurable_pi_apply _))).map
      (Prod.map f id) at h
  rw [←hD,map_compProd_comap_history _ _ _ mf,Measure.map_map mf mV,hEval,
    Measure.map_map (mf.prodMap measurable_id) (mV.prodMk (measurable_oyRankTwoRelativeState _))] at h
  simpa only [Function.comp_def,Prod.map_apply,id_eq,show ∀ p, f (V p) = _ from congrFun hEval] using h

private def oyRankTwoGridLastEquiv (k : ℕ) : (Fin (k+2) → ℝ) ≃ᵐ ((Fin (k+1) → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+2) ↦ ℝ) (Fin.last (k+1))).trans
    MeasurableEquiv.prodComm

private theorem oyRankTwoGridLastEquiv_apply (k : ℕ) (y : Fin (k+2) → ℝ) :
    oyRankTwoGridLastEquiv k y = (fun j ↦ y j.castSucc,y (Fin.last (k+1))) := by
  apply Prod.ext
  · funext j
    simp [oyRankTwoGridLastEquiv,MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  · simp [oyRankTwoGridLastEquiv,MeasurableEquiv.piFinSuccAbove_apply]
    rfl

private theorem volume_preserving_oyRankTwoGridLastEquiv (k : ℕ) :
    MeasurePreserving (oyRankTwoGridLastEquiv k) volume (volume.prod volume) := by
  unfold oyRankTwoGridLastEquiv
  exact Measure.measurePreserving_swap.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+2) ↦ ℝ) (Fin.last (k+1)))

private def rankTwoTodaGridDensity {k : ℕ} (α : ℝ≥0 → ℝ → ℝ)
    (t : Fin (k+1) → ℝ≥0) (y : Fin (k+1) → ℝ) : ℝ :=
  α (t 0) (y 0) *
    ∏ j : Fin k, oyRankTwoRelativeHTransition (t j.succ-t j.castSucc) (y j.castSucc) (y j.succ)

private theorem rankTwoTodaGridDensity_nonneg {k : ℕ} {α : ℝ≥0 → ℝ → ℝ}
    (hα : ∀ T y, 0 ≤ α T y) (t : Fin (k+1) → ℝ≥0) (y : Fin (k+1) → ℝ) :
    0 ≤ rankTwoTodaGridDensity α t y :=
  mul_nonneg (hα _ _) (Finset.prod_nonneg fun _ _ ↦ oyRankTwoRelativeHTransition_nonneg _ _ _)

private theorem measurable_rankTwoTodaGridDensity {k : ℕ} {α : ℝ≥0 → ℝ → ℝ}
    (mα : ∀ {T}, 0 < T → Measurable (α T)) (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) : Measurable (rankTwoTodaGridDensity α t) := by
  unfold rankTwoTodaGridDensity
  have m0 : Measurable (fun y : Fin (k+1) → ℝ ↦ y 0) := measurable_pi_apply 0
  apply ((mα h0).comp m0).mul
  refine Finset.measurable_fun_prod _ fun j _ ↦ ?_
  have hΔ : 0 < t j.succ-t j.castSucc := tsub_pos_of_lt (ht Fin.castSucc_lt_succ)
  have m : Measurable (fun y : Fin (k+1) → ℝ ↦ (y j.castSucc,y j.succ)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  change Measurable ((fun z : ℝ × ℝ ↦ oyRankTwoRelativeHTransition (t j.succ-t j.castSucc) z.1 z.2) ∘
    fun y : Fin (k+1) → ℝ ↦ (y j.castSucc,y j.succ))
  exact (measurable_oyRankTwoRelativeHTransition hΔ).comp m

private theorem map_rankTwoTodaGrid_single {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (mX : ∀ T, Measurable (X T))
    (α : ℝ≥0 → ℝ → ℝ) (mα : ∀ {T}, 0 < T → Measurable (α T))
    (hα : ∀ {T}, 0 < T → μ.map (X T) = volume.withDensity (fun x ↦ ENNReal.ofReal (α T x)))
    (t : Fin 1 → ℝ≥0) (h0 : 0 < t 0) :
    μ.map (fun p i ↦ X (t i) p) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (rankTwoTodaGridDensity α t y)) := by
  let E := (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hE : MeasurePreserving E volume volume := measurePreserving_funUnique volume (Fin 1)
  have he : E ∘ (fun p i ↦ X (t i) p) = X (t 0) := rfl
  have m := (measurable_rankTwoTodaGridDensity mα t h0 (Subsingleton.strictMono t)).ennreal_ofReal
  apply E.measurableEmbedding.map_injective
  have mObs : Measurable (fun p i ↦ X (t i) p) := Measurable.of_eval fun i ↦ mX (t i)
  rw [Measure.map_map E.measurable mObs,he,hα h0,map_withDensity_eq_of_measurePreserving_equiv E _ _ hE _ m]
  congr 1
  funext y
  simp [rankTwoTodaGridDensity,E]

/-- An entrance density and a last-state relative Toda transition
determine all finite positive-time densities of a carrier. -/
theorem map_rankTwoTodaGrid_eq_density_of_next {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (mX : ∀ T, Measurable (X T))
    (α : ℝ≥0 → ℝ → ℝ) (mα : ∀ {T}, 0 < T → Measurable (α T)) (hα : ∀ T y, 0 ≤ α T y)
    (hStart : ∀ {T}, 0 < T → μ.map (X T) = volume.withDensity (fun x ↦ ENNReal.ofReal (α T x)))
    (hNext : ∀ {k : ℕ} (t : Fin (k+1) → ℝ≥0), 0 < t 0 → Monotone t →
      ∀ {U : ℝ≥0}, 0 < U →
        μ.map (fun p ↦ ((fun j ↦ X (t j) p),X (t (Fin.last k)+U) p)) =
          (μ.map (fun p j ↦ X (t j) p)).compProd
            ((oyRankTwoRelativeTodaKernel U).comap (fun y ↦ y (Fin.last k)) (measurable_pi_apply _)))
    {k : ℕ} (t : Fin (k+1) → ℝ≥0) (h0 : 0 < t 0) (ht : StrictMono t) :
    μ.map (fun p j ↦ X (t j) p) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (α (t 0) (y 0)*∏ j : Fin k, oyRankTwoRelativeHTransition (t j.succ-t j.castSucc) (y j.castSucc) (y j.succ))) := by
  change μ.map (fun p j ↦ X (t j) p) = volume.withDensity (fun y ↦ ENNReal.ofReal (rankTwoTodaGridDensity α t y))
  induction k with
  | zero => exact map_rankTwoTodaGrid_single μ X mX α mα hStart t h0
  | succ k ih =>
    let s : Fin (k+1) → ℝ≥0 := fun i ↦ t i.castSucc
    let U := t (Fin.last (k+1)) - s (Fin.last k)
    let E := oyRankTwoGridLastEquiv k
    let D (z : Fin (k+1) → ℝ) := ENNReal.ofReal (rankTwoTodaGridDensity α s z)
    let G (z : (Fin (k+1) → ℝ) × ℝ) :=
      ENNReal.ofReal (oyRankTwoRelativeHTransition U (z.1 (Fin.last k)) z.2)
    have hs : StrictMono s := ht.comp Fin.strictMono_castSucc
    have hSU : s (Fin.last k) < t (Fin.last (k+1)) := ht (Fin.castSucc_lt_last _)
    have hU : 0 < U := tsub_pos_of_lt hSU
    have hsum : s (Fin.last k) + U = t (Fin.last (k+1)) := add_tsub_cancel_of_le hSU.le
    have mD : Measurable D := (measurable_rankTwoTodaGridDensity mα s h0 hs).ennreal_ofReal
    have mObs : Measurable (fun z : (Fin (k+1) → ℝ) × ℝ ↦ (z.1 (Fin.last k),z.2)) :=
      (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
    have mG : Measurable G := ((measurable_oyRankTwoRelativeHTransition hU).comp mObs).ennreal_ofReal
    have hE := volume_preserving_oyRankTwoGridLastEquiv k
    have hEval : E ∘ (fun p j ↦ X (t j) p) = fun p ↦ ((fun j ↦ X (s j) p),
        X (s (Fin.last k)+U) p) := by
      funext p
      change E ((fun j ↦ X (t j) p)) = _
      rw [show E ((fun j ↦ X (t j) p)) = _ from oyRankTwoGridLastEquiv_apply k _]
      rw [hsum]
    let K := (oyRankTwoRelativeTodaKernel U).comap (fun y : Fin (k+1) → ℝ ↦ y (Fin.last k))
      (measurable_pi_apply _)
    let B := Kernel.const (Fin (k+1) → ℝ) (volume : Measure ℝ)
    have hK : K = B.withDensity (Function.curry G) := by
      ext1 z
      rw [show K z = _ from Kernel.comap_apply _ _ _,oyRankTwoRelativeTodaKernel_apply hU,
        Kernel.withDensity_apply _ mG,Kernel.const_apply]
      rfl
    let _ := isMarkovKernel_oyRankTwoRelativeTodaKernel hU
    let _ : IsMarkovKernel K := inferInstance
    let _ : IsMarkovKernel (B.withDensity (Function.curry G)) := hK ▸ inferInstanceAs (IsMarkovKernel K)
    have mFull := (measurable_rankTwoTodaGridDensity mα t h0 ht).ennreal_ofReal
    have mObs : Measurable (fun p j ↦ X (t j) p) := Measurable.of_eval fun j ↦ mX (t j)
    apply E.measurableEmbedding.map_injective
    rw [Measure.map_map E.measurable (mObs),hEval,
      hNext s h0 hs.monotone hU,ih s h0 hs]
    change (volume.withDensity D).compProd K = _
    rw [hK,Measure.withDensity_compProd_withDensity mD mG,
      show volume.compProd B = volume.prod volume from Measure.compProd_const,
      map_withDensity_eq_of_measurePreserving_equiv E _ _ hE _ mFull]
    congr 1
    funext z
    let y := E.symm z
    have he : E y = z := E.apply_symm_apply z
    have hz₁ (i : Fin (k+1)) : z.1 i = y i.castSucc :=
      congrFun (congrArg Prod.fst (he.symm.trans (oyRankTwoGridLastEquiv_apply k y))) i
    have hz₂ : z.2 = y (Fin.last (k+1)) :=
      congrArg Prod.snd (he.symm.trans (oyRankTwoGridLastEquiv_apply k y))
    change D z.1 * G z = ENNReal.ofReal (rankTwoTodaGridDensity α t y)
    rw [←ENNReal.ofReal_mul (rankTwoTodaGridDensity_nonneg hα s z.1)]
    congr 1
    unfold rankTwoTodaGridDensity
    rw [Fin.prod_univ_castSucc]
    simp only [s,U,hz₁,hz₂,Fin.castSucc_zero,Fin.succ_last,Fin.castSucc_succ,mul_assoc]

/-- The relative half-gap finite-dimensional law, using the actual
entrance observation and the exact Toda ground-state transitions. -/
theorem map_oyRankTwoRelativeGrid_eq_density {k : ℕ} (t : Fin (k+1) → ℝ≥0)
    (h0 : 0 < t 0) (ht : StrictMono t) :
    brownianPathLaw.map (oyRankTwoRelativeGridEval t) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (oyRankTwoRelativeGridDensity t y)) :=
  map_rankTwoTodaGrid_eq_density_of_next brownianPathLaw oyRankTwoRelativeState
    measurable_oyRankTwoRelativeState oyRankTwoRelativeEntranceDensity
    (fun h ↦ measurable_oyRankTwoRelativeEntranceDensity h) oyRankTwoRelativeEntranceDensity_nonneg
    (fun h ↦ map_oyRankTwoRelativeState_eq_entranceDensity h)
    (fun t h0 ht _ hU ↦ map_oyRankTwoRelativeGrid_next t h0 ht hU) t h0 ht

end HalfSpaceKPZ.Polymer
