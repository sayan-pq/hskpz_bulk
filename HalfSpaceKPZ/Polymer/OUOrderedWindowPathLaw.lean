module

public import HalfSpaceKPZ.Polymer.OUOrderedWindowKernel
public import HalfSpaceKPZ.Polymer.FiniteRankWindowInteriorGrids

/-! # Lifting ordered OU grid identities to continuous paths -/

noncomputable section

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem ae_ouOrderedBridgeReference_endpoints {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (x y : Fin n → ℝ) :
    ∀ᵐ p ∂ouOrderedBridgeReference T x y, ∀ i, p i 0 = x i ∧ p i T = y i := by
  apply ae_all_iff.mpr
  intro i
  let B := ornsteinUhlenbeckBridgePath T (x i) (y i)
  have mB : Measurable B := measurable_ornsteinUhlenbeckBridgePath T (x i) (y i)
  have he : (ouOrderedBridgeReference T x y).map (fun p ↦ p i) = brownianPathLaw.map B := by
    unfold ouOrderedBridgeReference
    rw [Measure.pi_map_eval]
    have hOne (j : Fin n) : (brownianPathLaw.map (ornsteinUhlenbeckBridgePath T (x j) (y j))) univ = 1 := by
      rw [Measure.map_apply (measurable_ornsteinUhlenbeckBridgePath _ _ _) MeasurableSet.univ]
      simp
    simp only [hOne,Finset.prod_const_one,one_smul,B]
  have mP : MeasurableSet {p : C(ℝ≥0,ℝ) | p 0 = x i ∧ p T = y i} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval T) measurable_const)
  have h : ∀ᵐ p ∂brownianPathLaw.map B, p 0 = x i ∧ p T = y i := by
    apply (ae_map_iff mB.aemeasurable mP).mpr
    exact (ornsteinUhlenbeckBridgePath_eval_zero_ae T (x i) (y i)).mono fun p hp ↦
      ⟨hp,ornsteinUhlenbeckBridgePath_eval_end hT (x i) (y i) p⟩
  rw [← he] at h
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h

theorem ae_ouOrderedBridgeWindowKernel_endpoints {n : ℕ} {T : ℝ≥0} (hT : 0 < T)
    (x y : Fin n → ℝ) (hx : StrictAnti x) (hy : StrictAnti y) :
    ∀ᵐ p ∂ouOrderedBridgeWindowKernel n hT (x,y), ∀ i, p i 0 = x i ∧ p i T = y i := by
  rw [ouOrderedBridgeWindowKernel_apply_of_strictAnti hT x y hx hy]
  exact Measure.ae_smul_measure (ae_restrict_of_ae (ae_ouOrderedBridgeReference_endpoints hT x y)) _

/-- The whole-window OU disintegration follows from grid disintegration
using strictly interior sample times and retaining both boundary slices. -/
theorem map_finiteRankOUWindow_eq_compProd_of_interiorGrids {n : ℕ} (a : ℝ) {T : ℝ≥0} (hT : 0 < T)
    (μ : Measure C(Fin n × ℝ,ℝ)) [IsFiniteMeasure μ]
    (hEnds : ∀ᵐ z ∂μ.map (finiteRankOutside n a T),
      StrictAnti (ouWindowEndpoints n a T z).1 ∧ StrictAnti (ouWindowEndpoints n a T z).2)
    (h : ∀ (S : Finset (FiniteRankOutsideTime a T)) (U : Finset (Iic T : Set ℝ≥0)),
      finiteRankOutsideLeft a T ∈ S → finiteRankOutsideRight a T ∈ S →
      (∀ t ∈ U, 0 < t.val ∧ t.val < T) →
      (μ.map (fun f ↦ (finiteRankOutside n a T f,finiteRankWindow n a T f))).map
        (finiteRankWindowGrid S U) = ((μ.map (finiteRankOutside n a T)).compProd (finiteRankOUWindowKernel n a hT)).map
        (finiteRankWindowGrid S U)) :
    μ.map (fun f ↦ (finiteRankOutside n a T f,finiteRankWindow n a T f)) =
      (μ.map (finiteRankOutside n a T)).compProd (finiteRankOUWindowKernel n a hT) := by
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  have mPinned : MeasurableSet {p : FiniteRankOutside n a T × FiniteRankWindow n T | FiniteRankWindowPinned p} := by
    have mL (i : Fin n) : MeasurableSet {p : FiniteRankOutside n a T × FiniteRankWindow n T |
        p.2 (i,finiteRankWindowLeft T) = p.1 (i,finiteRankOutsideLeft a T)} :=
      measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp measurable_snd)
        ((ContinuousMap.measurable_eval _).comp measurable_fst)
    have mR (i : Fin n) : MeasurableSet {p : FiniteRankOutside n a T × FiniteRankWindow n T |
        p.2 (i,finiteRankWindowRight T) = p.1 (i,finiteRankOutsideRight a T)} :=
      measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp measurable_snd)
        ((ContinuousMap.measurable_eval _).comp measurable_fst)
    convert (MeasurableSet.iInter mL).inter (MeasurableSet.iInter mR) using 1
    ext p
    simp only [FiniteRankWindowPinned,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  apply measure_eq_of_map_finiteRankInteriorGrid_eq _ _ h
  · apply (ae_map_iff ((measurable_finiteRankOutside n a T).prodMk
        (measurable_finiteRankWindow n a T)).aemeasurable mPinned).mpr
    exact ae_of_all _ (finiteRankWindowPinned_readout a T)
  · apply Measure.ae_compProd_of_ae_ae mPinned
    filter_upwards [hEnds] with z hz
    rw [finiteRankOUWindowKernel_apply]
    have mP : MeasurableSet {p : FiniteRankWindow n T | FiniteRankWindowPinned (z,p)} :=
      mPinned.preimage measurable_prodMk_left
    apply (ae_map_iff (measurable_compactOUWindow n T).aemeasurable mP).mpr
    filter_upwards [ae_ouOrderedBridgeWindowKernel_endpoints hT _ _ hz.1 hz.2] with p hp
    exact ⟨fun i ↦ (hp i).1,fun i ↦ (hp i).2⟩

end HalfSpaceKPZ.Polymer
