import AggarwalHuang.BridgeWallLower
import AggarwalHuang.BridgeSectionBottomTail

/-!
# Gap tails for two uniformly close continuous lower walls
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal BigOperators

noncomputable section

/-- A common height shift lets the ordered height comparison treat
two floors which are close but cross. The shift cancels in the gaps. -/
theorem unitWallGapTail_le_of_floor_distance {m k : ℕ} (hk : k ≤ m)
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (f g : UnitPath) {d : ℝ} (hd : 0 ≤ d) (hNear : ∀ t, |f t-g t| ≤ d)
    (hF : 0 < independentUnitBridges x y (cutFloorEvent f))
    (hG : 0 < independentUnitBridges x y (cutFloorEvent g))
    (u : UnitTime) {scale tol : ℝ} (hScale : 0 < scale) (hTol : 0 < tol)
    (r : Fin k → ℝ) :
    normalizedRestriction (independentUnitBridges x y) (cutFloorEvent g)
        (blockGapObservation scale u hk ⁻¹' Ici (fun j => r j+2*scale*tol)) ≤
      normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
        (blockGapObservation scale u hk ⁻¹' Ici r)+ENNReal.ofReal (2*((k:ℝ)+1)*d/tol) := by
  let X (i : Fin (m+1)) := x i+d
  let Y (i : Fin (m+1)) := y i+d
  let G := g+unitChord d d
  let S := unitBlockChordShift (n := m+1) (unitChord d d)
  let μ := normalizedRestriction (independentUnitBridges x y) (cutFloorEvent f)
  let ν := normalizedRestriction (independentUnitBridges x y) (cutFloorEvent g)
  let θ := normalizedRestriction (independentUnitBridges X Y) (cutFloorEvent G)
  have hx' : StrictAnti X := fun _ _ h => add_lt_add_left (hx h) _
  have hy' : StrictAnti Y := fun _ _ h => add_lt_add_left (hy h) _
  have hConst (t : UnitTime) : unitChord d d t = d := by rw [unitChord_apply]; ring
  have hConst' (t : UnitTime) : unitChord (2*d) (2*d) t = 2*d := by rw [unitChord_apply]; ring
  have hS : Measurable S := (continuous_unitBlockChordShift _).measurable
  have hTranslation : ν.map S = θ := avoidingUnitBridge_map_chordShift x y g d d
  have hG' : 0 < independentUnitBridges X Y (cutFloorEvent G) := by
    apply normalizedRestriction_acceptance_pos_of_map hS hTranslation hG
  let sites (j : Fin (k+1)) : Fin (m+1) × UnitTime := (Fin.castLE (Nat.succ_le_succ hk) j,u)
  obtain ⟨ξ,hξ₁,hξ₂,_,hξNear⟩ := exists_unitBridgeHeightCoupling_finiteSite_smoothing
    hx hy hx' hy' (fun _ => le_add_of_nonneg_right hd) (fun _ => le_add_of_nonneg_right hd)
    f G (fun t => by
      simp only [G,ContinuousMap.add_apply,hConst]
      linarith only [(abs_le.mp (hNear t)).2])
    (c := 2*d) (d := 2*d) (fun i => by dsimp only [X]; linarith)
    (fun i => by dsimp only [Y]; linarith)
    (fun t => by
      simp only [G,ContinuousMap.add_apply,hConst,hConst']
      linarith only [(abs_le.mp (hNear t)).1])
    hF hG' sites hTol
  let π : Measure (Block m × Block m) := ξ.toMeasure.map Prod.swap
  have hπ₁ : π.fst = θ := by
    rw [Measure.fst,Measure.map_map measurable_fst measurable_swap]
    exact hξ₂
  have hπ₂ : π.snd = μ := by
    rw [Measure.snd,Measure.map_map measurable_snd measurable_swap]
    exact hξ₁
  let H : Set (Block m × Block m) := {p | ∀ j : Fin (k+1),
    |p.1 (sites j).1 u-p.2 (sites j).1 u| ≤ tol}
  have hH : MeasurableSet H := by
    apply IsClosed.measurableSet
    simp only [H,setOf_forall]
    exact isClosed_iInter fun j =>
      isClosed_le ((((continuous_eval_const u).comp (continuous_apply (sites j).1)).comp
        continuous_fst).sub (((continuous_eval_const u).comp (continuous_apply (sites j).1)).comp
        continuous_snd)).abs continuous_const
  have hBad : π Hᶜ ≤ ENNReal.ofReal (2*((k:ℝ)+1)*d/tol) := by
    change (ξ.toMeasure.map Prod.swap) Hᶜ ≤ _
    rw [Measure.map_apply measurable_swap hH.compl]
    simp only [sites,hConst',Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one] at hξNear
    change ξ.toMeasure {p | ¬ ∀ j : Fin (k+1),
      |p.2 (sites j).1 u - p.1 (sites j).1 u| ≤ tol} ≤ _
    simpa only [sites, ← mul_assoc, mul_comm ((k:ℝ)+1) 2] using hξNear
  let r' : Fin k → ℝ := fun j => r j+2*scale*tol
  have hBound := blockGapTail_le_of_rescaled_gap_coupling hk hπ₁ hπ₂ u u hScale hScale
    (G := H) (e := 2*tol) (fun p hp j => by
      let i := Fin.castLE hk j
      have hc : (sites j.castSucc).1 = i.castSucc := Fin.ext rfl
      have hs : (sites j.succ).1 = i.succ := Fin.ext rfl
      have h₁ := hp j.castSucc
      have h₂ := hp j.succ
      rw [hc] at h₁
      rw [hs] at h₂
      change 1*(p.1 i.castSucc u-p.1 i.succ u) ≤ 1*(p.2 i.castSucc u-p.2 i.succ u)+2*tol
      linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]) r'
  have hR : (fun j => (scale/scale)*r' j-scale*(2*tol)) = r := by
    funext j
    simp [r',hScale.ne']
    ring
  rw [hR] at hBound
  have hE := measurable_blockGapObservation scale u hk (measurableSet_Ici (a := r'))
  have hInvariance : S ⁻¹' (blockGapObservation scale u hk ⁻¹' Ici r') =
      blockGapObservation scale u hk ⁻¹' Ici r' := by
    ext p
    have he : blockGapObservation scale u hk (S p) = blockGapObservation scale u hk p := by
      funext j
      simp only [S,unitBlockChordShift,blockGapObservation,ContinuousMap.add_apply,add_sub_add_right_eq_sub]
    rw [mem_preimage,mem_preimage,mem_preimage,he]
  rw [← hTranslation,Measure.map_apply hS hE,hInvariance] at hBound
  exact hBound.trans (add_le_add_right hBad _)

end

end AggarwalHuang
