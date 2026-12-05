module

public import HalfSpaceKPZ.Polymer.AiryLastPassageWindowTails
import HalfSpaceKPZ.Polymer.LineEnsembleRankTilt
import Mathlib.Analysis.PSeries

/-! # DOV Theorem 6.3 -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private abbrev DriverPaths := ℕ → C(ℝ≥0,ℝ)

private def dov63BrownianShapeBad (x : ℝ) (k : ℕ) : Set DriverPaths :=
  {p | 1*dov63Size k^(3/7:ℝ) <
    |lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x-2*sqrt x*sqrt (dov63Size k)|}

private theorem measurableSet_dov63BrownianShapeBad (x : ℝ) (k : ℕ) :
    MeasurableSet (dov63BrownianShapeBad x k) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp ((measurable_brownianMelonDriverLastPassage k 0 x).sub measurable_const))

private theorem abs_dov63Brownian_shape_le {x : ℝ} (hx : 0 ≤ x) {k D : ℕ}
    (hL : 1 ≤ log ((k:ℝ)+2)) {p : DriverPaths} (hp : p ∉ dov63BrownianShapeBad x k) :
    |lineEnsembleLastPassage (dov63BrownianLines p) 0 k 0 x-airyLastPassageShapeCenter x k| ≤
      2*dov63Rate D k := by
  have hEq : lineEnsembleLastPassage (dov63BrownianLines p) 0 k 0 x =
      sqrt 2*lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x := by
    simpa only [dov63BrownianLines,one_mul,zero_add,zero_mul,add_zero] using
      (lineEnsembleLastPassage_affineRescale (brownianMelonDriverLines p) 0 (τ := 1)
        zero_lt_one (sqrt_nonneg 2) 0 (fun _ ↦ 0) 0 k hx)
  have hC : airyLastPassageShapeCenter x k = sqrt 2*(2*sqrt x*sqrt (dov63Size k)) := by
    unfold airyLastPassageShapeCenter
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [hEq,hC,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  have h : |lineEnsembleLastPassage (brownianMelonDriverLines p) 0 k 0 x-2*sqrt x*sqrt (dov63Size k)| ≤
      1*dov63Size k^(3/7:ℝ) := le_of_not_gt (show ¬ _ < _ from hp)
  rw [one_mul] at h
  have h₂ : sqrt 2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
  calc
    _ ≤ 2*dov63Size k^(3/7:ℝ) :=
      mul_le_mul h₂ h (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      unfold dov63Rate
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (rpow_nonneg (Nat.cast_nonneg _) _) (one_le_pow₀ hL)) (by norm_num)

private theorem airyBridgeExtendWindowPaths_airy {m k : ℕ} {T : ℝ≥0}
    {x : ℝ} (hx : 0 ≤ x) (hD : x ≤ ((m+1:ℕ):ℝ)*(T:ℝ)) (f : ℕ → C(ℝ,ℝ)) :
    lineEnsembleLastPassage (airyBridgeExtendWindowPaths (airyBridgeAiryWindow m (k+1) 0 T f)) 0 k 0 x =
      lineEnsembleLastPassage f 0 k 0 x := by
  apply lineEnsembleLastPassage_congr_active_ranks _ _ _ _ hx
  intro i hi s hs
  have hi' : i < k+1 := by have := hi.2; omega
  have hSD : s.toNNReal ≤ (m+1:ℕ)*T := by
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hs.1,NNReal.coe_mul,NNReal.coe_natCast]
    exact hs.2.trans hD
  simp only [airyBridgeExtendWindowPaths,dite_eq_left hi',airyBridgeAiryWindow,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,min_eq_left hSD,Real.coe_toNNReal _ hs.1,zero_add]

set_option maxHeartbeats 2000000 in
private theorem eventually_dov63_shape_tail {x : ℝ} (hx : 0 < x) :
    ∃ D : ℕ, ∀ᶠ k : ℕ in atTop,
      parabolicAiryRankedPathLaw {f | (4*x+36*(x+4)+2)*dov63Rate (D+3) k <
        |lineEnsembleLastPassage f 0 k 0 x-airyLastPassageShapeCenter x k|} ≤
        ENNReal.ofReal (9*dov63Size k^(-3:ℝ))+brownianMelonDriverLaw (dov63BrownianShapeBad x k) := by
  obtain ⟨D,hAiry⟩ := eventually_dov63_airyWindowOsc hx
  refine ⟨D,?_⟩
  filter_upwards [hAiry,eventually_dov63_windowTV hx,eventually_dov63_countTail hx,
    eventually_dov63_driverSlabTail hx,eventually_dov63_log_ge 1,eventually_const_le_log 1] with
      k hAiry hTV hCount hDriver hL hL'
  let T := dov63Mesh k
  let m := dov63Slabs x k
  let δ := dov63Separation k
  let N := dov63ActiveLimit k
  let hT : 0 < T := dov63Mesh_pos k
  let hK : k+1 ≤ (2*k+1)+1 := by omega
  let μ := airyBridgeDrivenLaw (2*k+1) (m+1) hT 0 δ
  let F := airyBridgeAiryWindow m (k+1) 0 T
  let G := airyBridgeDrivenWindow (m := m) hK T δ
  let P : AiryBridgeDrivenSample (2*k+1) (m+1) → DriverPaths := fun q ↦ q.2.2
  let wA := dov63AirySlabBound D k
  let wB := sqrt 2*dov63DriverSlabBound k
  let C := 4*x+36*(x+4)+2
  let B := {g : Fin (k+1) → C(Iic ((m+1:ℕ)*T),ℝ) |
    C*dov63Rate (D+3) k < |lineEnsembleLastPassage (airyBridgeExtendWindowPaths g) 0 k 0 x-
      airyLastPassageShapeCenter x k|}
  let U := dov63WindowOscBad (m := m) (k := k+1) T wA
  let A := dov63BoxCountBad k (m+1) δ N
  let V := dov63BrownianSlabBad x k
  let W := dov63BrownianShapeBad x k
  let e := ENNReal.ofReal (dov63Size k^(-4:ℝ))
  let b := ENNReal.ofReal (4*dov63Size k^(-3:ℝ))
  have mP : Measurable P := measurable_snd.comp measurable_snd
  have mG : Measurable G := measurable_airyBridgeDrivenWindow hK hT δ
  have mF : Measurable F := measurable_airyBridgeAiryWindow m (k+1) 0 T
  have mU : MeasurableSet U := measurableSet_dov63WindowOscBad _ _
  have mL : Measurable (fun g : Fin (k+1) → C(Iic ((m+1:ℕ)*T),ℝ) ↦
      lineEnsembleLastPassage (airyBridgeExtendWindowPaths g) 0 k 0 x) :=
    ((continuous_lineEnsembleLastPassage 0 k).comp
      (continuous_id.prodMk (continuous_const (y := (0,x))))).measurable.comp
      measurable_airyBridgeExtendWindowPaths
  have mB : MeasurableSet B := measurableSet_lt measurable_const (continuous_abs.measurable.comp (mL.sub measurable_const))
  have hX := (dov63Slabs_window k hx.le).1
  have hEq : {f : ℕ → C(ℝ,ℝ) | C*dov63Rate (D+3) k <
      |lineEnsembleLastPassage f 0 k 0 x-airyLastPassageShapeCenter x k|} = F ⁻¹' B := by
    ext f
    change (C*dov63Rate (D+3) k < |lineEnsembleLastPassage f 0 k 0 x-airyLastPassageShapeCenter x k|) ↔
      C*dov63Rate (D+3) k < |lineEnsembleLastPassage (airyBridgeExtendWindowPaths (F f))
      0 k 0 x-airyLastPassageShapeCenter x k|
    rw [airyBridgeExtendWindowPaths_airy hx.le hX]
  have hBad : μ (G ⁻¹' B) ≤ μ (G ⁻¹' U ∪ Prod.fst ⁻¹' A ∪ P ⁻¹' V ∪ P ⁻¹' W) := by
    apply measure_mono_ae
    filter_upwards [ae_airyBridgeDrivenLaw_pins (n := 2*k+1) (ℓ := m+1) hT 0 δ] with q hPins
    intro hBad
    by_contra hGood
    simp only [mem_union,mem_preimage,not_or] at hGood
    obtain ⟨⟨⟨hU,hA⟩,hV⟩,hW⟩ := hGood
    let f := airyBridgeDrivenSlabs T δ q.1 q.2.1 (P q)
    have hSplit : airyBridgeSplitWindow m (k+1) T (G q) = airyBridgeTopReadout hK T f :=
      airyBridgeSplitWindow_of_pins hK hT f q.1 hPins
    have hOsc (r : Fin (m+1)) (i : Fin (k+1)) (s u : ℝ≥0) (hs : s ≤ T) (hu : u ≤ T) :
        |f r (Fin.castLE hK i) s-f r (Fin.castLE hK i) u| ≤ wA := by
      by_contra! hh
      apply hU
      refine ⟨r,i,⟨s,hs⟩,⟨u,hu⟩,?_⟩
      rwa [hSplit]
    have hIncr (r : Fin (m+1)) (i : Fin (k+1)) (s : ℝ≥0) (hs : s ≤ T) :
        |dov63BrownianLines (P q) i.val ((airyBridgeGridTime (m+1) T r.castSucc:ℝ)+(s:ℝ))-
          dov63BrownianLines (P q) i.val (airyBridgeGridTime (m+1) T r.castSucc:ℝ)| ≤ wB := by
      have hh : |P q i.val (airyBridgeGridTime (m+1) T r.castSucc+s)-
          P q i.val (airyBridgeGridTime (m+1) T r.castSucc)| ≤ dov63DriverSlabBound k := by
        by_contra! hh
        exact hV (mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨i,s,hs,hh⟩⟩)
      rw [← NNReal.coe_add,dov63BrownianLines_apply,dov63BrownianLines_apply,← mul_sub,abs_mul,
        abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)
    have hDiff := abs_dov63_lastPassage_driven_sub_brownian hT hx.le hX
      (show 0 ≤ wA by unfold wA dov63AirySlabBound; positivity)
      (show 0 ≤ wB by unfold wB dov63DriverSlabBound; positivity) N q.1 f (P q)
      hPins hOsc hIncr hA (by
        intro r i hi s hs
        exact congrArg (fun g : C(ℝ≥0,ℝ) ↦ g s) (ite_eq_right hi))
    have hErr := hDiff.trans (dov63Comparison_budget hx.le D k hL)
    have hMain := abs_dov63Brownian_shape_le (D := D+3) hx.le hL' hW
    let a := lineEnsembleLastPassage (airyBridgeExtendWindowPaths (G q)) 0 k 0 x
    let c := airyLastPassageShapeCenter x k
    let b' := lineEnsembleLastPassage (dov63BrownianLines (P q)) 0 k 0 x
    have hTri : |a-c| ≤ |a-b'|+|b'-c| := by
      rw [show a-c = (a-b')+(b'-c) by ring]
      exact abs_add_le _ _
    change |a-b'| ≤ _ at hErr
    change |b'-c| ≤ _ at hMain
    change C*dov63Rate (D+3) k < |a-c| at hBad
    unfold C at hBad
    nlinarith only [hTri,hErr,hMain,hBad]
  have hUA : μ (G ⁻¹' U) ≤ b+e := by
    rw [← Measure.map_apply mG mU]
    exact (measure_apply_le_add_etvDist (μ.map G) (parabolicAiryRankedPathLaw.map F) mU).trans
      (add_le_add hAiry hTV)
  have hAA : μ (Prod.fst ⁻¹' A) ≤ e := by
    rw [← Measure.map_apply measurable_fst (measurableSet_dov63BoxCountBad _ _ _ _),
      map_airyBridgeDrivenLaw_exterior]
    exact hCount
  have hVA : μ (P ⁻¹' V) ≤ e := by
    rw [← Measure.map_apply mP (isOpen_dov63BrownianSlabBad _ _).measurableSet,
      map_airyBridgeDrivenLaw_drivers]
    exact hDriver
  have hWA : μ (P ⁻¹' W) = brownianMelonDriverLaw W := by
    rw [← Measure.map_apply mP (measurableSet_dov63BrownianShapeBad _ _),map_airyBridgeDrivenLaw_drivers]
  have hTransfer := measure_apply_le_add_etvDist (parabolicAiryRankedPathLaw.map F) (μ.map G) mB
  rw [etvDist_comm,Measure.map_apply mG mB,Measure.map_apply mF mB] at hTransfer
  rw [hEq]
  have hUnion : μ (G ⁻¹' U ∪ Prod.fst ⁻¹' A ∪ P ⁻¹' V ∪ P ⁻¹' W) ≤
      b+e+e+e+brownianMelonDriverLaw W :=
    (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hUA hAA)) hVA)) hWA.le)
  have hTV' : etvDist (μ.map G) (parabolicAiryRankedPathLaw.map F) ≤ e := hTV
  refine hTransfer.trans ((add_le_add (hBad.trans hUnion) hTV').trans ?_)
  have hPow : dov63Size k^(-4:ℝ) ≤ dov63Size k^(-3:ℝ) :=
    rpow_le_rpow_of_exponent_le (dov63Size_one_le k) (by norm_num)
  have hb : b+e+e+e+e ≤ ENNReal.ofReal (9*dov63Size k^(-3:ℝ)) := by
    unfold b e
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hPow,rpow_nonneg (show 0 ≤ dov63Size k by positivity) (-3:ℝ)])
  rw [show b+e+e+e+brownianMelonDriverLaw W+e = (b+e+e+e+e)+brownianMelonDriverLaw W by ac_rfl]
  exact add_le_add hb le_rfl

/-- DOV Theorem 6.3, with the active-box estimate from the corrected Proposition 6.7. -/
theorem airyLastPassageDOV63 : AiryLastPassageDOV63 := by
  intro x hx
  obtain ⟨D,h⟩ := eventually_dov63_shape_tail hx
  refine ⟨D+3+1,?_⟩
  intro ε hε
  let C := 4*x+36*(x+4)+2
  let f (k : ℕ) : ℝ := 9*dov63Size k^(-3:ℝ)
  have hSum : Summable f :=
    ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by norm_num : (-3:ℝ)< -1))).mul_left 9
  let t : ℝ≥0 := ⟨x,hx.le⟩
  have hBrownian : (∑' k : ℕ, brownianMelonDriverLaw (dov63BrownianShapeBad x k)) < ∞ :=
    brownianLastPassage_shape_tsum_lt_top (x := t) (NNReal.coe_pos.mp hx) (ε := 1) zero_lt_one
  have hB : (∑' k : ℕ, (ENNReal.ofReal (f k)+brownianMelonDriverLaw (dov63BrownianShapeBad x k))) < ∞ := by
    rw [tsum_add,← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by unfold f; positivity) hSum]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hBrownian⟩
  apply tsum_lt_top_of_eventually_le (fun _ ↦ measure_lt_top _ _) hB
  filter_upwards [h,eventually_const_le_log (C/ε)] with k hk hεk
  refine (measure_mono ?_).trans hk
  intro g hg
  change C*dov63Rate (D+3) k < _
  have hR : dov63Rate (D+3+1) k = dov63Rate (D+3) k*log ((k:ℝ)+2) := by
    simp only [dov63Rate,pow_succ,mul_assoc]
  have hC := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hεk) (dov63Rate_pos (D+3) k).le
  change ε*dov63Rate (D+3+1) k < _ at hg
  rw [hR] at hg
  exact lt_of_le_of_lt (by nlinarith only [hC]) hg

/-- The entrance-clock shape tails follow from the summable DOV estimate. -/
theorem airyCompactLastPassageShapeTails : AiryCompactLastPassageShapeTails :=
  airyCompactLastPassageShapeTails_of_dov63 airyLastPassageDOV63

end HalfSpaceKPZ.Polymer
