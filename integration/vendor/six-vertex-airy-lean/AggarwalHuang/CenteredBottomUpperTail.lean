import AggarwalHuang.CenteredBottomBridgeTails

/-!
# Upper tails for the bottom curve of an avoiding block

To control a single bottom height, raise the bottom reference endpoints
above the floor and separate the other reference endpoints widely.
The ordered reference paths then have uniformly positive probability
of accepting the same floor.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

private theorem tendsto_bridgeNormTail :
    Tendsto (fun R : ℝ => brownianUnitBridgeMeasure {p | R < ‖p‖}) atTop (𝓝 0) := by
  let E (R : ℝ) : Set UnitPath := {p | R < ‖p‖}
  have he : (⋂ R, E R) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro p hp
    have hp' : ‖p‖ < ‖p‖ := mem_iInter.mp hp ‖p‖
    exact (lt_irrefl _) hp'
  have h := tendsto_measure_iInter_atTop (μ := brownianUnitBridgeMeasure)
    (s := E) (fun _ => (isOpen_lt continuous_const continuous_norm).measurableSet.nullMeasurableSet)
    (show Antitone E from fun _ _ h p (hp : _ < ‖p‖) => h.trans_lt hp)
    ⟨(0:ℝ),measure_ne_top _ _⟩
  rw [he, measure_empty] at h
  exact h

private theorem measure_bad_coordinate {m : ℕ} (i : Fin (m+1)) (R : ℝ) :
    (Measure.pi (fun _ : Fin (m+1) => brownianUnitBridgeMeasure))
      {p | R < ‖p i‖} = brownianUnitBridgeMeasure {p | R < ‖p‖} := by
  let μ := Measure.pi (fun _ : Fin (m+1) => brownianUnitBridgeMeasure)
  let E : Set UnitPath := {p | R < ‖p‖}
  let e : Block m → UnitPath := fun p => p i
  have h := (measurePreserving_eval (fun _ : Fin (m+1) => brownianUnitBridgeMeasure) i).map_eq
  change μ (e ⁻¹' E) = brownianUnitBridgeMeasure E
  rw [← Measure.map_apply (measurable_pi_apply i) (isOpen_lt continuous_const continuous_norm).measurableSet]
  exact congrArg (fun ν : Measure UnitPath => ν E) h

/-- A one-time upper bound at the bottom of an avoiding block. Only
the bottom endpoints and an upper bound on the floor enter the estimate. -/
theorem unitBridgeAvoidance_bottom_upperTail_of_norm {m : ℕ}
    (x y : Fin (m+1) → ℝ) {ℓ : UnitTime → EReal} (hℓ : Continuous ℓ)
    {M R : ℝ} (hR : 0 < R) (hx : x (Fin.last m) ≤ M)
    (hy : y (Fin.last m) ≤ M) (hf : ∀ t, ℓ t ≤ (M:EReal))
    (hAcc : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent ℓ (fun _ => ⊤)))
    (hTail : brownianUnitBridgeMeasure {p | R/2 < ‖p‖} ≤ (4:ℝ≥0∞)⁻¹) (t : UnitTime) :
    let H : Set (Block m) := {p | M+2*R ≤ p (Fin.last m) t}
    independentUnitBridges x y (H ∩ unitBridgeAvoidanceEvent ℓ (fun _ => ⊤)) /
      independentUnitBridges x y (unitBridgeAvoidanceEvent ℓ (fun _ => ⊤)) ≤
      2 * brownianUnitBridgeMeasure {p | R/2 < ‖p‖} := by
  intro H
  let μ := Measure.pi (fun _ : Fin (m+1) => brownianUnitBridgeMeasure)
  let E := unitBridgeAvoidanceEvent (n := m+1) ℓ (fun _ => ⊤)
  let F (K : ℝ) (i : Fin (m+1)) : Set (Block m) := {p | K < ‖p i‖}
  have hε : 0 < ((4:ℝ≥0∞)*((m+1:ℕ):ℝ≥0∞))⁻¹ :=
    ENNReal.inv_pos.mpr (by finiteness)
  obtain ⟨K,hK,hKtail⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (tendsto_bridgeNormTail.eventually (gt_mem_nhds hε))).exists
  let D := 2*K+1+∑ i : Fin (m+1), (|x i|+|y i|+|M+R|)
  let z (i : Fin (m+1)) : ℝ := M+R + D*((m:ℝ)-(i.val:ℝ))
  have hD : 2*K+1 ≤ D :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have hDP : 0 < D := by linarith only [hD,hK]
  have hSeparation {i j : Fin (m+1)} (hij : i < j) : D ≤ z i - z j := by
    have hNat : i.val+1 ≤ j.val := Nat.succ_le_of_lt hij
    have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hNat
    have hDiff : 1 ≤ (j.val:ℝ)-(i.val:ℝ) := by linarith only [hh]
    have hp := mul_le_mul_of_nonneg_left hDiff hDP.le
    dsimp only [z]
    nlinarith only [hp]
  have hEnds (i : Fin (m+1)) : x i ≤ z i ∧ y i ≤ z i := by
    by_cases hi : i = Fin.last m
    · subst i
      simp only [z, Fin.val_last, sub_self, mul_zero, add_zero]
      exact ⟨hx.trans (le_add_of_nonneg_right hR.le), hy.trans (le_add_of_nonneg_right hR.le)⟩
    · have hm : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hi
      have hsep := hSeparation hm
      simp only [z,Fin.val_last,sub_self,mul_zero,add_zero] at hsep
      have hSum := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin (m+1) => |x j|+|y j|+|M+R|)
        (fun j _ => by positivity) (Finset.mem_univ i)
      refine ⟨?_,?_⟩
      · dsimp only [D] at hsep
        linarith only [hsep,hSum,hK,le_abs_self (x i),abs_nonneg (y i),neg_le_abs (M+R)]
      · dsimp only [D] at hsep
        linarith only [hsep,hSum,hK,le_abs_self (y i),abs_nonneg (x i),neg_le_abs (M+R)]
  let S (p : Block m) : Block m := fun i => p i + unitChord (z i) (z i)
  have hS : Measurable S := (continuous_pi fun i => (continuous_apply i).add continuous_const).measurable
  have hMap : μ.map S = independentUnitBridges z z := by
    unfold μ S independentUnitBridges
    have hSm : ∀ i : Fin (m+1), AEMeasurable
        (fun q : UnitPath => q + unitChord (z i) (z i)) brownianUnitBridgeMeasure :=
      fun _ => (continuous_id.add continuous_const).measurable.aemeasurable
    rw [Measure.pi_map_pi hSm]
    rfl
  let B := ⋃ i : Fin (m+1), F K i
  have hB : μ B ≤ (4:ℝ≥0∞)⁻¹ := by
    refine (measure_iUnion_fintype_le μ _).trans ?_
    simp only [F, μ, measure_bad_coordinate, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    refine (mul_le_mul_right hKtail.le _).trans_eq ?_
    let a : ℝ≥0∞ := (m+1 : ℕ)
    change a*((4:ℝ≥0∞)*a)⁻¹ = 4⁻¹
    have ha : a ≠ 0 := by dsimp only [a]; positivity
    have hf : a ≠ ∞ := by dsimp only [a]; finiteness
    rw [ENNReal.mul_inv (Or.inr hf) (Or.inr ha), mul_comm (4⁻¹ : ℝ≥0∞) a⁻¹,
      ENNReal.mul_inv_cancel_left ha hf]
  have hF : μ (F (R/2) (Fin.last m)) ≤ (4:ℝ≥0∞)⁻¹ := by
    simpa only [F, μ, measure_bad_coordinate] using hTail
  have hBad : MeasurableSet (B ∪ F (R/2) (Fin.last m)) := by
    have hM (K : ℝ) (i : Fin (m+1)) : MeasurableSet (F K i) :=
      (isOpen_lt continuous_const (continuous_apply i).norm).measurableSet
    exact (MeasurableSet.iUnion (hM K)).union (hM (R/2) (Fin.last m))
  have hSub : (B ∪ F (R/2) (Fin.last m))ᶜ ⊆ S ⁻¹' E := by
    intro p hp u
    have hExc (i : Fin (m+1)) : ‖p i‖ ≤ K := by
      apply le_of_not_gt
      intro hi
      exact hp (Or.inl (mem_iUnion.mpr ⟨i,hi⟩))
    have hBottom : ‖p (Fin.last m)‖ ≤ R/2 :=
      le_of_not_gt fun h => hp (Or.inr h)
    have hDev (i : Fin (m+1)) : |p i u| ≤ ‖p i‖ := by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (p i) u
    have hSimp (i : Fin (m+1)) : S p i u = p i u+z i := by simp [S,unitChord_apply]
    have hOrd (i j : Fin (m+1)) (hij : i < j) : S p j u < S p i u := by
      rw [hSimp,hSimp]
      have hh := hSeparation hij
      have hj := abs_le.mp ((hDev j).trans (hExc j))
      have hi := abs_le.mp ((hDev i).trans (hExc i))
      linarith only [hh,hD,hj.2,hi.1]
    refine ⟨hOrd, fun i => ⟨?_,EReal.coe_lt_top _⟩⟩
    apply (hf u).trans_lt
    apply EReal.coe_lt_coe_iff.mpr
    have hBd := (abs_le.mp ((hDev (Fin.last m)).trans hBottom)).1
    have hh : M < S p (Fin.last m) u := by
      rw [hSimp]
      simp only [z,Fin.val_last,sub_self,mul_zero,add_zero]
      linarith only [hBd,hR]
    have hAnti : StrictAnti (fun j : Fin (m+1) => S p j u) := fun _ _ hj => hOrd _ _ hj
    exact hh.trans_le (hAnti.antitone (Fin.le_last i))
  have hMeasE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent hℓ continuous_const
  have hRef : (2:ℝ≥0∞)⁻¹ ≤ independentUnitBridges z z E := by
    rw [← hMap, Measure.map_apply hS hMeasE]
    have hUnion := (measure_union_le B (F (R/2) (Fin.last m))).trans (add_le_add hB hF)
    have h4 : (4:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    have h2 : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    have he : (4:ℝ≥0∞)⁻¹ + (4:ℝ≥0∞)⁻¹ = 2⁻¹ := by
      rw [h4,h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [he] at hUnion
    have hh := tsub_le_tsub_left hUnion (1:ℝ≥0∞)
    rw [← prob_compl_eq_one_sub hBad] at hh
    have hHalf : (2:ℝ≥0∞)⁻¹ = 1 - 2⁻¹ := by
      rw [h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    exact (hHalf.le.trans hh).trans (measure_mono hSub)
  have hRefPos : 0 < independentUnitBridges z z E :=
    (by norm_num : (0:ℝ≥0∞) < 2⁻¹).trans_le hRef
  have hComp := unitBridgeAvoidance_upperTail_compare
    (fun i => (hEnds i).1) (fun i => (hEnds i).2)
    hℓ hℓ continuous_const continuous_const le_rfl le_rfl (Fin.last m) t (M+2*R) hAcc hRefPos
  refine hComp.trans ?_
  have hMH : MeasurableSet H :=
    measurableSet_le measurable_const
      ((continuous_eval_const t).measurable.comp (measurable_pi_apply (Fin.last m)))
  have hH : independentUnitBridges z z H ≤ brownianUnitBridgeMeasure {p | R/2 < ‖p‖} := by
    rw [← hMap, Measure.map_apply hS hMH, ← measure_bad_coordinate (Fin.last m)]
    apply measure_mono
    intro p hp
    change M+2*R ≤ S p (Fin.last m) t at hp
    have hh : S p (Fin.last m) t = p (Fin.last m) t+M+R := by
      simp [S,z,unitChord_apply,add_assoc]
    rw [hh] at hp
    have h := ContinuousMap.norm_coe_le_norm (p (Fin.last m)) t
    rw [Real.norm_eq_abs] at h
    have h' := (le_abs_self (p (Fin.last m) t)).trans h
    change R/2 < ‖p (Fin.last m)‖
    linarith only [hp,h',hR]
  exact (ENNReal.div_le_div ((measure_mono inter_subset_left).trans hH) hRef).trans_eq (by
    rw [div_eq_mul_inv, inv_inv, mul_comm])

end

end AggarwalHuang
