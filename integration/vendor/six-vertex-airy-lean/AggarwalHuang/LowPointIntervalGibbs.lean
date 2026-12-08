import AggarwalHuang.LowPointInterval
import AggarwalHuang.LogCubeTail
import AggarwalHuang.BridgeHeightPathComparison
import AggarwalHuang.ExteriorOnScale
import AggarwalHuang.HermitianBridgeSharpSpectrumTail
import AggarwalHuang.TopBridgeNormalization
import AggarwalHuang.WatermelonBoundaryComparison

/-!
# The Brownian Gibbs comparison in Lemma 6.5

Subtract the chord through the two low endpoint thresholds. The
remaining endpoint coordinates are strictly positive, so the normalized
Gibbs block dominates strict reference bridges approaching the
zero-endpoint Hermitian bridge law.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology

noncomputable section

theorem unitBridgeAvoidance_noWalls_eq {m : ℕ} :
    unitBridgeAvoidanceEvent (n := m+1) (fun _ => ⊥) (fun _ => ⊤) = freeBlockOrdered m := by
  ext p
  rw [mem_freeBlockOrdered]
  simp only [unitBridgeAvoidanceEvent, mem_setOf_eq, EReal.bot_lt_coe, EReal.coe_lt_top,
    and_self, implies_true, and_true]
  constructor
  · intro h j t
    exact h t _ _ (Fin.castSucc_lt_succ (i := j))
  · intro h t
    exact Fin.strictAnti_iff_succ_lt.mpr fun j => h j t

theorem freeBrownianBlockLaw_apply_ratio {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) {S : Set (Block m)} (hS : MeasurableSet S) :
    (freeBrownianBlockLaw x y hx hy : Measure (Block m)) S =
      independentUnitBridges x y (S ∩ freeBlockOrdered m) /
        independentUnitBridges x y (freeBlockOrdered m) := by
  let μ := independentUnitBridges x y
  let W := freeBlockOrdered m
  let ρ : FiniteMeasure (Block m) := ⟨μ.restrict W, inferInstance⟩
  have hPos := independentUnitBridges_freeBlockOrdered_pos hx hy
  have hρ : ρ ≠ 0 := by
    intro h
    have he := congrArg (fun ν : FiniteMeasure (Block m) => (ν : Measure (Block m)) univ) h
    change μ.restrict W univ = 0 at he
    rw [Measure.restrict_apply_univ] at he
    exact hPos.ne' he
  change (ρ.normalize : Measure (Block m)) S = _
  rw [ρ.toMeasure_normalize_eq_of_nonzero hρ]
  have hMass : (ρ.mass⁻¹ : ℝ≥0) = ((μ W).toNNReal)⁻¹ := by
    rw [← Measure.restrict_apply_univ]
    rfl
  rw [Measure.coe_nnreal_smul_apply, hMass,
    ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨hPos.ne', measure_ne_top _ _⟩),
    ENNReal.coe_toNNReal (measure_ne_top _ _)]
  change (μ W)⁻¹ * (μ.restrict W) S = μ (S ∩ W) / μ W
  rw [Measure.restrict_apply hS, div_eq_mul_inv, mul_comm]

private theorem onScaleTime_cube (k : ℕ) : onScaleTime k ^ 3 = (k : ℝ) := by
  rw [onScaleTime, ← Real.rpow_mul_natCast (show 0 ≤ (k:ℝ) by positivity)]
  norm_num

private theorem affine_subtract_floor_chord {a b d : ℝ} (hab : a < b) (t : ℝ) :
    let slope := (parabolicFloor d a - parabolicFloor d b)/(b-a)
    let intercept := -parabolicFloor d a - slope*a
    slope*t + intercept =
      -((b-t)/(b-a) * parabolicFloor d a + (t-a)/(b-a) * parabolicFloor d b) := by
  dsimp
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring

/-- An exterior with two high endpoints has the required conditional
comparison, on any central set contained in the resampling interval. -/
theorem blockBottomBelowFloorOn_le_spectrum_failure {m : ℕ} {a b : ℝ}
    (hab : a < b) (hLen : b-a ≤ 48*onScaleTime (m+1)) {D : Set ℝ} {L : Ensemble}
    (hOrder : StrictlyOrdered L)
    (hAcc : 0 < blockBridgeMeasure 1 a b 0 m L {Z | AcceptsBlock a b 0 m L Z})
    (ha : L ∈ bottomAboveFloor m (20*onScaleTime (m+1)^2) a)
    (hb : L ∈ bottomAboveFloor m (20*onScaleTime (m+1)^2) b)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1/4)
    (hTail : hermitianBridgeEigenMeasure (m+1)
      {p | 3*Real.sqrt ((m+1 : ℕ) : ℝ) < ‖p‖} ≤ ENNReal.ofReal ε) :
    avoidanceBlockMeasure 1 a b 0 m L
      (blockBottomBelowFloorOn m a b (450*onScaleTime (m+1)^2) D) ≤ ENNReal.ofReal (2*ε) := by
  let r := onScaleTime (m+1)
  let d := 20*r^2
  let d' := 450*r^2
  let R := (31/10 : ℝ)*Real.sqrt ((m+1 : ℕ) : ℝ)
  let σ := Real.sqrt (b-a)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hab)
  have hr : 0 ≤ r := (onScaleTime_pos (Nat.succ_pos m)).le
  let slope := (parabolicFloor d a-parabolicFloor d b)/(b-a)
  let intercept := -parabolicFloor d a-slope*a
  let L' := affineShift slope intercept L
  let x := normalizedEndpoint a b 0 a m L'
  let y := normalizedEndpoint a b 0 b m L'
  let f := normalizedFloor a b 0 m L'
  have hEnds (s : ℝ) : Antitone (fun i : Fin (m+1) => L i.val s) :=
    (Fin.strictAnti_iff_succ_lt.mpr fun i : Fin m => hOrder i.val s).antitone
  have ha' : 0 < x (Fin.last m) := by
    change 0 < (L m a + (slope*a+intercept) - 0)/σ
    have hZero : slope*a+intercept = -parabolicFloor d a := by
      dsimp only [intercept]
      ring
    rw [hZero, sub_zero, ← sub_eq_add_neg]
    exact div_pos (sub_pos.mpr ha) hσ
  have hb' : 0 < y (Fin.last m) := by
    change 0 < (L m b + (slope*b+intercept) - 0)/σ
    have hZero : slope*b+intercept = -parabolicFloor d b := by
      have h := affine_subtract_floor_chord (d := d) hab b
      simpa only [slope, intercept, sub_self, zero_div, zero_mul, div_self
        (ne_of_gt (sub_pos.mpr hab)), one_mul, zero_add] using h
    rw [hZero, sub_zero, ← sub_eq_add_neg]
    exact div_pos (sub_pos.mpr hb) hσ
  let spot := min (x (Fin.last m)) (y (Fin.last m))
  have hSpot : 0 < spot := lt_min ha' hb'
  have hX (i : Fin (m+1)) : spot ≤ x i := by
    refine (min_le_left _ _).trans ?_
    apply (div_le_div_iff_of_pos_right hσ).mpr
    have h := hEnds a (Fin.le_last i)
    change L m a ≤ L i.val a at h
    change L m a + (slope*a+intercept) - 0 ≤ L i.val a + (slope*a+intercept) - 0
    linarith only [h]
  have hY (i : Fin (m+1)) : spot ≤ y i := by
    refine (min_le_right _ _).trans ?_
    apply (div_le_div_iff_of_pos_right hσ).mpr
    have h := hEnds b (Fin.le_last i)
    change L m b ≤ L i.val b at h
    change L m b + (slope*b+intercept) - 0 ≤ L i.val b + (slope*b+intercept) - 0
    linarith only [h]
  have hR : 3*Real.sqrt ((m+1 : ℕ) : ℝ) < R := by
    apply mul_lt_mul_of_pos_right (by norm_num)
    apply Real.sqrt_pos.mpr
    positivity
  obtain ⟨v,hv,hvS,_,hRef⟩ :=
    exists_smallPositiveReferenceEndpoints_tail hR hε hε' hSpot hTail
  let g : UnitPath := ⟨fun u =>
    (parabolicFloor d' (physicalTime a b u) + (slope*physicalTime a b u + intercept))/σ,
    (((continuous_parabolicFloor d').comp (physicalTime a b).continuous).add
      ((continuous_const.mul (physicalTime a b).continuous).add continuous_const)).div_const _⟩
  have hg (u : UnitTime) : g u ≤ -R := by
    let t := physicalTime a b u
    have hat : a ≤ t := by
      change a ≤ physicalTime a b u
      rw [physicalTime_apply]
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) u.property.1)
    have htb : t ≤ b := by
      change physicalTime a b u ≤ b
      rw [physicalTime_apply]
      have h := mul_le_mul_of_nonneg_left u.property.2 (sub_nonneg.mpr hab.le)
      linarith only [h]
    have hFloor := lowPointInterval_reference_floor hab hr hat htb hLen
    have hAffine := affine_subtract_floor_chord (d := d) hab t
    change (parabolicFloor d' t + (slope*t+intercept))/σ ≤ -R
    apply (div_le_iff₀ hσ).mpr
    change slope*t+intercept = _ at hAffine
    change parabolicFloor d' t ≤
      (b-t)/(b-a)*parabolicFloor d a + (t-a)/(b-a)*parabolicFloor d b -
        σ*((31/10:ℝ)*Real.sqrt (r^3)) at hFloor
    rw [show r ^ 3 = ((m+1 : ℕ) : ℝ) from onScaleTime_cube _] at hFloor
    change parabolicFloor d' t ≤
      (b-t)/(b-a)*parabolicFloor d a + (t-a)/(b-a)*parabolicFloor d b - σ*R at hFloor
    rw [hAffine, neg_mul, mul_comm R σ]
    linarith only [hFloor]
  let H : Set (Block m) := {p | ∀ t, g t ≤ p (Fin.last m) t}
  have hH : MeasurableSet H := by
    have he : H = ⋂ t : UnitTime, {p : Block m | g t ≤ p (Fin.last m) t} := by
      ext p
      simp [H]
    rw [he]
    exact (isClosed_iInter (fun t => isClosed_le continuous_const
      ((continuous_eval_const t).comp (continuous_apply (Fin.last m))))).measurableSet
  have hRefGood : {p : Block m | ‖p‖ < R} ⊆ H := by
    intro p hp t
    have hpt : ‖p (Fin.last m) t‖ ≤ ‖p‖ :=
      (ContinuousMap.norm_coe_le_norm _ t).trans (norm_le_pi_norm p _)
    rw [Real.norm_eq_abs] at hpt
    exact (hg t).trans ((abs_le.mp (hpt.trans hp.le)).1)
  have hAcc' : 0 < blockBridgeMeasure 1 a b 0 m L' {Z | AcceptsBlock a b 0 m L' Z} := by
    rw [blockBridgeMeasure_acceptance_affineShift]
    exact hAcc
  have hActualPos : 0 < independentUnitBridges x y (unitBridgeAvoidanceEvent f (fun _ => ⊤)) :=
    normalizedTopBridge_pos hab 0 m L' hAcc'
  have hFreePos : 0 < independentUnitBridges v v
      (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := by
    rw [unitBridgeAvoidance_noWalls_eq]
    exact independentUnitBridges_freeBlockOrdered_pos hv hv
  have hCmp := unitBridgeAvoidance_abovePath_compare
    (fun i => ((hvS i).2.le.trans (hX i))) (fun i => ((hvS i).2.le.trans (hY i)))
    (l := fun _ => ⊥) (l' := f) (u := fun _ => ⊤) (u' := fun _ => ⊤)
    continuous_const (continuous_normalizedFloor a b 0 m L') continuous_const continuous_const
    (fun _ => bot_le) (fun _ => le_rfl) (Fin.last m) g hFreePos hActualPos
  change independentUnitBridges v v (H ∩ unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) /
      independentUnitBridges v v (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) ≤
    independentUnitBridges x y (H ∩ unitBridgeAvoidanceEvent f (fun _ => ⊤)) /
      independentUnitBridges x y (unitBridgeAvoidanceEvent f (fun _ => ⊤)) at hCmp
  let G := affineShiftBlock slope intercept a b ⁻¹' (normalizeTopBlock a b 0 ⁻¹' H)
  let μ := avoidanceBlockMeasure 1 a b 0 m L
  have hF : MeasurableSet (normalizeTopBlock a b 0 ⁻¹' H) :=
    (continuous_normalizeTopBlock a b 0 m).measurable hH
  have hG : MeasurableSet G := (measurable_affineShiftBlock slope intercept a b m) hF
  have hGood : (freeBrownianBlockLaw v v hv hv : Measure (Block m)) H ≤ μ G := by
    change (freeBrownianBlockLaw v v hv hv : Measure (Block m)) H ≤
      avoidanceBlockMeasure 1 a b 0 m L (affineShiftBlock slope intercept a b ⁻¹'
        (normalizeTopBlock a b 0 ⁻¹' H))
    rw [← avoidanceBlockMeasure_affineShift slope intercept 1 a b 0 m L _ hF,
      avoidanceBlockMeasure_normalized_preimage hab 0 m L' hH,
      freeBrownianBlockLaw_apply_ratio hv hv hH, unitBridgeAvoidance_noWalls_eq] at *
    exact hCmp
  have hSub : blockBottomBelowFloorOn m a b d' D ⊆ Gᶜ := by
    rintro p ⟨u,_,hLow⟩ hG'
    have hOrd := (show ∀ t, g t ≤ normalizeTopBlock a b 0
      (affineShiftBlock slope intercept a b p) (Fin.last m) t from hG') u
    rw [normalizeTopBlock_apply, affineShiftBlock_apply, sub_zero] at hOrd
    change (parabolicFloor d' (physicalTime a b u) +
      (slope*physicalTime a b u+intercept))/σ ≤
        (p (Fin.last m) u + (slope*physicalTime a b u+intercept))/σ at hOrd
    have hPhysical := (div_le_div_iff_of_pos_right hσ).mp hOrd
    exact hLow.not_ge (by linarith only [hPhysical])
  letI : IsProbabilityMeasure μ := avoidanceBlockMeasure_isProbability _ _ _ _ _ _ hAcc
  calc
    _ ≤ μ Gᶜ := measure_mono hSub
    _ = 1 - μ G := prob_compl_eq_one_sub hG
    _ ≤ 1 - (freeBrownianBlockLaw v v hv hv : Measure (Block m)) H := tsub_le_tsub_left hGood 1
    _ = (freeBrownianBlockLaw v v hv hv : Measure (Block m)) Hᶜ :=
      (prob_compl_eq_one_sub hH).symm
    _ ≤ (freeBrownianBlockLaw v v hv hv : Measure (Block m)) {p | ‖p‖ < R}ᶜ :=
      measure_mono (compl_subset_compl.mpr hRefGood)
    _ ≤ _ := hRef

/-- The event in Lemma 6.5. The block is indexed by `m`, so the bottom
rank is the paper's `k = m+1`. -/
def lowPointIntervalEvent (m : ℕ) (T : ℝ) : Set Ensemble :=
  let r := onScaleTime (m+1)
  let S := 8*r
  {L | L ∈ bottomBelowFloorOn m (450*r^2) (Icc (T-S) (T+S)) ∧
    (∃ a ∈ Icc (T-3*S) (T-2*S), L ∈ bottomAboveFloor m (20*r^2) a) ∧
    (∃ b ∈ Icc (T+2*S) (T+3*S), L ∈ bottomAboveFloor m (20*r^2) b)}

/-- Lemma 6.5 with a bound exponential in the block size. The proof uses
the stronger uniform Hermitian tail in place of the semicircle estimate. -/
theorem exists_lowPointInterval_expTail :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (μ : Measure Ensemble) [IsProbabilityMeasure μ],
      HasBrownianGibbs 1 μ → ∀ (m : ℕ) (T : ℝ),
        μ (lowPointIntervalEvent m T) ≤
          ENNReal.ofReal (C*Real.exp (-c*((m+1 : ℕ) : ℝ))) := by
  obtain ⟨C, c, hC, hc, hSpec⟩ := exists_hermitianBridgeEigenMeasure_sharpSpectrumTail
  refine ⟨4*C, c, mul_pos (by norm_num) hC, hc, ?_⟩
  intro μ _ hGibbs m T
  let r := onScaleTime (m+1)
  let S := 8*r
  let ε := C*Real.exp (-c*((m+1 : ℕ) : ℝ))
  have hε : 0 < ε := mul_pos hC (Real.exp_pos _)
  have h₀ : ENNReal.ofReal (2*ε) ≤
      ENNReal.ofReal (4*C*Real.exp (-c*((m+1 : ℕ) : ℝ))) :=
    ENNReal.ofReal_le_ofReal (by
      rw [mul_assoc]
      linarith only [hε])
  by_cases hSmall : ε < 1/4
  · apply le_trans ?_ h₀
    have hS : 0 < S := mul_pos (by norm_num) (onScaleTime_pos (Nat.succ_pos m))
    have hLeft : (Icc (T-3*S) (T-2*S)).Nonempty :=
      ⟨T-3*S,le_rfl,by linarith only [hS]⟩
    have hRight : (Icc (T+2*S) (T+3*S)).Nonempty :=
      ⟨T+2*S,le_rfl,by linarith only [hS]⟩
    have hSep : ∀ a ∈ Icc (T-3*S) (T-2*S), ∀ b ∈ Icc (T+2*S) (T+3*S),
        a < b ∧ Icc (T-S) (T+S) ⊆ Icc a b := by
      rintro a ⟨ha₁,ha₂⟩ b ⟨hb₁,hb₂⟩
      refine ⟨by linarith only [ha₂,hb₁,hS], ?_⟩
      rintro t ⟨ht₁,ht₂⟩
      exact ⟨by linarith only [ha₂,ht₁,hS], by linarith only [hb₁,ht₂,hS]⟩
    apply measure_bottomBelowFloorOn_with_sideHits_le hGibbs hLeft hRight hSep
    intro a ha b hb
    have hab := (hSep a ha b hb).1
    have hLen : b-a ≤ 48*r := by
      have h := ha.1
      have h' := hb.2
      dsimp only [S] at h h'
      nlinarith only [h,h']
    filter_upwards [hGibbs.2.1,(hGibbs.2.2 a b 0 m hab).1] with L hOrder hAcc
    intro hA hB
    exact blockBottomBelowFloorOn_le_spectrum_failure hab hLen hOrder hAcc hA hB
      hε hSmall (hSpec (m+1))
  · have hLarge : 1 ≤ 4*C*Real.exp (-c*((m+1 : ℕ) : ℝ)) := by
      rw [mul_assoc]
      have := le_of_not_gt hSmall
      linarith only [this]
    apply (prob_le_one : μ (lowPointIntervalEvent m T) ≤ 1).trans
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hLarge

/-- Lemma 6.5 with its stated cubic-logarithmic probability bound. -/
theorem exists_lowPointInterval_logCubeTail :
    ∃ C : ℝ, 1 < C ∧ ∀ (μ : Measure Ensemble) [IsProbabilityMeasure μ],
      HasBrownianGibbs 1 μ → ∀ (m : ℕ) (T : ℝ),
        μ (lowPointIntervalEvent m T) ≤
          ENNReal.ofReal (C*Real.exp (-((Real.log ((m+1 : ℕ) : ℝ))^3))) := by
  obtain ⟨C,c,hC,hc,hExp⟩ := exists_lowPointInterval_expTail
  obtain ⟨K,hK,hLog⟩ := exists_exp_le_exp_neg_logCube_tail hc
  let C' := 1+C*K
  have hPos : 0 < C*K := mul_pos hC (zero_lt_one.trans_le hK)
  have hC' : 1 < C' := by dsimp only [C']; linarith only [hPos]
  refine ⟨C',hC',?_⟩
  intro μ _ hG m T
  refine (hExp μ hG m T).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ C * (K * Real.exp (-((Real.log ((m+1 : ℕ) : ℝ))^3))) :=
      mul_le_mul_of_nonneg_left (hLog (m+1)) hC.le
    _ = C * K * Real.exp (-((Real.log ((m+1 : ℕ) : ℝ))^3)) := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_nonneg _)

end

end AggarwalHuang
