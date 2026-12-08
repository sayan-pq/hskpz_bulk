import AggarwalHuang.RecenteringConditionalSandwich
import AggarwalHuang.RecenteringNestedMeasure
import SixVertexJams.BrownianBlockWall

/-!
# Splitting a finite avoiding bridge block

The free law splits at a fixed rank into independent groups. After
conditioning on avoidance, a section over the lower group affects the
upper group only through the immediately adjacent lower path.
-/

namespace AggarwalHuang

open Filter MeasureTheory ProbabilityTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped BoundedContinuousFunction ENNReal Topology

noncomputable section

private def nestedIndex {m M : ℕ} (hm : m ≤ M) :
    Fin (m + 1) ⊕ Fin (M - m) ≃ Fin (M + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

private theorem nestedIndex_left {m M : ℕ} (hm : m ≤ M) (i : Fin (m + 1)) :
    (nestedIndex hm (.inl i)).val = i.val := rfl

private theorem nestedIndex_right {m M : ℕ} (hm : m ≤ M) (i : Fin (M - m)) :
    (nestedIndex hm (.inr i)).val = m + 1 + i.val := rfl

private def mergeTopTail {m M : ℕ} (hm : m ≤ M) :
    (Block m × (Fin (M - m) → UnitPath)) ≃ᵐ Block M :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (m + 1) ⊕ Fin (M - m) => UnitPath)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) => UnitPath) (nestedIndex hm))

private theorem mergeTopTail_left {m M : ℕ} (hm : m ≤ M)
    (p : Block m × (Fin (M - m) → UnitPath)) (i : Fin (m + 1)) :
    mergeTopTail hm p (nestedIndex hm (.inl i)) = p.1 i := by
  exact Equiv.piCongrLeft_sumInl (fun _ => UnitPath) (nestedIndex hm) p.1 p.2 i

private theorem mergeTopTail_right {m M : ℕ} (hm : m ≤ M)
    (p : Block m × (Fin (M - m) → UnitPath)) (i : Fin (M - m)) :
    mergeTopTail hm p (nestedIndex hm (.inr i)) = p.2 i := by
  exact Equiv.piCongrLeft_sumInr (fun _ => UnitPath) (nestedIndex hm) p.1 p.2 i

private theorem mergeTopTail_apply_top {m M : ℕ} (hm : m ≤ M)
    (p : Block m × (Fin (M - m) → UnitPath)) (i : Fin (M + 1)) (hi : i.val ≤ m) :
    mergeTopTail hm p i = p.1 ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
  let j : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_le hi⟩
  have hEq : i = nestedIndex hm (.inl j) := Fin.ext (nestedIndex_left hm j).symm
  exact (congrArg (mergeTopTail hm p) hEq).trans (mergeTopTail_left hm p j)

private theorem mergeTopTail_apply_tail {m M : ℕ} (hm : m ≤ M)
    (p : Block m × (Fin (M - m) → UnitPath)) (i : Fin (M + 1)) (hi : m < i.val) :
    mergeTopTail hm p i = p.2 ⟨i.val - (m + 1), by omega⟩ := by
  let j : Fin (M - m) := ⟨i.val - (m + 1), by omega⟩
  have hEq : i = nestedIndex hm (.inr j) := by
    apply Fin.ext
    rw [nestedIndex_right]
    dsimp [j]
    omega
  exact (congrArg (mergeTopTail hm p) hEq).trans (mergeTopTail_right hm p j)

private def freeTailMeasure {m M : ℕ} (d a b : ℝ) (L : Ensemble) : Measure (Fin (M - m) → UnitPath) :=
  Measure.pi fun i => affineUnitBridgeMeasure (Real.sqrt (d * (b - a)))
    (L (m + 1 + i) a) (L (m + 1 + i) b)

private theorem mergeTopTail_measurePreserving {m M : ℕ} (hm : m ≤ M)
    (d a b : ℝ) (L : Ensemble) :
    MeasurePreserving (mergeTopTail hm)
      ((blockBridgeMeasure d a b 0 m L).prod (freeTailMeasure (m := m) (M := M) d a b L))
      (blockBridgeMeasure d a b 0 M L) := by
  let W (i : Fin (M + 1)) :=
    affineUnitBridgeMeasure (Real.sqrt (d * (b - a))) (L i a) (L i b)
  letI (i : Fin (M + 1)) : SigmaFinite (W i) := by unfold W; infer_instance
  have hp := measurePreserving_piCongrLeft (fun i => W i) (nestedIndex hm)
  have hsp := measurePreserving_sumPiEquivProdPi_symm (fun i => W (nestedIndex hm i))
  have ht : (blockBridgeMeasure d a b 0 m L) = Measure.pi (fun i => W (nestedIndex hm (.inl i))) := by
    simp only [blockBridgeMeasure_eq_pi, W, zero_add, nestedIndex_left]
  have hb : freeTailMeasure (m := m) (M := M) d a b L =
      Measure.pi (fun i => W (nestedIndex hm (.inr i))) := by
    simp only [freeTailMeasure, W, nestedIndex_right]
  have hf : (blockBridgeMeasure d a b 0 M L) = Measure.pi W := by
    simp only [blockBridgeMeasure_eq_pi, W, zero_add]
  rw [ht, hb, hf]
  exact hp.comp hsp


theorem extendTopBridge_apply_physical {M : ℕ} {T : ℝ} (hT : 0 < T)
    (L : Ensemble) (Z : Block M) (i : Fin (M + 1)) (t : UnitTime) :
    extendTopBridge T L Z i (physicalTime (-T) T t) = Z i t := by
  simp only [extendTopBridge, dif_pos (Nat.le_of_lt_succ i.isLt), ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  congr 1
  apply Subtype.ext
  change clipUnit ((physicalTime (-T) T t + T) / (2 * T)) = t.val
  have he : (physicalTime (-T) T t + T) / (2 * T) = t.val := by
    rw [physicalTime_apply]
    field_simp [hT.ne']
    ring
  rw [he, clipUnit_of_unit t.property.1 t.property.2]

private theorem nestedTop_acceptance_section {m M : ℕ} (hm : m < M) {T : ℝ}
    (hT : 0 < T) (L : Ensemble) (p : Block m × (Fin (M - m) → UnitPath))
    (hp : AcceptsBlock (-T) T 0 M L (mergeTopTail hm.le p)) (Z : Block m) :
    AcceptsBlock (-T) T 0 M L (mergeTopTail hm.le (Z, p.2)) ↔
      AcceptsBlock (-T) T 0 m (extendTopBridge T L (mergeTopTail hm.le p)) Z := by
  let P := mergeTopTail hm.le p
  let Q := mergeTopTail hm.le (Z, p.2)
  have hTop (i : Fin (M + 1)) (hi : i.val ≤ m) :
      Q i = Z ⟨i.val, Nat.lt_succ_of_le hi⟩ :=
    mergeTopTail_apply_top hm.le (Z, p.2) i hi
  have hTail (i : Fin (M + 1)) (hi : m < i.val) : Q i = P i := by
    rw [show Q i = p.2 ⟨i.val - (m + 1), by omega⟩ from
      mergeTopTail_apply_tail hm.le (Z, p.2) i hi]
    exact (mergeTopTail_apply_tail hm.le p i hi).symm
  let j₀ : Fin M := ⟨m, hm⟩
  have hFloor (t : UnitTime) :
      extendTopBridge T L P (m + 1) (physicalTime (-T) T t) = P j₀.succ t :=
    extendTopBridge_apply_physical hT L P j₀.succ t
  constructor
  · intro h
    refine ⟨fun i t => ?_, fun t => ?_, fun hk => False.elim (Nat.lt_irrefl 0 hk)⟩
    · let j : Fin M := ⟨i.val, i.isLt.trans hm⟩
      have hq := h.1 j t
      change Q j.succ t < Q j.castSucc t at hq
      rw [hTop j.succ (by have := i.isLt; exact Nat.succ_le_of_lt this),
        hTop j.castSucc i.isLt.le] at hq
      exact hq
    · rw [zero_add, hFloor t]
      have hq := h.1 j₀ t
      change Q j₀.succ t < Q j₀.castSucc t at hq
      rw [hTail j₀.succ (by exact Nat.lt_succ_self m), hTop j₀.castSucc (le_refl m)] at hq
      exact hq
  · intro h
    refine ⟨fun j t => ?_, fun t => ?_, fun hk => False.elim (Nat.lt_irrefl 0 hk)⟩
    · change Q j.succ t < Q j.castSucc t
      rcases lt_trichotomy j.val m with hj | hj | hj
      · let i : Fin m := ⟨j.val, hj⟩
        rw [hTop j.succ (Nat.succ_le_of_lt hj), hTop j.castSucc hj.le]
        exact h.1 i t
      · have he : j = j₀ := Fin.ext hj
        subst j
        rw [hTail j₀.succ (by exact Nat.lt_succ_self m), hTop j₀.castSucc (le_refl m)]
        have hLt := h.2.1 t
        rwa [zero_add, hFloor t] at hLt
      · rw [hTail j.succ (hj.trans (Nat.lt_succ_self _)), hTail j.castSucc hj]
        exact hp.1 j t
    · change L (0 + M + 1) (physicalTime (-T) T t) < Q (Fin.last M) t
      rw [hTail (Fin.last M) hm]
      exact hp.2.1 t

theorem blockBridgeMeasure_endpoints_ae (d a b : ℝ) (M : ℕ) (L : Ensemble) :
    ∀ᵐ Z ∂blockBridgeMeasure d a b 0 M L,
      ∀ i : Fin (M + 1), Z i unitTimeZero = L i a ∧ Z i unitTimeOne = L i b := by
  let W (i : Fin (M + 1)) :=
    affineUnitBridgeMeasure (Real.sqrt (d * (b - a))) (L i a) (L i b)
  letI (i : Fin (M + 1)) : IsProbabilityMeasure (W i) := by unfold W; infer_instance
  have hM : blockBridgeMeasure d a b 0 M L = Measure.pi W := by
    simp only [blockBridgeMeasure_eq_pi, W, zero_add]
  rw [hM, ae_all_iff]
  intro i
  let A : Set UnitPath := {p | p unitTimeZero = L i a ∧ p unitTimeOne = L i b}
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (continuous_eval_const _).measurable measurable_const).inter
      (measurableSet_eq_fun (continuous_eval_const _).measurable measurable_const)
  have he := (measurePreserving_eval W i)
  apply (ae_map_iff he.measurable.aemeasurable hA).mp
  exact he.map_eq.symm ▸ affineUnitBridgeMeasure_endpoints_ae _ _ _


private theorem measurableSet_positiveTopBridge (T : ℝ) (k m : ℕ) :
    MeasurableSet {Z : Ensemble | 0 < blockBridgeMeasure 1 (-T) T k m Z
      {p | AcceptsBlock (-T) T k m Z p}} := by
  have hEq : {Z : Ensemble | 0 < blockBridgeMeasure 1 (-T) T k m Z {p | AcceptsBlock (-T) T k m Z p}} =
      {Z : Ensemble | 0 < avoidanceKernel 1 (-T) T k m Z univ} := by
    ext Z
    change (0 < blockBridgeMeasure 1 (-T) T k m Z {p | AcceptsBlock (-T) T k m Z p}) ↔
      0 < avoidanceBlockMeasure 1 (-T) T k m Z univ
    rw [avoidanceBlockMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    constructor
    · intro h
      rw [ENNReal.inv_mul_cancel h.ne' (measure_ne_top _ _)]
      exact zero_lt_one
    · intro h
      by_contra! hn
      have hZero : blockBridgeMeasure 1 (-T) T k m Z {p | AcceptsBlock (-T) T k m Z p} = 0 :=
        le_antisymm hn bot_le
      rw [hZero, mul_zero] at h
      exact lt_irrefl _ h
  rw [hEq]
  exact measurableSet_lt measurable_const (Kernel.measurable_coe _ MeasurableSet.univ)

set_option maxHeartbeats 1000000 in
/-- The nested top block inherits the exact Gibbs kernel from a finite
avoiding bridge law on the same interval. -/
theorem avoidingBridge_nestedTopResampling {m M : ℕ} (hm : m < M) {T : ℝ}
    (hT : 0 < T) (L : Ensemble) :
    let ω := (avoidanceBlockMeasure 1 (-T) T 0 M L).map (extendTopBridge T L)
    (∀ᵐ Z ∂ω, 0 < blockBridgeMeasure 1 (-T) T 0 m Z {p | AcceptsBlock (-T) T 0 m Z p}) ∧
    ∀ (k : ℕ) (sites : Fin k → ℕ × ℝ) (hW : SitesInBlock m T sites) (f : (Fin k → ℝ) →ᵇ ℝ),
      (∫ Z, f (finiteEval sites Z) ∂ω) = ∫ Z, topGibbsTest hT sites hW f Z ∂ω := by
  let U := Block m × (Fin (M - m) → UnitPath)
  let μ := blockBridgeMeasure 1 (-T) T 0 m L
  let ν := freeTailMeasure (m := m) (M := M) 1 (-T) T L
  letI : IsProbabilityMeasure ν := by unfold ν freeTailMeasure; infer_instance
  let e : U ≃ᵐ Block M := mergeTopTail hm.le
  let A : Set (Block M) := {Z | AcceptsBlock (-T) T 0 M L Z}
  let E : Set U := e ⁻¹' A
  let Q := normalizedRestriction (μ.prod ν) E
  let W := extendTopBridge T L ∘ e
  have he := mergeTopTail_measurePreserving hm.le 1 (-T) T L
  have hA : MeasurableSet A := (isOpen_acceptsBlock (-T) T 0 M L).measurableSet
  have hE : MeasurableSet E := e.measurable hA
  have hWm : Measurable W := (measurable_extendTopBridge T L).comp e.measurable
  have hMap : (avoidanceBlockMeasure 1 (-T) T 0 M L).map (extendTopBridge T L) = Q.map W := by
    change (normalizedRestriction (blockBridgeMeasure 1 (-T) T 0 M L) A).map (extendTopBridge T L) =
      Q.map W
    rw [← he.map_eq, normalizedRestriction, Measure.restrict_map e.measurable hA,
      Measure.map_apply e.measurable hA, ← Measure.map_smul _ e.measurable.aemeasurable, Measure.map_map
        (measurable_extendTopBridge _ _) e.measurable]
    rfl
  have hAcc : ∀ᵐ p ∂Q, p ∈ E :=
    Measure.ae_smul_measure (ae_restrict_mem hE) _
  have hEnds : ∀ᵐ p ∂Q, ∀ i : Fin (M + 1),
      e p i unitTimeZero = L i (-T) ∧ e p i unitTimeOne = L i T :=
    Measure.ae_smul_measure
      ((he.quasiMeasurePreserving.ae (blockBridgeMeasure_endpoints_ae 1 (-T) T M L)).filter_mono
        (ae_mono Measure.restrict_le_self)) _
  have hKernel : ∀ᵐ p ∂Q,
      (fun z : Block m => (z, p.2)) ⁻¹' E = {z | AcceptsBlock (-T) T 0 m (W p) z} ∧
      blockBridgeMeasure 1 (-T) T 0 m (W p) = μ := by
    filter_upwards [hAcc, hEnds] with p hp hEndpoints
    refine ⟨Set.ext (fun z => nestedTop_acceptance_section hm hT L p hp z), ?_⟩
    rw [blockBridgeMeasure_eq_pi, show μ = blockBridgeMeasure 1 (-T) T 0 m L from rfl,
      blockBridgeMeasure_eq_pi]
    congr 1
    funext i
    simp only [zero_add]
    let j : Fin (M + 1) := Fin.castLE (Nat.succ_le_succ hm.le) i
    have ha : W p i (-T) = L i (-T) := by
      have h := (extendTopBridge_apply_physical hT L (e p) j unitTimeZero).trans (hEndpoints j).1
      simpa only [W, j, Function.comp_def, unitTimeZero, physicalTime_apply, ZeroMemClass.coe_zero, mul_zero, add_zero] using! h
    have hb : W p i T = L i T := by
      have ht : physicalTime (-T) T unitTimeOne = T := by simp [unitTimeOne]
      have h := (extendTopBridge_apply_physical hT L (e p) j unitTimeOne).trans (hEndpoints j).2
      simpa only [W, j, Function.comp_def, ht] using! h
    rw [ha, hb]
  dsimp only
  rw [hMap]
  constructor
  · apply (ae_map_iff hWm.aemeasurable (measurableSet_positiveTopBridge T 0 m)).mpr
    filter_upwards [normalizedRestriction_prod_section_pos μ ν hE, hKernel] with p hp hK
    rwa [hK.2, ← hK.1]
  · intro k sites hW f
    let F (Z : Block m) := f (evalTopBlock hT sites hW Z)
    let J := topGibbsTest hT sites hW f
    have hF : Measurable F := (f.continuous.comp (evalTopBlock hT sites hW).continuous).measurable
    have hJ : Measurable J := measurable_topGibbsTest hT sites hW f.continuous
    have hEval : Measurable (fun Z => f (finiteEval sites Z)) :=
      f.continuous.measurable.comp (measurable_finiteEval sites)
    rw [integral_map hWm.aemeasurable hEval.aestronglyMeasurable,
      integral_map hWm.aemeasurable hJ.aestronglyMeasurable]
    have hVal (p : U) : finiteEval sites (W p) = evalTopBlock hT sites hW p.1 := by
      funext i
      let j : Fin (M + 1) := ⟨(sites i).1, Nat.lt_succ_of_le ((hW i).1.trans hm.le)⟩
      let u := unitTimeOfInterval (-T) T ((neg_lt_zero.mpr hT).trans hT) ⟨(sites i).2, (hW i).2⟩
      have ht : physicalTime (-T) T u = (sites i).2 := by
        dsimp only [u]
        rw [physicalTime_apply, unitTimeOfInterval_val]
        field_simp [show T - -T ≠ 0 by linarith]
        ring
      change extendTopBridge T L (e p) j (sites i).2 = p.1 ⟨(sites i).1, _⟩ u
      rw [← ht, extendTopBridge_apply_physical hT L (e p) j u]
      exact congrArg (fun z : UnitPath => z u) (mergeTopTail_apply_top hm.le p j (hW i).1)
    have hEq : (∫ p, f (finiteEval sites (W p)) ∂Q) = ∫ p, F p.1 ∂Q :=
      integral_congr_ae (ae_of_all _ fun p => congrArg f (hVal p))
    rw [hEq]
    refine (normalizedRestriction_prod_integral μ ν hE hF (norm_nonneg f)
      (fun Z => f.norm_coe_le_norm (evalTopBlock hT sites hW Z))).trans ?_
    apply integral_congr_ae
    filter_upwards [hKernel] with p hp
    change (∫ z, F z ∂normalizedRestriction μ ((fun z : Block m => (z, p.2)) ⁻¹' E)) =
      topGibbsTest hT sites hW f (W p)
    rw [hp.1, ← hp.2]
    rfl

theorem eventually_prop20SmallBottom_lt :
    ∀ᶠ n in atTop, prop20SmallBottom n < prop20Bottom n := by
  filter_upwards [tendsto_prop20Size.eventually_ge_atTop 2] with n hn
  let x := prop20Size n
  have hx : 2 ≤ x := hn
  have hPow : x ^ (1 / 6 : ℝ) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith) (show (1 / 6 : ℝ) ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one x)
  have hSquare : 2 * x ≤ x ^ (2 : ℕ) := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ x)]
  have h15 : x ^ (2 : ℕ) ≤ x ^ (15 : ℕ) :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hSmall : (prop20SmallRank n : ℝ) ≤ x ^ (15 : ℕ) :=
    (prop20SmallRank_bounds n).2.trans ((mul_le_mul_of_nonneg_left hPow (by norm_num)).trans
      (hSquare.trans h15))
  have hNat : prop20SmallRank n ≤ (n + 1) ^ (15 : ℕ) := by
    have h' : (prop20SmallRank n : ℝ) ≤ ((n : ℝ) + 1) ^ (15 : ℕ) := hSmall
    exact_mod_cast h'
  have hL : 2 ≤ (n + 1) ^ 15 := by
    have h' : (2 : ℝ) ≤ (n : ℝ) + 1 := hx
    have hh : (2 : ℕ) ≤ n + 1 := by exact_mod_cast h'
    exact hh.trans (le_self_pow₀ (by omega) (by norm_num))
  unfold prop20SmallBottom prop20Bottom
  omega

/-- Identify the lower subblock after removing the first s lines. -/
def selectBridgeTail {M : ℕ} (s : ℕ) (hs : s ≤ M) (Z : Block M) : Block (M-s) :=
  fun i => Z ⟨s+i.val, by have := i.isLt; omega⟩

private theorem selectBridgeTail_merge {m M : ℕ} (hm : m < M)
    (u : Block m) (v : Block (M-(m+1))) :
    selectBridgeTail (m+1) hm (mergeTopTail hm.le (u, fun i =>
      v ⟨i.val, by have := i.isLt; omega⟩)) = v := by
  funext i
  unfold selectBridgeTail
  rw [mergeTopTail_apply_tail hm.le _ _ (by change m < m+1+i.val; omega)]
  change v ⟨m+1+i.val-(m+1), by have := i.isLt; omega⟩ = v i
  congr 1
  apply Fin.ext
  change m + 1 + i.val - (m+1) = i.val
  omega

private theorem nestedTail_acceptance_section {m M : ℕ} (hm : m < M) {T : ℝ}
    (hT : 0 < T) (L : Ensemble) (u : Block m) (v : Block (M-(m+1)))
    (hp : AcceptsBlock (-T) T 0 M L (mergeTopTail hm.le
      (u, fun i => v ⟨i.val, by have := i.isLt; omega⟩))) (Z : Block (M-(m+1))) :
    AcceptsBlock (-T) T 0 M L (mergeTopTail hm.le
      (u, fun i => Z ⟨i.val, by have := i.isLt; omega⟩)) ↔
      AcceptsBlock (-T) T (m+1) (M-(m+1))
        (extendTopBridge T L (mergeTopTail hm.le
          (u, fun i => v ⟨i.val, by have := i.isLt; omega⟩))) Z := by
  let P := mergeTopTail hm.le (u, fun i => v ⟨i.val, by have := i.isLt; omega⟩)
  let Q := mergeTopTail hm.le (u, fun i => Z ⟨i.val, by have := i.isLt; omega⟩)
  let W := extendTopBridge T L P
  let r := M-(m+1)
  have hTop (i : Fin (M+1)) (hi : i.val ≤ m) : Q i = P i := by
    rw [show Q i = u ⟨i.val, Nat.lt_succ_of_le hi⟩ from
      mergeTopTail_apply_top hm.le _ i hi]
    exact (mergeTopTail_apply_top hm.le
      (u, fun l => v ⟨l.val, by have := l.isLt; omega⟩) i hi).symm
  have hTail (i : Fin (M+1)) (hi : m < i.val) :
      Q i = Z ⟨i.val - (m+1), by omega⟩ := mergeTopTail_apply_tail hm.le _ i hi
  let j₀ : Fin M := ⟨m, hm⟩
  have hRoof (t : UnitTime) :
      W (m + 1 - 1) (physicalTime (-T) T t) = P j₀.castSucc t :=
    extendTopBridge_apply_physical hT L P j₀.castSucc t
  have hFloor (t : UnitTime) :
      W (m+1+r+1) (physicalTime (-T) T t) = L (0+M+1) (physicalTime (-T) T t) := by
    have he : m+1+r+1 = M+1 := by unfold r; omega
    change (extendTopBridge T L P) _ _ = _
    rw [he]
    simp only [extendTopBridge, dif_neg (Nat.not_succ_le_self M), zero_add]
  have hPair (i : Fin r) (t : UnitTime) :
      Q (⟨m+1+i.val, by have := i.isLt; unfold r at this; omega⟩ : Fin M).succ t <
        Q (⟨m+1+i.val, by have := i.isLt; unfold r at this; omega⟩ : Fin M).castSucc t ↔
        Z i.succ t < Z i.castSucc t := by
    let j : Fin M := ⟨m + 1 + i.val, by have := i.isLt; unfold r at this; omega⟩
    change Q j.succ t < Q j.castSucc t ↔ _
    rw [hTail j.succ (by dsimp [j]; omega), hTail j.castSucc (by dsimp [j]; omega)]
    have hs : (⟨j.succ.val - (m+1), by dsimp [j]; have := i.isLt; unfold r at this; omega⟩ : Fin (r+1)) = i.succ := by
      apply Fin.ext
      change m + 1 + i.val + 1 - (m+1) = i.val+1
      omega
    have hc : (⟨j.castSucc.val - (m+1), by dsimp [j]; have := i.isLt; unfold r at this; omega⟩ : Fin (r+1)) = i.castSucc := by
      apply Fin.ext
      change m + 1 + i.val - (m+1) = i.val
      omega
    rw [hs, hc]
  have hLast : Q (Fin.last M) = Z (Fin.last r) := by
    rw [hTail (Fin.last M) hm]
    congr 1
  have hFirst : Q j₀.succ = Z 0 := by
    rw [hTail j₀.succ (Nat.lt_succ_self _)]
    congr 1
    apply Fin.ext
    simp [j₀]
  constructor
  · intro h
    refine ⟨fun i t => (hPair i t).mp (h.1 _ t), fun t => ?_, fun _ t => ?_⟩
    · rw [hFloor t, ← hLast]
      exact h.2.1 t
    · rw [hRoof t, ← hFirst, ← hTop j₀.castSucc (le_rfl : m ≤ m)]
      exact h.1 j₀ t
  · intro h
    refine ⟨fun j t => ?_, fun t => ?_, fun hk => False.elim (Nat.lt_irrefl 0 hk)⟩
    · change Q j.succ t < Q j.castSucc t
      rcases lt_trichotomy j.val m with hj | hj | hj
      · rw [hTop j.succ (Nat.succ_le_of_lt hj), hTop j.castSucc hj.le]
        exact hp.1 j t
      · have he : j = j₀ := Fin.ext hj
        subst j
        rw [hFirst, hTop j₀.castSucc (le_rfl : m ≤ m), ← hRoof t]
        exact h.2.2 (Nat.succ_pos _) t
      · let i : Fin r := ⟨j.val-(m+1), by have := j.isLt; unfold r; omega⟩
        have he : (⟨m+1+i.val, by have := i.isLt; unfold r at this; omega⟩ : Fin M) = j :=
          Fin.ext (by dsimp [i]; omega)
        rw [← he]
        exact (hPair i t).mpr (h.1 i t)
    · change L (0+M+1) (physicalTime (-T) T t) < Q (Fin.last M) t
      rw [hLast, ← hFloor t]
      exact h.2.1 t

private def mergeTailTop {m M : ℕ} (hm : m < M) :
    (Block (M-(m+1)) × Block m) ≃ᵐ Block M :=
  let e : Fin (M-m) ≃ Fin (M-(m+1)+1) := finCongr (by omega)
  (MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.piCongrLeft (fun _ => UnitPath) e.symm))).trans (mergeTopTail hm.le)

private theorem mergeTailTop_apply {m M : ℕ} (hm : m < M)
    (p : Block (M-(m+1)) × Block m) :
    mergeTailTop hm p = mergeTopTail hm.le (p.2, fun i => p.1 ⟨i.val, by have := i.isLt; omega⟩) := by
  rfl


private theorem mergeTailTop_measurePreserving {m M : ℕ} (hm : m < M)
    (d a b : ℝ) (L : Ensemble) :
    MeasurePreserving (mergeTailTop hm)
      ((blockBridgeMeasure d a b (m+1) (M-(m+1)) L).prod (blockBridgeMeasure d a b 0 m L))
      (blockBridgeMeasure d a b 0 M L) := by
  let r := M-(m+1)
  let μ := blockBridgeMeasure d a b 0 m L
  let ν := blockBridgeMeasure d a b (m+1) r L
  let W (i : Fin (M-m)) :=
    affineUnitBridgeMeasure (Real.sqrt (d*(b-a))) (L (m+1+i) a) (L (m+1+i) b)
  let e : Fin (r+1) ≃ Fin (M-m) := finCongr (by unfold r; omega)
  letI (i : Fin (M-m)) : SigmaFinite (W i) := by unfold W; infer_instance
  have hν : ν = Measure.pi (fun i => W (e i)) := by
    rw [show ν = blockBridgeMeasure d a b (m+1) r L from rfl, blockBridgeMeasure_eq_pi]
    rfl
  have hPi := measurePreserving_piCongrLeft W e
  have hProd := (MeasurePreserving.id μ).prod hPi
  have hFull := (mergeTopTail_measurePreserving hm.le d a b L).comp hProd
  change MeasurePreserving (mergeTailTop hm) (ν.prod μ) _
  rw [hν]
  exact hFull.comp Measure.measurePreserving_swap

set_option maxHeartbeats 1050000 in
/-- Resampling the lower tail after the first m+1 paths of a finite bridge
block uses the sampled upper neighbor and the original lower neighbor. -/
theorem avoidingBridge_nestedTailEvent {m M : ℕ} (hm : m < M) {T : ℝ}
    (hT : 0 < T) (L : Ensemble) {H : Set (Block (M-(m+1)))} (hH : MeasurableSet H) :
    let μ := avoidanceBlockMeasure 1 (-T) T 0 M L
    (∀ᵐ Z ∂μ, 0 < blockBridgeMeasure 1 (-T) T (m+1) (M-(m+1)) (extendTopBridge T L Z)
      {p | AcceptsBlock (-T) T (m+1) (M-(m+1)) (extendTopBridge T L Z) p}) ∧
    μ (selectBridgeTail (m+1) hm ⁻¹' H) =
      ∫⁻ Z, avoidanceBlockMeasure 1 (-T) T (m+1) (M-(m+1)) (extendTopBridge T L Z) H ∂μ := by
  let r := M-(m+1)
  let U := Block r × Block m
  let μ := blockBridgeMeasure 1 (-T) T (m+1) r L
  let ν := blockBridgeMeasure 1 (-T) T 0 m L
  let e : U ≃ᵐ Block M := mergeTailTop hm
  let A : Set (Block M) := {Z | AcceptsBlock (-T) T 0 M L Z}
  let E : Set U := e ⁻¹' A
  let Q := normalizedRestriction (μ.prod ν) E
  let W := extendTopBridge T L ∘ e
  let extLaw := avoidanceBlockMeasure 1 (-T) T 0 M L
  have he := mergeTailTop_measurePreserving hm 1 (-T) T L
  have hA : MeasurableSet A := (isOpen_acceptsBlock (-T) T 0 M L).measurableSet
  have hE : MeasurableSet E := e.measurable hA
  have hMap : Q.map e = extLaw := by
    change Q.map e = normalizedRestriction (blockBridgeMeasure 1 (-T) T 0 M L) A
    rw [← he.map_eq, normalizedRestriction, Measure.restrict_map e.measurable hA,
      Measure.map_apply e.measurable hA, ← Measure.map_smul _ e.measurable.aemeasurable]
    rfl
  have hAcc : ∀ᵐ p ∂Q, p ∈ E :=
    Measure.ae_smul_measure (ae_restrict_mem hE) _
  have hEnds : ∀ᵐ p ∂Q, ∀ i : Fin (M+1),
      e p i unitTimeZero = L i (-T) ∧ e p i unitTimeOne = L i T :=
    Measure.ae_smul_measure
      ((he.quasiMeasurePreserving.ae (blockBridgeMeasure_endpoints_ae 1 (-T) T M L)).filter_mono
        (ae_mono Measure.restrict_le_self)) _
  have hKernel : ∀ᵐ p ∂Q,
      (fun z : Block r => (z, p.2)) ⁻¹' E = {z | AcceptsBlock (-T) T (m+1) r (W p) z} ∧
      blockBridgeMeasure 1 (-T) T (m+1) r (W p) = μ := by
    filter_upwards [hAcc, hEnds] with p hp hEndpoints
    have hP : AcceptsBlock (-T) T 0 M L
        (mergeTopTail hm.le (p.2, fun i => p.1 ⟨i.val, by have := i.isLt; omega⟩)) := by
      change AcceptsBlock (-T) T 0 M L (mergeTailTop hm p) at hp
      rwa [mergeTailTop_apply] at hp
    refine ⟨?_, ?_⟩
    · apply Set.ext
      intro z
      change AcceptsBlock (-T) T 0 M L (mergeTailTop hm (z,p.2)) ↔
        AcceptsBlock (-T) T (m+1) r (extendTopBridge T L (mergeTailTop hm p)) z
      rw [mergeTailTop_apply, mergeTailTop_apply]
      exact nestedTail_acceptance_section hm hT L p.2 p.1 hP z
    · rw [blockBridgeMeasure_eq_pi, show μ = blockBridgeMeasure 1 (-T) T (m+1) r L from rfl,
        blockBridgeMeasure_eq_pi]
      congr 1
      funext i
      let j : Fin (M+1) := ⟨m+1+i.val, by have := i.isLt; unfold r at this; omega⟩
      have ha : W p (m+1+i.val) (-T) = L (m+1+i.val) (-T) := by
        have h := (extendTopBridge_apply_physical hT L (e p) j unitTimeZero).trans (hEndpoints j).1
        simpa only [W, j, Function.comp_def, unitTimeZero, physicalTime_apply, ZeroMemClass.coe_zero, mul_zero, add_zero] using! h
      have hb : W p (m+1+i.val) T = L (m+1+i.val) T := by
        have ht : physicalTime (-T) T unitTimeOne = T := by simp [unitTimeOne]
        have h := (extendTopBridge_apply_physical hT L (e p) j unitTimeOne).trans (hEndpoints j).2
        simpa only [W, j, Function.comp_def, ht] using! h
      rw [ha, hb]
  dsimp only
  change (∀ᵐ Z ∂extLaw, _) ∧ extLaw _ = _
  rw [← hMap]
  constructor
  · apply (ae_map_iff e.measurable.aemeasurable ((measurable_extendTopBridge T L)
      (measurableSet_positiveTopBridge T (m+1) r))).mpr
    filter_upwards [normalizedRestriction_prod_section_pos μ ν hE, hKernel] with p hp hK
    change 0 < blockBridgeMeasure 1 (-T) T (m+1) r (W p)
      {z | AcceptsBlock (-T) T (m+1) r (W p) z}
    rw [hK.2, ← hK.1]
    exact hp
  · have hSelect : Measurable (selectBridgeTail (m+1) hm) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have hEv (p : U) : selectBridgeTail (m+1) hm (e p) = p.1 := by
      change selectBridgeTail (m+1) hm (mergeTailTop hm p) = p.1
      rw [mergeTailTop_apply, selectBridgeTail_merge]
    have hBdd (p : Block r) : ‖H.indicator (1 : Block r → ℝ) p‖ ≤ 1 := by
      by_cases hp : p ∈ H
      · rw [indicator_of_mem hp, Pi.one_apply, norm_one]
      · rw [indicator_of_notMem hp, norm_zero]
        exact zero_le_one
    have hInner := normalizedRestriction_prod_integral μ ν hE
      (measurable_const.indicator hH) (by norm_num) hBdd
    let V : Block M → ℝ≥0∞ := fun Z =>
      avoidanceBlockMeasure 1 (-T) T (m+1) r (extendTopBridge T L Z) H
    have hV : Measurable V :=
      (Kernel.measurable_coe (avoidanceKernel 1 (-T) T (m+1) r) hH).comp
        (measurable_extendTopBridge T L)
    have hFinite (p : U) : V (e p) ≠ ∞ :=
      (le_trans (measure_mono (subset_univ H))
        (avoidanceBlockMeasure_univ_le_one 1 (-T) T (m+1) r (W p))).trans_lt
          ENNReal.one_lt_top |>.ne
    have hInnerEq (p : U) (hK : (fun z : Block r => (z,p.2)) ⁻¹' E =
        {z | AcceptsBlock (-T) T (m+1) r (W p) z} ∧
        blockBridgeMeasure 1 (-T) T (m+1) r (W p) = μ) :
        (∫ z, H.indicator (1 : Block r → ℝ) z
          ∂normalizedRestriction μ ((fun z => (z,p.2)) ⁻¹' E)) = (V (e p)).toReal := by
      rw [integral_indicator_one hH, measureReal_def, hK.1, ← hK.2]
      rfl
    have hEq := hInner.trans (integral_congr_ae (hKernel.mono hInnerEq))
    have hM : Measurable (fun p : U => V (e p)) := hV.comp e.measurable
    change (∫ p, H.indicator (1 : Block r → ℝ) p.1 ∂Q) =
      ∫ p : U, (V (e p)).toReal ∂Q at hEq
    rw [integral_toReal hM.aemeasurable (ae_of_all _ fun p => lt_top_iff_ne_top.mpr (hFinite p))] at hEq
    have hLeft : (∫ p, H.indicator (1 : Block r → ℝ) p.1 ∂Q) =
        ((Q.map e) (selectBridgeTail (m+1) hm ⁻¹' H)).toReal := by
      rw [Measure.map_apply e.measurable (hSelect hH), ← measureReal_def,
        ← integral_indicator_one (e.measurable (hSelect hH))]
      apply integral_congr_ae
      apply ae_of_all
      intro p
      change H.indicator (1 : Block r → ℝ) p.1 = (e ⁻¹' (selectBridgeTail (m+1) hm ⁻¹' H)).indicator 1 p
      by_cases hp : p.1 ∈ H
      · rw [indicator_of_mem hp, indicator_of_mem (by simpa only [mem_preimage, hEv] using hp),
          Pi.one_apply, Pi.one_apply]
      · rw [indicator_of_notMem hp, indicator_of_notMem (by simpa only [mem_preimage, hEv] using hp)]
    rw [hLeft] at hEq
    change (Q.map e) _ = ∫⁻ Z, V Z ∂extLaw
    rw [← hMap, lintegral_map hV e.measurable]
    apply (ENNReal.toReal_eq_toReal_iff' _ _).mp hEq
    · rw [hMap]
      exact ((measure_mono (subset_univ _)).trans
        (avoidanceBlockMeasure_univ_le_one 1 (-T) T 0 M L)).trans_lt ENNReal.one_lt_top |>.ne
    · have hMass : ∫⁻ p, V (e p) ∂Q ≤ 1 := by
        calc
          _ ≤ ∫⁻ _ : U, (1 : ℝ≥0∞) ∂Q := lintegral_mono fun p =>
            (measure_mono (subset_univ H)).trans (avoidanceBlockMeasure_univ_le_one 1 (-T) T (m+1) r (W p))
          _ = Q univ := by rw [lintegral_const, one_mul]
          _ ≤ 1 := normalizedRestriction_univ_le_one (μ.prod ν) E
      exact (hMass.trans_lt ENNReal.one_lt_top).ne

theorem avoidingBridge_nestedTailEvent_of_pos {s M : ℕ} (hs : 0 < s) (hSM : s ≤ M) {T : ℝ}
    (hT : 0 < T) (L : Ensemble) {H : Set (Block (M-s))} (hH : MeasurableSet H) :
    let μ := avoidanceBlockMeasure 1 (-T) T 0 M L
    (∀ᵐ Z ∂μ, 0 < blockBridgeMeasure 1 (-T) T s (M-s) (extendTopBridge T L Z)
      {p | AcceptsBlock (-T) T s (M-s) (extendTopBridge T L Z) p}) ∧
    μ (selectBridgeTail s hSM ⁻¹' H) =
      ∫⁻ Z, avoidanceBlockMeasure 1 (-T) T s (M-s) (extendTopBridge T L Z) H ∂μ := by
  cases s with
  | zero => omega
  | succ k => exact avoidingBridge_nestedTailEvent (by omega : k < M) hT L hH

/-- The nested resampling condition in the proof of Proposition 20.1
holds for its finite conditioned bridge laws. -/
theorem hasProp20NestedTopResampling : HasProp20NestedTopResampling := by
  filter_upwards [eventually_prop20SmallBottom_lt] with n hn L hAcc
  exact avoidingBridge_nestedTopResampling hn (pos_prop20Radius n) L


/-- The only probabilistic bridge event in Lemma 20.2 is the
small-rank floor profile on the entire resampling interval. -/
def prop20SmallFloorGood (n : ℕ) : Set Ensemble :=
  {Z | ∀ t ∈ Icc (-prop20Radius n) (prop20Radius n),
    |Z (prop20SmallBottom n + 1) t - airyReferenceHeight (prop20SmallBottom n + 1) t| ≤
      prop20SmallFloorError n}

theorem measurableSet_prop20SmallFloorGood (n : ℕ) :
    MeasurableSet (prop20SmallFloorGood n) := by
  let j := prop20SmallBottom n + 1
  let T := prop20Radius n
  have hEq : prop20SmallFloorGood n =
      ⋂ t : Icc (-T) T, {Z : Ensemble | |Z j t - airyReferenceHeight j t| ≤ prop20SmallFloorError n} := by
    ext Z
    simp only [prop20SmallFloorGood, mem_setOf_eq, mem_iInter, Subtype.forall, j, T]
  rw [hEq]
  apply IsClosed.measurableSet
  exact isClosed_iInter fun t : Icc (-T) T =>
    isClosed_le ((((continuous_eval_const (x := (t : ℝ))).comp (continuous_apply j)).sub
      continuous_const).abs) continuous_const

/-- Lemma 20.2 stated as uniform convergence of its exceptional
probabilities, using exactly its rank-dependent tolerance. -/
def HasProp20SmallFloorRigidity (bad : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ (L : Ensemble), FitsProp20Boundary n L →
    ∀ hAcc : 0 < blockBridgeMeasure 1 (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L
      {Z | AcceptsBlock (-prop20Radius n) (prop20Radius n) 0 (prop20Bottom n) L Z},
    (prop20ExtendedBridgeLaw n L hAcc : Measure Ensemble).real (prop20SmallFloorGood n)ᶜ ≤ bad n

set_option maxHeartbeats 900000 in
/-- The prescribed endpoints are pinned almost surely, so adding their
bounds to the floor event does not change the exceptional probability. -/
theorem HasProp20SmallFloorRigidity.to_boundaryControl {bad : ℕ → ℝ}
    (hFloor : HasProp20SmallFloorRigidity bad) : HasProp20SmallBoundaryControl bad := by
  filter_upwards [hFloor, eventually_prop20SmallBottom_lt] with n hn hSmall L hFit hAcc
  let T := prop20Radius n
  let M := prop20Bottom n
  let m := prop20SmallBottom n
  let W := extendTopBridge (m := M) T L
  let ρ := avoidanceBlockMeasure 1 (-T) T 0 M L
  let μ : Measure Ensemble := prop20ExtendedBridgeLaw n L hAcc
  have hEnd : ∀ᵐ Z ∂ρ, ∀ i : Fin (M + 1),
      Z i unitTimeZero = L i (-T) ∧ Z i unitTimeOne = L i T :=
    Measure.ae_smul_measure ((blockBridgeMeasure_endpoints_ae 1 (-T) T M L).filter_mono
      (ae_mono Measure.restrict_le_self)) _
  have hEq : μ (prop20BridgeGood n)ᶜ = μ (prop20SmallFloorGood n)ᶜ := by
    change (ρ.map W) (prop20BridgeGood n)ᶜ = (ρ.map W) (prop20SmallFloorGood n)ᶜ
    have hBg : MeasurableSet (prop20BridgeGood n) := measurableSet_topProfileEvent _ _ _ _ _
    rw [Measure.map_apply (measurable_extendTopBridge T L) hBg.compl,
      Measure.map_apply (measurable_extendTopBridge T L) (measurableSet_prop20SmallFloorGood n).compl]
    apply measure_congr
    filter_upwards [hEnd] with Z hp
    change W Z ∉ prop20BridgeGood n ↔ W Z ∉ prop20SmallFloorGood n
    apply not_congr
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    intro i hi t ht
    let j : Fin (M + 1) := ⟨i, Nat.lt_succ_of_le (hi.trans hSmall.le)⟩
    have hZL : W Z i (-T) = L i (-T) := by
      have hx := (extendTopBridge_apply_physical (pos_prop20Radius n) L Z j unitTimeZero).trans (hp j).1
      simpa only [W, j, Function.comp_def, unitTimeZero, physicalTime_apply, ZeroMemClass.coe_zero, mul_zero, add_zero] using! hx
    have hZR : W Z i T = L i T := by
      have hTime : physicalTime (-T) T unitTimeOne = T := by simp [unitTimeOne]
      have hx := (extendTopBridge_apply_physical (pos_prop20Radius n) L Z j unitTimeOne).trans (hp j).2
      change W Z i (physicalTime (-T) T unitTimeOne) = L i T at hx
      rwa [hTime] at hx
    have hh := hFit.1 j
    change |L i (-T) - airyReferenceHeight i (-T)| + |L i T - airyReferenceHeight i T| ≤
      prop20SandwichEndpointError n i at hh
    rcases mem_insert_iff.mp ht with rfl | ht
    · change |W Z i (-T) - airyReferenceHeight i (-T)| ≤ _
      rw [hZL]
      linarith only [hh, abs_nonneg (L i T - airyReferenceHeight i T)]
    · have hEq : t = T := mem_singleton_iff.mp ht
      subst t
      change |W Z i T - airyReferenceHeight i T| ≤ _
      rw [hZR]
      linarith only [hh, abs_nonneg (L i (-T) - airyReferenceHeight i (-T))]
  change μ.real (prop20BridgeGood n)ᶜ ≤ bad n
  rw [measureReal_def, hEq]
  exact hn L hFit hAcc

/-- Proposition 20.1 follows from the small-floor estimate and the
comparison Airy exteriors through verified finite bridge resampling. -/
theorem hasProp20BridgeLimit_of_floorRigidity
    {A : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (A : Measure Ensemble))
    (hS : HasBrownianGibbs 1 ((A : Measure Ensemble).map scaledParabolicAiry))
    {bad badL badU : ℕ → ℝ}
    (hBad : Tendsto bad atTop (𝓝 0)) (hBadL : Tendsto badL atTop (𝓝 0))
    (hBadU : Tendsto badU atTop (𝓝 0))
    (hFloor : HasProp20SmallFloorRigidity bad)
    (hAiry : HasProp20AirySandwichControl ((A : Measure Ensemble).map scaledParabolicAiry) badL badU) :
    HasProp20BridgeLimit ((A : Measure Ensemble).map scaledParabolicAiry) :=
  hasProp20BridgeLimit_of_smallBoundary hA hS hBad hBadL hBadU hFloor.to_boundaryControl hAiry
    hasProp20NestedTopResampling

end

end AggarwalHuang
