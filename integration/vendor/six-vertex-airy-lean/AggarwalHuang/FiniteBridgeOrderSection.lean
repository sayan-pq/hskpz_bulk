import AggarwalHuang.FiniteBridgeSubsetResample

/-!
# The chamber constraint in a consecutive rank section
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams Brownian Dyson LineEnsemble

noncomputable section

def descendingBridgeRank {n : ℕ} (p : BridgeFamily n) (j : ℕ) (hj : j < n) : UnitPath :=
  p (Fin.rev ⟨j,hj⟩)

def consecutiveRankEmbedding {m n : ℕ} (k : ℕ) (hk : k+m < n) : Fin (m+1) ↪ Fin n :=
  ⟨fun i => Fin.rev ⟨k+i.val,(Nat.add_le_add_left (Nat.lt_succ_iff.mp i.isLt) k).trans_lt hk⟩,
    fun i l he => Fin.ext (by
      have q := congrArg (fun i : Fin n => i.rev.val) he
      simp only [Fin.rev_rev] at q
      omega)⟩

theorem replaceBridgeSubset_rank_in {m n : ℕ} {k : ℕ} (hk : k+m < n) (p : BridgeFamily n)
    (z : Block m) {j : ℕ} (hj : j ∈ Icc k (k+m)) :
    descendingBridgeRank (replaceBridgeSubset (consecutiveRankEmbedding k hk) p z) j
      (hj.2.trans_lt hk) = z ⟨j-k,by have := hj.1; have := hj.2; omega⟩ := by
  let i : Fin (m+1) := ⟨j-k,by have := hj.1; have := hj.2; omega⟩
  have he : Fin.rev ⟨j,hj.2.trans_lt hk⟩ = consecutiveRankEmbedding k hk i := by
    apply Fin.rev_injective
    change (Fin.rev (Fin.rev ⟨j, _⟩) : Fin n) = Fin.rev (Fin.rev ⟨k + i.val, _⟩)
    simp only [Fin.rev_rev]
    apply Fin.ext
    change j = k+(j-k)
    have hkj := hj.1
    omega
  unfold descendingBridgeRank
  rw [he,replaceBridgeSubset_at_pick]

theorem replaceBridgeSubset_rank_out {m n : ℕ} {k : ℕ} (hk : k+m < n) (p : BridgeFamily n)
    (z : Block m) {j : ℕ} (hjn : j < n) (hj : j ∉ Icc k (k+m)) :
    descendingBridgeRank (replaceBridgeSubset (consecutiveRankEmbedding k hk) p z) j hjn =
      descendingBridgeRank p j hjn := by
  unfold descendingBridgeRank
  apply replaceBridgeSubset_off_pick
  rintro ⟨i,he⟩
  have h := congrArg (fun l : Fin n => l.rev.val) he
  change ((Fin.rev (⟨k+i.val,_⟩ : Fin n)).rev).val = ((Fin.rev (⟨j,hjn⟩ : Fin n)).rev).val at h
  simp only [Fin.rev_rev] at h
  apply hj
  change k ≤ j ∧ j ≤ k+m
  omega

theorem strictlyOrderedBridges_iff_descending_adjacent {n : ℕ} (p : BridgeFamily n) :
    p ∈ strictlyOrderedBridges n ↔ ∀ (j : ℕ) (hj : j+1 < n) (u : UnitTime),
      descendingBridgeRank p (j+1) hj u < descendingBridgeRank p j (by omega) u := by
  constructor
  · intro h j hj t
    change p (Fin.rev ⟨j+1,hj⟩) t < p (Fin.rev ⟨j,by omega⟩) t
    exact h t (Fin.rev_lt_rev.mpr (Nat.lt_succ_self _))
  · intro h t
    cases n with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      let f (i : Fin (n+1)) := p i.rev t
      have hF : StrictAnti f := Fin.strictAnti_iff_succ_lt.mpr fun i =>
        h i.val (Nat.succ_lt_succ i.isLt) t
      intro i j hij
      have hh := hF (Fin.rev_lt_rev.mpr hij)
      simpa only [f,Fin.rev_rev] using hh

def localSegmentParameter (a b t : ℝ) : UnitTime :=
  ⟨min 1 (max 0 ((t-a)/(b-a))),
    le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem continuous_localSegmentParameter (a b : ℝ) : Continuous (localSegmentParameter a b) :=
  (continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))).subtype_mk _

theorem localSegmentParameter_physical {a b : ℝ} (hab : a < b) (t : UnitTime) :
    localSegmentParameter a b (physicalTime a b t) = t := by
  apply Subtype.ext
  change min 1 (max 0 ((physicalTime a b t-a)/(b-a))) = t.val
  have h : (physicalTime a b t-a)/(b-a) = t.val := by
    rw [physicalTime_apply,add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hab.ne')]
  rw [h,max_eq_right t.property.1,min_eq_right t.property.2]

def affineSegmentEnsemble {n : ℕ} (a b c v : ℝ) (p : BridgeFamily n) : Ensemble := fun j =>
  if hj : j < n then
    c • ((descendingBridgeRank p j hj).comp
      ⟨localSegmentParameter a b,continuous_localSegmentParameter a b⟩) + ContinuousMap.const _ v
  else 0

theorem affineSegmentEnsemble_apply_physical {n : ℕ} {a b : ℝ} (hab : a < b) (c v : ℝ)
    (p : BridgeFamily n) {j : ℕ} (hj : j < n) (t : UnitTime) :
    affineSegmentEnsemble a b c v p j (physicalTime a b t) =
      c*descendingBridgeRank p j hj t+v := by
  simp only [affineSegmentEnsemble,dif_pos hj,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,ContinuousMap.comp_apply,ContinuousMap.coe_mk,ContinuousMap.const_apply,
    localSegmentParameter_physical hab]

def affineResampledBlock {m : ℕ} (c v : ℝ) (z : Block m) : Block m :=
  fun i => c • z i + ContinuousMap.const _ v

theorem measurable_affineResampledBlock (m : ℕ) (c v : ℝ) :
    Measurable (affineResampledBlock (m := m) c v) :=
  (continuous_pi fun i => ((continuous_apply i).const_smul c).add continuous_const).measurable

@[simp]
theorem affineResampledBlock_apply {m : ℕ} (c v : ℝ) (z : Block m) (i : Fin (m+1)) (t : UnitTime) :
    affineResampledBlock c v z i t = c*z i t+v := rfl

theorem ordered_replacedBridgeSubset_iff_acceptsBlock {m n : ℕ} {k : ℕ}
    (hk : k+m+1 < n) {a b c v : ℝ} (hab : a < b) (hc : 0 < c)
    (p : BridgeFamily n) (hp : p ∈ strictlyOrderedBridges n) (z : Block m) :
    replaceBridgeSubset (consecutiveRankEmbedding k (by omega : k+m < n)) p z ∈ strictlyOrderedBridges n ↔
      AcceptsBlock a b k m (affineSegmentEnsemble a b c v p) (affineResampledBlock c v z) := by
  have hkn : k+m < n := by omega
  let q := replaceBridgeSubset (consecutiveRankEmbedding k hkn) p z
  have hi {j : ℕ} (hj : j ∈ Icc k (k+m)) (u : UnitTime) :
      descendingBridgeRank q j (hj.2.trans_lt hkn) u = z ⟨j-k,by have := hj.1; have := hj.2; omega⟩ u :=
    congrArg (fun f : UnitPath => f u) (replaceBridgeSubset_rank_in hkn p z hj)
  have ho {j : ℕ} (hjn : j < n) (hj : j ∉ Icc k (k+m)) (u : UnitTime) :
      descendingBridgeRank q j hjn u = descendingBridgeRank p j hjn u :=
    congrArg (fun f : UnitPath => f u) (replaceBridgeSubset_rank_out hkn p z hjn hj)
  have hOrd := (strictlyOrderedBridges_iff_descending_adjacent p).mp hp
  change q ∈ strictlyOrderedBridges n ↔ _
  rw [strictlyOrderedBridges_iff_descending_adjacent q]
  constructor
  · intro h
    refine ⟨fun i t => ?_,fun t => ?_,fun hK t => ?_⟩
    · let j := k+i.val
      have hA : j ∈ Icc k (k+m) := ⟨by omega, by have := i.isLt; omega⟩
      have hB : j+1 ∈ Icc k (k+m) := ⟨by omega, by have := i.isLt; omega⟩
      have hh := h j (hB.2.trans_lt hkn) t
      rw [hi hA t,hi hB t] at hh
      have e₁ : (⟨j-k,by have := i.isLt; omega⟩ : Fin (m+1)) = i.castSucc :=
        Fin.ext (by change k+i.val-k = i.val; omega)
      have e₂ : (⟨j+1-k,by have := i.isLt; omega⟩ : Fin (m+1)) = i.succ :=
        Fin.ext (by change k+i.val+1-k = i.val+1; omega)
      rw [e₁,e₂] at hh
      simp only [affineResampledBlock_apply,add_lt_add_iff_right,mul_lt_mul_iff_right₀ hc]
      exact hh
    · have hA : k+m ∈ Icc k (k+m) := ⟨by omega,le_rfl⟩
      have hB : k+m+1 ∉ Icc k (k+m) := fun h => by have := h.2; omega
      have hh := h (k+m) hk t
      rw [hi hA t,ho hk hB t] at hh
      have he : (⟨k+m-k,by omega⟩ : Fin (m+1)) = Fin.last m := Fin.ext (by simp)
      rw [he] at hh
      rw [affineSegmentEnsemble_apply_physical hab _ _ p hk t,affineResampledBlock_apply,
        add_lt_add_iff_right,mul_lt_mul_iff_right₀ hc]
      exact hh
    · have hA : k-1 ∉ Icc k (k+m) := fun h => by have := h.1; omega
      have hB : k ∈ Icc k (k+m) := ⟨le_rfl,by omega⟩
      have hj : k-1 < n := by omega
      have hEQ : k-1+1 = k := by omega
      have hh := h (k-1) (by omega) t
      simp only [hEQ] at hh
      rw [hi hB t,ho hj hA t] at hh
      have he : (⟨k-k,by omega⟩ : Fin (m+1)) = 0 := Fin.ext (Nat.sub_self _)
      rw [he] at hh
      rw [affineSegmentEnsemble_apply_physical hab _ _ p hj t,affineResampledBlock_apply,
        add_lt_add_iff_right,mul_lt_mul_iff_right₀ hc]
      exact hh
  · rintro ⟨hInner,hBottom,hTop⟩ j hj t
    by_cases hL : j < k
    · have hA : j ∉ Icc k (k+m) := fun h => hL.not_ge h.1
      rw [ho (by omega) hA t]
      by_cases hB : j+1 < k
      · rw [ho hj (fun h => hB.not_ge h.1) t]
        exact hOrd j hj t
      · have hEQ : j+1 = k := by omega
        simp only [hEQ]
        have hK : k ∈ Icc k (k+m) := ⟨le_rfl,by omega⟩
        rw [hi hK t]
        have he : (⟨k-k,by omega⟩ : Fin (m+1)) = 0 := Fin.ext (Nat.sub_self _)
        rw [he]
        have h := hTop (by omega) t
        rw [affineResampledBlock_apply,affineSegmentEnsemble_apply_physical hab _ _ p (by omega) t,
          add_lt_add_iff_right,mul_lt_mul_iff_right₀ hc] at h
        have hEQ' : k-1 = j := by omega
        simpa only [hEQ'] using h
    · by_cases hM : j < k+m
      · have hA : j ∈ Icc k (k+m) := ⟨by omega,hM.le⟩
        have hB : j+1 ∈ Icc k (k+m) := ⟨by omega,by omega⟩
        rw [hi hA t,hi hB t]
        let i : Fin m := ⟨j-k,by omega⟩
        have h := hInner i t
        simp only [affineResampledBlock_apply,add_lt_add_iff_right,mul_lt_mul_iff_right₀ hc] at h
        have e₁ : (⟨j-k,by omega⟩ : Fin (m+1)) = i.castSucc := rfl
        have e₂ : (⟨j+1-k,by omega⟩ : Fin (m+1)) = i.succ := Fin.ext (by
          change j+1-k = j-k+1
          omega)
        rwa [e₁,e₂]
      · by_cases hE : j = k+m
        · subst j
          rw [hi (show k+m ∈ Icc k (k+m) from ⟨by omega,le_rfl⟩) t,
            ho hj (fun h => by have := h.2; omega) t]
          have he : (⟨k+m-k,by omega⟩ : Fin (m+1)) = Fin.last m := Fin.ext (by simp)
          rw [he]
          have h := hBottom t
          rwa [affineSegmentEnsemble_apply_physical hab _ _ p hk t,affineResampledBlock_apply,
            add_lt_add_iff_right,mul_lt_mul_iff_right₀ hc] at h
        · rw [ho (j := j) (by omega) (fun h => by have := h.2; omega) t,
            ho (j := j+1) hj (fun h => by have := h.2; omega) t]
          exact hOrd j hj t

end

end AggarwalHuang
