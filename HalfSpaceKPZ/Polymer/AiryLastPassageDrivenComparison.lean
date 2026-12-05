module

public import HalfSpaceKPZ.Polymer.AiryBridgeBrownianDecomposition
public import HalfSpaceKPZ.Polymer.LineEnsembleAffineRescaling

/-! # Deterministic comparison for the driven Airy bridges -/

noncomputable section
public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

namespace HalfSpaceKPZ.Polymer

/-- Extend the compact observation window by its endpoint values. -/
@[expose] def airyBridgeExtendWindowPaths {k : ℕ} {D : ℝ≥0}
    (f : Fin k → C(Iic D,ℝ)) (i : ℕ) : C(ℝ,ℝ) :=
  if hi : i < k then (f ⟨i,hi⟩).comp
    ⟨fun x ↦ ⟨min x.toNNReal D,min_le_right _ _⟩,
      (continuous_real_toNNReal.min continuous_const).subtype_mk _⟩ else 0

theorem measurable_airyBridgeExtendWindowPaths {k : ℕ} {D : ℝ≥0} :
    Measurable (airyBridgeExtendWindowPaths (k := k) (D := D)) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i < k
  · simp only [airyBridgeExtendWindowPaths, dite_eq_left hi]
    exact (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply _)
  · simp only [airyBridgeExtendWindowPaths,dite_eq_right hi]
    exact measurable_const

theorem airyBridgeExtendWindowPaths_slab {k m : ℕ} {T : ℝ≥0}
    (f : Fin k → C(Iic ((m+1:ℕ)*T),ℝ)) (r : Fin (m+1)) (i : Fin k) {s : ℝ≥0} (hs : s ≤ T) :
    airyBridgeExtendWindowPaths f i.val ((airyBridgeGridTime (m+1) T r.castSucc:ℝ)+(s:ℝ)) =
      airyBridgeSplitWindow m k T f r i ⟨s,hs⟩ := by
  simp only [airyBridgeExtendWindowPaths,dite_eq_left i.isLt,airyBridgeSplitWindow,ContinuousMap.comp_apply]
  congr 1
  apply Subtype.ext
  let τ := airyBridgeGridInclusion m T r ⟨s,hs⟩
  change min (((airyBridgeGridTime (m+1) T r.castSucc:ℝ)+(s:ℝ)).toNNReal) _ = τ.val
  rw [← NNReal.coe_add,Real.toNNReal_coe]
  have hτ : τ.val = airyBridgeGridTime (m+1) T r.castSucc+s := rfl
  rw [← hτ]
  exact min_eq_left τ.property

/-- The Brownian comparison ensemble has variance two. -/
@[expose] def dov63BrownianLines (p : ℕ → C(ℝ≥0,ℝ)) : ℕ → C(ℝ,ℝ) :=
  lineEnsembleAffineRescale (brownianMelonDriverLines p) 0 1 (sqrt 2) 0 (fun _ ↦ 0)

theorem dov63BrownianLines_apply (p : ℕ → C(ℝ≥0,ℝ)) (i : ℕ) (s : ℝ≥0) :
    dov63BrownianLines p i s = sqrt 2*p i s := by
  simp [dov63BrownianLines,lineEnsembleAffineRescale,brownianMelonDriverLines]

theorem airyBridgeSplitWindow_of_pins {n m k : ℕ} (hk : k ≤ n+1)
    {T : ℝ≥0} (hT : 0 < T) (f : AiryBridgeSlabs n (m+1)) (z : AiryBridgeExterior n (m+1))
    (hPins : ∀ r i, f r i 0 = z.1 r.castSucc i ∧ f r i T = z.1 r.succ i) :
    airyBridgeSplitWindow m k T (airyBridgeStitchWindow m k T (airyBridgeTopReadout hk T f)) =
      airyBridgeTopReadout hk T f := by
  obtain ⟨W,hW⟩ := airyBridgeSlab_mem_range_split_of_matching m k hT (airyBridgeTopReadout hk T f) (by
    intro j i
    change f j.castSucc (Fin.castLE hk i) T = f j.succ (Fin.castLE hk i) 0
    rw [(hPins j.castSucc (Fin.castLE hk i)).2,(hPins j.succ (Fin.castLE hk i)).1,
      show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl])
  rw [← hW,airyBridgeStitchWindow_split _ _ hT]

set_option maxHeartbeats 1500000 in
/-- Drive interior isolated bridges by the Brownian increment. A slope
bound and the bounds for the active boxes control the last-passage error. -/
theorem abs_dov63_lastPassage_driven_sub_brownian {k m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {x wA wB δ : ℝ} (hx : 0 ≤ x) (hxT : x ≤ ((m+1:ℕ):ℝ)*(T:ℝ))
    (hwA : 0 ≤ wA) (hwB : 0 ≤ wB) (N : ℕ)
    (z : AiryBridgeExterior (2*k+1) (m+1))
    (f : AiryBridgeSlabs (2*k+1) (m+1)) (p : ℕ → C(ℝ≥0,ℝ))
    (hPins : ∀ r i, f r i 0 = z.1 r.castSucc i ∧ f r i T = z.1 r.succ i)
    (hA : ∀ (r : Fin (m+1)) (i : Fin (k+1)) (s u : ℝ≥0), s ≤ T → u ≤ T →
      |f r (Fin.castLE (by omega) i) s-f r (Fin.castLE (by omega) i) u| ≤ wA)
    (hB : ∀ (r : Fin (m+1)) (i : Fin (k+1)) (s : ℝ≥0), s ≤ T →
      |dov63BrownianLines p i.val ((airyBridgeGridTime (m+1) T r.castSucc:ℝ)+(s:ℝ))-
        dov63BrownianLines p i.val (airyBridgeGridTime (m+1) T r.castSucc:ℝ)| ≤ wB)
    (hN : z ∉ dov63BoxCountBad k (m+1) δ N)
    (hInactive : ∀ r i, ¬ airyBridgeRankActive δ z.1 r i → ∀ s ≤ T,
      f r i s = airyBridgeFromDriver T z p r i s) :
    let F := airyBridgeStitchWindow m (k+1) T (airyBridgeTopReadout (by omega) T f)
    |lineEnsembleLastPassage (airyBridgeExtendWindowPaths F) 0 k 0 x-
      lineEnsembleLastPassage (dov63BrownianLines p) 0 k 0 x| ≤
        (wA+wB)/(T:ℝ)*x+
          ((dov63RankBlocks k+(m+1)-1:ℕ):ℝ)*N*(3*(wA+wB)) := by
  classical
  let hk : k+1 ≤ (2*k+1)+1 := by omega
  let I (i : Fin (k+1)) : Fin (2*k+2) := Fin.castLE hk i
  let F := airyBridgeStitchWindow m (k+1) T (airyBridgeTopReadout hk T f)
  let B := airyBridgeExtendWindowPaths F
  let H := dov63BrownianLines p
  let gridN := airyBridgeGridTime (m+1) T
  let grid (j : Fin (m+2)) := (gridN j:ℝ)
  let w := wA+wB
  let pin (j : Fin (m+2)) (i : Fin (k+1)) := z.1 j (I i)-H i.val (grid j)
  let CS (a b : ℝ) : C(Iic T,ℝ) :=
    ⟨fun u ↦ bridgePinLine T a b u.val,by unfold bridgePinLine; fun_prop⟩
  let S (r : Fin (m+1)) (i : Fin (k+1)) := CS (pin r.castSucc i) (pin r.succ i)
  have hT₀ := NNReal.coe_pos.mpr hT
  have hTimes (r : Fin (m+1)) : gridN r.castSucc+T = gridN r.succ := by
    simp only [gridN,airyBridgeGridTime,Fin.val_succ,Fin.val_castSucc,Nat.cast_succ,add_mul,one_mul]
  have hTimes' (r : Fin (m+1)) : grid r.castSucc+(T:ℝ) = grid r.succ := by
    simpa only [grid,NNReal.coe_add] using congrArg (fun u : ℝ≥0 ↦ (u : ℝ)) (hTimes r)
  have hMono : Monotone grid := fun i j hij ↦ NNReal.coe_le_coe.mpr ((strictMono_airyBridgeGridTime _ hT).monotone hij)
  have hStart : grid 0 = 0 := by simp [grid,gridN,airyBridgeGridTime]
  have hEnd : grid (Fin.last (m+1)) = ((m+1:ℕ):ℝ)*(T:ℝ) := by simp [grid,gridN,airyBridgeGridTime]
  have hCS₀ (a b : ℝ) : CS a b ⟨0,by change (0:ℝ≥0) ≤ T; exact bot_le⟩ = a := by
    simp [CS,bridgePinLine]
  have hCST (a b : ℝ) : CS a b ⟨T,le_rfl⟩ = b := by
    simp [CS,bridgePinLine,hT₀.ne']
  obtain ⟨R',hR'⟩ := airyBridgeSlab_mem_range_split_of_matching m (k+1) hT S (by
    intro j i
    change CS (pin j.castSucc.castSucc i) (pin j.castSucc.succ i) ⟨T,le_rfl⟩ =
      CS (pin j.succ.castSucc i) (pin j.succ.succ i) ⟨0,by change (0:ℝ≥0) ≤ T; exact bot_le⟩
    rw [hCST,hCS₀,show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl])
  let R := airyBridgeExtendWindowPaths R'
  let X := B-H-R
  have hBsplit : airyBridgeSplitWindow m (k+1) T F = airyBridgeTopReadout hk T f :=
    airyBridgeSplitWindow_of_pins hk hT f z hPins
  have hBEval (i : Fin (k+1)) (r : Fin (m+1)) {s : ℝ≥0} (hs : s ≤ T) :
      B i.val (grid r.castSucc+(s:ℝ)) = f r (I i) s := by
    change airyBridgeExtendWindowPaths F i.val _ = _
    rw [airyBridgeExtendWindowPaths_slab _ r i hs,hBsplit]
    rfl
  have hREval (i : Fin (k+1)) (r : Fin (m+1)) {s : ℝ≥0} (hs : s ≤ T) :
      R i.val (grid r.castSucc+(s:ℝ)) = bridgePinLine T (pin r.castSucc i) (pin r.succ i) s := by
    change airyBridgeExtendWindowPaths R' i.val _ = _
    rw [airyBridgeExtendWindowPaths_slab _ r i hs,hR']
    rfl
  have hCoordinate (r : Fin (m+1)) {s : ℝ} (hs : s ∈ Icc (grid r.castSucc) (grid r.succ)) :
      let u := (s-grid r.castSucc).toNNReal
      u ≤ T ∧ grid r.castSucc+(u:ℝ) = s := by
    have h₀ : 0 ≤ s-grid r.castSucc := sub_nonneg.mpr hs.1
    dsimp only
    have he := Real.coe_toNNReal _ h₀
    refine ⟨?_,by rw [he]; ring⟩
    apply NNReal.coe_le_coe.mp
    rw [he]
    exact sub_le_iff_le_add'.mpr (hTimes' r ▸ hs.2)
  have hSlope (r : Fin (m+1)) (i : Fin (k+1)) :
      |pin r.succ i-pin r.castSucc i| ≤ w := by
    have hf := hA r i T 0 le_rfl zero_le
    rw [(hPins r (I i)).2,(hPins r (I i)).1] at hf
    have hg := hB r i T le_rfl
    rw [hTimes' r] at hg
    unfold pin w
    rw [show z.1 r.succ (I i)-H i.val (grid r.succ)-(z.1 r.castSucc (I i)-H i.val (grid r.castSucc)) =
      (z.1 r.succ (I i)-z.1 r.castSucc (I i))-(H i.val (grid r.succ)-H i.val (grid r.castSucc)) by ring]
    exact (abs_sub _ _).trans (add_le_add hf hg)
  have hAffine (r : Fin (m+1)) (i : Fin (k+1)) (s : ℝ)
      (hs : s ∈ Icc (grid r.castSucc) (grid r.succ)) :
      R i.val s = pin r.castSucc i+(s-grid r.castSucc)/(T:ℝ)*(pin r.succ i-pin r.castSucc i) := by
    obtain ⟨hu,he⟩ := hCoordinate r hs
    rw [← he,hREval i r hu]
    unfold bridgePinLine
    ring
  have hRglobal (j : Fin (k+1)) (u : ℝ) (hu : u ∈ Icc (0:ℝ) x) (v : ℝ) (hv : v ∈ Icc (0:ℝ) x)
      (huv : u ≤ v) : |R (k-j.val) v-R (k-j.val) u| ≤ (w/(T:ℝ))*(v-u) := by
    let i : Fin (k+1) := ⟨k-j.val,by omega⟩
    apply abs_increment_le_of_grid_slopes grid hMono (fun s ↦ R i.val s)
      (fun r ↦ (pin r.succ i-pin r.castSucc i)/(T:ℝ)) _
      _ (hStart.symm ▸ hu.1) (hEnd.symm ▸ hv.2.trans hxT) huv
    · intro r
      rw [abs_div,abs_of_pos hT₀]
      exact div_le_div_of_nonneg_right (hSlope r i) hT₀.le
    · intro r s hs t ht
      rw [hAffine r i s hs,hAffine r i t ht]
      ring
  have hXosc (r : Fin (m+1)) (i : Fin (k+1))
      (u : ℝ) (hu : u ∈ Icc (grid r.castSucc) (grid r.succ))
      (v : ℝ) (hv : v ∈ Icc (grid r.castSucc) (grid r.succ)) :
      |X i.val v-X i.val u| ≤ 3*w := by
    obtain ⟨hu₀,hu'⟩ := hCoordinate r hu
    obtain ⟨hv₀,hv'⟩ := hCoordinate r hv
    have hA' := hA r i _ _ hv₀ hu₀
    rw [← hBEval i r hv₀,← hBEval i r hu₀,hv',hu'] at hA'
    have hBu := hB r i _ hu₀
    have hBv := hB r i _ hv₀
    rw [hu'] at hBu
    rw [hv'] at hBv
    have hB' : |H i.val v-H i.val u| ≤ 2*wB := by
      rw [show H i.val v-H i.val u =
        (H i.val v-H i.val (grid r.castSucc))-(H i.val u-H i.val (grid r.castSucc)) by ring]
      exact (abs_sub _ _).trans ((add_le_add hBv hBu).trans_eq (by ring))
    have hΔ : |(v-u)/(T:ℝ)| ≤ 1 := by
      rw [abs_div,abs_of_pos hT₀,div_le_one hT₀,abs_le]
      constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,hTimes' r]
    have hR' : |R i.val v-R i.val u| ≤ w := by
      rw [hAffine r i v hv,hAffine r i u hu,show
        pin r.castSucc i+(v-grid r.castSucc)/(T:ℝ)*(pin r.succ i-pin r.castSucc i)-
        (pin r.castSucc i+(u-grid r.castSucc)/(T:ℝ)*(pin r.succ i-pin r.castSucc i)) =
        (pin r.succ i-pin r.castSucc i)*((v-u)/(T:ℝ)) by ring,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hΔ).trans (hSlope r i)
    change |(B i.val v-H i.val v-R i.val v)-(B i.val u-H i.val u-R i.val u)| ≤ _
    rw [show (B i.val v-H i.val v-R i.val v)-(B i.val u-H i.val u-R i.val u) =
      ((B i.val v-B i.val u)-(H i.val v-H i.val u))-(R i.val v-R i.val u) by ring]
    exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add hA' hB')) hR').trans
      (by dsimp [w]; linarith only [hwA]))
  have hXzero (r : Fin (m+1)) (i : Fin (k+1)) (hi : ¬ airyBridgeRankActive δ z.1 r (I i))
      (s : ℝ) (hs : s ∈ Icc (grid r.castSucc) (grid r.succ)) : X i.val s = 0 := by
    obtain ⟨hu,he⟩ := hCoordinate r hs
    let u := (s-grid r.castSucc).toNNReal
    have h := hInactive r (I i) hi u hu
    change B i.val s-H i.val s-R i.val s = _
    rw [← he,hBEval i r hu,hREval i r hu,h,airyBridgeFromDriver_apply hu]
    have hEq (j : Fin (m+2)) : H i.val (grid j) = sqrt 2*p i.val (gridN j) :=
      dov63BrownianLines_apply _ _ _
    have hEq' : H i.val (grid r.castSucc+(u:ℝ)) = sqrt 2*p i.val (gridN r.castSucc+u) := by
      rw [← NNReal.coe_add]
      exact dov63BrownianLines_apply _ _ _
    rw [hEq']
    unfold pin bridgePinLine
    rw [hEq r.castSucc,hEq r.succ]
    dsimp only [I,Fin.val_castLE,gridN,u]
    ring
  have hSparse : LineEnsembleSparseGridBound X 0 k 0 x
      (((dov63RankBlocks k+(m+1)-1:ℕ):ℝ) * N * (3*w)) := by
    refine {
      rankBlocks := dov63RankBlocks k
      timeSlabs := m+1
      grid := grid
      grid_mono := hMono
      start_le := hStart.le
      end_le := hxT.trans_eq hEnd.symm
      block := dov63RankBlock k
      block_mono := dov63RankBlock_mono k
      active := fun r ↦ Finset.univ.filter fun j ↦ airyBridgeRankActive δ z.1 r (dov63PathRank k j)
      maxActive := N
      maxIncrement := 3*w
      maxIncrement_nonneg := by unfold w; positivity
      card_active_le := ?_
      abs_increment_le := ?_
      eq_of_not_active := ?_
      budget := le_rfl }
    · intro a r
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact (dov63Box_count_le δ z.1 a r).trans (by
        exact_mod_cast (le_of_not_gt (fun h ↦ hN ⟨a,r,h⟩) :
          (airyBridgeActiveRankCount δ z.1 r (dov63BoxLower k a) (dov63BoxUpper k a):ℝ) ≤ N))
    · intro j r u hu v hv
      simp only [zero_add]
      exact hXosc r ⟨k-j.val,by omega⟩ u hu v hv
    · intro j r hj u hu v hv
      let i : Fin (k+1) := ⟨k-j.val,by omega⟩
      have hi : ¬ airyBridgeRankActive δ z.1 r (I i) := fun h ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp only [zero_add]
      exact (hXzero r i hi v hv).trans (hXzero r i hi u hu).symm
  have h := abs_lineEnsembleLastPassage_bridge_error (H := H) (R := R) (X := X) hx hRglobal hSparse
  have hEq : H+R+X = B := by
    unfold X
    abel
  rw [hEq] at h
  exact h

end HalfSpaceKPZ.Polymer
