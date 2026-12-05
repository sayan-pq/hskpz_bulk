module

public import HalfSpaceKPZ.Polymer.AiryTopBlockHermiteGibbs
public import HalfSpaceKPZ.Polymer.HermiteEdgeWindowBridgeReadout
public import HalfSpaceKPZ.Polymer.HermiteWindowPathGluing

/-! # Outside and inside observations of a physical Hermite top block -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace HalfSpaceKPZ.Polymer

local instance (T : ℝ≥0) : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
local instance (a : ℝ) (T : ℝ≥0) : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
  (isClosed_Iic.union isClosed_Ici).locallyCompactSpace

/-- Absolute physical time at the left endpoint of an edge window. -/
@[expose] def hermiteEdgePhysicalLeft (n : ℕ) (a : ℝ) : ℝ :=
  hermiteSoftEdgeTimeMesh (n+1)*a

theorem coe_hermiteEdgePhysicalDuration (n : ℕ) (T : ℝ≥0) :
    (hermiteEdgePhysicalDuration n T : ℝ) = hermiteSoftEdgeTimeMesh (n+1)*(T:ℝ) := by
  have hb : 0 < hermiteSoftEdgeTimeMesh (n+1) := Real.rpow_pos_of_pos (by positivity) _
  exact Real.coe_toNNReal _ (mul_nonneg hb.le T.coe_nonneg)

theorem hermiteEdgePhysicalRight (n : ℕ) (a : ℝ) (T : ℝ≥0) :
    hermiteEdgePhysicalLeft n a + (hermiteEdgePhysicalDuration n T : ℝ) =
      hermiteEdgePhysicalLeft n (a+(T:ℝ)) := by
  rw [coe_hermiteEdgePhysicalDuration]
  unfold hermiteEdgePhysicalLeft
  ring

private theorem hermiteEdgeParabolicValue_zero_add (a : ℝ) (n : ℕ) (t x : ℝ) :
    hermiteEdgeParabolicValue 0 n (a+t) x = hermiteEdgeParabolicValue a n t x := by
  simp only [hermiteEdgeParabolicValue,zero_add]

/-- The rank partition at an available, strictly interior top block. -/
@[expose] def hermitePhysicalTopBlockIndex (m n : ℕ) (hn : m < n) :
    (Fin 0 ⊕ Fin (n-m)) ⊕ Fin (m+1) ≃ Fin (n+1) :=
  (hermiteTopBridgeBlockIndex (m+1) (n-m)).trans (finCongr (by omega))

@[simp] theorem hermitePhysicalTopBlockIndex_inside_val (m n : ℕ) (hn : m < n) (i : Fin (m+1)) :
    (hermitePhysicalTopBlockIndex m n hn (.inr i)).val = i.val := rfl

@[simp] theorem hermitePhysicalTopBlockIndex_lower_val (m n : ℕ) (hn : m < n) (j : Fin (n-m)) :
    (hermitePhysicalTopBlockIndex m n hn (.inl (.inr j))).val = m+1+j.val := rfl

private def hermiteOuterTime (n : ℕ) (a : ℝ) (T : ℝ≥0) :
    C(FiniteRankOutsideTime a T, FiniteRankOutsideTime (hermiteEdgePhysicalLeft n a)
      (hermiteEdgePhysicalDuration n T)) := by
  have hb : 0 < hermiteSoftEdgeTimeMesh (n+1) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨fun t ↦ ⟨hermiteEdgePhysicalLeft n t.val,?_⟩,?_⟩
  · rcases t.property with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left h hb.le)
    · right
      change hermiteEdgePhysicalLeft n a + (hermiteEdgePhysicalDuration n T : ℝ) ≤ hermiteEdgePhysicalLeft n t.val
      rw [hermiteEdgePhysicalRight]
      exact mul_le_mul_of_nonneg_left h hb.le
  · exact (continuous_subtypeVal.const_mul _).subtype_mk _

@[expose] def hermiteInsideTime (n : ℕ) (T : ℝ≥0) : C(Iic T,Iic (hermiteEdgePhysicalDuration n T)) where
  toFun t := ⟨hermiteEdgePhysicalDuration n t.val,by
    change hermiteEdgePhysicalDuration n t.val ≤ hermiteEdgePhysicalDuration n T
    have hb : 0 < hermiteSoftEdgeTimeMesh (n+1) := Real.rpow_pos_of_pos (by positivity) _
    rw [← NNReal.coe_le_coe,coe_hermiteEdgePhysicalDuration,coe_hermiteEdgePhysicalDuration]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr t.property) hb.le⟩
  continuous_toFun :=
    ((continuous_real_toNNReal.comp (NNReal.continuous_coe.const_mul _)).comp continuous_subtypeVal).subtype_mk _

/-- The physical lower lines are glued before being changed to edge time;
the top-block observations retain only the closed exterior. -/
def hermitePhysicalPrefixExterior (m k n : ℕ) (hn : m+1+k ≤ n) (a : ℝ) (T : ℝ≥0)
    (z : FiniteRankOutside (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T))
    (p : FiniteRankWindow (n+1) (hermiteEdgePhysicalDuration n T)) : AiryTopBlockPrefixExterior m k a T :=
  let A := hermiteEdgePhysicalLeft n a
  let S := hermiteEdgePhysicalDuration n T
  let e := hermitePhysicalTopBlockIndex m n (by omega)
  (fun j ↦
    let i := e (.inl (.inr ⟨j.val,by have := j.isLt; omega⟩))
    let f := glueFiniteRankWindow A S z p i
    ⟨fun t ↦ hermiteEdgeParabolicValue 0 n t (f (hermiteEdgePhysicalLeft n t)),by
      unfold hermiteEdgeParabolicValue hermiteEdgePhysicalLeft
      exact (((f.continuous.comp (continuous_id.const_mul _)).sub continuous_const).div_const _).sub
        ((continuous_const.add continuous_id).pow 2)⟩,
   fun i ↦
    let g := z.comp ⟨fun t ↦ (e (.inr i),hermiteOuterTime n a T t),
      continuous_const.prodMk (hermiteOuterTime n a T).continuous⟩
    ⟨fun t ↦ hermiteEdgeParabolicValue 0 n t.val (g t),by
      unfold hermiteEdgeParabolicValue
      exact ((g.continuous.sub continuous_const).div_const _).sub
        ((continuous_const.add continuous_subtypeVal).pow 2)⟩)

theorem measurable_hermitePhysicalPrefixExterior (m k n : ℕ) (hn : m+1+k ≤ n) (a : ℝ) (T : ℝ≥0) :
    Measurable (fun q : FiniteRankOutside (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T) ×
      FiniteRankWindow (n+1) (hermiteEdgePhysicalDuration n T) ↦
      hermitePhysicalPrefixExterior m k n hn a T q.1 q.2) := by
  unfold hermitePhysicalPrefixExterior
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i <;>
    apply ContinuousMap.measurable_iff_eval.mpr <;> intro t
  · apply Measurable.sub_const
    apply Measurable.div_const
    apply Measurable.sub_const
    exact (ContinuousMap.measurable_eval _).comp (measurable_glueFiniteRankWindow _ _ _)
  · let i' := hermitePhysicalTopBlockIndex m n (by omega) (.inr i)
    change Measurable (fun q : FiniteRankOutside (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T) ×
      FiniteRankWindow (n+1) (hermiteEdgePhysicalDuration n T) ↦
      hermiteEdgeParabolicValue 0 n t.val (q.1 (i',hermiteOuterTime n a T t)))
    unfold hermiteEdgeParabolicValue
    exact ((((ContinuousMap.measurable_eval _).comp measurable_fst).sub_const _).div_const _).sub_const _

/-- The resampled physical ranks, expressed on the closed edge window. -/
@[expose] def hermitePhysicalTopBlockWindow (m n : ℕ) (hn : m < n) (a : ℝ) (T : ℝ≥0)
    (p : FiniteRankWindow (n+1) (hermiteEdgePhysicalDuration n T)) : AiryTopBlockWindow m T :=
  fun i ↦
    let f := p.comp ⟨fun t ↦ (hermitePhysicalTopBlockIndex m n hn (.inr i),hermiteInsideTime n T t),
      continuous_const.prodMk (hermiteInsideTime n T).continuous⟩
    ⟨fun t ↦ hermiteEdgeParabolicValue a n (t.val:ℝ) (f t),by
      unfold hermiteEdgeParabolicValue
      exact ((f.continuous.sub continuous_const).div_const _).sub
        ((continuous_const.add (NNReal.continuous_coe.comp continuous_subtypeVal)).pow 2)⟩

theorem measurable_hermitePhysicalTopBlockWindow (m n : ℕ) (hn : m < n) (a : ℝ) (T : ℝ≥0) :
    Measurable (hermitePhysicalTopBlockWindow m n hn a T) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : FiniteRankWindow (n+1) (hermiteEdgePhysicalDuration n T) ↦
    hermiteEdgeParabolicValue a n t.val (p (hermitePhysicalTopBlockIndex m n hn (.inr i),hermiteInsideTime n T t)))
  unfold hermiteEdgeParabolicValue
  exact (((ContinuousMap.measurable_eval _).sub_const _).div_const _).sub_const _

theorem hermitePhysicalTopBlockWindow_compactOUWindow (m n : ℕ) (hn : m < n) (a : ℝ) (T : ℝ≥0)
    (w : BrownianBridgeFamily (n+1)) :
    hermitePhysicalTopBlockWindow m n hn a T (compactOUWindow (n+1) (hermiteEdgePhysicalDuration n T) w) =
      hermiteEdgeParabolicWindow a T n (fun i ↦ w (hermitePhysicalTopBlockIndex m n hn (.inr i))) := by
  funext i
  ext t
  rfl

/-- The exact parabolic scaling of the retained prefix of a physical
OU path. -/
@[expose] def hermitePhysicalPrefixParabolic (d n : ℕ) (hd : d ≤ n)
    (f : C(Fin (n+1) × ℝ,ℝ)) : C(Fin (d+1) × ℝ,ℝ) where
  toFun q := hermiteEdgeParabolicValue 0 n q.2
    (f (Fin.castLE (Nat.succ_le_succ hd) q.1,hermiteEdgePhysicalLeft n q.2))
  continuous_toFun := by
    unfold hermiteEdgeParabolicValue hermiteEdgePhysicalLeft
    let g (q : Fin (d+1) × ℝ) : Fin (n+1) × ℝ :=
      (Fin.castLE (Nat.succ_le_succ hd) q.1,hermiteSoftEdgeTimeMesh (n+1)*q.2)
    have hg₁ : Continuous (fun q : Fin (d+1) × ℝ ↦ Fin.castLE (Nat.succ_le_succ hd) q.1) :=
      (continuous_of_discreteTopology (f := fun i : Fin (d+1) ↦ Fin.castLE (Nat.succ_le_succ hd) i)).comp
        continuous_fst
    have hg₂ : Continuous (fun q : Fin (d+1) × ℝ ↦ hermiteSoftEdgeTimeMesh (n+1)*q.2) :=
      continuous_snd.const_mul _
    have hg : Continuous g := hg₁.prodMk hg₂
    exact (((f.continuous.comp hg).sub continuous_const).div_const _).sub
      ((continuous_const.add continuous_snd).pow 2)

theorem measurable_hermitePhysicalPrefixParabolic (d n : ℕ) (hd : d ≤ n) :
    Measurable (hermitePhysicalPrefixParabolic d n hd) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro q
  change Measurable (fun f : C(Fin (n+1) × ℝ,ℝ) ↦ hermiteEdgeParabolicValue 0 n q.2
    (f (Fin.castLE (Nat.succ_le_succ hd) q.1,hermiteEdgePhysicalLeft n q.2)))
  unfold hermiteEdgeParabolicValue
  exact (((ContinuousMap.measurable_eval _).sub_const _).div_const _).sub_const _

theorem hermitePhysicalPrefixExterior_readouts (m k n : ℕ) (hn : m+1+k ≤ n) (a : ℝ) (T : ℝ≥0)
    (f : C(Fin (n+1) × ℝ,ℝ)) :
    hermitePhysicalPrefixExterior m k n hn a T
      (finiteRankOutside (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T) f)
      (finiteRankWindow (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T) f) =
    finiteRankTopBlockExterior m k a T (hermitePhysicalPrefixParabolic (m+1+k) n hn f) := by
  apply Prod.ext
  · funext j
    ext t
    rw [finiteRankTopBlockExterior_lower_apply]
    change hermiteEdgeParabolicValue 0 n t (glueFiniteRankWindow _ _ _ _
      (hermitePhysicalTopBlockIndex m n _ (.inl (.inr ⟨j.val,_⟩))) (hermiteEdgePhysicalLeft n t)) = _
    rw [glueFiniteRankWindow_readouts]
    rfl
  · funext i
    ext t
    rw [finiteRankTopBlockExterior_upper_apply]
    rfl

theorem hermitePhysicalTopBlockWindow_readouts (m k n : ℕ) (hn : m+1+k ≤ n) (a : ℝ) (T : ℝ≥0)
    (f : C(Fin (n+1) × ℝ,ℝ)) :
    hermitePhysicalTopBlockWindow m n (by omega) a T
      (finiteRankWindow (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T) f) =
    finiteRankTopBlockWindow m k a T (hermitePhysicalPrefixParabolic (m+1+k) n hn f) := by
  funext i
  ext t
  rw [finiteRankTopBlockWindow_apply]
  change hermiteEdgeParabolicValue a n t.val
    (f (hermitePhysicalTopBlockIndex m n _ (.inr i),hermiteEdgePhysicalLeft n a +
      (hermiteEdgePhysicalDuration n t.val:ℝ))) = _
  rw [hermiteEdgePhysicalRight,← hermiteEdgeParabolicValue_zero_add]
  rfl

private def fillTopBlockCoordinates {N l k : ℕ} (e : (Fin 0 ⊕ Fin l) ⊕ Fin k ≃ Fin N)
    (w : (Fin 0 ⊕ Fin l) → C(ℝ≥0,ℝ)) : BrownianBridgeFamily N :=
  fun i ↦ Sum.elim w (fun _ ↦ ContinuousMap.const _ 0) (e.symm i)

private theorem measurable_fillTopBlockCoordinates {N l k : ℕ} (e : (Fin 0 ⊕ Fin l) ⊕ Fin k ≃ Fin N) :
    Measurable (fillTopBlockCoordinates e) := by
  apply Measurable.of_eval
  intro i
  unfold fillTopBlockCoordinates
  cases e.symm i with
  | inl j => exact measurable_pi_apply j
  | inr j => exact measurable_const

private theorem fillTopBlockCoordinates_apply_lower {N l k : ℕ} (e : (Fin 0 ⊕ Fin l) ⊕ Fin k ≃ Fin N)
    (w : (Fin 0 ⊕ Fin l) → C(ℝ≥0,ℝ)) (j : Fin l) :
    fillTopBlockCoordinates e w (e (.inl (.inr j))) = w (.inr j) := by
  simp only [fillTopBlockCoordinates,Equiv.symm_apply_apply,Sum.elim_inl]

private theorem hermitePhysicalPrefixExterior_compactOUWindow_fill
    (m k n : ℕ) (hn : m+1+k ≤ n) (a : ℝ) (T : ℝ≥0)
    (z : FiniteRankOutside (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T))
    (w : BrownianBridgeFamily (n+1)) :
    let e := hermitePhysicalTopBlockIndex m n (by omega)
    hermitePhysicalPrefixExterior m k n hn a T z
      (compactOUWindow (n+1) (hermiteEdgePhysicalDuration n T)
        (fillTopBlockCoordinates e (fun j ↦ w (e (.inl j))))) =
    hermitePhysicalPrefixExterior m k n hn a T z
      (compactOUWindow (n+1) (hermiteEdgePhysicalDuration n T) w) := by
  intro e
  apply Prod.ext
  · funext j
    ext t
    let J : Fin (n-m) := ⟨j.val,by have := j.isLt; omega⟩
    have h := glueFiniteRankWindow_congr_rank (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T)
      z (compactOUWindow (n+1) _ (fillTopBlockCoordinates e (fun j ↦ w (e (.inl j)))))
      (compactOUWindow (n+1) _ w) (e (.inl (.inr J))) (fun s ↦ by
        change fillTopBlockCoordinates e (fun j ↦ w (e (.inl j))) (e (.inl (.inr J))) s.val =
          w (e (.inl (.inr J))) s.val
        rw [fillTopBlockCoordinates_apply_lower])
    exact congrArg (fun g : C(ℝ,ℝ) ↦ hermiteEdgeParabolicValue 0 n t (g (hermiteEdgePhysicalLeft n t))) h
  · rfl

/-- With a fixed the physical outer restriction, splitting the whole OU
window gives exactly the finite parabolic Gibbs kernel for its top block. -/
theorem map_finiteRankOUWindowKernel_hermiteTopBlock (m k n : ℕ) (hn : m+1+k ≤ n) (a : ℝ)
    {T : ℝ≥0} (hT : 0 < T)
    (z : FiniteRankOutside (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T))
    (hx : StrictAnti (ouWindowEndpoints (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T) z).1)
    (hy : StrictAnti (ouWindowEndpoints (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration n T) z).2) :
    let K := finiteRankOUWindowKernel (n+1) (hermiteEdgePhysicalLeft n a) (hermiteEdgePhysicalDuration_pos hT n)
    let E := hermitePhysicalPrefixExterior m k n hn a T z
    let I := hermitePhysicalTopBlockWindow m n (by omega) a T
    (K z).map (fun w ↦ (E w,I w)) = ((K z).map E) ⊗ₘ hermiteTopBlockPrefixBridgeKernel m k a T hT n := by
  intro K E I
  let A := hermiteEdgePhysicalLeft n a
  let S := hermiteEdgePhysicalDuration n T
  let endpoints := ouWindowEndpoints (n+1) A S z
  let x := endpoints.1
  let y := endpoints.2
  let C := compactOUWindow (n+1) S
  let e := hermitePhysicalTopBlockIndex m n (by omega)
  let R := brownianBridgeBlockCoordinates e
  let j₀ : Fin (n-m) := ⟨0,by omega⟩
  let G := E ∘ C ∘ fillTopBlockCoordinates e
  let P := airyTopBlockPrefixBridgeParameters m k a T
  have mE : Measurable E := (measurable_hermitePhysicalPrefixExterior m k n hn a T).comp measurable_prodMk_left
  have mI : Measurable I := measurable_hermitePhysicalTopBlockWindow m n (by omega) a T
  have mC : Measurable C := measurable_compactOUWindow (n+1) S
  have mG : Measurable G := mE.comp (mC.comp (measurable_fillTopBlockCoordinates e))
  have mP : Measurable P := (continuous_airyTopBlockPrefixBridgeParameters m k a T).measurable
  have hOuter : E ∘ C = G ∘ Prod.fst ∘ R := by
    funext w
    exact (hermitePhysicalPrefixExterior_compactOUWindow_fill m k n hn a T z w).symm
  have hInner : I ∘ C = hermiteEdgeParabolicWindow a T n ∘ Prod.snd ∘ R := by
    funext w
    exact hermitePhysicalTopBlockWindow_compactOUWindow m n (by omega) a T w
  have he : StrictMono (fun i : Fin (m+1) ↦ e (.inr i)) := by
    intro i j hij
    exact hij
  have hl (j : Fin (n-m)) (i : Fin (m+1)) : e (.inr i) < e (.inl (.inr j)) := by
    change i.val < m+1+j.val
    have := i.isLt
    omega
  have hj (j : Fin (n-m)) : e (.inl (.inr j₀)) ≤ e (.inl (.inr j)) := by
    change m+1+0 ≤ m+1+j.val
    omega
  have h := map_ouOrderedBridgeWindowKernel_top_block e j₀ he hl hj a hT n x y hx hy G mG P mP
    (by
      intro w hw
      let w' := fillTopBlockCoordinates e w
      let p := C w'
      have hp : G w = hermitePhysicalPrefixExterior m k n hn a T z p := rfl
      unfold P
      rw [airyTopBlockPrefixBridgeParameters_read,hp]
      refine ⟨?_,?_,?_⟩
      · funext i
        change hermiteEdgeParabolicValue 0 n a
          (z (e (.inr i),hermiteOuterTime n a T ⟨a,Or.inl le_rfl⟩)) =
          hermiteEdgeParabolicValue a n 0 (x (e (.inr i)))
        have h0 : hermiteOuterTime n a T ⟨a,Or.inl le_rfl⟩ = finiteRankOutsideLeft A S := by
          apply Subtype.ext
          rfl
        rw [h0,show (hermiteEdgeParabolicValue 0 n a) = hermiteEdgeParabolicValue a n 0 by
          funext r; simp only [hermiteEdgeParabolicValue,zero_add,add_zero]]
        rfl
      · funext i
        have hT' : hermiteOuterTime n a T ⟨a+(T:ℝ),Or.inr le_rfl⟩ = finiteRankOutsideRight A S :=
          Subtype.ext (hermiteEdgePhysicalRight n a T).symm
        change hermiteEdgeParabolicValue 0 n (a+(T:ℝ))
          (z (e (.inr i),hermiteOuterTime n a T ⟨a+(T:ℝ),Or.inr le_rfl⟩)) =
            hermiteEdgeParabolicValue a n T (y (e (.inr i)))
        rw [hT',hermiteEdgeParabolicValue_zero_add]
        rfl
      · intro j t ht
        let u := hermiteInsideTime n T ⟨t,ht⟩
        have hw₀ : p (e (.inl (.inr j₀)),finiteRankWindowLeft S) =
            z (e (.inl (.inr j₀)),finiteRankOutsideLeft A S) := by
          change w' (e (.inl (.inr j₀))) 0 = x (e (.inl (.inr j₀)))
          rw [show w' (e (.inl (.inr j₀))) = w (.inr j₀) from fillTopBlockCoordinates_apply_lower e w j₀]
          exact (hw j₀).1
        have hw₁ : p (e (.inl (.inr j₀)),finiteRankWindowRight S) =
            z (e (.inl (.inr j₀)),finiteRankOutsideRight A S) := by
          change w' (e (.inl (.inr j₀))) S = y (e (.inl (.inr j₀)))
          rw [show w' (e (.inl (.inr j₀))) = w (.inr j₀) from fillTopBlockCoordinates_apply_lower e w j₀]
          exact (hw j₀).2
        change hermiteEdgeParabolicValue 0 n (a+(t:ℝ)) (glueFiniteRankWindow A S z p (e (.inl (.inr j₀)))
          (hermiteEdgePhysicalLeft n (a+(t:ℝ)))) =
          hermiteEdgeParabolicPath a n (w (.inr j₀)) t
        rw [← hermiteEdgePhysicalRight,hermiteEdgeParabolicValue_zero_add,hermiteEdgeParabolicPath_apply]
        congr 1
        exact (glueFiniteRankWindow_inside A S z p (e (.inl (.inr j₀))) u hw₀ hw₁).trans (by
          change w' (e (.inl (.inr j₀))) (hermiteEdgePhysicalDuration n t) = _
          rw [show w' (e (.inl (.inr j₀))) = w (.inr j₀) from fillTopBlockCoordinates_apply_lower e w j₀]))
  have hL : (hermiteEdgeAvoidingBridgeIicKernel a hT n).comap P mP =
      hermiteTopBlockPrefixBridgeKernel m k a T hT n := by
    ext q V hV
    rw [Kernel.comap_apply,hermiteTopBlockPrefixBridgeKernel_apply]
  simp only [hL] at h
  change (finiteRankOUWindowKernel (n+1) A (hermiteEdgePhysicalDuration_pos hT n) z).map
    (fun w ↦ (E w,I w)) = _
  rw [finiteRankOUWindowKernel_apply,Measure.map_map (mE.prodMk mI) mC,Measure.map_map mE mC]
  change ((ouOrderedBridgeWindowKernel (n+1) (hermiteEdgePhysicalDuration_pos hT n) (x,y))).map
    (fun w ↦ ((E ∘ C) w,(I ∘ C) w)) =
    (((ouOrderedBridgeWindowKernel (n+1) (hermiteEdgePhysicalDuration_pos hT n) (x,y))).map (E ∘ C)) ⊗ₘ _
  rw [hOuter,hInner]
  exact h

end HalfSpaceKPZ.Polymer
