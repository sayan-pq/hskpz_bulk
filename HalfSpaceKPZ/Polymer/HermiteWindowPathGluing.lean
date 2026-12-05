module

public import HalfSpaceKPZ.Polymer.FiniteRankWindowInteriorGrids

/-! # A continuous path readout of pinned outside and inside window data -/

noncomputable section
public section

open MeasureTheory Set
open scoped NNReal

namespace HalfSpaceKPZ.Polymer

private def outsideLeftClamp (a : ℝ) (T : ℝ≥0) :
    C(ℝ,(Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ)) :=
  ⟨fun t ↦ ⟨min t a,Or.inl (min_le_right _ _)⟩, (continuous_id.min continuous_const).subtype_mk _⟩

private def outsideRightClamp (a : ℝ) (T : ℝ≥0) :
    C(ℝ,(Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ)) :=
  ⟨fun t ↦ ⟨max t (a+(T:ℝ)),Or.inr (le_max_right _ _)⟩,
    (continuous_id.max continuous_const).subtype_mk _⟩

private def insideClamp (a : ℝ) (T : ℝ≥0) : C(ℝ,Iic T) :=
  ⟨fun t ↦ ⟨min (t-a).toNNReal T,min_le_right _ _⟩,
    ((continuous_real_toNNReal.comp (continuous_id.sub continuous_const)).min continuous_const).subtype_mk _⟩

/-- The two outside clamps and the inside clamp reconstruct the whole
path when the two pairs of endpoint values agree. -/
def glueFiniteRankWindow {N : ℕ} (a : ℝ) (T : ℝ≥0)
    (z : FiniteRankOutside N a T) (p : FiniteRankWindow N T) (i : Fin N) : C(ℝ,ℝ) :=
  let u := z.comp ⟨fun t ↦ (i,outsideLeftClamp a T t),continuous_const.prodMk (outsideLeftClamp a T).continuous⟩
  let v := z.comp ⟨fun t ↦ (i,outsideRightClamp a T t),continuous_const.prodMk (outsideRightClamp a T).continuous⟩
  let w := p.comp ⟨fun t ↦ (i,insideClamp a T t),continuous_const.prodMk (insideClamp a T).continuous⟩
  u+w+v-ContinuousMap.const _ (p (i,finiteRankWindowLeft T))-ContinuousMap.const _ (p (i,finiteRankWindowRight T))

theorem measurable_glueFiniteRankWindow {N : ℕ} (a : ℝ) (T : ℝ≥0) (i : Fin N) :
    Measurable (fun q : FiniteRankOutside N a T × FiniteRankWindow N T ↦ glueFiniteRankWindow a T q.1 q.2 i) := by
  let : LocallyCompactSpace (Iic a ∪ Ici (a+(T:ℝ)) : Set ℝ) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  unfold glueFiniteRankWindow
  simp only [sub_apply,add_apply,ContinuousMap.comp_apply,ContinuousMap.const_apply]
  exact (((((ContinuousMap.measurable_eval _).comp measurable_fst).add
    ((ContinuousMap.measurable_eval _).comp measurable_snd)).add
    ((ContinuousMap.measurable_eval _).comp measurable_fst)).sub
    ((ContinuousMap.measurable_eval _).comp measurable_snd)).sub
    ((ContinuousMap.measurable_eval _).comp measurable_snd)

private theorem glueFiniteRankWindow_apply {N : ℕ} (a : ℝ) (T : ℝ≥0)
    (z : FiniteRankOutside N a T) (p : FiniteRankWindow N T) (i : Fin N) (t : ℝ) :
    glueFiniteRankWindow a T z p i t =
      z (i,outsideLeftClamp a T t)+p (i,insideClamp a T t)+z (i,outsideRightClamp a T t)-
      p (i,finiteRankWindowLeft T)-p (i,finiteRankWindowRight T) := rfl

theorem glueFiniteRankWindow_congr_rank {N : ℕ} (a : ℝ) (T : ℝ≥0)
    (z : FiniteRankOutside N a T) (p q : FiniteRankWindow N T) (i : Fin N)
    (h : ∀ t, p (i,t) = q (i,t)) :
    glueFiniteRankWindow a T z p i = glueFiniteRankWindow a T z q i := by
  ext t
  rw [glueFiniteRankWindow_apply,glueFiniteRankWindow_apply,h,h,h]

/-- The glued path agrees with the original inside path throughout the
closed window when the joint observation is pinned. -/
theorem glueFiniteRankWindow_inside {N : ℕ} (a : ℝ) (T : ℝ≥0)
    (z : FiniteRankOutside N a T) (p : FiniteRankWindow N T) (i : Fin N) (t : Iic T)
    (hL : p (i,finiteRankWindowLeft T) = z (i,⟨a,Or.inl le_rfl⟩))
    (hR : p (i,finiteRankWindowRight T) = z (i,⟨a+(T:ℝ),Or.inr le_rfl⟩)) :
    glueFiniteRankWindow a T z p i (a+(t.val:ℝ)) = p (i,t) := by
  have ht : (t.val:ℝ) ≤ (T:ℝ) := NNReal.coe_le_coe.mpr t.property
  have hlt : a ≤ a+(t.val:ℝ) := le_add_of_nonneg_right t.val.coe_nonneg
  have hrt : a+(t.val:ℝ) ≤ a+(T:ℝ) := by linarith
  rw [glueFiniteRankWindow_apply]
  have hMin : outsideLeftClamp a T (a+(t.val:ℝ)) = ⟨a,Or.inl le_rfl⟩ := by
    apply Subtype.ext
    exact min_eq_right hlt
  have hMax : outsideRightClamp a T (a+(t.val:ℝ)) = ⟨a+(T:ℝ),Or.inr le_rfl⟩ := by
    apply Subtype.ext
    exact max_eq_right hrt
  have hMid : insideClamp a T (a+(t.val:ℝ)) = t := by
    apply Subtype.ext
    change min (a+(t.val:ℝ)-a).toNNReal T = t.val
    rw [add_sub_cancel_left,Real.toNNReal_coe]
    exact min_eq_left (show t.val ≤ T from t.property)
  rw [hMin,hMid,hMax,← hL,← hR]
  ring

/-- Taking both window observations from one continuous path makes
gluing exactly reconstruct that path on the entire real line. -/
theorem glueFiniteRankWindow_readouts {N : ℕ} (a : ℝ) (T : ℝ≥0)
    (f : C(Fin N × ℝ,ℝ)) (i : Fin N) (t : ℝ) :
    glueFiniteRankWindow a T (finiteRankOutside N a T f) (finiteRankWindow N a T f) i t = f (i,t) := by
  rcases le_total t a with h | h
  · rw [glueFiniteRankWindow_apply]
    have hm : min (t-a).toNNReal T = (0:ℝ≥0) := by
      rw [Real.toNNReal_of_nonpos (sub_nonpos.mpr h),min_eq_left zero_le]
    have hr : max t (a+(T:ℝ)) = a+(T:ℝ) := max_eq_right (h.trans (le_add_of_nonneg_right T.coe_nonneg))
    change f (i,min t a)+f (i,a+((min (t-a).toNNReal T : ℝ≥0):ℝ))+f (i,max t (a+(T:ℝ)))-
      f (i,a+((0:ℝ≥0):ℝ))-f (i,a+(T:ℝ)) = f (i,t)
    rw [min_eq_left h,hm,hr]
    ring
  rcases le_total t (a+(T:ℝ)) with h' | h'
  · let u : Iic T := ⟨(t-a).toNNReal,by
      change (t-a).toNNReal ≤ T
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (sub_nonneg.mpr h)]
      linarith⟩
    have hu : a+(u.val:ℝ) = t := by
      change a+((t-a).toNNReal:ℝ) = t
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr h)]
      ring
    have hh := glueFiniteRankWindow_inside a T (finiteRankOutside N a T f) (finiteRankWindow N a T f)
      i u (by simp [finiteRankOutside,finiteRankWindow,finiteRankWindowLeft]) rfl
    rw [hu] at hh
    change glueFiniteRankWindow a T (finiteRankOutside N a T f) (finiteRankWindow N a T f) i t =
      f (i,a+(u.val:ℝ)) at hh
    rwa [hu] at hh
  · rw [glueFiniteRankWindow_apply]
    have hm : min (t-a).toNNReal T = T := by
      apply min_eq_right
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (sub_nonneg.mpr h)]
      linarith
    change f (i,min t a)+f (i,a+((min (t-a).toNNReal T : ℝ≥0):ℝ))+f (i,max t (a+(T:ℝ)))-
      f (i,a+((0:ℝ≥0):ℝ))-f (i,a+(T:ℝ)) = f (i,t)
    rw [min_eq_right h,hm,max_eq_left h',NNReal.coe_zero,add_zero]
    ring

end HalfSpaceKPZ.Polymer
