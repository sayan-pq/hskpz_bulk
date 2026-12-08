import AggarwalHuang.DysonJoinedArc
import AggarwalHuang.DysonContourSubarcs
import Mathlib.Topology.Piecewise

/-!
# Concatenating genuine native arcs at a finite corner

Only the right arc needs a finite right derivative at the joining
endpoint. The two velocities may differ at the corner.
-/

namespace AggarwalHuang

open Complex Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option maxHeartbeats 600000

theorem continuousOn_joined_native_path {a c b : ℝ}
    (L : DysonContourArc a c) (R : DysonContourArc c b) (hJoin : L.path c=R.path c) :
    ContinuousOn (joinedContourPath c L.path R.path) (Icc a b) := by
  apply ContinuousOn.if (p := fun q : ℝ => q ≤ c)
  · intro q hq
    have hFront : q ∈ frontier (Iic c) := hq.2
    have he : q=c := by simpa only [frontier_Iic,mem_singleton_iff] using hFront
    subst q
    exact hJoin
  · change ContinuousOn L.path (Icc a b ∩ closure (Iic c))
    rw [isClosed_Iic.closure_eq]
    exact L.continuousOn_path.mono (fun q hq => ⟨hq.1.1,hq.2⟩)
  · have hSet : {q : ℝ | ¬q ≤ c}=Ioi c := by ext q;simp
    rw [hSet,closure_Ioi]
    exact R.continuousOn_path.mono (fun q hq => ⟨hq.2,hq.1.2⟩)

theorem intervalIntegrable_joined_native_velocity {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (L : DysonContourArc a c) (R : DysonContourArc c b) :
    IntervalIntegrable (joinedContourVelocity c L.velocity R.velocity) volume a b := by
  have hNo : ∀ᵐ q : ℝ ∂volume,q ≠ c := ae_iff.mpr (by simp)
  have hLeft : IntervalIntegrable (joinedContourVelocity c L.velocity R.velocity) volume a c := by
    apply L.intervalIntegrable_velocity.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,ae_restrict_of_ae hNo] with q hq hNe
    rw [uIoc_of_le hac] at hq
    simp only [joinedContourVelocity,if_pos (lt_of_le_of_ne hq.2 hNe)]
  have hRight : IntervalIntegrable (joinedContourVelocity c L.velocity R.velocity) volume c b := by
    apply R.intervalIntegrable_velocity.congr
    intro q hq
    rw [uIoc_of_le hcb] at hq
    simp only [joinedContourVelocity,if_neg (not_lt.mpr hq.1.le)]
  exact hLeft.trans hRight

theorem hasDerivWithinAt_joined_native_path {a c b : ℝ}
    (L : DysonContourArc a c) (R : DysonContourArc c b) (hJoin : L.path c=R.path c)
    (hRightStart : HasDerivWithinAt R.path (R.velocity c) (Ioi c) c)
    {q : ℝ} (hq : q ∈ Ioo a b) :
    HasDerivWithinAt (joinedContourPath c L.path R.path)
      (joinedContourVelocity c L.velocity R.velocity q) (Ioi q) q := by
  by_cases hLess : q<c
  · rw [joinedContourVelocity,if_pos hLess]
    have hEq : joinedContourPath c L.path R.path =ᶠ[𝓝 q] L.path := by
      filter_upwards [Iio_mem_nhds hLess] with r hr
      exact if_pos hr.le
    exact (L.hasDerivWithinAt_path q ⟨hq.1,hLess⟩).congr_of_eventuallyEq
      (hEq.filter_mono nhdsWithin_le_nhds) (if_pos hLess.le)
  · rw [joinedContourVelocity,if_neg hLess]
    have hLe : c ≤ q := le_of_not_gt hLess
    have hAt : joinedContourPath c L.path R.path q=R.path q := by
      rcases hLe.eq_or_lt with rfl|hStrict
      · exact (if_pos le_rfl).trans hJoin
      · exact if_neg hStrict.not_ge
    have hEq : joinedContourPath c L.path R.path =ᶠ[𝓝[>] q] R.path := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact if_neg (not_le.mpr (hLe.trans_lt hr))
    have hDeriv : HasDerivWithinAt R.path (R.velocity q) (Ioi q) q := by
      rcases hLe.eq_or_lt with rfl|hStrict
      · exact hRightStart
      · exact R.hasDerivWithinAt_path q ⟨hStrict,hq.2⟩
    exact hDeriv.congr_of_eventuallyEq hEq hAt

def DysonContourArc.concatenate {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (L : DysonContourArc a c) (R : DysonContourArc c b) (hJoin : L.path c=R.path c)
    (hRightStart : HasDerivWithinAt R.path (R.velocity c) (Ioi c) c) : DysonContourArc a b where
  path := joinedContourPath c L.path R.path
  velocity := joinedContourVelocity c L.velocity R.velocity
  continuousOn_path := continuousOn_joined_native_path L R hJoin
  hasDerivWithinAt_path := fun _ hq => hasDerivWithinAt_joined_native_path L R hJoin hRightStart hq
  intervalIntegrable_velocity := intervalIntegrable_joined_native_velocity hac hcb L R

theorem DysonContourArc.concatenate_path_left {a c b q : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (L : DysonContourArc a c) (R : DysonContourArc c b) (hJoin : L.path c=R.path c)
    (hRightStart : HasDerivWithinAt R.path (R.velocity c) (Ioi c) c) (hq : q ≤ c) :
    (L.concatenate hac hcb R hJoin hRightStart).path q=L.path q := if_pos hq

theorem DysonContourArc.concatenate_path_right {a c b q : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (L : DysonContourArc a c) (R : DysonContourArc c b) (hJoin : L.path c=R.path c)
    (hRightStart : HasDerivWithinAt R.path (R.velocity c) (Ioi c) c) (hq : c ≤ q) :
    (L.concatenate hac hcb R hJoin hRightStart).path q=R.path q := by
  rcases hq.eq_or_lt with rfl|hStrict
  · exact (if_pos le_rfl).trans hJoin
  · exact if_neg hStrict.not_ge

theorem DysonContourArc.integral_concatenate {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (L : DysonContourArc a c) (R : DysonContourArc c b) (hJoin : L.path c=R.path c)
    (hRightStart : HasDerivWithinAt R.path (R.velocity c) (Ioi c) c)
    {f : ℂ → ℂ} (hf : ContinuousOn f (L.path '' Icc a c ∪ R.path '' Icc c b)) :
    (L.concatenate hac hcb R hJoin hRightStart).integral f=L.integral f+R.integral f := by
  let J := L.concatenate hac hcb R hJoin hRightStart
  have hImage : J.path '' Icc a b ⊆ L.path '' Icc a c ∪ R.path '' Icc c b := by
    rintro _ ⟨q,hq,rfl⟩
    by_cases hqc : q ≤ c
    · left
      exact ⟨q,⟨hq.1,hqc⟩,by exact (L.concatenate_path_left hac hcb R hJoin hRightStart hqc).symm⟩
    · right
      exact ⟨q,⟨(le_of_not_ge hqc),hq.2⟩,
        by exact (L.concatenate_path_right hac hcb R hJoin hRightStart (le_of_not_ge hqc)).symm⟩
  have hLeft : (J.subarc le_rfl hac hcb).integral f=L.integral f := by
    apply L.integral_eq_of_path_eqOn hac
    intro q hq
    exact L.concatenate_path_left hac hcb R hJoin hRightStart hq.2
  have hRight : (J.subarc hac hcb le_rfl).integral f=R.integral f := by
    apply R.integral_eq_of_path_eqOn hcb
    intro q hq
    exact L.concatenate_path_right hac hcb R hJoin hRightStart hq.1
  exact (J.integral_eq_add_subarcs hac hcb (hf.mono hImage)).trans (congrArg₂ (·+·) hLeft hRight)

end

end AggarwalHuang
