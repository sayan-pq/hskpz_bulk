module

public import HalfSpaceKPZ.Polymer.LandscapeWholeLineRewards

/-! # A bounded cone penalty localizes a whole-line reward at its anchor -/

noncomputable section
public section

open Filter MeasureTheory Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- A continuous penalty with a unique zero at the source origin and
constant value beyond distance one. -/
@[expose] def landscapeSourceConePenalty (A : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x ↦ A*min |x| 1,(continuous_abs.min continuous_const).const_mul A⟩

/-- A bounded-above continuous reward, penalized by the source cone
with growing strength, converges to its unpenalized value at zero. -/
theorem tendsto_sSup_range_sub_landscapeSourceConePenalty (f : C(ℝ,ℝ)) (hB : BddAbove (range f)) :
    Tendsto (fun n : ℕ ↦ sSup (range fun x ↦ f x-landscapeSourceConePenalty n x)) atTop (𝓝 (f 0)) := by
  obtain ⟨B,hB⟩ := hB
  let g (n : ℕ) (x : ℝ) := f x-landscapeSourceConePenalty n x
  have hg (n : ℕ) : BddAbove (range (g n)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨x,rfl⟩
    have hh : 0 ≤ landscapeSourceConePenalty n x := by
      change 0 ≤ (n:ℝ)*min |x| 1
      exact mul_nonneg (Nat.cast_nonneg _) (le_min (abs_nonneg _) zero_le_one)
    exact (sub_le_self _ hh).trans (hB (mem_range_self x))
  have h0 (n : ℕ) : g n 0 = f 0 := by simp [g,landscapeSourceConePenalty]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    refine Eventually.of_forall fun n ↦ hb.trans_le ?_
    exact le_csSup (hg n) ⟨0,h0 n⟩
  · intro b hb
    let c := (b+f 0)/2
    have hC : f 0 < c := by unfold c; linarith
    have hCb : c < b := by unfold c; linarith
    obtain ⟨δ,hδ,hBelow⟩ := Metric.mem_nhds_iff.mp (((f.continuous.tendsto 0).eventually_lt_const hC))
    let e := min δ (1:ℝ)
    have he : 0 < e := lt_min hδ zero_lt_one
    have hAt : Tendsto (fun n : ℕ ↦ (n:ℝ)*e) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const he
    filter_upwards [hAt.eventually_ge_atTop (B-c)] with n hn
    apply lt_of_le_of_lt (csSup_le (range_nonempty (g n)) ?_) hCb
    rintro _ ⟨x,rfl⟩
    change f x-(n:ℝ)*min |x| 1 ≤ c
    by_cases hx : |x| < δ
    · have hX : x ∈ Metric.ball (0:ℝ) δ := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hx
      exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (le_min (abs_nonneg _) zero_le_one))).trans
        (le_of_lt (hBelow hX))
    · have hX : e ≤ min |x| 1 := min_le_min (le_of_not_gt hx) le_rfl
      have hN := mul_le_mul_of_nonneg_left hX (show 0 ≤ (n:ℝ) from Nat.cast_nonneg _)
      have hB' : f x ≤ B := hB (mem_range_self x)
      linarith only [hN,hn,hB']

/-- The same localization works jointly at finitely many terminal
locations, under the quadratic envelopes used for the whole-line
stationary reward. -/
theorem tendsto_landscapeWholeLineMaxRewards_sub_landscapeSourceConePenalty
    {ι : Type*} [Fintype ι] (y : ι → ℝ) (g : C(ℝ,ℝ)) (F : C(ℝ × ℝ,ℝ)) {a : ℝ} (ha : 0 < a)
    (hU : ∀ i, ∃ U : ℝ, ∀ x, landscapeInitialRewardSlice (y i) (g,F) x ≤ U-a*x^2) :
    Tendsto (fun n : ℕ ↦ landscapeWholeLineMaxRewards y (g-landscapeSourceConePenalty n,F)) atTop
      (𝓝 (fun i ↦ g 0+F (0,y i))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  let f := landscapeInitialRewardSlice (y i) (g,F)
  have hB : BddAbove (range f) := by
    obtain ⟨B,hB⟩ := hU i
    exact ⟨B,by rintro _ ⟨x,rfl⟩; exact (hB x).trans (sub_le_self _ (by positivity))⟩
  have hPen (n : ℕ) : ∀ j, ∃ U : ℝ, ∀ x,
      landscapeInitialRewardSlice (y j) (g-landscapeSourceConePenalty n,F) x ≤ U-a*x^2 := by
    intro j
    obtain ⟨B,hB⟩ := hU j
    refine ⟨B,fun x ↦ ?_⟩
    have h0 : 0 ≤ landscapeSourceConePenalty n x := by
      change 0 ≤ (n:ℝ)*min |x| 1
      exact mul_nonneg (Nat.cast_nonneg _) (le_min (abs_nonneg _) zero_le_one)
    have hx := hB x
    simp only [landscapeInitialRewardSlice_apply,sub_apply] at hx ⊢
    linarith only [h0,hx]
  refine (tendsto_sSup_range_sub_landscapeSourceConePenalty f hB).congr fun n ↦ ?_
  rw [(eventually_landscapeCompactInitialMaxRewards_eq_wholeLine y _ ha (hPen n)).1 i]
  congr 1
  congr 1
  funext x
  simp only [f,landscapeInitialRewardSlice_apply,sub_apply]
  ring

end HalfSpaceKPZ.Polymer
