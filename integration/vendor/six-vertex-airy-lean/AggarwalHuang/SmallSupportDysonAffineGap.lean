import AggarwalHuang.SmallSupportDysonGapTheorem
import AggarwalHuang.DysonTranslation

/-!
# Translation and dilation of the fixed-time small-source gap estimate

The centered support condition transports to every interval of the
same width.  Positive spatial dilation simultaneously rescales the
Dyson time and both terms in the gap allowance.  The failure bound
is preserved by the two exact transformations of the actual law.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal Topology

noncomputable section

theorem preimage_shift_spectralGapFailure {n : ℕ} (b R η : ℝ) :
    shiftDysonCoordinates b ⁻¹' spectralGapFailure n R η = spectralGapFailure n R η := by
  ext z
  simp only [mem_preimage,spectralGapFailure,mem_setOf_eq,shiftDysonCoordinates,
    add_sub_add_right_eq_sub]

theorem dysonMotionMeasure_spectralGapFailure_shift {n : ℕ} {t : ℝ}
    (ht : 0 < t) (b : ℝ) (x : closedChamber n) (R η : ℝ) :
    dysonMotionMeasure t (shiftDysonChamber b x) (spectralGapFailure n R η) =
      dysonMotionMeasure t x (spectralGapFailure n R η) := by
  rw [← dysonMotionMeasure_map_shift ht,Measure.map_apply
    (continuous_shiftDysonCoordinates b).measurable
    (isOpen_spectralGapFailure n R η).measurableSet,preimage_shift_spectralGapFailure]

theorem exists_smallSupport_dysonGapBounds_affine :
    ∃ ρ > (0:ℝ),∃ R > (1:ℝ),∃ κ > (0:ℝ),∀ᶠ n : ℕ in atTop,
      ∀ (c b : ℝ),0 < c → ∀ x : closedChamber n,
      (∀ i,|x.val i-b| ≤ c*ρ*onScaleTime n^2) →
      dysonMotionMeasure (c^2*onScaleTime n) x
        (spectralGapFailure n (c*R) (c*(Real.log (n:ℝ))^20)) ≤
        ENNReal.ofReal (κ⁻¹*Real.exp (-κ*(Real.log (n:ℝ))^2)) := by
  obtain ⟨ρ,hρ,R,hR,κ,hκ,hGap⟩ := hasSmallSupportDysonGapBounds
  refine ⟨ρ,hρ,R,hR,κ,hκ,?_⟩
  filter_upwards [hGap,eventually_gt_atTop (0:ℕ)] with n hn hnPos
  intro c b hc x hx
  let z : closedChamber n := ⟨fun i => (x.val i-b)/c,
    fun i j hij => (div_le_div_iff_of_pos_right hc).mpr (sub_le_sub_right (x.property hij) b)⟩
  have hz : ∀ i,|z.val i| ≤ ρ*onScaleTime n^2 := by
    intro i
    change |(x.val i-b)/c| ≤ ρ*onScaleTime n^2
    rw [abs_div,abs_of_pos hc]
    apply (div_le_iff₀ hc).mpr
    convert hx i using 1
    ring
  have hSource : shiftDysonChamber b (scaleChamberPoint c hc.le z)=x := by
    apply Subtype.ext
    funext i
    change c*((x.val i-b)/c)+b=x.val i
    field_simp
    ring
  have hTime : 0 < c^2*onScaleTime n := mul_pos (sq_pos_of_pos hc) (onScaleTime_pos hnPos)
  rw [← hSource,dysonMotionMeasure_spectralGapFailure_shift hTime,
    dysonMotionMeasure_spectralGapFailure_scale (onScaleTime_pos hnPos) hc]
  exact hn z hz

theorem exists_smallSupport_dysonGapBounds_of_intervalWidth :
    ∃ ρ > (0:ℝ),∃ R > (1:ℝ),∃ κ > (0:ℝ),∀ᶠ n : ℕ in atTop,
      ∀ c : ℝ,0 < c → ∀ a b : ℝ,a ≤ b → b-a ≤ 2*c*ρ*onScaleTime n^2 →
      ∀ x : closedChamber n,(∀ i,x.val i ∈ Icc a b) →
      dysonMotionMeasure (c^2*onScaleTime n) x
        (spectralGapFailure n (c*R) (c*(Real.log (n:ℝ))^20)) ≤
        ENNReal.ofReal (κ⁻¹*Real.exp (-κ*(Real.log (n:ℝ))^2)) := by
  obtain ⟨ρ,hρ,R,hR,κ,hκ,hGap⟩ := exists_smallSupport_dysonGapBounds_affine
  refine ⟨ρ,hρ,R,hR,κ,hκ,?_⟩
  filter_upwards [hGap] with n hn
  intro c hc a b _hab hWidth x hx
  apply hn c ((a+b)/2) hc x
  intro i
  rw [abs_le]
  have hX := hx i
  constructor <;> nlinarith only [hX.1,hX.2,hWidth]

theorem exists_smallSupport_dysonGapBounds_normalizedTime :
    ∃ ρ > (0:ℝ),∃ R > (1:ℝ),∃ κ > (0:ℝ),∀ᶠ n : ℕ in atTop,
      ∀ t : ℝ,0 < t → ∀ a b : ℝ,a ≤ b → b-a ≤ 2*ρ*Real.sqrt t →
      ∀ x : closedChamber n,(∀ i,x.val i ∈ Icc a b) →
      dysonMotionMeasure (t/(n:ℝ)) x
        (spectralGapFailure n (Real.sqrt t/onScaleTime n^2*R)
          (Real.sqrt t/onScaleTime n^2*(Real.log (n:ℝ))^20)) ≤
        ENNReal.ofReal (κ⁻¹*Real.exp (-κ*(Real.log (n:ℝ))^2)) := by
  obtain ⟨ρ,hρ,R,hR,κ,hκ,hGap⟩ := exists_smallSupport_dysonGapBounds_of_intervalWidth
  refine ⟨ρ,hρ,R,hR,κ,hκ,?_⟩
  filter_upwards [hGap,eventually_gt_atTop (0:ℕ)] with n hn hnPos
  intro t ht a b hab hWidth x hx
  let S := onScaleTime n
  let c := Real.sqrt t/S^2
  have hS : 0 < S := onScaleTime_pos hnPos
  have hc : 0 < c := div_pos (Real.sqrt_pos.mpr ht) (sq_pos_of_pos hS)
  have hScale : 2*c*ρ*S^2=2*ρ*Real.sqrt t := by dsimp only [c]; field_simp
  have hCube : S^3=(n:ℝ) := by
    unfold S onScaleTime
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hTime : c^2*S=t/(n:ℝ) := by
    dsimp only [c]
    rw [div_pow,Real.sq_sqrt ht.le,← hCube]
    field_simp
  have h := hn c hc a b hab (by change b-a ≤ 2*c*ρ*S^2; rw [hScale]; exact hWidth) x hx
  rw [hTime] at h
  exact h

end
end AggarwalHuang
