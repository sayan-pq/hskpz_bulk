module

public import HalfSpaceKPZ.Probability.LinearInterpolationMoments

/-! # Interpolation with a second spatial parameter -/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- If every grid value depends continuously on a parameter, the interpolant
is jointly continuous in that parameter and the interpolated coordinate. -/
theorem continuous_linearInterpolate_parameter {E : Type*} [TopologicalSpace E]
    (f : ℤ → E → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous (fun p : ℝ × E ↦ linearInterpolate (fun k ↦ f k p.2) p.1) := by
  have hl : Tendsto (fun k : ℤ ↦ (k : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop
  have hr : Tendsto (fun k : ℤ ↦ (k : ℝ) + 1) atBot atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.mpr tendsto_id)
  let C (k : ℤ) : Set (ℝ × E) := Prod.fst ⁻¹' Icc (k:ℝ) ((k:ℝ)+1)
  have hC : (⋃ k, C k) = univ := by
    apply eq_univ_of_forall
    intro p
    exact mem_iUnion.mpr ⟨⌊p.1⌋,Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hLoc : LocallyFinite C := (locallyFinite_Icc_of_tendsto hl hr).preimage_continuous continuous_fst
  refine hLoc.continuous hC (fun _ ↦ isClosed_Icc.preimage continuous_fst) fun k ↦ ?_
  refine ContinuousOn.congr ?_ (fun p hp ↦ linearInterpolate_of_mem _ k hp)
  exact (((hf k).comp continuous_snd).add ((continuous_fst.sub continuous_const).mul
    (((hf (k+1)).comp continuous_snd).sub ((hf k).comp continuous_snd)))).continuousOn

/-- Convex interpolation in a shared coordinate preserves a common bound on
increments in a second parameter. -/
theorem hasLpIncrement_linearInterpolate_parameter {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {U V : ℤ → Ω → ℝ} {B u : ℝ}
    (h₀ : HasLpIncrement μ p (U ⌊u⌋) (V ⌊u⌋) B)
    (h₁ : HasLpIncrement μ p (U (⌊u⌋+1)) (V (⌊u⌋+1)) B) :
    HasLpIncrement μ p (fun ω ↦ linearInterpolate (fun j ↦ U j ω) u)
      (fun ω ↦ linearInterpolate (fun j ↦ V j ω) u) B := by
  let k := ⌊u⌋
  let a := u-(k:ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (Int.floor_le _)
  have hb : 0 ≤ 1-a := by dsimp only [a,k]; linarith [Int.lt_floor_add_one u]
  obtain ⟨F,hF,hFN⟩ := h₀
  obtain ⟨G,hG,hGN⟩ := h₁
  refine ⟨(1-a) • F+a • G, ?_,?_⟩
  · filter_upwards [Lp.coeFn_add ((1-a) • F) (a • G),Lp.coeFn_smul (1-a) F,Lp.coeFn_smul a G,hF,hG]
      with ω hz hFs hGs hf hg
    rw [hz,Pi.add_apply,hFs,hGs,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hf,hg,
      linearInterpolate_of_mem _ k ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩,
      linearInterpolate_of_mem _ k ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩]
    change (1-a)*(U k ω-V k ω)+a*(U (k+1) ω-V (k+1) ω) = _
    unfold a
    ring
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hFN hb) (mul_le_mul_of_nonneg_left hGN ha)).trans_eq (by ring)

end HalfSpaceKPZ
