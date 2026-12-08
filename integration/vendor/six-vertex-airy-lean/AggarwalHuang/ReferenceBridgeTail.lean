import AggarwalHuang.WatermelonBoundaryComparison
import AggarwalHuang.BridgeHeightTailComparison
import Mathlib.Probability.ConditionalProbability

/-!
# Bounding the reference bridge after imposing its lower wall
-/

namespace AggarwalHuang

open Set MeasureTheory ProbabilityTheory SixVertexJams.Brownian SixVertexJams.Dyson
open SixVertexJams.LineEnsemble
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

theorem freeBrownianBlockLaw_eq_cond {m : ℕ} {x y : Fin (m+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) :
    (freeBrownianBlockLaw x y hx hy : Measure (Block m)) =
      (independentUnitBridges x y)[| freeBlockOrdered m] := by
  let μ := independentUnitBridges x y
  let ρ : FiniteMeasure (Block m) := ⟨μ.restrict (freeBlockOrdered m), inferInstance⟩
  have hPos := independentUnitBridges_freeBlockOrdered_pos hx hy
  have hρ : ρ ≠ 0 := by
    intro h
    have he := congrArg (fun w : FiniteMeasure (Block m) => (w : Measure (Block m)) univ) h
    change μ.restrict (freeBlockOrdered m) univ = 0 at he
    rw [Measure.restrict_apply_univ] at he
    exact hPos.ne' he
  change (ρ.normalize : Measure (Block m)) = _
  rw [ρ.toMeasure_normalize_eq_of_nonzero hρ]
  have hMass : (ρ.mass⁻¹ : ℝ≥0) = ((μ (freeBlockOrdered m)).toNNReal)⁻¹ := by
    rw [← Measure.restrict_apply_univ]
    rfl
  ext1 S _
  rw [Measure.coe_nnreal_smul_apply, hMass,
    ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨hPos.ne', measure_ne_top _ _⟩),
    ENNReal.coe_toNNReal (measure_ne_top _ _)]
  rfl

/-- If a free ordered reference bridge is usually in a norm ball strictly
above the floor and strictly below the height threshold, its avoiding
version has a small upper tail. -/
theorem reference_avoidance_upperTail_le {m : ℕ} (y : Fin (m+1) → ℝ) (hy : StrictAnti y)
    {l : UnitTime → EReal} (hl : Continuous l) (i : Fin (m+1)) (t : UnitTime)
    {R x : ℝ} (hR : R ≤ x) (hf : ∀ u, l u ≤ ((-R : ℝ) : EReal))
    (hG : (2 : ℝ≥0∞)⁻¹ <
      (freeBrownianBlockLaw y y hy hy : Measure (Block m)) {p | ‖p‖ < R}) :
    let μ := independentUnitBridges y y
    let E := unitBridgeAvoidanceEvent l (fun _ => (⊤ : EReal))
    0 < μ E ∧
      μ ({p | x ≤ p i t} ∩ E) / μ E ≤
        2 * (freeBrownianBlockLaw y y hy hy : Measure (Block m)) {p | ‖p‖ < R}ᶜ := by
  intro μ E
  let O := freeBlockOrdered m
  let G : Set (Block m) := {p | ‖p‖ < R}
  let H : Set (Block m) := {p | x ≤ p i t}
  let nu₀ := freeBrownianBlockLaw y y hy hy
  let nu : Measure (Block m) := nu₀
  haveI : IsProbabilityMeasure nu := nu₀.property
  have hO : MeasurableSet O := (isOpen_freeBlockOrdered m).measurableSet
  have hE : MeasurableSet E := measurableSet_unitBridgeAvoidanceEvent hl continuous_const
  have hnu : nu = μ[|O] := freeBrownianBlockLaw_eq_cond hy hy
  have hOrd : ∀ᵐ p ∂nu, p ∈ O := hnu ▸ ae_cond_mem hO
  have hEO : E ⊆ O := by
    intro p hp
    exact mem_freeBlockOrdered.mpr (fun j s => (hp s).1 _ _ (Fin.castSucc_lt_succ (i := j)))
  have hGO : O ∩ G ⊆ E := by
    rintro p ⟨hp,hpG⟩ s
    have hAnti : StrictAnti (fun j : Fin (m+1) => p j s) :=
      Fin.strictAnti_iff_succ_lt.mpr (fun k => mem_freeBlockOrdered.mp hp k s)
    refine ⟨fun _ _ hj => hAnti hj, fun j => ?_⟩
    have hh := (ContinuousMap.norm_coe_le_norm (p j) s).trans (norm_le_pi_norm p j)
    rw [Real.norm_eq_abs] at hh
    have hlt : |p j s| < R := hh.trans_lt hpG
    exact ⟨(hf s).trans_lt (EReal.coe_lt_coe_iff.mpr ((abs_lt.mp hlt).1)),
      EReal.coe_lt_top _⟩
  have hHE : H ∩ E ⊆ Gᶜ := by
    rintro p ⟨hp,_⟩ hpG
    have hh := (ContinuousMap.norm_coe_le_norm (p i) t).trans (norm_le_pi_norm p i)
    rw [Real.norm_eq_abs] at hh
    have hlt : p i t < R := (le_abs_self (p i t)).trans_lt (hh.trans_lt hpG)
    exact (not_lt_of_ge hp) (hlt.trans_le hR)
  have hnuE : (2 : ℝ≥0∞)⁻¹ < nu E := hG.trans_le
    (measure_mono_ae (hOrd.mono fun p ho hg => hGO ⟨ho,hg⟩))
  have hμE : 0 < μ E := by
    have h : 0 < nu E := (by norm_num : (0:ℝ≥0∞) < 2⁻¹).trans hnuE
    rw [hnu, cond_apply hO, inter_eq_right.mpr hEO] at h
    exact pos_iff_ne_zero.mpr (right_ne_zero_of_mul h.ne')
  refine ⟨hμE, ?_⟩
  have hCond : nu[|E] = μ[|E] := by
    rw [hnu, cond_cond_eq_cond_inter hO hE, inter_eq_right.mpr hEO]
  have hratio : μ (H ∩ E) / μ E = nu (H ∩ E) / nu E := by
    have h := congrArg (fun p : Measure (Block m) => p H) hCond.symm
    simpa only [cond_apply hE, inter_comm E H, div_eq_mul_inv, mul_comm (_⁻¹)] using h
  rw [hratio]
  calc
    _ ≤ nu Gᶜ / (2 : ℝ≥0∞)⁻¹ := ENNReal.div_le_div (measure_mono hHE) hnuE.le
    _ = _ := by rw [div_eq_mul_inv, inv_inv, mul_comm]

end

end AggarwalHuang
