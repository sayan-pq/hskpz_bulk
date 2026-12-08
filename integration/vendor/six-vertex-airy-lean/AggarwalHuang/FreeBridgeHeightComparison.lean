import AggarwalHuang.UnitBridgeHeightCoupling
import AggarwalHuang.TallRectangleUniformComparison

/-!
# Pathwise height comparison with a free lower bridge

A continuous wall lowered by an increasing constant eventually lies
below every ordered sample path. Weak limits of the monotone couplings
then preserve the full space-time height order.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped Topology ENNReal ProbabilityTheory

noncomputable section

private theorem tendsto_cond_of_monotone_union {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : ℕ → Set X} {B : Set X}
    (hA : ∀ j, MeasurableSet (A j)) (hMono : Monotone A) (hEq : (⋃ j, A j) = B)
    (hPos : ∀ j, 0 < μ (A j)) (hB : 0 < μ B) :
    Tendsto (fun j => (⟨μ[|A j],cond_isProbabilityMeasure (hPos j).ne'⟩ : ProbabilityMeasure X))
      atTop (nhds (X := ProbabilityMeasure X) ⟨μ[|B],cond_isProbabilityMeasure hB.ne'⟩) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hI (g : X → ℝ) (hg : Integrable g μ) :
      Tendsto (fun j => ∫ p in A j, g p ∂μ) atTop (𝓝 (∫ p in B, g p ∂μ)) := by
    simpa only [hEq] using tendsto_setIntegral_of_monotone hA hMono hg.integrableOn
  have hD : (∫ _ in B, (1 : ℝ) ∂μ) ≠ 0 := by
    rw [integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
    exact (ENNReal.toReal_pos hB.ne' (measure_ne_top _ _)).ne'
  have hRatio (s : Set X) :
      ∫ p, f p ∂(μ[|s]) = (∫ p in s, f p ∂μ) / (∫ _ in s, (1 : ℝ) ∂μ) := by
    rw [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
      integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one,div_eq_inv_mul]
  change Tendsto (fun j => ∫ p, f p ∂(μ[|A j])) atTop (𝓝 (∫ p, f p ∂(μ[|B])))
  simp_rw [hRatio]
  exact (hI f (BoundedContinuousFunction.integrable μ f)).div (hI _ (integrable_const _)) hD

/-- A free ordered block and a wall-constrained block with the same
endpoints have a coupling with the free block below the constrained
block everywhere. -/
theorem exists_freeBridge_below_wall {n : ℕ} {x y : Fin (n+1) → ℝ}
    (hx : StrictAnti x) (hy : StrictAnti y) (f : UnitPath)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))) :
    ∃ π : ProbabilityMeasure (Block n × Block n),
      π.toMeasure.fst = freeOrderedBridgeMeasure x y ∧
      π.toMeasure.snd = normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) ∧
      ∀ᵐ p ∂π.toMeasure, ∀ (i : Fin (n+1)) (t : UnitTime), p.1 i t ≤ p.2 i t := by
  let μ := independentUnitBridges x y
  let g (j : ℕ) : UnitPath := f - ContinuousMap.const UnitTime (j : ℝ)
  let E := unitBridgeAvoidanceEvent (n := n+1) (fun t => (f t : EReal)) (fun _ => ⊤)
  let A (j : ℕ) := unitBridgeAvoidanceEvent (n := n+1) (fun t => (g j t : EReal)) (fun _ => ⊤)
  let B := freeBridgeOrdered (n+1)
  have hA (j : ℕ) : MeasurableSet (A j) :=
    measurableSet_unitBridgeAvoidanceEvent (continuous_coe_real_ereal.comp (g j).continuous)
      continuous_const
  have hG (j : ℕ) (t : UnitTime) : g j t = f t - (j : ℝ) := by
    simp [g]
  have hMono : Monotone A := by
    intro j k h p hp t
    refine ⟨(hp t).1,fun i => ⟨?_,((hp t).2 i).2⟩⟩
    apply lt_of_le_of_lt _ ((hp t).2 i).1
    simp only [EReal.coe_le_coe_iff,hG,sub_le_sub_iff_left]
    exact_mod_cast h
  have hFloor (j : ℕ) (t : UnitTime) : g j t ≤ f t := by
    rw [hG]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hSub (j : ℕ) : E ⊆ A j := by
    intro p hp t
    exact ⟨(hp t).1,fun i => ⟨(EReal.coe_le_coe_iff.mpr (hFloor j t)).trans_lt
      ((hp t).2 i).1,((hp t).2 i).2⟩⟩
  have hEq : (⋃ j, A j) = B := by
    ext p
    refine ⟨?_,?_⟩
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact mem_freeBridgeOrdered.mpr fun t => (hj t).1
    · intro hp
      have hOrd := mem_freeBridgeOrdered.mp hp
      let F := p (Fin.last n) - f
      obtain ⟨t₀,_,ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        (f := F) F.continuous.continuousOn
      obtain ⟨j,hj⟩ := exists_nat_gt (-(F t₀))
      apply mem_iUnion.mpr
      refine ⟨j,fun t => ⟨hOrd t,fun i => ⟨?_,EReal.coe_lt_top _⟩⟩⟩
      have ht := ht₀ (Set.mem_univ t)
      have hbelow : g j t < p (Fin.last n) t := by
        rw [hG]
        change p (Fin.last n) t₀ - f t₀ ≤ p (Fin.last n) t - f t at ht
        change -(p (Fin.last n) t₀ - f t₀) < (j : ℝ) at hj
        linarith
      exact EReal.coe_lt_coe_iff.mpr (hbelow.trans_le
        ((show StrictAnti (fun i => p i t) from fun _ _ => hOrd t _ _).antitone (Fin.le_last i)))
  have hAP (j : ℕ) : 0 < μ (A j) := hP.trans_le (measure_mono (hSub j))
  have hBP : 0 < μ B := (hAP 0).trans_le (measure_mono (hEq ▸ subset_iUnion A 0))
  have hCouple (j : ℕ) := exists_unitBridgeHeightCoupling hx hy hx hy
    le_rfl le_rfl (g j) f (hFloor j) (hAP j) hP
  choose γ hL hR hγ using hCouple
  let C : Set (Block n × Block n) := {p | ∀ (i : Fin (n+1)) (t : UnitTime), p.1 i t ≤ p.2 i t}
  have hC : IsClosed C := by
    simp only [C,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun t => isClosed_le (by fun_prop) (by fun_prop)
  let P : ProbabilityMeasure (Block n) := ⟨μ[|B],cond_isProbabilityMeasure hBP.ne'⟩
  let Q : ProbabilityMeasure (Block n) := ⟨μ[|E],cond_isProbabilityMeasure hP.ne'⟩
  have hLeft : Tendsto (fun j => (γ j).map Prod.fst) atTop (𝓝 P) :=
    (tendsto_cond_of_monotone_union hA hMono hEq hAP hBP).congr
      (fun j => Subtype.ext (hL j).symm)
  have hRight : Tendsto (fun j => (γ j).map Prod.snd) atTop (𝓝 Q) :=
    tendsto_const_nhds.congr (fun j => Subtype.ext (hR j).symm)
  obtain ⟨π,hπL,hπR,hπ⟩ := exists_coupling_of_weak_marginals γ hLeft hRight
    (fun _ : Unit => C) (fun _ => hC) (fun _ => Eventually.of_forall hγ)
  have hFree : (P : Measure (Block n)) = freeOrderedBridgeMeasure x y := by
    change μ[|B] = _
    unfold ProbabilityTheory.cond freeOrderedBridgeMeasure
    change (μ B)⁻¹ • μ.restrict B = ((μ.restrict B) univ)⁻¹ • μ.restrict B
    rw [Measure.restrict_apply_univ]
  exact ⟨π,(congrArg Subtype.val hπL).trans hFree,congrArg Subtype.val hπR,hπ ()⟩

end
end AggarwalHuang
