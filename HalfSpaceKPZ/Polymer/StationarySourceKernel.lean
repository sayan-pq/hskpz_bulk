module

public import HalfSpaceKPZ.Polymer.StationaryGammaPathSum
public import HalfSpaceKPZ.Polymer.PolymerWindowMoments
import Mathlib.Probability.Independence.Integration

/-! # Excluding the source weight in stationary spatial superposition -/

public section

open MeasureTheory ProbabilityTheory Filter Real Set

namespace HalfSpaceKPZ.Polymer

private theorem measurable_partitionAfterStart {Ω : Type*} [MeasurableSpace Ω]
    (w : Site → Ω → ℝ) (hm : ∀ v, Measurable (w v)) (p q : Site) :
    Measurable (fun ω ↦ partitionAfterStart (fun v ↦ w v ω) p q) := by
  unfold partitionAfterStart
  refine Finset.measurable_fun_sum _ fun u _ ↦ ?_
  split_ifs with hu
  · let L := (vertices p (List.ofFn u)).tail
    simpa only [List.map_map,Function.comp_def] using
      (List.measurable_fun_prod (L.map w) (fun g hg ↦ by
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hg
        exact hm v))
  · exact measurable_const

/-- The Robin kernel in the stationary path sum with the source weight
replaced by the bulk mean used in the spatial Riemann sum. -/
@[expose] noncomputable def normalizedRobinPartitionAfterStart (N : ℕ) (α : ℝ)
    (p q : EvenSite) (ω : Environment) : ℝ :=
  ((N : ℝ) ^ (stepCount p q / 2 + 1) / (2 * sqrt (N : ℝ))) *
    partitionAfterStart (halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω)) p q

/-- The discarded source factor in the same spatial normalization. -/
@[expose] noncomputable def robinPartitionSourceFactor (N : ℕ) (α : ℝ)
    (p : EvenSite) (ω : Environment) : ℝ :=
  (2 * sqrt (N : ℝ)) * halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω) p

private theorem robin_halfWeights_eq_raw (N α : ℝ) (p : Site) (ω : Environment) :
    halfWeights (bulkWeight ω) (boundaryWeight (latticeTheta N) α ω) p =
      if 0 ≤ position p then robinRawWeight N α p ω else 0 := by
  unfold halfWeights robinRawWeight position
  split_ifs <;> (first | rfl | (exfalso; omega))

/-- Restoring the source factor gives the normalized inclusive partition. -/
theorem normalized_robin_partition_eq_source_mul (N : ℕ) (hN : 0 < N) (α : ℝ)
    (p q : EvenSite) (ω : Environment) :
    normalizedLogGammaPartition N .reflected α p q ω =
      robinPartitionSourceFactor N α p ω * normalizedRobinPartitionAfterStart N α p q ω := by
  unfold normalizedLogGammaPartition robinPartitionSourceFactor normalizedRobinPartitionAfterStart
  rw [partition_eq_mul_partitionAfterStart]
  have hs : 0 < sqrt (N : ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  field_simp [hs.ne']

theorem measurable_normalizedRobinPartitionAfterStart (N : ℕ) (α : ℝ)
    (p q : EvenSite) : Measurable (normalizedRobinPartitionAfterStart N α p q) := by
  unfold normalizedRobinPartitionAfterStart
  refine (measurable_partitionAfterStart _ (fun v ↦ ?_) p q).const_mul _
  simp_rw [robin_halfWeights_eq_raw]
  split_ifs
  · exact measurable_robinRawWeight _ _ _
  · exact measurable_const

theorem measurable_robinPartitionSourceFactor (N : ℕ) (α : ℝ)
    (p : EvenSite) : Measurable (robinPartitionSourceFactor N α p) := by
  unfold robinPartitionSourceFactor
  simp_rw [robin_halfWeights_eq_raw]
  split_ifs
  · exact (measurable_robinRawWeight _ _ _).const_mul _
  · exact measurable_const

/-- The source factor is independent of the future-only partition, including
when the source lies on the wall. -/
theorem indepFun_robinPartitionSourceFactor_afterStart (N : ℕ) (α : ℝ) (p q : EvenSite) :
    robinPartitionSourceFactor N α p ⟂ᵢ[environmentLaw (latticeTheta N)]
      normalizedRobinPartitionAfterStart N α p q := by
  classical
  let W := robinRawWeight N α
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  let S : Set Site := {(p : Site)}
  let T : Set Site := {v | time p < time v}
  have hST : Disjoint S T := by
    refine disjoint_left.mpr fun v hv h ↦ ?_
    have he : v = p := hv
    change time p < time v at h
    exact lt_irrefl _ (he ▸ h)
  have h := (iIndepFun_robinRawWeight hθ α).indepFun_set S T hST (measurable_robinRawWeight N α)
  let R (u : S → ℝ) := (2 * sqrt (N : ℝ)) * if 0 ≤ position p then u ⟨p,mem_singleton _⟩ else 0
  let b (u : T → ℝ) (v : Site) := if hv : v ∈ T then if 0 ≤ position v then u ⟨v,hv⟩ else 0 else 0
  let K (u : T → ℝ) := ((N : ℝ) ^ (stepCount p q / 2 + 1) / (2 * sqrt (N : ℝ))) *
    partitionAfterStart (b u) p q
  have hR : Measurable R := by
    unfold R
    split_ifs
    · exact (measurable_pi_apply _).const_mul _
    · exact measurable_const
  have hK : Measurable K := by
    unfold K
    refine (measurable_partitionAfterStart _ (fun v ↦ ?_) p q).const_mul _
    split_ifs <;> first | exact measurable_const | exact measurable_pi_apply _
  have hR_eq : (R ∘ fun ω v ↦ W v ω) = robinPartitionSourceFactor N α p := by
    funext ω
    unfold R robinPartitionSourceFactor
    rw [robin_halfWeights_eq_raw]
    rfl
  have hK_eq : (K ∘ fun ω v ↦ W v ω) = normalizedRobinPartitionAfterStart N α p q := by
    funext ω
    change K (fun v : T ↦ W v ω) = _
    unfold K normalizedRobinPartitionAfterStart
    congr 1
    apply partitionAfterStart_eq_of_eqOn_future
    intro v hv
    rw [robin_halfWeights_eq_raw]
    unfold b
    rw [dite_eq_left (show v ∈ T from hv)]
  rw [← hR_eq,← hK_eq]
  exact h.comp hR hK

end HalfSpaceKPZ.Polymer
