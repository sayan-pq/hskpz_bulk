import AHPortCompat
import SixVertexJams.BoundedTensorMeasureExt
import SixVertexJams.BrownianBridgeOneStep
import SixVertexJams.BrownianBridgeFamilyCut
import SixVertexJams.BridgeInteriorMarginal

/-!
# One-time law and next-step identities determine finite bridge observations
-/

namespace SixVertexJams.Dyson

open Brownian MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

noncomputable section

def finiteBridgeObservations {n : ℕ} {D : Set UnitTime} (A : Finset D) (p : BridgeFamily n) :
    A → Fin n → ℝ := fun j => observeBridgeFamily j.val.val p

theorem continuous_finiteBridgeObservations {n : ℕ} {D : Set UnitTime} (A : Finset D) :
    Continuous (finiteBridgeObservations (n := n) A) :=
  continuous_pi fun _ => continuous_observeBridgeFamily _

private def prefixFiniteBridgeObservations {n : ℕ} {D : Set UnitTime}
    (s : D) (A : Finset D) (hA : ∀ j ∈ A, j ≤ s) (p : BridgeFamily n) : A → Fin n → ℝ :=
  fun j => observeBridgeFamily (bridgePrefixTime s.val j.val.val (hA j.val j.property)) p

private theorem continuous_prefixFiniteBridgeObservations {n : ℕ} {D : Set UnitTime}
    (s : D) (A : Finset D) (hA : ∀ j ∈ A, j ≤ s) :
    Continuous (prefixFiniteBridgeObservations (n := n) s A hA) :=
  continuous_pi fun _ => continuous_observeBridgeFamily _

private theorem prefixFiniteBridgeObservations_recover {n : ℕ} {D : Set UnitTime}
    (s : D) (A : Finset D) (hA : ∀ j ∈ A, j ≤ s) (p : BridgeFamily n) :
    prefixFiniteBridgeObservations s A hA (bridgeFamilyInterior unitTimeZero s.val s.val.property.1 p) = finiteBridgeObservations A p := by
  funext j i
  exact bridgePrefix_apply_recover s.val j.val.val (hA j.val j.property) (p i)

/-- Weak continuity of the transition yields bounded continuous conditional expectations. -/
def bridgeTransitionTest {X : Type*} [TopologicalSpace X] {n : ℕ}
    (K : X → ProbabilityMeasure (Fin n → ℝ)) (hK : Continuous K)
    (g : (Fin n → ℝ) →ᵇ ℝ) : X →ᵇ ℝ := by
  let F (x : X) : ℝ := ∫ z, g z ∂(K x : Measure (Fin n → ℝ))
  have hF : Continuous F :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hK
  refine .mkOfBound ⟨F, hF⟩ (2 * ‖g‖) ?_
  intro x y
  have h (x : X) : ‖F x‖ ≤ ‖g‖ := by
    simpa [F] using (norm_integral_le_of_norm_le_const
      (μ := (K x : Measure (Fin n → ℝ))) (f := g) (C := ‖g‖)
      (ae_of_all _ (BoundedContinuousFunction.norm_coe_le_norm g)))
  change dist (F x) (F y) ≤ _
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [h x, h y])

/-- A next-time transition tested against the normalized prefix history. -/
def HasBridgeTransition {n : ℕ} (ρ : Measure (BridgeFamily n))
    (s t : UnitTime) (K : (Fin n → ℝ) → ProbabilityMeasure (Fin n → ℝ)) : Prop :=
  ∀ (ψ : BridgeFamily n →ᵇ ℝ) (g : (Fin n → ℝ) →ᵇ ℝ),
    (∀ p, 0 ≤ ψ p) → (∀ z, 0 ≤ g z) →
    (∫ p, ψ (bridgeFamilyInterior unitTimeZero s s.property.1 p) * g (observeBridgeFamily t p) ∂ρ) =
      ∫ p, ψ (bridgeFamilyInterior unitTimeZero s s.property.1 p) *
        (∫ z, g z ∂(K (observeBridgeFamily s p) : Measure _)) ∂ρ

private theorem eq_joint_of_eq_earlier_and_transition {n : ℕ} {D : Set UnitTime}
    {μ ν : Measure (BridgeFamily n)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s t : D) (A : Finset D) (hs : s ∈ A) (hAs : ∀ j ∈ A, j ≤ s)
    (K : (Fin n → ℝ) → ProbabilityMeasure (Fin n → ℝ)) (hK : Continuous K)
    (hμ : HasBridgeTransition μ s.val t.val K) (hν : HasBridgeTransition ν s.val t.val K)
    (hA : μ.map (finiteBridgeObservations A) = ν.map (finiteBridgeObservations A)) :
    μ.map (fun p => (finiteBridgeObservations A p, observeBridgeFamily t.val p)) =
      ν.map (fun p => (finiteBridgeObservations A p, observeBridgeFamily t.val p)) := by
  let E := finiteBridgeObservations (n := n) A
  let T := observeBridgeFamily (n := n) t.val
  have hE : Continuous E := continuous_finiteBridgeObservations A
  have hT : Continuous T := continuous_observeBridgeFamily _
  have hET : Continuous (fun p => (E p, T p)) := hE.prodMk hT
  apply measure_ext_of_nonneg_boundedContinuous_tensor
  intro f g hf hg
  let F := prefixFiniteBridgeObservations (n := n) s A hAs
  let ψ := f.compContinuous ⟨F, continuous_prefixFiniteBridgeObservations s A hAs⟩
  have hψ (p : BridgeFamily n) : 0 ≤ ψ p := hf (F p)
  have hRecover (p : BridgeFamily n) : ψ (bridgeFamilyInterior unitTimeZero s.val s.val.property.1 p) = f (E p) :=
    congrArg f (prefixFiniteBridgeObservations_recover s A hAs p)
  have hTest : Continuous (fun z : (A → Fin n → ℝ) × (Fin n → ℝ) => f z.1 * g z.2) :=
    (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  rw [integral_map hET.measurable.aemeasurable hTest.measurable.aestronglyMeasurable,
    integral_map hET.measurable.aemeasurable hTest.measurable.aestronglyMeasurable]
  change (∫ p, f (E p) * g (T p) ∂μ) = ∫ p, f (E p) * g (T p) ∂ν
  simp_rw [← hRecover]
  rw [hμ ψ g hψ hg, hν ψ g hψ hg]
  simp_rw [hRecover]
  let H : (A → Fin n → ℝ) → Fin n → ℝ := fun z => z ⟨s, hs⟩
  let R := f * bridgeTransitionTest (K ∘ H) (hK.comp (continuous_apply (⟨s, hs⟩ : A))) g
  change (∫ p, R (E p) ∂μ) = ∫ p, R (E p) ∂ν
  rw [← integral_map hE.measurable.aemeasurable R.continuous.measurable.aestronglyMeasurable,
    ← integral_map hE.measurable.aemeasurable R.continuous.measurable.aestronglyMeasurable, hA]

/-- An initial marginal and a common continuous transition determine all finite observations. -/
theorem finiteBridgeObservations_eq_of_common_transition {n : ℕ} {D : Set UnitTime}
    {μ ν : Measure (BridgeFamily n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hOne : ∀ t : D, μ.map (observeBridgeFamily t.val) = ν.map (observeBridgeFamily t.val))
    (K : D → D → (Fin n → ℝ) → ProbabilityMeasure (Fin n → ℝ))
    (hK : ∀ s t : D, s < t → Continuous (K s t))
    (hμ : ∀ s t : D, s < t → HasBridgeTransition μ s.val t.val (K s t))
    (hν : ∀ s t : D, s < t → HasBridgeTransition ν s.val t.val (K s t))
    (A : Finset D) : μ.map (finiteBridgeObservations A) = ν.map (finiteBridgeObservations A) := by
  classical
  induction A using Finset.induction_on_max with
  | empty =>
    letI : Subsingleton ((↑(∅ : Finset D)) → Fin n → ℝ) := by infer_instance
    haveI : IsProbabilityMeasure (μ.map (finiteBridgeObservations (∅ : Finset D))) :=
      Measure.isProbabilityMeasure_map (continuous_finiteBridgeObservations _).measurable.aemeasurable
    haveI : IsProbabilityMeasure (ν.map (finiteBridgeObservations (∅ : Finset D))) :=
      Measure.isProbabilityMeasure_map (continuous_finiteBridgeObservations _).measurable.aemeasurable
    apply Measure.ext
    intro S hS
    rcases S.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    · obtain ⟨z, hz⟩ := hs
      have he : S = Set.univ := Set.eq_univ_of_forall fun w => Subsingleton.elim z w ▸ hz
      simp [he]
  | insert t A ht ih =>
    by_cases hA : A.Nonempty
    · let s := A.max' hA
      have hs : s ∈ A := Finset.max'_mem _ _
      have hst : s < t := ht _ hs
      have hAs (j : D) (hj : j ∈ A) : j ≤ s := Finset.le_max' _ _ hj
      have hJoint := eq_joint_of_eq_earlier_and_transition s t A hs hAs (K s t)
        (hK s t hst) (hμ s t hst) (hν s t hst) ih
      let S (z : (A → Fin n → ℝ) × (Fin n → ℝ)) (j : (insert t A : Finset D)) : Fin n → ℝ :=
        if hj : j.val = t then z.2 else z.1 ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left hj⟩
      have hS : Continuous S := continuous_pi fun j => by
        change Continuous (fun z : (A → Fin n → ℝ) × (Fin n → ℝ) =>
          if hj : j.val = t then z.2 else z.1 ⟨j.val, (Finset.mem_insert.mp j.property).resolve_left hj⟩)
        by_cases hj : j.val = t
        · simpa only [dif_pos hj] using continuous_snd
        · simpa only [dif_neg hj, Function.comp_def] using (continuous_apply (⟨j.val,
            (Finset.mem_insert.mp j.property).resolve_left hj⟩ : A)).comp continuous_fst
      have hES : Continuous (fun p : BridgeFamily n =>
          (finiteBridgeObservations A p, observeBridgeFamily t.val p)) :=
        (continuous_finiteBridgeObservations _).prodMk (continuous_observeBridgeFamily _)
      have hRebuild : S ∘ (fun p : BridgeFamily n =>
          (finiteBridgeObservations A p, observeBridgeFamily t.val p)) = finiteBridgeObservations (insert t A) := by
        funext p j
        unfold S
        by_cases hj : j.val = t
        · rw [Function.comp_apply, dif_pos hj]
          exact congrArg (fun u : D => observeBridgeFamily u.val p) hj.symm
        · rw [Function.comp_apply, dif_neg hj]
          rfl
      have he := congrArg (Measure.map S) hJoint
      rw [Measure.map_map hS.measurable hES.measurable,
        Measure.map_map hS.measurable hES.measurable, hRebuild] at he
      exact he
    · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      subst A
      let S (z : Fin n → ℝ) (_ : ((↑({t} : Finset D)))) := z
      have hS : Continuous S := continuous_pi fun _ => continuous_id
      have hT := (continuous_observeBridgeFamily (n := n) t.val).measurable
      have he := congrArg (Measure.map S) (hOne t)
      rw [Measure.map_map hS.measurable hT, Measure.map_map hS.measurable hT] at he
      have hEq : S ∘ observeBridgeFamily t.val = finiteBridgeObservations (n := n) {t} := by
        funext p j
        have hj : j.val = t := Finset.mem_singleton.mp j.property
        exact congrArg (fun u : D => observeBridgeFamily u.val p) hj.symm
      rwa [hEq] at he

end

end SixVertexJams.Dyson
