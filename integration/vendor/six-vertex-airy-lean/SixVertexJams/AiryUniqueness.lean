import SixVertexJams.AiryGapCylinder
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Uniqueness of the Airy line law from its correlation densities

Rational-window occupancies identify each ordered curve at every
rational time. Continuity recovers the entire ordered line ensemble.
-/

namespace SixVertexJams.Airy

open MeasureTheory Set LineEnsemble

noncomputable section

private theorem continuousPath_polishSpace : PolishSpace Probe.ContinuousPath := by
  infer_instance

private def rationallyOrdered : Set Ensemble :=
  {L | ∀ (i : ℕ) (t : ℚ), L (i + 1) t < L i t}

private theorem measurableSet_rationallyOrdered : MeasurableSet rationallyOrdered := by
  unfold rationallyOrdered
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun t =>
    measurableSet_lt (LineEnsemble.measurable_eval (i + 1) t) (LineEnsemble.measurable_eval i t)

private theorem separates_ordered_sequences {f g : ℕ → ℝ}
    (hf : StrictAnti f) (hg : StrictAnti g) {n : ℕ}
    (hPrior : ∀ m < n, f m = g m) (hne : g n < f n) :
    ∃ a b : ℚ, (a : ℝ) < f n ∧ f n < (b : ℝ) ∧
      ∀ j, ¬ ((a : ℝ) < g j ∧ g j < (b : ℝ)) := by
  obtain ⟨a, ha, hfa⟩ := exists_rat_btwn hne
  have hB : ∃ b : ℚ, f n < (b : ℝ) ∧ ∀ j < n, (b : ℝ) ≤ g j := by
    cases n with
    | zero =>
        obtain ⟨b, hb⟩ := exists_rat_gt (f 0)
        exact ⟨b, hb, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m =>
        have hfm : f (m + 1) < g m := by
          rw [← hPrior m (Nat.lt_succ_self m)]
          exact hf (Nat.lt_succ_self m)
        obtain ⟨b, hfb, hb⟩ := exists_rat_btwn hfm
        refine ⟨b, hfb, fun j hj => hb.le.trans ?_⟩
        exact hg.antitone (Nat.le_of_lt_succ hj)
  obtain ⟨b, hb, hgb⟩ := hB
  refine ⟨a, b, hfa, hb, ?_⟩
  intro j hj
  rcases lt_or_ge j n with hjn | hnj
  · exact (not_lt_of_ge (hgb j hjn)) hj.2
  · exact not_lt_of_ge ((hg.antitone hnj).trans ha.le) hj.1

private theorem windowOccupancy_injOn : Set.InjOn windowOccupancy rationallyOrdered := by
  intro L hL M hM hEq
  have heval (q : ℚ) (i : ℕ) : L i q = M i q := by
    let f (j : ℕ) : ℝ := L j q
    let g (j : ℕ) : ℝ := M j q
    have hf : StrictAnti f := strictAnti_nat_of_succ_lt (fun j => hL j q)
    have hg : StrictAnti g := strictAnti_nat_of_succ_lt (fun j => hM j q)
    change f i = g i
    induction i using Nat.strong_induction_on with
    | ind n ih =>
      apply le_antisymm
      · by_contra! hh
        obtain ⟨a, b, ha, hb, hh'⟩ := separates_ordered_sequences hf hg ih hh
        have hO : windowOccupancy L (q, a, b) = true :=
          (windowOccupancy_eq_true L (q, a, b)).2 ⟨n, ha, hb⟩
        have hN : windowOccupancy M (q, a, b) = false :=
          (windowOccupancy_eq_false M (q, a, b)).2 hh'
        rw [hEq, hN] at hO
        contradiction
      · by_contra! hh
        obtain ⟨a, b, ha, hb, hh'⟩ :=
          separates_ordered_sequences hg hf (fun j hj => (ih j hj).symm) hh
        have hO : windowOccupancy M (q, a, b) = true :=
          (windowOccupancy_eq_true M (q, a, b)).2 ⟨n, ha, hb⟩
        have hN : windowOccupancy L (q, a, b) = false :=
          (windowOccupancy_eq_false L (q, a, b)).2 hh'
        rw [← hEq, hN] at hO
        contradiction
  funext i
  apply ContinuousMap.ext
  intro t
  exact Rat.denseRange_cast.induction_on t (isClosed_eq (L i).continuous (M i).continuous)
    (fun q => heval q i)

/-- The actual extended Airy correlation kernel determines at most one
probability measure on ordered continuous line ensembles. -/
theorem stationaryAiryLaw_unique {μ ν : Measure Ensemble}
    (hμ : IsStationaryAiryLaw μ) (hν : IsStationaryAiryLaw ν) : μ = ν := by
  letI : PolishSpace Probe.ContinuousPath := continuousPath_polishSpace
  letI : StandardBorelSpace rationallyOrdered := measurableSet_rationallyOrdered.standardBorel
  let c : rationallyOrdered → Ensemble := Subtype.val
  let F : rationallyOrdered → (RationalWindow → Bool) := windowOccupancy ∘ c
  have hc : Measurable c := measurable_subtype_coe
  have hF : Measurable F := measurable_windowOccupancy.comp hc
  have hInj : Function.Injective F := fun x y h =>
    Subtype.ext (windowOccupancy_injOn x.property y.property h)
  have hEmb : MeasurableEmbedding F := hF.measurableEmbedding hInj
  have hUnit (η : Measure Ensemble) (hη : IsStationaryAiryLaw η) :
      (η.comap c).map c = η := by
    rw [map_comap_subtype_coe measurableSet_rationallyOrdered]
    exact Measure.restrict_eq_self_of_ae_mem (hη.2.1.mono fun L hL i t => hL i t)
  have hMap (η : Measure Ensemble) (hη : IsStationaryAiryLaw η) :
      (η.comap c).map F = η.map windowOccupancy := by
    unfold F
    rw [← Measure.map_map measurable_windowOccupancy hc, hUnit η hη]
  have he : (μ.comap c).map F = (ν.comap c).map F := by
    rw [hMap μ hμ, hMap ν hν, stationaryAiryLaw_map_windowOccupancy_eq hμ hν]
  have h := congrArg (Measure.comap F) he
  rw [hEmb.comap_map, hEmb.comap_map] at h
  rw [← hUnit μ hμ, ← hUnit ν hν, h]

end

end SixVertexJams.Airy
