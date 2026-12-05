module

public import HalfSpaceKPZ.Polymer.TowerSeparatorJoin
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! # Recovering a finite tower law from its adjacent shape laws -/

public section

open MeasureTheory MeasurableSpace ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

private theorem countablyGenerated_prefix {S : Type*} [MeasurableSpace S] [CountablyGenerated S]
    (n : ℕ) : CountablyGenerated (Fin n → S) := by
  induction n with
  | zero =>
    have : Subsingleton (Fin 0 → S) := ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
    infer_instance
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ S) 0
    have h : @CountablyGenerated (Fin (n+1) → S) (MeasurableSpace.comap e inferInstance) :=
      CountablyGenerated.comap e
    rw [e.measurableEmbedding.comap_eq] at h
    exact h

/-- The past and the next shape have conditionally independent laws at
one position of a sequence of shapes. -/
@[expose] def TowerSequenceSeparator {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) (s : Ω → ℕ → S) (n : ℕ) : Prop :=
  let P := μ.map (fun ω ↦ (s ω n, (fun i : Fin n ↦ s ω i.val), s ω (n+1)))
  ∃ κ : Kernel S (Fin n → S), ∃ η : Kernel S S,
    IsMarkovKernel κ ∧ IsMarkovKernel η ∧ P = P.fst.compProd (κ.prod η)

/-- The first shape law and all consecutive pair laws determine the finite
joint shape laws under the conditional independence at each separator. -/
theorem towerSequencePrefix_eq_of_adjacentLaws {Ω Ω' S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S] [CountablyGenerated S]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν]
    (s : Ω → ℕ → S) (t : Ω' → ℕ → S)
    (ms : ∀ n, Measurable (s · n)) (mt : ∀ n, Measurable (t · n)) {q : ℕ}
    (h₀ : μ.map (s · 0) = ν.map (t · 0))
    (hEdge : ∀ n < q, μ.map (fun ω ↦ (s ω n,s ω (n+1))) = ν.map (fun ω ↦ (t ω n,t ω (n+1))))
    (hs : ∀ n < q, TowerSequenceSeparator μ s n) (ht : ∀ n < q, TowerSequenceSeparator ν t n) :
    ∀ n ≤ q, μ.map (fun ω (i : Fin (n+1)) ↦ s ω i.val) =
      ν.map (fun ω (i : Fin (n+1)) ↦ t ω i.val) := by
  intro n
  induction n with
  | zero =>
    intro _
    let F (x : S) : Fin 1 → S := fun _ ↦ x
    have mF : Measurable F := Measurable.of_eval fun _ ↦ measurable_id
    have h := congrArg (Measure.map F) h₀
    rw [Measure.map_map mF (ms 0), Measure.map_map mF (mt 0)] at h
    have heS : F ∘ (s · 0) = fun ω (i : Fin 1) ↦ s ω i.val := by funext ω i; simp [F]
    have heT : F ∘ (t · 0) = fun ω (i : Fin 1) ↦ t ω i.val := by funext ω i; simp [F]
    rwa [heS,heT] at h
  | succ n ih =>
    intro hn
    have hnq : n < q := hn
    obtain ⟨κ,η,mκ,mη,hS⟩ := hs n hnq
    obtain ⟨κ',η',mκ',mη',hT⟩ := ht n hnq
    let S₃ (ω : Ω) := (s ω n, (fun i : Fin n ↦ s ω i.val), s ω (n+1))
    let T₃ (ω : Ω') := (t ω n, (fun i : Fin n ↦ t ω i.val), t ω (n+1))
    have mS₃ : Measurable S₃ := (ms n).prodMk ((Measurable.of_eval fun i : Fin n ↦ ms i.val).prodMk (ms (n+1)))
    have mT₃ : Measurable T₃ := (mt n).prodMk ((Measurable.of_eval fun i : Fin n ↦ mt i.val).prodMk (mt (n+1)))
    have hLeft : (μ.map S₃).map (Prod.map id Prod.fst) = (ν.map T₃).map (Prod.map id Prod.fst) := by
      let P (z : Fin (n+1) → S) : S × (Fin n → S) := (z (Fin.last n), fun i ↦ z i.castSucc)
      have mP : Measurable P := (measurable_pi_apply (Fin.last n)).prodMk
        (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.castSucc)
      have h := congrArg (Measure.map P) (ih (Nat.le_of_succ_le hn))
      rw [Measure.map_map mP (Measurable.of_eval fun i : Fin (n+1) ↦ ms i.val),
        Measure.map_map mP (Measurable.of_eval fun i : Fin (n+1) ↦ mt i.val)] at h
      rw [Measure.map_map (measurable_id.prodMap measurable_fst) mS₃,
        Measure.map_map (measurable_id.prodMap measurable_fst) mT₃]
      exact h
    have hRight : (μ.map S₃).map (Prod.map id Prod.snd) = (ν.map T₃).map (Prod.map id Prod.snd) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_snd) mS₃,
        Measure.map_map (measurable_id.prodMap measurable_snd) mT₃]
      exact hEdge n hnq
    have := countablyGenerated_prefix (S := S) n
    have hJoin := towerSeparatorJoin_eq_of_pairLaws (μ.map S₃) (ν.map T₃) κ κ' η η' hS hT hLeft hRight
    let Q (z : S × ((Fin n → S) × S)) : Fin (n+2) → S := Fin.lastCases z.2.2 (Fin.lastCases z.1 z.2.1)
    have mQ : Measurable Q := by
      apply Measurable.of_eval
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simpa only [Q,Fin.lastCases_last] using measurable_snd.snd
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa only [Q,Fin.lastCases_castSucc,Fin.lastCases_last] using measurable_fst
        · simp only [Q,Fin.lastCases_castSucc]
          change Measurable ((fun x : Fin n → S ↦ x j) ∘ fun z : S × ((Fin n → S) × S) ↦ z.2.1)
          exact (measurable_pi_apply j).comp measurable_snd.fst
    have he := congrArg (Measure.map Q) hJoin
    rw [Measure.map_map mQ mS₃, Measure.map_map mQ mT₃] at he
    have hS_eq : Q ∘ S₃ = fun ω (i : Fin (n+2)) ↦ s ω i.val := by
      funext ω
      apply funext
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simp [Q,S₃]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Q,S₃]
    have hT_eq : Q ∘ T₃ = fun ω (i : Fin (n+2)) ↦ t ω i.val := by
      funext ω
      apply funext
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simp [Q,T₃]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Q,T₃]
    simpa only [hS_eq,hT_eq] using he

end HalfSpaceKPZ.Polymer
