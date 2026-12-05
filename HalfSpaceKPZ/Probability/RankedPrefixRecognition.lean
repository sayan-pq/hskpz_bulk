module

public import HalfSpaceKPZ.Probability.PathProductLaws
public import HalfSpaceKPZ.Probability.FiniteOrthantMeasureExt

/-! # Recognition of ranked path laws from finite prefix extensions -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace HalfSpaceKPZ

/-- The first `n` coordinates of a ranked array. -/
@[expose] def rankedPrefixProjection {A : Type*} (n : ℕ) (f : ℕ → A) : Fin n → A :=
  fun i ↦ f i.val

theorem measurable_rankedPrefixProjection {A : Type*} [MeasurableSpace A] (n : ℕ) :
    Measurable (rankedPrefixProjection (A := A) n) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.val

/-- The first `n` coordinates and the next coordinate as a pair. -/
@[expose] def rankedPrefixAndNext {A : Type*} (n : ℕ) (f : ℕ → A) : (Fin n → A) × A :=
  (rankedPrefixProjection n f,f n)

theorem measurable_rankedPrefixAndNext {A : Type*} [MeasurableSpace A] (n : ℕ) :
    Measurable (rankedPrefixAndNext (A := A) n) :=
  (measurable_rankedPrefixProjection n).prodMk (measurable_pi_apply n)

/-- The joint laws of all nonempty prefixes determine the full ranked law. -/
theorem measure_eq_of_map_rankedPrefixProjection_eq {A : Type*} [MeasurableSpace A]
    {μ ν : Measure (ℕ → A)} [IsFiniteMeasure μ]
    (h : ∀ n, μ.map (rankedPrefixProjection (n+1)) = ν.map (rankedPrefixProjection (n+1))) : μ = ν := by
  let P (S : Finset ℕ) := μ.map S.restrict
  let _ (S : Finset ℕ) : IsFiniteMeasure (P S) := μ.isFiniteMeasure_map _
  apply IsProjectiveLimit.unique (P := P) (fun _ ↦ rfl)
  intro S
  let n := S.sup id
  have hN (i : S) : i.val < n+1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
  let R (f : Fin (n+1) → A) (i : S) := f ⟨i.val,hN i⟩
  have mR : Measurable R := Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.val,hN i⟩ : Fin (n+1))
  change ν.map S.restrict = μ.map S.restrict
  rw [show S.restrict = R ∘ rankedPrefixProjection (n+1) from rfl,
    ← Measure.map_map mR (measurable_rankedPrefixProjection _),
    ← Measure.map_map mR (measurable_rankedPrefixProjection _),h n]

/-- Equality of the top path law and reconstruction of each next path
jointly with its known prefix imply equality of the entire ranked law. -/
theorem measure_eq_of_topLaw_of_rankedPrefixExtension {A : Type*} [MeasurableSpace A]
    {μ ν : Measure (ℕ → A)} [IsFiniteMeasure μ]
    (hTop : μ.map (fun f ↦ f 0) = ν.map (fun f ↦ f 0))
    (hStep : ∀ n,
      μ.map (rankedPrefixProjection (n+1)) = ν.map (rankedPrefixProjection (n+1)) →
      μ.map (rankedPrefixAndNext (n+1)) = ν.map (rankedPrefixAndNext (n+1))) : μ = ν := by
  apply measure_eq_of_map_rankedPrefixProjection_eq
  intro n
  induction n with
  | zero =>
    let R (a : A) (_ : Fin 1) := a
    have mR : Measurable R := Measurable.of_eval fun _ ↦ measurable_id
    have hR : rankedPrefixProjection (A := A) 1 = R ∘ (fun f ↦ f 0) := by
      funext f i
      rw [show i = 0 from Subsingleton.elim _ _]
      rfl
    rw [hR,← Measure.map_map mR (measurable_pi_apply 0),
      ← Measure.map_map mR (measurable_pi_apply 0),hTop]
  | succ n ih =>
    let R (p : (Fin (n+1) → A) × A) : Fin (n+2) → A := Fin.snoc p.1 p.2
    have mR : Measurable R := by
      apply Measurable.of_eval
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [R,Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : ((Fin (n+1) → A) × A) → A))
      · simpa only [R,Fin.snoc_castSucc,Function.comp_def] using (measurable_pi_apply j).comp measurable_fst
    have hR : rankedPrefixProjection (A := A) (n+2) = R ∘ rankedPrefixAndNext (n+1) := by
      funext f i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [R,Function.comp_apply,rankedPrefixProjection,rankedPrefixAndNext,Fin.snoc_last,Fin.val_last]
      · simp only [R,Function.comp_apply,rankedPrefixProjection,rankedPrefixAndNext,Fin.snoc_castSucc,Fin.val_castSucc]
    rw [hR,← Measure.map_map mR (measurable_rankedPrefixAndNext _),
      ← Measure.map_map mR (measurable_rankedPrefixAndNext _),hStep n ih]

/-- Sample a given time grid simultaneously on every path of a finite prefix. -/
@[expose] def rankedPrefixGridEvaluation {n : ℕ} (S : Finset ℝ) (f : Fin n → C(ℝ,ℝ)) :
    Fin n × S → ℝ := fun i ↦ f i.1 i.2.val

theorem measurable_rankedPrefixGridEvaluation {n : ℕ} (S : Finset ℝ) :
    Measurable (rankedPrefixGridEvaluation (n := n) S) :=
  Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval i.2.val).comp (measurable_pi_apply i.1)

/-- Joint equality of arbitrary prefix-grid events and lower orthants on
the next path determines the entire finite path tuple. -/
theorem measure_eq_of_pathTuple_grid_next_lowerOrthants {n : ℕ}
    {μ ν : Measure (Fin (n+1) → C(ℝ,ℝ))} [IsFiniteMeasure μ]
    (h : ∀ (S T : Finset ℝ) (U : Set (Fin n × S → ℝ)), MeasurableSet U → ∀ r : T → ℝ,
      μ {f | rankedPrefixGridEvaluation S (fun i : Fin n ↦ f i.castSucc) ∈ U ∧
        ∀ j : T, f (Fin.last n) j.val < r j} =
      ν {f | rankedPrefixGridEvaluation S (fun i : Fin n ↦ f i.castSucc) ∈ U ∧
        ∀ j : T, f (Fin.last n) j.val < r j}) : μ = ν := by
  classical
  apply measure_eq_of_map_finset_pathProductEvaluation_eq (D := fun _ : Fin (n+1) ↦ ℝ)
  intro W
  let S : Finset ℝ := W.image (fun p ↦ p.2)
  let t (p : W) : S := ⟨p.val.2,Finset.mem_image_of_mem _ p.property⟩
  let V (f : Fin (n+1) → C(ℝ,ℝ)) :=
    (rankedPrefixGridEvaluation S (fun i : Fin n ↦ f i.castSucc), fun j : S ↦ f (Fin.last n) j.val)
  have mV : Measurable V := (measurable_rankedPrefixGridEvaluation S |>.comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc)).prodMk
    (Measurable.of_eval fun j ↦ (ContinuousMap.measurable_eval j.val).comp (measurable_pi_apply (Fin.last n)))
  have hV : μ.map V = ν.map V := by
    apply measure_eq_of_prod_lowerOrthants
    intro U mU r
    let L := {v : S → ℝ | ∀ j, v j < r j}
    have mL : MeasurableSet L := by
      rw [show L = ⋂ j, {v : S → ℝ | v j < r j} by ext; simp [L]]
      exact .iInter fun j ↦ measurableSet_lt (measurable_pi_apply j) measurable_const
    change μ.map V (U ×ˢ L) = ν.map V (U ×ˢ L)
    rw [Measure.map_apply mV (mU.prod mL), Measure.map_apply mV (mU.prod mL)]
    exact h S S U mU r
  let R (v : (Fin n × S → ℝ) × (S → ℝ)) (p : W) : ℝ :=
    Fin.lastCases (v.2 (t p)) (fun i ↦ v.1 (i,t p)) p.val.1
  have mR : Measurable R := by
    apply Measurable.of_eval
    intro p
    unfold R
    generalize p.val.1 = i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.lastCases_last,Function.comp_def] using (measurable_pi_apply (t p)).comp measurable_snd
    · simpa only [Fin.lastCases_castSucc,Function.comp_def] using (measurable_pi_apply (j,t p)).comp measurable_fst
  have hR : W.restrict ∘ pathProductEvaluation = R ∘ V := by
    funext f p
    change f p.val.1 p.val.2 = Fin.lastCases ((V f).2 (t p)) (fun i ↦ (V f).1 (i,t p)) p.val.1
    generalize p.val.1 = i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.lastCases_last,V,t]
    · simp only [Fin.lastCases_castSucc,V,rankedPrefixGridEvaluation,t]
  rw [hR,← Measure.map_map mR mV,← Measure.map_map mR mV,hV]

/-- Mixed lower orthants and measurable tests of the preceding grid
values identify the finite prefix and the next path jointly. -/
theorem map_rankedPrefixAndNext_eq_of_grid_lowerOrthants (n : ℕ)
    {μ ν : Measure (ℕ → C(ℝ,ℝ))} [IsFiniteMeasure μ]
    (h : ∀ (S T : Finset ℝ) (U : Set (Fin n × S → ℝ)), MeasurableSet U → ∀ r : T → ℝ,
      μ {f | rankedPrefixGridEvaluation S (rankedPrefixProjection n f) ∈ U ∧
        ∀ j : T, f n j.val < r j} =
      ν {f | rankedPrefixGridEvaluation S (rankedPrefixProjection n f) ∈ U ∧
        ∀ j : T, f n j.val < r j}) : μ.map (rankedPrefixAndNext n) = ν.map (rankedPrefixAndNext n) := by
  let π := rankedPrefixProjection (A := C(ℝ,ℝ)) (n+1)
  let R (f : Fin (n+1) → C(ℝ,ℝ)) := (fun i : Fin n ↦ f i.castSucc,f (Fin.last n))
  have mR : Measurable R := (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc).prodMk
    (measurable_pi_apply (Fin.last n))
  have hπ : μ.map π = ν.map π := by
    apply measure_eq_of_pathTuple_grid_next_lowerOrthants
    intro S T U mU r
    let V := {f : Fin (n+1) → C(ℝ,ℝ) |
      rankedPrefixGridEvaluation S (fun i : Fin n ↦ f i.castSucc) ∈ U ∧
        ∀ j : T, f (Fin.last n) j.val < r j}
    have mV : MeasurableSet V := by
      rw [show V = {f | rankedPrefixGridEvaluation S (fun i : Fin n ↦ f i.castSucc) ∈ U} ∩
          ⋂ j : T, {f | f (Fin.last n) j.val < r j} by ext; simp [V]]
      exact (mU.preimage ((measurable_rankedPrefixGridEvaluation _).comp
        (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc))).inter
        (.iInter fun j ↦ measurableSet_lt
          ((ContinuousMap.measurable_eval j.val).comp (measurable_pi_apply (Fin.last n))) measurable_const)
    change μ.map π V = ν.map π V
    rw [Measure.map_apply (measurable_rankedPrefixProjection _) mV,
      Measure.map_apply (measurable_rankedPrefixProjection _) mV]
    exact h S T U mU r
  rw [show rankedPrefixAndNext (A := C(ℝ,ℝ)) n = R ∘ π from rfl,
    ← Measure.map_map mR (measurable_rankedPrefixProjection _),
    ← Measure.map_map mR (measurable_rankedPrefixProjection _),hπ]

/-- Integrating a prefix-grid indicator on the next-curve lower orthant
gives the joint cylinder probability. -/
theorem lintegral_rankedPrefixGrid_indicator_nextLowerOrthant
    (μ : Measure (ℕ → C(ℝ,ℝ))) (n : ℕ) (S T : Finset ℝ) {U : Set (Fin n × S → ℝ)}
    (mU : MeasurableSet U) (r : T → ℝ) :
    (∫⁻ f in {f : ℕ → C(ℝ,ℝ) | ∀ j : T, f n j.val < r j},
      U.indicator (fun _ ↦ (1:ℝ≥0∞)) (rankedPrefixGridEvaluation S (rankedPrefixProjection n f)) ∂μ) =
      μ {f | rankedPrefixGridEvaluation S (rankedPrefixProjection n f) ∈ U ∧
        ∀ j : T, f n j.val < r j} := by
  let Q := rankedPrefixGridEvaluation S ∘ rankedPrefixProjection n
  have mQ : Measurable Q := (measurable_rankedPrefixGridEvaluation S).comp
    (measurable_rankedPrefixProjection n)
  have hQ : (fun f ↦ U.indicator (fun _ ↦ (1:ℝ≥0∞)) (Q f)) =
      (Q ⁻¹' U).indicator (fun _ ↦ (1:ℝ≥0∞)) := by
    funext f
    by_cases hf : Q f ∈ U
    · rw [indicator_of_mem hf,indicator_of_mem (show f ∈ Q ⁻¹' U from hf)]
    · rw [indicator_of_notMem hf,indicator_of_notMem (show f ∉ Q ⁻¹' U from hf)]
  change (∫⁻ f in {f : ℕ → C(ℝ,ℝ) | ∀ j : T, f n j.val < r j},
    U.indicator (fun _ ↦ (1:ℝ≥0∞)) (Q f) ∂μ) = _
  rw [hQ,lintegral_indicator_const (mQ mU),one_mul,Measure.restrict_apply (mQ mU)]
  rfl

/-- If the same prefix observables converge to the mixed grid probes for
both laws, equality of the prefix laws extends by one path. -/
theorem map_rankedPrefixAndNext_eq_of_grid_probeLimits (n : ℕ)
    {μ ν : Measure (ℕ → C(ℝ,ℝ))} [IsFiniteMeasure μ]
    (hPrefix : μ.map (rankedPrefixProjection n) = ν.map (rankedPrefixProjection n))
    (h : ∀ (S T : Finset ℝ) (U : Set (Fin n × S → ℝ)), MeasurableSet U → ∀ r : T → ℝ,
      let L (ρ : Measure (ℕ → C(ℝ,ℝ))) := ∫⁻ f in {f : ℕ → C(ℝ,ℝ) | ∀ j : T, f n j.val < r j},
        U.indicator (fun _ ↦ (1:ℝ≥0∞)) (rankedPrefixGridEvaluation S (rankedPrefixProjection n f)) ∂ρ
      ∃ q : ℕ → (Fin n → C(ℝ,ℝ)) → ℝ≥0∞,
        Tendsto (fun k ↦ ∫⁻ f,q k f ∂μ.map (rankedPrefixProjection n)) atTop (𝓝 (L μ)) ∧
        Tendsto (fun k ↦ ∫⁻ f,q k f ∂ν.map (rankedPrefixProjection n)) atTop (𝓝 (L ν))) :
    μ.map (rankedPrefixAndNext n) = ν.map (rankedPrefixAndNext n) := by
  apply map_rankedPrefixAndNext_eq_of_grid_lowerOrthants n
  intro S T U mU r
  obtain ⟨q,hμ,hν⟩ := h S T U mU r
  rw [hPrefix] at hμ
  have hL := tendsto_nhds_unique hμ hν
  dsimp only at hL
  rwa [lintegral_rankedPrefixGrid_indicator_nextLowerOrthant μ n S T mU r,
    lintegral_rankedPrefixGrid_indicator_nextLowerOrthant ν n S T mU r] at hL

end HalfSpaceKPZ
