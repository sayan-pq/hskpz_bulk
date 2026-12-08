import AggarwalHuang.CouplingComposition

/-!
# Lifting couplings of observations to the original spaces
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

private theorem measurableSet_eq_of_standardBorel {X A : Type*} [MeasurableSpace X]
    [MeasurableSpace A] [StandardBorelSpace A] {f g : X → A}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} := by
  letI := upgradeStandardBorel A
  have hD : MeasurableSet (Set.diagonal A) := isClosed_diagonal.measurableSet
  exact (hf.prodMk hg) hD

private theorem isFiniteMeasure_of_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (π : Measure (X × Y)) [IsFiniteMeasure π.fst] : IsFiniteMeasure π := by
  constructor
  simpa only [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ]
    using measure_lt_top π.fst Set.univ

/-- A coupling of observed laws lifts to a coupling preserving the same relation. -/
theorem exists_lifted_observation_coupling
    {X Y A B : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace A] [StandardBorelSpace B]
    [StandardBorelSpace Y]
    [Nonempty B] [Nonempty Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : X → A} (hf : Measurable f) {g : Y → B} (hg : Measurable g)
    {ξ : Measure (A × B)} [IsFiniteMeasure ξ]
    (hL : ξ.fst = μ.map f) (hR : ξ.snd = ν.map g)
    {R : A → B → Prop} (hRM : MeasurableSet {z : A × B | R z.1 z.2})
    (hRae : ∀ᵐ z ∂ξ, R z.1 z.2) :
    ∃ π : Measure (X × Y), π.fst = μ ∧ π.snd = ν ∧
      ∀ᵐ z ∂π, R (f z.1) (g z.2) := by
  let G₁ (x : X) : X × A := (x, f x)
  let G₂ (y : Y) : B × Y := (g y, y)
  have hG₁ : Measurable G₁ := measurable_id.prodMk hf
  have hG₂ : Measurable G₂ := hg.prodMk measurable_id
  let μ₁ := μ.map G₁
  let ν₂ := ν.map G₂
  letI : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ _
  have hμ₁ : μ₁.fst = μ := by
    change (μ.map G₁).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hG₁]
    exact Measure.map_id
  have hμ₂ : μ₁.snd = μ.map f := by
    change (μ.map G₁).map Prod.snd = μ.map f
    rw [Measure.map_map measurable_snd hG₁]
    rfl
  have hν₁ : ν₂.fst = ν.map g := by
    change (ν.map G₂).map Prod.fst = ν.map g
    rw [Measure.map_map measurable_fst hG₂]
    rfl
  have hν₂ : ν₂.snd = ν := by
    change (ν.map G₂).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hG₂]
    exact Measure.map_id
  have hMeasL : MeasurableSet {z : X × A | f z.1 = z.2} :=
    measurableSet_eq_of_standardBorel (hf.comp measurable_fst) measurable_snd
  have hμae : ∀ᵐ z ∂μ₁, f z.1 = z.2 :=
    (ae_map_iff hG₁.aemeasurable hMeasL).mpr (ae_of_all _ fun _ => rfl)
  have hCompL : MeasurableSet {z : X × B | R (f z.1) z.2} :=
    (hf.prodMap measurable_id) hRM
  obtain ⟨η, hηL, hηR, hηae⟩ := exists_composed_coupling
    (R := fun x a => f x = a) (S := R) (T := fun x b => R (f x) b)
    (hμ₂.trans hL.symm) hμae hRae hCompL
    (fun x a b h₁ h₂ => by
      change R (f x) b
      rw [h₁]
      exact h₂)
  letI : IsFiniteMeasure η.fst := by rw [hηL, hμ₁]; infer_instance
  letI : IsFiniteMeasure η := isFiniteMeasure_of_fst η
  have hMeasR : MeasurableSet {z : B × Y | z.1 = g z.2} :=
    measurableSet_eq_of_standardBorel measurable_fst (hg.comp measurable_snd)
  have hνae : ∀ᵐ z ∂ν₂, z.1 = g z.2 :=
    (ae_map_iff hG₂.aemeasurable hMeasR).mpr (ae_of_all _ fun _ => rfl)
  have hCompR : MeasurableSet {z : X × Y | R (f z.1) (g z.2)} :=
    (hf.prodMap hg) hRM
  obtain ⟨π, hπL, hπR, hπae⟩ := exists_composed_coupling
    (R := fun x b => R (f x) b) (S := fun b y => b = g y) (T := fun x y => R (f x) (g y))
    (hηR.trans (hR.trans hν₁.symm)) hηae hνae hCompR (fun x b y h₁ h₂ => by
      change R (f x) (g y)
      rw [← h₂]
      exact h₁)
  exact ⟨π, hπL.trans (hηL.trans hμ₁), hπR.trans hν₂, hπae⟩

end
end AggarwalHuang
