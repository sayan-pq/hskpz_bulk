import AggarwalHuang.CouplingComposition

/-!
# Lifting the complete joint law of two observations
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory

noncomputable section

/-- A coupling of the two observation laws lifts with the entire
observed joint law, hence with the probability of every observed event. -/
theorem exists_coupling_map_observations_of_measurableDiagonal
    {X Y A B : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace Y] [Nonempty Y]
    (hDA : MeasurableSet (diagonal A)) (hDB : MeasurableSet (diagonal B))
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {ξ : Measure (A × B)} [IsFiniteMeasure ξ]
    {f : X → A} (hf : Measurable f) {g : Y → B} (hg : Measurable g)
    (hL : ξ.fst = μ.map f) (hR : ξ.snd = ν.map g) :
    ∃ π : Measure (X × Y), π.fst = μ ∧ π.snd = ν ∧ π.map (Prod.map f g) = ξ := by
  let G_L (x : X) : X × A := (x,f x)
  let G_R (y : Y) : B × Y := (g y,y)
  have hGL : Measurable G_L := measurable_id.prodMk hf
  have hGR : Measurable G_R := hg.prodMk measurable_id
  let μL := μ.map G_L
  let νR := ν.map G_R
  letI : IsFiniteMeasure μL := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure νR := Measure.isFiniteMeasure_map _ _
  have hμL : μL.fst = μ := by
    change (μ.map G_L).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hGL]
    exact Measure.map_id
  have hμR : μL.snd = μ.map f := by
    change (μ.map G_L).map Prod.snd = μ.map f
    rw [Measure.map_map measurable_snd hGL]
    rfl
  have hνL : νR.fst = ν.map g := by
    change (ν.map G_R).map Prod.fst = ν.map g
    rw [Measure.map_map measurable_fst hGR]
    rfl
  have hνR : νR.snd = ν := by
    change (ν.map G_R).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hGR]
    exact Measure.map_id
  obtain ⟨η,hηL,hηR⟩ := exists_glued_coupling (hR.trans hνL.symm)
  let e (p : (A × B) × Y) : A × Y := (p.1.1,p.2)
  let o (p : (A × B) × Y) : B × Y := (p.1.2,p.2)
  have hE : Measurable e := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hO : Measurable o := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  haveI : IsFiniteMeasure η := ⟨by
    change η (Prod.fst ⁻¹' (Set.univ : Set (A × B))) < ⊤
    rw [← Measure.fst_apply MeasurableSet.univ, hηL]
    exact measure_lt_top _ _⟩
  let η' := η.map e
  letI : IsFiniteMeasure η' := Measure.isFiniteMeasure_map _ _
  have hη'L : η'.fst = μ.map f := by
    change (η.map e).map Prod.fst = μ.map f
    rw [Measure.map_map measurable_fst hE,← hL,← hηL]
    change _ = (η.map Prod.fst).map Prod.fst
    rw [Measure.map_map measurable_fst measurable_fst]
    rfl
  have hη'R : η'.snd = ν := by
    change (η.map e).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hE,← hνR, ← hηR,Measure.snd,
      Measure.map_map measurable_snd hO]
    rfl
  have hΓ : ∀ᵐ p ∂η, p.1.2 = g p.2 := by
    refine ae_of_ae_map (p := fun z : B × Y => z.1=g z.2) hO.aemeasurable ?_
    change ∀ᵐ p ∂η.map o, p.1=g p.2
    rw [hηR]
    change ∀ᵐ p ∂ν.map G_R, p.1=g p.2
    exact (ae_map_iff (p := fun z : B × Y => z.1=g z.2) hGR.aemeasurable
      ((measurable_fst.prodMk (hg.comp measurable_snd)) hDB)).mpr
      (ae_of_all _ fun _ => rfl)
  have hη'Obs : η'.map (Prod.map id g) = ξ := by
    change (η.map e).map (Prod.map id g) = ξ
    rw [Measure.map_map (measurable_id.prodMap hg) hE,← hηL,Measure.fst]
    apply Measure.map_congr
    filter_upwards [hΓ] with p hp
    exact Prod.ext rfl hp.symm
  obtain ⟨κ,hκL,hκR⟩ := exists_glued_coupling (hμR.trans hη'L.symm)
  let T (p : (X × A) × Y) : X × Y := (p.1.1,p.2)
  let U (p : (X × A) × Y) : A × Y := (p.1.2,p.2)
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hU : Measurable U := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  refine ⟨κ.map T,?_,?_,?_⟩
  · change (κ.map T).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hT,← hμL,← hκL]
    change _ = (κ.map Prod.fst).map Prod.fst
    rw [Measure.map_map measurable_fst measurable_fst]
    rfl
  · change (κ.map T).map Prod.snd = ν
    rw [Measure.map_map measurable_snd hT,← hη'R,← hκR,Measure.snd,Measure.map_map measurable_snd hU]
    rfl
  · have hGraph : ∀ᵐ p ∂κ, f p.1.1=p.1.2 := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun z : X × A => f z.1=z.2)
        measurable_fst.aemeasurable ?_
      change ∀ᵐ p ∂κ.fst, f p.1=p.2
      rw [hκL]
      change ∀ᵐ p ∂μ.map G_L, f p.1=p.2
      exact (ae_map_iff (p := fun z : X × A => f z.1=z.2) hGL.aemeasurable
        (((hf.comp measurable_fst).prodMk measurable_snd) hDA)).mpr
        (ae_of_all _ fun _ => rfl)
    rw [Measure.map_map (hf.prodMap hg) hT,← hη'Obs,← hκR,Measure.map_map (measurable_id.prodMap hg) hU]
    apply Measure.map_congr
    filter_upwards [hGraph] with p hp
    exact Prod.ext hp rfl

theorem exists_coupling_map_observations
    {X Y A B : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B]
    [Countable A] [Countable B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {ξ : Measure (A × B)} [IsFiniteMeasure ξ]
    {f : X → A} (hf : Measurable f) {g : Y → B} (hg : Measurable g)
    (hL : ξ.fst = μ.map f) (hR : ξ.snd = ν.map g) :
    ∃ π : Measure (X × Y), π.fst = μ ∧ π.snd = ν ∧ π.map (Prod.map f g) = ξ :=
  exists_coupling_map_observations_of_measurableDiagonal
    ((diagonal A).to_countable.measurableSet) ((diagonal B).to_countable.measurableSet)
    hf hg hL hR

theorem exists_coupling_map_standardBorel_observations
    {X Y A B : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace A] [StandardBorelSpace B]
    [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {ξ : Measure (A × B)} [IsFiniteMeasure ξ]
    {f : X → A} (hf : Measurable f) {g : Y → B} (hg : Measurable g)
    (hL : ξ.fst = μ.map f) (hR : ξ.snd = ν.map g) :
    ∃ π : Measure (X × Y), π.fst = μ ∧ π.snd = ν ∧ π.map (Prod.map f g) = ξ := by
  letI := upgradeStandardBorel A
  letI := upgradeStandardBorel B
  exact exists_coupling_map_observations_of_measurableDiagonal
    isClosed_diagonal.measurableSet isClosed_diagonal.measurableSet hf hg hL hR

end
end AggarwalHuang
