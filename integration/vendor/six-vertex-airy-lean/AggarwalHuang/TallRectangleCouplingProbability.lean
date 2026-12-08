import AggarwalHuang.CouplingComposition
import AggarwalHuang.TallRectangleConditionalLimit

/-!
# Probability transfer from the two boundary-removal couplings

The upper and lower comparisons have the same original bridge
marginal. Gluing along this marginal lets their two good events be
used simultaneously with a single union bound.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem measureReal_compl_le_of_twoCouplings
    {Y X Z : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {γ : Measure (Y × X)} {η : Measure (X × Z)}
    [IsFiniteMeasure γ] [IsFiniteMeasure η]
    (hCommon : γ.snd = η.fst)
    {A : Set (Y × X)} {B : Set (X × Z)} {D : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hCompose : ∀ y x z, (y,x) ∈ A → (x,z) ∈ B → x ∈ D) :
    γ.snd.real Dᶜ ≤ γ.real Aᶜ + η.real Bᶜ := by
  obtain ⟨joint,hfst,hlast⟩ := exists_glued_coupling hCommon
  let f (p : (Y × X) × Z) := p.1.2
  let g (p : (Y × X) × Z) := (p.1.2,p.2)
  have hf : Measurable f := measurable_snd.comp measurable_fst
  have hg : Measurable g := hf.prodMk measurable_snd
  have hmap : joint.map f = γ.snd := by
    change joint.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst]
    exact congrArg Measure.snd hfst
  haveI : IsFiniteMeasure joint := by
    constructor
    have h := congrArg (fun m : Measure (Y × X) => m univ) hfst
    change (joint.map Prod.fst) univ = γ univ at h
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h
    rw [h]
    exact measure_lt_top _ _
  have hA' : joint.real (Prod.fst ⁻¹' Aᶜ) = γ.real Aᶜ := by
    change (joint (Prod.fst ⁻¹' Aᶜ)).toReal = _
    rw [← Measure.map_apply measurable_fst hA.compl]
    exact congrArg (fun m : Measure (Y × X) => m.real Aᶜ) hfst
  have hB' : joint.real (g ⁻¹' Bᶜ) = η.real Bᶜ := by
    change (joint (g ⁻¹' Bᶜ)).toReal = _
    rw [← Measure.map_apply hg hB.compl]
    exact congrArg (fun m : Measure (X × Z) => m.real Bᶜ) hlast
  rw [← hmap,measureReal_def,Measure.map_apply hf hD.compl]
  change joint.real (f ⁻¹' Dᶜ) ≤ _
  have hSub : f ⁻¹' Dᶜ ⊆ (Prod.fst ⁻¹' Aᶜ) ∪ (g ⁻¹' Bᶜ) := by
    rintro ⟨⟨y,x⟩,z⟩ hp
    by_contra! h
    have hYA : (y,x) ∈ A := by
      by_contra! hn
      exact h (Or.inl hn)
    have hZB : (x,z) ∈ B := by
      by_contra! hn
      exact h (Or.inr hn)
    exact hp (hCompose y x z hYA hZB)
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans_eq (by rw [hA',hB']))

theorem isClosed_tallRectangleQuantileBounds (H : ℝ → ℝ → ℝ)
    (k M : ℕ) (θ e : ℝ) :
    IsClosed {X : Ensemble | TallRectangleQuantileBounds X H k M θ e} := by
  let d := ⌊θ^6*(k:ℝ)⌋₊
  let I := {i : ℕ // i+d < M}
  let ev (i : ℕ) (t : ℝ) (X : Ensemble) := X i (t*onScaleTime k)/onScaleTime k^2
  have hEv (i : ℕ) (t : ℝ) : Continuous (ev i t) :=
    ((continuous_eval_const (x := t*onScaleTime k)).comp (continuous_apply i)).div_const _
  have hEq : {X : Ensemble | TallRectangleQuantileBounds X H k M θ e} =
      ⋂ i : I, ⋂ t : Icc (-2:ℝ) 2,
        ({X | ev (i.val+d) t X-(θ^6+e) ≤ H t (tallRectangleRank k i.val)} ∩
          ⋂ (_ : d ≤ i.val), {X | H t (tallRectangleRank k i.val) ≤ ev (i.val-d) t X+θ^6}) := by
    ext X
    simp only [mem_setOf_eq,mem_iInter,mem_inter_iff]
    constructor
    · intro h i t
      exact h i.val i.2 t.val t.2
    · intro h i hi t ht
      exact h ⟨i,hi⟩ ⟨t,ht⟩
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_iInter fun t =>
    (isClosed_le ((hEv _ _).sub continuous_const) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_le continuous_const ((hEv _ _).add continuous_const))

/-- Probability form of the two-coupling quantile transfer in Section 16.3.
The events on the two coupled spaces can be chosen separately. -/
theorem tallRectangleQuantileBounds_probability_of_twoCouplings
    {k M N : ℕ} {θ e : ℝ} {ν : ℝ → Measure ℝ}
    {Y : BridgeFamily N → ℝ → Fin N → ℝ}
    {γ : Measure (BridgeFamily N × Ensemble)} {η : Measure (Ensemble × BridgeFamily N)}
    [IsFiniteMeasure γ] [IsFiniteMeasure η] (hCommon : γ.snd = η.fst)
    (hk : 0 < k) (hMN : M ≤ N) (hLarge : 2 ≤ θ^6*(k:ℝ))
    (hFinite : ∀ t ∈ Icc (-2:ℝ) 2, ν ((t+2)/4) univ ≠ ∞)
    {A : Set (BridgeFamily N × Ensemble)} {B : Set (Ensemble × BridgeFamily N)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hFirst : ∀ p ∈ A,
      (∀ t ∈ Icc (-2:ℝ) 2, Antitone (Y p.1 t)) ∧
      (∀ t ∈ Icc (-2:ℝ) 2,
        TallTailClose k (Y p.1 t) (fun z => (ν ((t+2)/4)).real (Ici z)) (θ^6/2)) ∧
      ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin N), i.val < M →
        p.2 i.val (t*onScaleTime k)/onScaleTime k^2 ≤ 2*Y p.1 t i + e)
    (hSecond : ∀ p ∈ B,
      (∀ t ∈ Icc (-2:ℝ) 2, Antitone (Y p.2 t)) ∧
      (∀ t ∈ Icc (-2:ℝ) 2,
        TallTailClose k (Y p.2 t) (fun z => (ν ((t+2)/4)).real (Ici z)) (θ^6/2)) ∧
      ∀ t ∈ Icc (-2:ℝ) 2, ∀ (i : Fin N), i.val < M →
        2*Y p.2 t i ≤ p.1 i.val (t*onScaleTime k)/onScaleTime k^2) :
    γ.snd.real {X | TallRectangleQuantileBounds X
      (fun t y => 2*invertedHeight (ν ((t+2)/4)) y) k M θ e}ᶜ ≤ γ.real Aᶜ + η.real Bᶜ := by
  apply measureReal_compl_le_of_twoCouplings hCommon hA hB
    (isClosed_tallRectangleQuantileBounds _ _ _ _ _).measurableSet
  intro y x z hp hq
  obtain ⟨hY,hYT,hYO⟩ := hFirst (y,x) hp
  obtain ⟨hZ,hZT,hZO⟩ := hSecond (x,z) hq
  exact tallRectangleQuantileBounds_of_empiricalCouplings hk hMN hLarge hFinite
    hY hZ hYT hZT hYO hZO

end

end AggarwalHuang
