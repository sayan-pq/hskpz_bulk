import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Conditional-law transfer in Lou, Theorem 3.9

The two kernels describe the conditional distributions of the two passage
observables, with the second observable already reindexed. Each kernel is
used for both the full-space and the half-space law, as in Theorem 3.7.
Absolute continuity of the anchor laws is the input from Lemma 3.5.
-/

namespace HalfSpaceTower

open MeasureTheory ProbabilityTheory

variable {Anchor Observation : Type*}
  [MeasurableSpace Anchor] [MeasurableSpace Observation]
  [MeasurableSpace.CountableOrCountablyGenerated Anchor Observation]

/-- Equality of the full-space joint laws transfers to the half-space joint laws
when the conditional kernels are shared and the half-space anchor law is dominated
by the full-space anchor law. -/
theorem transfer_jointLaw
    {fullAnchor halfAnchor : Measure Anchor}
    [IsFiniteMeasure fullAnchor] [IsFiniteMeasure halfAnchor]
    {left right : Kernel Anchor Observation}
    [IsFiniteKernel left] [IsFiniteKernel right]
    (hAnchor : halfAnchor ≪ fullAnchor)
    (hFull : fullAnchor ⊗ₘ left = fullAnchor ⊗ₘ right) :
    halfAnchor ⊗ₘ left = halfAnchor ⊗ₘ right := by
  have hConditional : left =ᵐ[fullAnchor] right :=
    Kernel.ae_eq_of_compProd_eq hFull
  exact Measure.compProd_congr (hAnchor.ae_le hConditional)

/-- Projecting the transferred joint laws onto the passage observations
gives the distributional conclusion of the conditional-law argument. -/
theorem transfer_observationLaw
    {fullAnchor halfAnchor : Measure Anchor}
    [IsFiniteMeasure fullAnchor] [IsFiniteMeasure halfAnchor]
    {left right : Kernel Anchor Observation}
    [IsFiniteKernel left] [IsFiniteKernel right]
    (hAnchor : halfAnchor ≪ fullAnchor)
    (hFull : fullAnchor ⊗ₘ left = fullAnchor ⊗ₘ right) :
    left ∘ₘ halfAnchor = right ∘ₘ halfAnchor := by
  simpa only [Measure.snd_compProd] using
    congrArg Measure.snd (transfer_jointLaw hAnchor hFull)


/-- A finite geometric environment charges every matrix. Consequently every
half-space input law is dominated before taking the passage observable. -/
theorem geometric_input_ac {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1) (half : Measure (I → ℕ)) :
    half ≪ Measure.pi (fun i => geometricMeasure (hp i) (hp' i).le) := by
  classical
  let μ : I → Measure ℕ := fun i => geometricMeasure (hp i) (hp' i).le
  letI (i : I) : IsProbabilityMeasure (μ i) :=
    isProbabilityMeasureGeometric (hp i) (hp' i).le
  intro s hs
  have hempty : s = ∅ := by
    apply Set.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have hbox : Set.univ.pi (fun i => ({x i} : Set ℕ)) ⊆ s := by
      intro y hy
      have hxy : y = x := funext fun i => Set.mem_singleton_iff.mp (hy i (Set.mem_univ i))
      simpa [hxy] using hx
    have hmass : Measure.pi μ (Set.univ.pi (fun i => ({x i} : Set ℕ))) ≠ 0 := by
      rw [Measure.pi_pi]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      dsimp [μ]
      rw [geometricMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (geometricPMFReal_pos (hp i) (hp' i)))
    exact hmass (le_antisymm (hs ▸ measure_mono hbox) bot_le)
  simp [hempty]

/-- The geometric case of the anchor domination argument works for every
measurable statistic of the finite matrix, including the diagonal passage data. -/
theorem geometric_anchor_ac {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1)
    (half : Measure (I → ℕ)) {anchor : (I → ℕ) → Anchor} (ha : Measurable anchor) :
    half.map anchor ≪
      (Measure.pi (fun i => geometricMeasure (hp i) (hp' i).le)).map anchor := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hzero
  rw [Measure.map_apply ha hs] at hzero ⊢
  exact geometric_input_ac p hp hp' half hzero

/-- The common reference measure can be taken on the strictly ordered chamber
for the exponential model, or on the positive orthant for the polymer model. -/
theorem anchor_ac_of_positive_density
    {reference half : Measure Anchor} {density : Anchor → ENNReal}
    (hd : AEMeasurable density reference)
    (hpositive : ∀ᵐ x ∂reference, density x ≠ 0)
    (hhalf : half ≪ reference) :
    half ≪ reference.withDensity density :=
  hhalf.trans (withDensity_absolutelyContinuous' hd hpositive)

omit [MeasurableSpace.CountableOrCountablyGenerated Anchor Observation] in
/-- Adding independent exterior data and evaluating a measurable reconstruction
preserves the use of a common conditional kernel. -/
theorem compProd_reconstruct {Boundary Exterior : Type*}
    [MeasurableSpace Boundary] [MeasurableSpace Exterior]
    (μ : Measure Anchor) [IsFiniteMeasure μ]
    (K : Kernel Anchor Boundary) [IsFiniteKernel K]
    (ν : Measure Exterior) [IsFiniteMeasure ν]
    {f : Boundary × Exterior → Observation} (hf : Measurable f) :
    ((μ ⊗ₘ K).prod ν).map (fun p => (p.1.1, f (p.1.2, p.2))) =
      μ ⊗ₘ (K.prod (Kernel.const Anchor ν)).map f := by
  have hg : Measurable (fun p : (Anchor × Boundary) × Exterior =>
      (p.1.1, f (p.1.2, p.2))) := by fun_prop
  ext s hs
  rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.compProd_apply hs,
    MeasureTheory.Measure.lintegral_compProd]
  · congr with a
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.const_apply,
      Measure.map_apply hf (measurable_prodMk_left hs),
      Measure.prod_apply (hf (measurable_prodMk_left hs))]
    rfl
  · exact measurable_measure_prodMk_left (ν := ν) (hg hs)

/-- The exterior law is preserved when distinct exterior sites use distinct
half-space representatives and corresponding weights have the same marginal law. -/
theorem exterior_law_eq {I J Ω Ω' Weight : Type*} [Fintype I]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Weight]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : I → Ω → Weight} {Y : J → Ω' → Weight} {representative : I → J}
    (hinj : Function.Injective representative)
    (hX : iIndepFun X P) (hY : iIndepFun Y Q)
    (hmX : ∀ i, AEMeasurable (X i) P) (hmY : ∀ j, AEMeasurable (Y j) Q)
    (hmarginal : ∀ i, P.map (X i) = Q.map (Y (representative i))) :
    P.map (fun ω i => X i ω) = Q.map (fun ω i => Y (representative i) ω) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map hmX).mp hX,
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => hmY (representative i))).mp
      (hY.precomp hinj)]
  exact congrArg Measure.pi (funext hmarginal)

/-- Geometric transfer from a shared anchor-boundary kernel and a common,
independent exterior. Absolute continuity and the observation kernels are
derived inside the proof. -/
theorem geometric_observation_transfer {I Boundary Exterior : Type*} [Fintype I]
    [MeasurableSpace Boundary] [MeasurableSpace Exterior]
    (p : I → ℝ) (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i < 1)
    (halfInput : Measure (I → ℕ)) [IsFiniteMeasure halfInput]
    {anchor : (I → ℕ) → Anchor} (ha : Measurable anchor)
    (K : Kernel Anchor Boundary) [IsFiniteKernel K]
    (ν : Measure Exterior) [IsFiniteMeasure ν]
    {f g : Boundary × Exterior → Observation} (hf : Measurable f) (hg : Measurable g) :
    let full := (Measure.pi (fun i => geometricMeasure (hp i) (hp' i).le)).map anchor
    let half := halfInput.map anchor
    let joint (μ : Measure Anchor) (r : Boundary × Exterior → Observation) :=
      ((μ ⊗ₘ K).prod ν).map (fun q => (q.1.1, r (q.1.2, q.2)))
    joint full f = joint full g → (joint half f).snd = (joint half g).snd := by
  classical
  let μ : I → Measure ℕ := fun i => geometricMeasure (hp i) (hp' i).le
  letI (i : I) : IsProbabilityMeasure (μ i) :=
    isProbabilityMeasureGeometric (hp i) (hp' i).le
  letI := (Measure.pi μ).isFiniteMeasure_map anchor
  letI := halfInput.isFiniteMeasure_map anchor
  dsimp only
  rw [compProd_reconstruct _ _ _ hf, compProd_reconstruct _ _ _ hg,
      compProd_reconstruct _ _ _ hf, compProd_reconstruct _ _ _ hg]
  intro h
  exact congrArg Measure.snd (transfer_jointLaw (geometric_anchor_ac p hp hp' halfInput ha) h)

#print axioms exterior_law_eq
#print axioms geometric_observation_transfer
#print axioms geometric_anchor_ac
#print axioms anchor_ac_of_positive_density
#print axioms compProd_reconstruct
#print axioms transfer_jointLaw
#print axioms transfer_observationLaw

end HalfSpaceTower
