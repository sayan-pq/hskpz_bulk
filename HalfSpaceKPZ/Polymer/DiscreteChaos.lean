module

public import HalfSpaceKPZ.Polymer.BoundaryWeightReplacement
public import HalfSpaceKPZ.Polymer.Lattice
import Mathlib.Order.Hom.Set
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-! # The covariance identity of finite discrete polynomial chaoses -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

/-- Products on different sets of sites are orthogonal for independent centered noise. -/
theorem integral_centered_product_pair {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (S T : Finset ι) :
    (∫ ω, (∏ i ∈ S, X i ω) * ∏ i ∈ T, X i ω ∂μ) =
      if S = T then ∏ i ∈ S, ∫ ω, X i ω ^ 2 ∂μ else 0 := by
  rw [integral_independent_product_pair X hind hmeas]
  by_cases h : S = T
  · subst T
    simp only [ite_true, Finset.union_self, Finset.inter_self]
    exact Finset.prod_congr rfl fun i hi ↦ ite_eq_left hi
  · rw [ite_eq_right h]
    obtain ⟨i, hu, hi⟩ : ∃ i ∈ S ∪ T, i ∉ S ∩ T := by
      by_contra! he
      apply h
      ext i
      constructor
      · intro hs
        exact (Finset.mem_inter.mp (he i (Finset.mem_union_left _ hs))).2
      · intro ht
        exact (Finset.mem_inter.mp (he i (Finset.mem_union_right _ ht))).1
    exact Finset.prod_eq_zero hu (by rw [ite_eq_right hi, hmean])

/-- The finite chaos integral with coefficients indexed by the sets of visited noise sites.
For a time-ordered word its successive sites determine the same set uniquely. -/
@[expose] noncomputable def discreteChaos {ι Ω : Type*} (X : ι → Ω → ℝ)
    (A : Finset (Finset ι)) (f : Finset ι → ℝ) (ω : Ω) : ℝ :=
  ∑ S ∈ A, f S * ∏ i ∈ S, X i ω

/-- Exact discrete chaos isometry with the product of the site variances as the coefficient
weight. Both polynomials use the same array, so the formula also applies across models. -/
theorem integral_discreteChaos_mul {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hint : ∀ i, Integrable (X i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (A : Finset (Finset ι)) (f g : Finset ι → ℝ) :
    (∫ ω, discreteChaos X A f ω * discreteChaos X A g ω ∂μ) =
      ∑ S ∈ A, f S * g S * ∏ i ∈ S, ∫ ω, X i ω ^ 2 ∂μ := by
  let term (S T : Finset ι) := fun ω ↦ (f S * g T) * ((∏ i ∈ S, X i ω) * ∏ i ∈ T, X i ω)
  have hterm (S T : Finset ι) : Integrable (term S T) μ :=
    (integrable_independent_product_pair X hind hmeas hint hsq S T).const_mul _
  have hexpand (ω : Ω) : discreteChaos X A f ω * discreteChaos X A g ω =
      ∑ S ∈ A, ∑ T ∈ A, term S T ω := by
    rw [discreteChaos, discreteChaos, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    dsimp [term]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun S _ ↦ integrable_finsetSum _ (fun T _ ↦ hterm S T))]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [integral_finsetSum _ (fun T _ ↦ hterm S T)]
  rw [Finset.sum_eq_single S]
  · simp only [term, integral_const_mul, integral_centered_product_pair X hind hmeas hmean, ite_true]
  · intro T _ hTS
    simp [term, integral_const_mul, integral_centered_product_pair X hind hmeas hmean, hTS.symm]
  · intro hn
    exact (hn hS).elim

/-- The first-order case of the discrete chaos covariance formula. -/
theorem integral_centered_weighted_sum_sq {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hint : ∀ i, Integrable (X i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ) (S : Finset ι) (f : ι → ℝ) :
    (∫ ω, (∑ i ∈ S, f i * X i ω) ^ 2 ∂μ) =
      ∑ i ∈ S, f i ^ 2 * ∫ ω, X i ω ^ 2 ∂μ := by
  have hs : Set.InjOn (fun i : ι ↦ ({i} : Finset ι)) (↑S : Set ι) := by
    intro i _ j _ h
    exact Finset.singleton_inj.1 h
  simpa only [discreteChaos, Finset.sum_image hs, Finset.sum_singleton, Finset.prod_singleton, sq] using
    integral_discreteChaos_mul X hind hmeas hmean hint hsq (S.image fun i ↦ {i})
      (fun T ↦ ∑ i ∈ T, f i) (fun T ↦ ∑ i ∈ T, f i)

/-- A tuple with strictly increasing lattice times is determined by its site set. -/
theorem eq_of_ordered_siteFinsets_eq {k : ℕ} {p q : Fin k → Site}
    (hp : StrictMono (fun j ↦ time (p j))) (hq : StrictMono (fun j ↦ time (q j)))
    (h : Finset.univ.image p = Finset.univ.image q) : p = q := by
  have hset : Set.range p = Set.range q := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      congrArg (fun s : Finset Site ↦ (↑s : Set Site)) h
  have ht : Set.range (time ∘ p) = Set.range (time ∘ q) := by
    rw [Set.range_comp, Set.range_comp, hset]
  have htimes := hp.eq_of_range_eq hq ht
  funext j
  have hm : p j ∈ Set.range q := hset ▸ Set.mem_range_self j
  obtain ⟨l, hl⟩ := hm
  have hej : time (q j) = time (q l) := by rw [hl, congrFun htimes j]
  have he : l = j := (hq.injective hej).symm
  subst l
  exact hl.symm

/-- The finite discrete chaos covariance in the indexing by ordered tuples.
Coefficients with distinct tuples remain orthogonal even if some sites agree. -/
theorem integral_ordered_discreteChaos_mul {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Site → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hint : ∀ i, Integrable (X i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ) (S : Finset (Fin k → Site))
    (horder : ∀ p ∈ S, StrictMono (fun j ↦ time (p j))) (f g : (Fin k → Site) → ℝ) :
    (∫ ω, (∑ p ∈ S, f p * ∏ j, X (p j) ω) * (∑ p ∈ S, g p * ∏ j, X (p j) ω) ∂μ) =
      ∑ p ∈ S, f p * g p * ∏ j, ∫ ω, X (p j) ω ^ 2 ∂μ := by
  classical
  let sites (p : Fin k → Site) := Finset.univ.image p
  have hinj : Set.InjOn sites (↑S : Set (Fin k → Site)) := by
    intro p hp q hq h
    exact eq_of_ordered_siteFinsets_eq (horder p hp) (horder q hq) h
  let u := Function.invFunOn sites (↑S : Set (Fin k → Site))
  have hu (p : Fin k → Site) (hp : p ∈ S) : u (sites p) = p := hinj.leftInvOn_invFunOn hp
  have hp_inj (p : Fin k → Site) (hp : p ∈ S) : Function.Injective p := by
    intro i j h
    exact (horder p hp).injective (congrArg time h)
  have hsum (a : (Fin k → Site) → ℝ) (ω : Ω) :
      (∑ p ∈ S, a p * ∏ j, X (p j) ω) = discreteChaos X (S.image sites) (a ∘ u) ω := by
    rw [discreteChaos, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Function.comp_apply, hu p hp]
    dsimp only [sites]
    rw [Finset.prod_image (hp_inj p hp).injOn]
  simp_rw [hsum]
  rw [integral_discreteChaos_mul X hind hmeas hmean hint hsq, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [Function.comp_apply, hu p hp]
  dsimp only [sites]
  rw [Finset.prod_image (hp_inj p hp).injOn]

end HalfSpaceKPZ.Polymer
