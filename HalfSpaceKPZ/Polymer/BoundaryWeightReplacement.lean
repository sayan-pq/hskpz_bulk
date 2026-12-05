module

public import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The overlap contribution to the boundary-weight replacement second moment -/

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ.Polymer

private theorem prod_union_with_overlap {ι R : Type*} [DecidableEq ι] [CommMonoid R]
    (S T : Finset ι) (f : ι → R) :
    (∏ i ∈ S ∪ T, if i ∈ S ∩ T then f i ^ 2 else f i) =
      (∏ i ∈ S, f i) * ∏ i ∈ T, f i := by
  have hfactor (i : ι) : (if i ∈ S ∩ T then f i ^ 2 else f i) =
      f i * (if i ∈ S ∩ T then f i else 1) := by
    split_ifs <;> simp [pow_two]
  simp only [hfactor, Finset.prod_mul_distrib]
  rw [← Finset.prod_filter]
  have hfilter : (S ∪ T).filter (fun i ↦ i ∈ S ∩ T) = S ∩ T := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
    tauto
  rw [hfilter, Finset.prod_union_inter]

/-- An independent coordinate contributes a second moment on the intersection and a first
moment on the symmetric difference of the two sets of sites. -/
theorem integral_independent_product_pair {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (S T : Finset ι) :
    (∫ ω, (∏ i ∈ S, X i ω) * ∏ i ∈ T, X i ω ∂μ) =
      ∏ i ∈ S ∪ T, if i ∈ S ∩ T then ∫ ω, X i ω ^ 2 ∂μ else ∫ ω, X i ω ∂μ := by
  let transform (i : ι) := fun v : ℝ ↦ if i ∈ S ∩ T then v ^ 2 else v
  let Y (i : ι) := transform i ∘ X i
  have htransform (i : ι) : Measurable (transform i) := by
    by_cases hi : i ∈ S ∩ T
    · simpa only [transform, ite_eq_left hi, id_eq] using measurable_id.pow_const (2 : ℕ)
    · simp only [transform, ite_eq_right hi]
      exact measurable_id
  have hindY : iIndepFun Y μ := hind.comp transform htransform
  have hprod := (hindY.precomp (Subtype.val_injective : Function.Injective
      (Subtype.val : ↥(S ∪ T) → ι))).integral_fun_prod_eq_prod_integral (fun i ↦
    ((htransform i.val).comp (hmeas i.val)).aestronglyMeasurable)
  change (∫ ω, ∏ i : ↥(S ∪ T), Y i ω ∂μ) = ∏ i : ↥(S ∪ T), ∫ ω, Y i ω ∂μ at hprod
  have hleft : (fun ω ↦ ∏ i : ↥(S ∪ T), Y i ω) = fun ω ↦ ∏ i ∈ S ∪ T, Y i ω :=
    funext fun ω ↦ Finset.prod_coe_sort (S ∪ T) (fun i ↦ Y i ω)
  rw [hleft, Finset.prod_coe_sort (S ∪ T) (fun i ↦ ∫ ω, Y i ω ∂μ)] at hprod
  calc
    _ = ∫ ω, ∏ i ∈ S ∪ T, Y i ω ∂μ := by
      congr 1
      funext ω
      exact (prod_union_with_overlap S T (fun i ↦ X i ω)).symm
    _ = ∏ i ∈ S ∪ T, ∫ ω, Y i ω ∂μ := hprod
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      by_cases h : i ∈ S ∩ T
      · simp only [Y, Function.comp_apply, transform, ite_eq_left h]
      · simp only [Y, Function.comp_apply, transform, ite_eq_right h]

private theorem integrable_independent_finsetProd {ι Ω : Type*} [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (hint : ∀ i, Integrable (X i) μ) (S : Finset ι) :
    Integrable (fun ω ↦ ∏ i ∈ S, X i ω) μ := by
  have := hind.isProbabilityMeasure
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using integrable_const (1 : ℝ)
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    have heq : (∏ j ∈ S, X j) = fun ω ↦ ∏ j ∈ S, X j ω :=
      funext fun ω ↦ Finset.prod_apply ω S X
    have hprod : Integrable (∏ j ∈ S, X j) μ := heq ▸ ih
    have h := (hind.indepFun_finsetProd_of_notMem hmeas hi).symm.integrable_mul (hint i) hprod
    rw [heq] at h
    exact h

theorem integrable_independent_product_pair {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hint : ∀ i, Integrable (X i) μ) (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (S T : Finset ι) : Integrable (fun ω ↦ (∏ i ∈ S, X i ω) * ∏ i ∈ T, X i ω) μ := by
  let f (i : ι) := fun v : ℝ ↦ if i ∈ S ∩ T then v ^ 2 else v
  have hf (i : ι) : Measurable (f i) := by
    by_cases h : i ∈ S ∩ T
    · simpa only [f, ite_eq_left h, id_eq] using measurable_id.pow_const (2 : ℕ)
    · simp only [f, ite_eq_right h]
      exact measurable_id
  have hfi (i : ι) : Integrable (f i ∘ X i) μ := by
    by_cases h : i ∈ S ∩ T
    · simpa only [Function.comp_def, f, ite_eq_left h] using hsq i
    · simpa only [Function.comp_def, f, ite_eq_right h] using hint i
  simp_rw [← prod_union_with_overlap S T]
  exact integrable_independent_finsetProd (fun i ↦ f i ∘ X i) (hind.comp f hf)
    (fun i ↦ (hf i).comp (hmeas i)) hfi (S ∪ T)

/-- For independent mean-one site weights, the mixed second moment of two path products
is a product of second moments over the sites shared by the two paths. -/
theorem integral_boundaryWeight_product_pair {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 1) (S T : Finset ι) :
    (∫ ω, (∏ i ∈ S, X i ω) * ∏ i ∈ T, X i ω ∂μ) =
      ∏ i ∈ S ∩ T, ∫ ω, X i ω ^ 2 ∂μ := by
  rw [integral_independent_product_pair X hind hmeas]
  simp only [hmean, ← Finset.prod_filter]
  have hfilter : (S ∪ T).filter (fun i ↦ i ∈ S ∩ T) = S ∩ T := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
    tauto
  rw [hfilter]

/-- Replacing the normalized wall variables by one keeps every bulk variable in both products.
Their cross moment factors as a bulk overlap moment times the excess wall overlap moment. -/
theorem integral_boundary_replacement_pair {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 1) (hint : ∀ i, Integrable (X i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ) (bulk : ι → Prop) [DecidablePred bulk]
    (S T : Finset ι) :
    (∫ ω,
      ((∏ i ∈ S, X i ω) - ∏ i ∈ S.filter bulk, X i ω) *
        ((∏ i ∈ T, X i ω) - ∏ i ∈ T.filter bulk, X i ω) ∂μ) =
      (∏ i ∈ (S ∩ T).filter bulk, ∫ ω, X i ω ^ 2 ∂μ) *
        ((∏ i ∈ (S ∩ T).filter (fun i ↦ ¬ bulk i), ∫ ω, X i ω ^ 2 ∂μ) - 1) := by
  let P (U : Finset ι) := fun ω ↦ ∏ i ∈ U, X i ω
  let B := S.filter bulk
  let D := T.filter bulk
  have hprod (U V : Finset ι) : Integrable (fun ω ↦ P U ω * P V ω) μ :=
    integrable_independent_product_pair X hind hmeas hint hsq U V
  have hpoly (ω : Ω) : (P S ω - P B ω) * (P T ω - P D ω) =
      P S ω * P T ω - P S ω * P D ω - P B ω * P T ω + P B ω * P D ω := by ring
  change (∫ ω, (P S ω - P B ω) * (P T ω - P D ω) ∂μ) = _
  simp_rw [hpoly]
  have hdiff : Integrable (fun ω ↦ P S ω * P T ω - P S ω * P D ω) μ :=
    (hprod S T).sub (hprod S D)
  have hdiff' : Integrable (fun ω ↦ P S ω * P T ω - P S ω * P D ω - P B ω * P T ω) μ :=
    hdiff.sub (hprod B T)
  rw [integral_add hdiff' (hprod B D), integral_sub hdiff (hprod B T),
    integral_sub (hprod S T) (hprod S D)]
  have hmoment (U V : Finset ι) :
      (∫ ω, P U ω * P V ω ∂μ) = ∏ i ∈ U ∩ V, ∫ ω, X i ω ^ 2 ∂μ :=
    integral_boundaryWeight_product_pair X hind hmeas hmean U V
  rw [hmoment, hmoment, hmoment, hmoment]
  have hSD : S ∩ D = (S ∩ T).filter bulk := by
    ext i
    simp [D, and_assoc]
  have hBT : B ∩ T = (S ∩ T).filter bulk := by
    ext i
    simp only [B, Finset.mem_filter, Finset.mem_inter]
    tauto
  have hBD : B ∩ D = (S ∩ T).filter bulk := by
    ext i
    simp only [B, D, Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [hSD, hBT, hBD]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := S ∩ T)
    (p := bulk) (f := fun i ↦ ∫ ω, X i ω ^ 2 ∂μ)
  rw [← hsplit]
  ring

private theorem integral_weighted_sum_sq {κ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (paths : Finset κ) (c : κ → ℝ) (D : κ → Ω → ℝ)
    (hpair : ∀ p q, Integrable (fun ω ↦ D p ω * D q ω) μ) :
    (∫ ω, (∑ p ∈ paths, c p * D p ω) ^ 2 ∂μ) =
      ∑ p ∈ paths, ∑ q ∈ paths, (c p * c q) * ∫ ω, D p ω * D q ω ∂μ := by
  let term (p q : κ) := fun ω ↦ (c p * c q) * (D p ω * D q ω)
  have hterm (p q : κ) : Integrable (term p q) μ := (hpair p q).const_mul _
  have hexpand (ω : Ω) : (∑ p ∈ paths, c p * D p ω) ^ 2 =
      ∑ p ∈ paths, ∑ q ∈ paths, term p q ω := by
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [term]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ hterm p q))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ (fun q _ ↦ hterm p q)]
  simp only [term, integral_const_mul]

/-- The finite second moment of the normalized boundary replacement is a sum over
ordered pairs of paths, with each term depending on their common departures. -/
theorem integral_boundary_replacement_sq {ι κ Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 1) (hint : ∀ i, Integrable (X i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ) (bulk : ι → Prop) [DecidablePred bulk]
    (paths : Finset κ) (sites : κ → Finset ι) (c : κ → ℝ) :
    (∫ ω, (∑ p ∈ paths, c p * ((∏ i ∈ sites p, X i ω) - ∏ i ∈ (sites p).filter bulk, X i ω)) ^ 2 ∂μ) =
      ∑ p ∈ paths, ∑ q ∈ paths, (c p * c q) *
        ((∏ i ∈ (sites p ∩ sites q).filter bulk, ∫ ω, X i ω ^ 2 ∂μ) *
          ((∏ i ∈ (sites p ∩ sites q).filter (fun i ↦ ¬ bulk i), ∫ ω, X i ω ^ 2 ∂μ) - 1)) := by
  let P (S : Finset ι) := fun ω ↦ ∏ i ∈ S, X i ω
  let D (p : κ) := fun ω ↦ P (sites p) ω - P ((sites p).filter bulk) ω
  have hpair (S T : Finset ι) : Integrable (fun ω ↦ P S ω * P T ω) μ :=
    integrable_independent_product_pair X hind hmeas hint hsq S T
  have hD (p q : κ) : Integrable (fun ω ↦ D p ω * D q ω) μ := by
    have h := (((hpair (sites p) (sites q)).sub
      (hpair (sites p) ((sites q).filter bulk))).sub
      (hpair ((sites p).filter bulk) (sites q))).add
      (hpair ((sites p).filter bulk) ((sites q).filter bulk))
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, D]
    ring
  change (∫ ω, (∑ p ∈ paths, c p * D p ω) ^ 2 ∂μ) = _
  rw [integral_weighted_sum_sq paths c D hD]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact congrArg ((c p * c q) * ·)
    (integral_boundary_replacement_pair X hind hmeas hmean hint hsq bulk (sites p) (sites q))

/-- The prefix second moment before replacement keeps the entire common-site product. -/
theorem integral_boundary_paths_sq {ι κ Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 1) (hint : ∀ i, Integrable (X i) μ)
    (hsq : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (paths : Finset κ) (sites : κ → Finset ι) (c : κ → ℝ) :
    (∫ ω, (∑ p ∈ paths, c p * ∏ i ∈ sites p, X i ω) ^ 2 ∂μ) =
      ∑ p ∈ paths, ∑ q ∈ paths, (c p * c q) * ∏ i ∈ sites p ∩ sites q, ∫ ω, X i ω ^ 2 ∂μ := by
  rw [integral_weighted_sum_sq paths c (fun p ω ↦ ∏ i ∈ sites p, X i ω)
    (fun p q ↦ integrable_independent_product_pair X hind hmeas hint hsq (sites p) (sites q))]
  simp_rw [integral_boundaryWeight_product_pair X hind hmeas hmean]

/-- Restoring a terminal site independently of the prefix multiplies the prefix second
moment by the mean-square deviation of the terminal weight from one. -/
theorem integral_independent_terminal_correction_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {V P : Ω → ℝ} (hind : V ⟂ᵢ[μ] P) (hV : Measurable V) (hP : Measurable P) :
    (∫ ω, (V ω * P ω - P ω) ^ 2 ∂μ) =
      (∫ ω, (V ω - 1) ^ 2 ∂μ) * (∫ ω, P ω ^ 2 ∂μ) := by
  let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2
  let g : ℝ → ℝ := fun x ↦ x ^ 2
  have hf : Measurable f := (measurable_id.sub measurable_const).pow_const _
  have hg : Measurable g := measurable_id.pow_const _
  have hfactor (ω : Ω) : (V ω * P ω - P ω) ^ 2 = f (V ω) * g (P ω) := by dsimp [f, g]; ring
  simp_rw [hfactor]
  exact (hind.comp hf hg).integral_fun_mul_eq_mul_integral
    (hf.comp hV).aestronglyMeasurable (hg.comp hP).aestronglyMeasurable

/-- A marked overlap sum can be indexed by one finite ambient set of possible marks.
At least one marked site lies outside the bulk. -/
theorem boundaryOverlap_eq_sum_markSets {ι : Type*} [DecidableEq ι] {U S : Finset ι}
    (hSU : S ⊆ U) (bulk : ι → Prop) [DecidablePred bulk] (v : ι → ℝ) :
    (∏ i ∈ S.filter bulk, (1 + v i)) * ((∏ i ∈ S.filter (fun i ↦ ¬ bulk i), (1 + v i)) - 1) =
      ∑ M ∈ U.powerset.filter (fun M ↦ ¬ ∀ i ∈ M, bulk i),
        if M ⊆ S then ∏ i ∈ M, v i else 0 := by
  classical
  rw [mul_sub, Finset.prod_filter_mul_prod_filter_not (s := S) (p := bulk), mul_one,
    Finset.prod_one_add, Finset.prod_one_add]
  have hsub : (S.filter bulk).powerset ⊆ S.powerset := Finset.powerset_mono.mpr (Finset.filter_subset ..)
  have hsum := Finset.sum_sdiff (f := fun M ↦ ∏ i ∈ M, v i) hsub
  rw [← eq_sub_of_add_eq hsum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext M
  simp only [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_filter]
  have hbulk : M ⊆ S.filter bulk ↔ M ⊆ S ∧ ∀ i ∈ M, bulk i := by
    constructor
    · intro h
      exact ⟨h.trans (Finset.filter_subset ..), fun i hi ↦ (Finset.mem_filter.mp (h hi)).2⟩
    · rintro ⟨hS, hb⟩ i hi
      exact Finset.mem_filter.mpr ⟨hS hi, hb i hi⟩
  rw [hbulk]
  constructor
  · rintro ⟨hS, hb⟩
    exact ⟨⟨hS.trans hSU, fun h ↦ hb ⟨hS, h⟩⟩, hS⟩
  · rintro ⟨⟨_, hb⟩, hS⟩
    exact ⟨hS, fun h ↦ hb h.2⟩

private theorem sum_pairOverlap_factor {ι κ : Type*} [DecidableEq ι]
    (marks : Finset (Finset ι)) (paths : Finset κ) (S : κ → Finset ι) (c : κ → ℝ) (v : ι → ℝ) :
    (∑ p ∈ paths, ∑ q ∈ paths, (c p * c q) *
      (∑ M ∈ marks, if M ⊆ S p ∩ S q then ∏ i ∈ M, v i else 0)) =
      ∑ M ∈ marks, (∏ i ∈ M, v i) * (∑ p ∈ paths, if M ⊆ S p then c p else 0) ^ 2 := by
  let D (M : Finset ι) (p : κ) := if M ⊆ S p then c p else 0
  let w (M : Finset ι) := ∏ i ∈ M, v i
  have hpair (p q : κ) :
      (c p * c q) * (∑ M ∈ marks, if M ⊆ S p ∩ S q then ∏ i ∈ M, v i else 0) =
        ∑ M ∈ marks, w M * (D M p * D M q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    have hf : M ⊆ S p ∩ S q ↔ M ⊆ S p ∧ M ⊆ S q := Finset.subset_inter_iff
    by_cases hp' : M ⊆ S p <;> by_cases hq' : M ⊆ S q <;>
      simp [w, D, hf, hp', hq', mul_comm]
  calc
    _ = ∑ p ∈ paths, ∑ q ∈ paths, ∑ M ∈ marks, w M * (D M p * D M q) :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ hpair p q
    _ = ∑ M ∈ marks, ∑ p ∈ paths, ∑ q ∈ paths, w M * (D M p * D M q) := by
      simp only [Finset.sum_comm (s := paths) (t := marks)]
    _ = _ := by
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]

/-- Summing over pairs of words that share chosen marks gives the square of the mass
of individual words constrained to those marks. -/
theorem sum_pairOverlap_eq_sum_markSets {ι κ : Type*} [DecidableEq ι]
    (U : Finset ι) (paths : Finset κ) (S : κ → Finset ι) (c : κ → ℝ)
    (hU : ∀ p ∈ paths, S p ⊆ U) (bulk : ι → Prop) [DecidablePred bulk] (v : ι → ℝ) :
    (∑ p ∈ paths, ∑ q ∈ paths, (c p * c q) *
      ((∏ i ∈ (S p ∩ S q).filter bulk, (1 + v i)) *
        ((∏ i ∈ (S p ∩ S q).filter (fun i ↦ ¬ bulk i), (1 + v i)) - 1))) =
      ∑ M ∈ U.powerset.filter (fun M ↦ ¬ ∀ i ∈ M, bulk i),
        (∏ i ∈ M, v i) * (∑ p ∈ paths, if M ⊆ S p then c p else 0) ^ 2 := by
  rw [← sum_pairOverlap_factor _ paths S c v]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [boundaryOverlap_eq_sum_markSets (Finset.inter_subset_left.trans (hU p hp)) bulk v]

/-- An unrestricted pair overlap expands into all subsets of common marks, including
the empty subset. This is the expansion used for the unreplaced prefix second moment. -/
theorem sum_pairOverlap_eq_sum_allMarkSets {ι κ : Type*} [DecidableEq ι]
    (U : Finset ι) (paths : Finset κ) (S : κ → Finset ι) (c : κ → ℝ)
    (hU : ∀ p ∈ paths, S p ⊆ U) (v : ι → ℝ) :
    (∑ p ∈ paths, ∑ q ∈ paths, (c p * c q) * ∏ i ∈ S p ∩ S q, (1 + v i)) =
      ∑ M ∈ U.powerset, (∏ i ∈ M, v i) * (∑ p ∈ paths, if M ⊆ S p then c p else 0) ^ 2 := by
  rw [← sum_pairOverlap_factor _ paths S c v]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.prod_one_add, ← Finset.sum_filter]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext M
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun hM ↦ ⟨hM.trans (Finset.inter_subset_left.trans (hU p hp)), hM⟩, And.right⟩

end HalfSpaceKPZ.Polymer
