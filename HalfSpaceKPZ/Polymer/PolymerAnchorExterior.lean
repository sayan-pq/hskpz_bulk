module

public import HalfSpaceKPZ.Polymer.LogGammaEnvironment
public import HalfSpaceKPZ.Polymer.GeometricRSKSymmetricVolume
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independence of the anchor and its vertical exterior -/

public section

open MeasureTheory ProbabilityTheory Set

namespace HalfSpaceKPZ.Polymer

/-- One representative per reflection orbit of the diagonal anchor square,
including its diagonal. -/
@[expose] def anchorLowerSites (P Q : ℤ) : Set Site :=
  {p | p.1 ∈ Icc P Q ∧ p.2 ∈ Icc P Q ∧ p.2 ≤ p.1}

/-- The two vertical strips outside the diagonal anchor square. -/
@[expose] def anchorExteriorSites (P Q : ℤ) : Set Site :=
  {p | p.1 ∈ Icc P Q ∧ p.2 ∉ Icc P Q}

theorem vertical_rectangle_outside_anchor_subset {P Q left right bottom top : ℤ}
    (hleft : P ≤ left) (hright : right ≤ Q) :
    Icc left right ×ˢ Icc bottom top \ (Icc P Q ×ˢ Icc P Q) ⊆ anchorExteriorSites P Q := by
  intro p hp
  have hfirst : p.1 ∈ Icc P Q := ⟨hleft.trans hp.1.1.1, hp.1.1.2.trans hright⟩
  exact ⟨hfirst, fun hsecond ↦ hp.2 ⟨hfirst, hsecond⟩⟩

/-- Relabel a finite square as a square of the integer lattice. -/
@[expose] def anchorSquareEmbedding (P : ℤ) (n : ℕ) : (Fin n × Fin n) ↪ Site :=
  ⟨fun p ↦ (P + (p.1.val : ℤ), P + (p.2.val : ℤ)), by
    intro i j h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> apply Fin.ext <;> dsimp at * <;> omega⟩

theorem anchorSquareEmbedding_mem {P : ℤ} {n : ℕ} (p : Fin (n + 1) × Fin (n + 1)) :
    anchorSquareEmbedding P (n + 1) p ∈ Icc P (P + n) ×ˢ Icc P (P + n) := by
  have hi := p.1.isLt
  have hj := p.2.isLt
  exact ⟨⟨by change P ≤ P + (p.1.val : ℤ); omega,
      by change P + (p.1.val : ℤ) ≤ P + n; omega⟩,
    ⟨by change P ≤ P + (p.2.val : ℤ); omega,
      by change P + (p.2.val : ℤ) ≤ P + n; omega⟩⟩

/-- Relabel the lower triangular pattern by its integer lattice sites. -/
@[expose] def anchorLowerEmbedding (P : ℤ) (n : ℕ) : GRSKLowerIndex n ↪ Site :=
  ⟨fun p ↦ anchorSquareEmbedding P n p.val, fun _ _ h ↦
    Subtype.ext ((anchorSquareEmbedding P n).injective h)⟩

theorem anchorLowerEmbedding_mem {P : ℤ} {n : ℕ} (p : GRSKLowerIndex (n + 1)) :
    anchorLowerEmbedding P (n + 1) p ∈ anchorLowerSites P (P + n) := by
  have hs := anchorSquareEmbedding_mem (P := P) p.val
  refine ⟨hs.1, hs.2, ?_⟩
  change P + (p.val.2.val : ℤ) ≤ P + (p.val.1.val : ℤ)
  have hp : p.val.2.val ≤ p.val.1.val := p.property
  omega

@[simp] theorem anchorLowerEmbedding_diagonal_iff {P : ℤ} {n : ℕ} (p : GRSKLowerIndex n) :
    (anchorLowerEmbedding P n p).1 = (anchorLowerEmbedding P n p).2 ↔ p.val.1 = p.val.2 := by
  change P + (p.val.1.val : ℤ) = P + (p.val.2.val : ℤ) ↔ _
  rw [add_left_cancel_iff, Int.ofNat_inj]
  exact Fin.val_inj

private def reflectedWeightSite (p : Site) : Site :=
  if p.2 ≤ p.1 then p else p.swap

private def symmetricWeightCoordinate (p : Site) : Site ⊕ ℤ :=
  if p.1 = p.2 then .inr p.1 else .inl (reflectedWeightSite p)

private def coordinateSite : Site ⊕ ℤ → Site
  | .inl p => p
  | .inr i => (i,i)

private theorem coordinateSite_symmetricWeightCoordinate (p : Site) :
    coordinateSite (symmetricWeightCoordinate p) = reflectedWeightSite p := by
  rcases p with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp [symmetricWeightCoordinate, reflectedWeightSite, coordinateSite]
  · simp [symmetricWeightCoordinate, h, coordinateSite]

private theorem eq_or_eq_swap_of_symmetricWeightCoordinate_eq {p q : Site}
    (h : symmetricWeightCoordinate p = symmetricWeightCoordinate q) :
    p = q ∨ p = q.swap := by
  have hsite := congrArg coordinateSite h
  simp only [coordinateSite_symmetricWeightCoordinate] at hsite
  by_cases hp : p.2 ≤ p.1 <;> by_cases hq : q.2 ≤ q.1 <;>
    simp only [reflectedWeightSite, hp, hq, ite_true, ite_false] at hsite
  · exact Or.inl hsite
  · exact Or.inr hsite
  · exact Or.inr (by simpa only [Prod.swap_swap] using congrArg Prod.swap hsite)
  · exact Or.inl (by simpa only [Prod.swap_swap] using congrArg Prod.swap hsite)

private theorem symmetricWeightCoordinate_injOn_lower {P Q : ℤ} :
    (anchorLowerSites P Q).InjOn symmetricWeightCoordinate := by
  intro p hp q hq h
  have hsite := congrArg coordinateSite h
  simpa only [coordinateSite_symmetricWeightCoordinate, reflectedWeightSite,
    ite_eq_left hp.2.2, ite_eq_left hq.2.2] using hsite

private theorem symmetricWeightCoordinate_injOn_exterior {P Q : ℤ} :
    (anchorExteriorSites P Q).InjOn symmetricWeightCoordinate := by
  intro p hp q hq h
  rcases eq_or_eq_swap_of_symmetricWeightCoordinate_eq h with he | he
  · exact he
  · rw [he] at hp
    exact False.elim (hq.2 hp.1)

private theorem symmetricWeightCoordinate_ne_exterior {P Q : ℤ} {p q : Site}
    (hp : p ∈ anchorLowerSites P Q) (hq : q ∈ anchorExteriorSites P Q) :
    symmetricWeightCoordinate p ≠ symmetricWeightCoordinate q := by
  intro h
  rcases eq_or_eq_swap_of_symmetricWeightCoordinate_eq h with he | he
  · exact hq.2 (he ▸ hp.2.1)
  · rw [he] at hp
    exact hq.2 hp.1

private theorem symmetricWeightCoordinate_sum_injective {A E : Type*} {P Q : ℤ}
    (a : A ↪ Site) (e : E ↪ Site)
    (ha : ∀ i, a i ∈ anchorLowerSites P Q) (he : ∀ i, e i ∈ anchorExteriorSites P Q) :
    Function.Injective (symmetricWeightCoordinate ∘ Sum.elim a e) := by
  intro i j h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact congrArg Sum.inl (a.injective (symmetricWeightCoordinate_injOn_lower (ha i) (ha j) h))
    | inr j => exact False.elim (symmetricWeightCoordinate_ne_exterior (ha i) (he j) h)
  | inr i =>
    cases j with
    | inl j => exact False.elim (symmetricWeightCoordinate_ne_exterior (ha j) (he i) h.symm)
    | inr j =>
      exact congrArg Sum.inr (e.injective (symmetricWeightCoordinate_injOn_exterior (he i) (he j) h))

private noncomputable def environmentWeight (θ α : ℝ) (i : Site ⊕ ℤ) (ω : Environment) : ℝ :=
  match i with
  | .inl p => bulkWeight ω p
  | .inr j => boundaryWeight θ α ω j

private theorem measurable_environmentWeight (θ α : ℝ) (i : Site ⊕ ℤ) :
    Measurable (environmentWeight θ α i) := by
  cases i with
  | inl p => exact measurable_environment_bulkWeight p
  | inr j => exact measurable_environment_boundaryWeight θ α j

/-- Scalar scaling of an independent weight in the symmetric environment. -/
@[expose] noncomputable def symmetricWeightScale (p : Site) : ℝ :=
  if p.1 = p.2 then 1 / 2 else 1

/-- Shape of the inverse-gamma weight before its diagonal scaling. -/
@[expose] def symmetricWeightShape (θ α : ℝ) (p : Site) : ℝ :=
  if p.1 = p.2 then θ + α else 2 * θ

private theorem symmetricWeights_eq_scale_environmentWeight (θ α : ℝ) (p : Site) (ω : Environment) :
    symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) p =
      symmetricWeightScale p * environmentWeight θ α (symmetricWeightCoordinate p) ω := by
  rcases lt_trichotomy p.2 p.1 with hp | hp | hp
  · simp [symmetricWeights, symmetricWeightScale, symmetricWeightCoordinate, reflectedWeightSite,
      environmentWeight, hp, hp.le, ne_of_gt hp]
  · rw [show p = (p.1,p.1) from Prod.ext rfl hp]
    simp [symmetricWeightScale, symmetricWeightCoordinate, environmentWeight, div_eq_mul_inv,
      mul_comm]
  · simp [symmetricWeights, symmetricWeightScale, symmetricWeightCoordinate, reflectedWeightSite,
      environmentWeight, not_lt_of_gt hp, not_le_of_gt hp, ne_of_lt hp]

/-- The symmetric representatives of the anchor and the selected exterior
sites use distinct independent environment coordinates. -/
theorem iIndepFun_symmetricAnchorExterior {A E : Type*} {P Q : ℤ} {θ : ℝ} (hθ : 0 < θ)
    (α : ℝ) (a : A ↪ Site) (e : E ↪ Site)
    (ha : ∀ i, a i ∈ anchorLowerSites P Q) (he : ∀ i, e i ∈ anchorExteriorSites P Q) :
    iIndepFun (fun i ω ↦ symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω)
      (Sum.elim a e i)) (environmentLaw θ) := by
  have hind : iIndepFun (environmentWeight θ α) (environmentLaw θ) :=
    iIndepFun_environment_weights hθ α
  have h := hind.precomp (symmetricWeightCoordinate_sum_injective a e ha he)
  have hscaled := h.comp (fun i (w : ℝ) ↦ symmetricWeightScale (Sum.elim a e i) * w)
    (fun _ ↦ measurable_id.const_mul _)
  change iIndepFun (fun i ω ↦ symmetricWeightScale (Sum.elim a e i) *
    environmentWeight θ α (symmetricWeightCoordinate (Sum.elim a e i)) ω) (environmentLaw θ) at hscaled
  simpa only [← symmetricWeights_eq_scale_environmentWeight] using hscaled

private theorem map_raw_symmetricWeight {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < θ + α) (p : Site) :
    (environmentLaw θ).map (environmentWeight θ α (symmetricWeightCoordinate p)) =
      inverseGammaMeasure (symmetricWeightShape θ α p) := by
  by_cases hp : p.1 = p.2
  · rw [symmetricWeightCoordinate, symmetricWeightShape, ite_eq_left hp, ite_eq_left hp]
    exact map_environment_boundaryWeight hθ hα p.1
  · rw [symmetricWeightCoordinate, symmetricWeightShape, ite_eq_right hp, ite_eq_right hp]
    exact map_environment_bulkWeight hθ (reflectedWeightSite p)

/-- Exterior sites have the full-space bulk law in the actual symmetric
environment. -/
theorem map_symmetricWeight_of_mem_anchorExterior {P Q : ℤ} {θ : ℝ}
    (hθ : 0 < θ) (α : ℝ) {p : Site} (hp : p ∈ anchorExteriorSites P Q) :
    (environmentLaw θ).map (fun ω ↦ symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) p) =
      inverseGammaMeasure (2 * θ) := by
  have hn : p.1 ≠ p.2 := fun h ↦ hp.2 (h ▸ hp.1)
  simp_rw [symmetricWeights_eq_scale_environmentWeight]
  simpa only [symmetricWeightScale, symmetricWeightCoordinate, ite_eq_right hn, one_mul,
    environmentWeight] using map_environment_bulkWeight hθ (reflectedWeightSite p)

private theorem map_pair_of_iIndepFun {A E Ω : Type*} [Fintype A] [Fintype E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : A ⊕ E → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (hi : iIndepFun f μ) :
    μ.map (fun ω ↦ ((fun a ↦ f (.inl a) ω), (fun e ↦ f (.inr e) ω))) =
      (Measure.pi fun a ↦ μ.map (f (.inl a))).prod (Measure.pi fun e ↦ μ.map (f (.inr e))) := by
  let μi (i : A ⊕ E) := μ.map (f i)
  let inst (i : A ⊕ E) : IsProbabilityMeasure (μi i) :=
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : A ⊕ E ↦ ℝ)
  change μ.map (split ∘ fun ω i ↦ f i ω) = _
  rw [← Measure.map_map split.measurable (Measurable.of_eval hf),
    hi.map_fun_eq_pi_map (fun i ↦ (hf i).aemeasurable)]
  exact (measurePreserving_sumPiEquivProdPi μi).map_eq

/-- A product inverse-gamma array, with each coordinate logged after a
deterministic rescaling. -/
@[expose] noncomputable def logGammaArrayLaw {I : Type*} [Fintype I] (shape scale : I → ℝ) :
    Measure (I → ℝ) :=
  (Measure.pi fun i ↦ inverseGammaMeasure (shape i)).map
    (fun x i ↦ Real.log (scale i * x i))

private theorem logGammaArrayLaw_eq_pi {I : Type*} [Fintype I] {shape scale : I → ℝ}
    (hshape : ∀ i, 0 < shape i) :
    logGammaArrayLaw shape scale = Measure.pi fun i ↦ (inverseGammaMeasure (shape i)).map
      (fun w ↦ Real.log (scale i * w)) := by
  let inst (i : I) : IsProbabilityMeasure (inverseGammaMeasure (shape i)) :=
    isProbabilityMeasure_inverseGammaMeasure (hshape i)
  unfold logGammaArrayLaw
  exact Measure.pi_map_pi (fun i ↦ ((measurable_id.const_mul (scale i)).log).aemeasurable)

/-- The bottom anchor inputs in the actual symmetric environment are
independent of the exterior log weights. The exterior factor has the
homogeneous full-space law. -/
theorem map_symmetricAnchorExterior_log {A E : Type*} [Fintype A] [Fintype E] {P Q : ℤ} {θ α : ℝ}
    (hθ : 0 < θ) (hα : 0 < θ + α) (a : A ↪ Site) (e : E ↪ Site)
    (ha : ∀ i, a i ∈ anchorLowerSites P Q) (he : ∀ i, e i ∈ anchorExteriorSites P Q) :
    (environmentLaw θ).map (fun ω ↦
      ((fun i ↦ Real.log (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (a i))),
       (fun i ↦ Real.log (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (e i))))) =
      (logGammaArrayLaw (fun i ↦ symmetricWeightShape θ α (a i))
        (fun i ↦ symmetricWeightScale (a i))).prod
        (logGammaArrayLaw (fun _ : E ↦ 2 * θ) (fun _ ↦ 1)) := by
  let p := Sum.elim (⇑a) (⇑e)
  let f (i : A ⊕ E) (ω : Environment) :=
    Real.log (symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (p i))
  let := isProbabilityMeasure_environmentLaw hθ
  have hf (i : A ⊕ E) : Measurable (f i) := by
    dsimp [f]
    simp_rw [symmetricWeights_eq_scale_environmentWeight]
    exact ((measurable_environmentWeight θ α _).const_mul _).log
  have hind : iIndepFun f (environmentLaw θ) :=
    (iIndepFun_symmetricAnchorExterior hθ α a e ha he).comp
      (fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log)
  change (environmentLaw θ).map (fun ω ↦ ((fun i ↦ f (.inl i) ω), (fun i ↦ f (.inr i) ω))) = _
  rw [map_pair_of_iIndepFun hf hind, logGammaArrayLaw_eq_pi, logGammaArrayLaw_eq_pi]
  · congr 1
    · apply congrArg Measure.pi
      funext i
      dsimp only [f, p, Sum.elim_inl]
      simp_rw [symmetricWeights_eq_scale_environmentWeight]
      let g (w : ℝ) := Real.log (symmetricWeightScale (a i) * w)
      change (environmentLaw θ).map (g ∘ environmentWeight θ α (symmetricWeightCoordinate (a i))) = _
      have hg : Measurable g := (measurable_id.const_mul _).log
      rw [← Measure.map_map hg (measurable_environmentWeight θ α _), map_raw_symmetricWeight hθ hα]
    · apply congrArg Measure.pi
      funext i
      have hg : Measurable (fun ω ↦ symmetricWeights (bulkWeight ω) (boundaryWeight θ α ω) (e i)) := by
        simp_rw [symmetricWeights_eq_scale_environmentWeight]
        exact (measurable_environmentWeight θ α _).const_mul _
      change (environmentLaw θ).map (Real.log ∘ fun ω ↦ symmetricWeights
        (bulkWeight ω) (boundaryWeight θ α ω) (e i)) = _
      rw [← Measure.map_map Real.measurable_log hg, map_symmetricWeight_of_mem_anchorExterior hθ α (he i)]
      simp only [one_mul]
  · exact fun _ ↦ mul_pos two_pos hθ
  · intro i
    unfold symmetricWeightShape
    split
    · exact hα
    · exact mul_pos two_pos hθ

/-- In the full environment the full square and the selected exterior log
weights are independent arrays of the homogeneous bulk shape. -/
theorem map_fullAnchorExterior_log {A E : Type*} [Fintype A] [Fintype E] {P Q : ℤ} {θ : ℝ}
    (hθ : 0 < θ) (a : A ↪ Site) (e : E ↪ Site)
    (ha : ∀ i, a i ∈ Icc P Q ×ˢ Icc P Q) (he : ∀ i, e i ∈ anchorExteriorSites P Q) :
    (environmentLaw θ).map (fun ω ↦
      ((fun i ↦ Real.log (bulkWeight ω (a i))), (fun i ↦ Real.log (bulkWeight ω (e i))))) =
      (logGammaArrayLaw (fun _ : A ↦ 2 * θ) (fun _ ↦ 1)).prod
        (logGammaArrayLaw (fun _ : E ↦ 2 * θ) (fun _ ↦ 1)) := by
  let p := Sum.elim (⇑a) (⇑e)
  have hdisjoint (i : A) (j : E) : a i ≠ e j := by
    intro h
    exact (he j).2 (h ▸ (ha i).2)
  have hp : Function.Injective p := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (a.injective h)
      | inr j => exact False.elim (hdisjoint i j h)
    | inr i =>
      cases j with
      | inl j => exact False.elim (hdisjoint j i h.symm)
      | inr j => exact congrArg Sum.inr (e.injective h)
  let f (i : A ⊕ E) (ω : Environment) := Real.log (bulkWeight ω (p i))
  let := isProbabilityMeasure_environmentLaw hθ
  have hf (i : A ⊕ E) : Measurable (f i) := (measurable_environment_bulkWeight (p i)).log
  have hbulk : iIndepFun (fun i ω ↦ bulkWeight ω (p i)) (environmentLaw θ) :=
    (iIndepFun_environment_weights hθ 0).precomp
      (Sum.inl_injective.comp hp : Function.Injective ((Sum.inl : Site → Site ⊕ ℤ) ∘ p))
  have hind : iIndepFun f (environmentLaw θ) :=
    hbulk.comp (fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log)
  have hmap (i : A ⊕ E) : (environmentLaw θ).map (f i) =
      (inverseGammaMeasure (2 * θ)).map (fun w ↦ Real.log (1 * w)) := by
    change (environmentLaw θ).map (Real.log ∘ fun ω ↦ bulkWeight ω (p i)) = _
    rw [← Measure.map_map Real.measurable_log (measurable_environment_bulkWeight (p i)),
      map_environment_bulkWeight hθ]
    simp only [one_mul]
  change (environmentLaw θ).map (fun ω ↦ ((fun i ↦ f (.inl i) ω), (fun i ↦ f (.inr i) ω))) = _
  rw [map_pair_of_iIndepFun hf hind, logGammaArrayLaw_eq_pi, logGammaArrayLaw_eq_pi]
  · simp_rw [hmap]
  · exact fun _ ↦ mul_pos two_pos hθ
  · exact fun _ ↦ mul_pos two_pos hθ

/-- The first rectangle family on page 23 of the manuscript. -/
@[expose] def anchorRectU (P Q k : ℤ) : Set Site :=
  Icc (P + k) (Q - k) ×ˢ Icc (P - k) (Q + k)

/-- The second rectangle family on page 23 of the manuscript. -/
@[expose] def anchorRectV (P Q k : ℤ) : Set Site :=
  Icc P (Q - 2 * k) ×ˢ Icc P (Q + 2 * k)

theorem anchorRectV_eq_translate_anchorRectU (P Q k : ℤ) :
    (fun p : Site ↦ (p.1 - k, p.2 + k)) '' anchorRectU P Q k = anchorRectV P Q k := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    refine ⟨(p.1 + k, p.2 - k), ?_, by ext <;> dsimp <;> omega⟩
    exact ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩

/-- In the first family the horizontal intervals shrink while the
vertical intervals grow. -/
theorem anchorRectU_nested {P Q k l : ℤ} (hkl : k ≤ l) :
    Icc (P + l) (Q - l) ⊆ Icc (P + k) (Q - k) ∧
      Icc (P - k) (Q + k) ⊆ Icc (P - l) (Q + l) :=
  ⟨Icc_subset_Icc (by omega) (by omega), Icc_subset_Icc (by omega) (by omega)⟩

/-- In the second family the horizontal intervals shrink while the
vertical intervals grow. -/
theorem anchorRectV_nested {P Q k l : ℤ} (hkl : k ≤ l) :
    Icc P (Q - 2 * l) ⊆ Icc P (Q - 2 * k) ∧ Icc P (Q + 2 * k) ⊆ Icc P (Q + 2 * l) :=
  ⟨Icc_subset_Icc le_rfl (by omega), Icc_subset_Icc le_rfl (by omega)⟩

/-- The square crosses the first family horizontally. -/
theorem anchorSquare_horizontally_crosses_U {P Q k : ℤ} (hk : 0 ≤ k) :
    Icc (P + k) (Q - k) ⊆ Icc P Q ∧ Icc P Q ⊆ Icc (P - k) (Q + k) :=
  ⟨Icc_subset_Icc (by omega) (by omega), Icc_subset_Icc (by omega) (by omega)⟩

/-- The square crosses the second family horizontally. -/
theorem anchorSquare_horizontally_crosses_V {P Q k : ℤ} (hk : 0 ≤ k) :
    Icc P (Q - 2 * k) ⊆ Icc P Q ∧ Icc P Q ⊆ Icc P (Q + 2 * k) :=
  ⟨Icc_subset_Icc le_rfl (by omega), Icc_subset_Icc le_rfl (by omega)⟩

theorem anchorRectU_outside_anchor_subset {P Q k : ℤ} (hk : 0 ≤ k) :
    anchorRectU P Q k \ (Icc P Q ×ˢ Icc P Q) ⊆ anchorExteriorSites P Q :=
  vertical_rectangle_outside_anchor_subset (by omega) (by omega)

theorem anchorRectV_outside_anchor_subset {P Q k : ℤ} (hk : 0 ≤ k) :
    anchorRectV P Q k \ (Icc P Q ×ˢ Icc P Q) ⊆ anchorExteriorSites P Q :=
  vertical_rectangle_outside_anchor_subset le_rfl (by omega)

end HalfSpaceKPZ.Polymer
