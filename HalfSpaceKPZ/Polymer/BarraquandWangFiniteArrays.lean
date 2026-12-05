module

public import HalfSpaceKPZ.Polymer.BarraquandWangLaplace
import HalfSpaceKPZ.Polymer.StationaryGammaSlice
import Mathlib.Probability.Independence.InfinitePi

/-! # Finite product arrays for the trapezoid and exceptional rectangle -/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- The half-space trapezoid ending on the time-`2*T` anti-diagonal.
Here `m` is half the least allowed terminal spatial coordinate. -/
@[expose] def wallTailTrapezoid (T m : ℤ) : Finset Site :=
  (Finset.Icc 0 (2*T) ×ˢ Finset.Icc 0 (T-m)).filter
    (fun v ↦ v.2 ≤ v.1 ∧ v.1 + v.2 ≤ 2*T)

theorem mem_wallTailTrapezoid (T m : ℤ) (v : Site) :
    v ∈ wallTailTrapezoid T m ↔
      0 ≤ v.2 ∧ v.2 ≤ T-m ∧ v.2 ≤ v.1 ∧ v.1 + v.2 ≤ 2*T := by
  simp only [wallTailTrapezoid, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-- The reflected rectangle ending at the terminal cutoff. -/
@[expose] def wallTailRectangle (T m : ℤ) : Finset Site :=
  Finset.Icc 0 (T-m) ×ˢ Finset.Icc 0 (T+m)

private theorem coordinates_between_of_mem_vertices {p v : Site} {word : List Bool}
    (hv : v ∈ vertices p word) :
    (p.1 ≤ v.1 ∧ p.2 ≤ v.2) ∧
      (v.1 ≤ (endpoint p word).1 ∧ v.2 ≤ (endpoint p word).2) := by
  induction word generalizing p with
  | nil =>
      simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hv
      subst v
      exact ⟨⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩⟩
  | cons b bs ih =>
      rw [vertices, List.mem_cons] at hv
      rcases hv with he | hv
      · subst v
        exact ⟨⟨le_rfl,le_rfl⟩, coordinates_le_endpoint _ _⟩
      · obtain ⟨⟨h₁,h₂⟩, hu⟩ := ih hv
        have h₀ : p.1 ≤ (step p b).1 ∧ p.2 ≤ (step p b).2 := by
          cases b <;> simp [step]
        exact ⟨⟨h₀.1.trans h₁,h₀.2.trans h₂⟩,hu⟩

private theorem pathWeight_eq_of_eqOn_vertices {w v : Site → ℝ} {p : Site} {u : List Bool}
    (h : ∀ z ∈ vertices p u, w z = v z) : pathWeight w p u = pathWeight v p u := by
  unfold pathWeight
  congr 1
  exact List.map_congr_left h

/-- Extend a finite array by zero off of its indexing set. -/
@[expose] def extendFiniteWeights (S : Finset Site) (w : S → ℝ) (v : Site) : ℝ :=
  if hv : v ∈ S then w ⟨v,hv⟩ else 0

/-- The unnormalized trapezoid path sum as a function of its finite site array. -/
@[expose] def wallTailTrapezoidObservable (T m : ℤ) (w : wallTailTrapezoid T m → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc m T,
    partition (extendFiniteWeights _ w) (0,0) (robinWallTailSite T k)

/-- The unnormalized rectangle partition as a function of its finite site array. -/
@[expose] def wallTailRectangleObservable (T m : ℤ) (w : wallTailRectangle T m → ℝ) : ℝ :=
  partition (extendFiniteWeights _ w) (0,0) (T-m,T+m)

/-- The half-space endpoint sum uses exactly the finite trapezoid coordinates. -/
theorem wallTailTrapezoidObservable_restrict (T m : ℤ) (bulk : Site → ℝ) (wall : ℤ → ℝ) :
    wallTailTrapezoidObservable T m (fun v ↦ halfWeights bulk wall v.val) =
      ∑ k ∈ Finset.Icc m T, partition (halfWeights bulk wall) (0,0) (robinWallTailSite T k) := by
  classical
  unfold wallTailTrapezoidObservable
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hkm,hkT⟩ := Finset.mem_Icc.mp hk
  unfold partition
  apply Finset.sum_congr rfl
  intro f _
  split_ifs with he
  · apply pathWeight_eq_of_eqOn_vertices
    intro v hv
    obtain ⟨⟨hl₁,hl₂⟩,⟨hu₁,hu₂⟩⟩ := coordinates_between_of_mem_vertices hv
    rw [he] at hu₁ hu₂
    change v.1 ≤ T+k at hu₁
    change v.2 ≤ T-k at hu₂
    by_cases hwall : v.2 ≤ v.1
    · have hmem : v ∈ wallTailTrapezoid T m :=
        (mem_wallTailTrapezoid T m v).mpr ⟨hl₂,by omega,hwall,by omega⟩
      exact dite_eq_left hmem
    · have hmem : v ∉ wallTailTrapezoid T m :=
        fun h ↦ hwall ((mem_wallTailTrapezoid T m v).mp h).2.2.1
      rw [extendFiniteWeights, dite_eq_right hmem, halfWeights]
      simp [show ¬ v.2 < v.1 by omega, show v.1 ≠ v.2 by omega]
  · rfl

/-- The full rectangle partition uses exactly the site coordinates within
its two sides, including the terminal and the origin. -/
theorem wallTailRectangleObservable_restrict (T m : ℤ) (w : Site → ℝ) :
    wallTailRectangleObservable T m (fun v ↦ w v.val) =
      partition w (0,0) (T-m,T+m) := by
  classical
  unfold wallTailRectangleObservable partition
  apply Finset.sum_congr rfl
  intro f _
  split_ifs with he
  · apply pathWeight_eq_of_eqOn_vertices
    intro v hv
    obtain ⟨⟨hl₁,hl₂⟩,⟨hu₁,hu₂⟩⟩ := coordinates_between_of_mem_vertices hv
    rw [he] at hu₁ hu₂
    have hmem : v ∈ wallTailRectangle T m := by
      simpa only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc] using
        (show (0 ≤ v.1 ∧ v.1 ≤ T-m) ∧ 0 ≤ v.2 ∧ v.2 ≤ T+m from ⟨⟨hl₁,hu₁⟩,⟨hl₂,hu₂⟩⟩)
    exact dite_eq_left hmem
  · rfl

/-- Product inverse-gamma law on the trapezoid, with the special shape
only on its diagonal. -/
@[expose] noncomputable def wallTailTrapezoidLaw (T m : ℤ) (θ a : ℝ) :
    Measure (wallTailTrapezoid T m → ℝ) :=
  Measure.pi fun v ↦ inverseGammaMeasure (if v.val.1 = v.val.2 then a else 2*θ)

/-- Product inverse-gamma law on the rectangle, with the special shape
only on its bottom row. -/
@[expose] noncomputable def wallTailRectangleLaw (T m : ℤ) (θ a : ℝ) :
    Measure (wallTailRectangle T m → ℝ) :=
  Measure.pi fun v ↦ inverseGammaMeasure (if v.val.2 = 0 then a else 2*θ)

private noncomputable def rawEnvironmentWeight (θ α : ℝ) (u : Site ⊕ ℤ) (ω : Environment) : ℝ :=
  match u with
  | .inl v => bulkWeight ω v
  | .inr j => boundaryWeight θ α ω j

private theorem measurable_rawEnvironmentWeight (θ α : ℝ) (u : Site ⊕ ℤ) :
    Measurable (rawEnvironmentWeight θ α u) := by
  cases u
  · exact measurable_environment_bulkWeight _
  · exact measurable_environment_boundaryWeight _ _ _

/-- Restricting the actual quantile-coupled Robin environment to the
trapezoid gives the specified independent finite product law. -/
theorem map_environment_to_wallTailTrapezoid {θ α : ℝ} (hθ : 0 < θ) (ha : 0 < θ+α) (T m : ℤ) :
    (environmentLaw θ).map (fun ω (v : wallTailTrapezoid T m) ↦
      halfWeights (bulkWeight ω) (boundaryWeight θ α ω) v.val) =
      wallTailTrapezoidLaw T m θ (θ+α) := by
  let I := wallTailTrapezoid T m
  let e (v : I) : Site ⊕ ℤ := if v.val.1 = v.val.2 then .inr v.val.1 else .inl v.val
  have he : Function.Injective e := by
    intro v w h
    apply Subtype.val_injective
    by_cases hv : v.val.1 = v.val.2 <;> by_cases hw : w.val.1 = w.val.2
    · simp only [e, ite_eq_left hv, ite_eq_left hw, Sum.inr.injEq] at h
      exact Prod.ext h (by simpa only [← hv, ← hw] using h)
    · simp [e,hv,hw] at h
    · simp [e,hv,hw] at h
    · simpa only [e, ite_eq_right hv, ite_eq_right hw, Sum.inl.injEq] using h
  have hw (v : I) (ω : Environment) :
      halfWeights (bulkWeight ω) (boundaryWeight θ α ω) v.val = rawEnvironmentWeight θ α (e v) ω := by
    have hv := ((mem_wallTailTrapezoid T m v.val).mp v.property).2.2.1
    by_cases h : v.val.1 = v.val.2
    · simp [e,rawEnvironmentWeight,halfWeights,h]
    · simp [e,rawEnvironmentWeight,halfWeights,h,show v.val.2 < v.val.1 by omega]
  simp_rw [hw]
  have h := (iIndepFun_environment_weights hθ α).precomp he
  change iIndepFun (fun v : I ↦ rawEnvironmentWeight θ α (e v)) (environmentLaw θ) at h
  rw [h.map_fun_eq_pi_map fun v ↦ (measurable_rawEnvironmentWeight θ α (e v)).aemeasurable]
  unfold wallTailTrapezoidLaw
  congr 1
  funext v
  by_cases h : v.val.1 = v.val.2
  · simp only [e,ite_eq_left h]
    exact map_environment_boundaryWeight hθ ha v.val.1
  · simp only [e,ite_eq_right h]
    exact map_environment_bulkWeight hθ v.val


/-- Restricting the independent exceptional row and bulk to the rectangle
gives the finite product law with shape `latticeTheta N + α` on the bottom. -/
theorem map_environment_to_wallTailRectangle {N : ℕ} {α : ℝ}
    (ha : 1 ≤ latticeTheta N + α) (T m : ℤ) :
    ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
      (fun z (v : wallTailRectangle T m) ↦
        replaceRowWeights (bulkWeight z.2) (fun i ↦ z.1 i.toNat) 0 v.val) =
      wallTailRectangleLaw T m (latticeTheta N) (latticeTheta N+α) := by
  let θ := latticeTheta N
  let μ := (exceptionalRowLaw α N).prod (environmentLaw θ)
  let V : ℕ ⊕ Site → Measure ℝ := Sum.elim
    (fun _ ↦ inverseGammaMeasure (θ+α)) (fun _ ↦ inverseGammaMeasure (2*θ))
  have hθ : 0 < θ := by unfold θ latticeTheta; positivity
  let _ (j : ℕ ⊕ Site) : IsProbabilityMeasure (V j) := by
    cases j
    · exact isProbabilityMeasure_inverseGammaMeasure (zero_lt_one.trans_le ha)
    · exact isProbabilityMeasure_inverseGammaMeasure (mul_pos two_pos hθ)
  let R (z : (ℕ → ℝ) × Environment) := z.1
  let B (z : (ℕ → ℝ) × Environment) := bulkWeight z.2
  let G (z : (ℕ → ℝ) × Environment) := Sum.elim (R z) (B z)
  have hmB : Measurable bulkWeight := Measurable.of_eval measurable_environment_bulkWeight
  have mR : Measurable R := measurable_fst
  have mB : Measurable B := hmB.comp measurable_snd
  have hI : iIndepFun (fun v ω ↦ bulkWeight ω v) (environmentLaw θ) :=
    (iIndepFun_environment_coordinates hθ).precomp Sum.inl_injective
  have hBulk : (environmentLaw θ).map bulkWeight =
      Measure.infinitePi (fun _ : Site ↦ inverseGammaMeasure (2*θ)) := by
    rw [hI.map_fun_eq_infinitePi_map measurable_environment_bulkWeight]
    simp_rw [map_environment_bulkWeight hθ]
  have hRow : μ.map R = Measure.infinitePi (fun i : ℕ ↦ V (.inl i)) := by
    rw [show μ.map R = exceptionalRowLaw α N from measurePreserving_fst.map_eq]
    unfold exceptionalRowLaw
    have hshape : max 1 (sqrt (N : ℝ) + (α + 1/2)) = θ+α := by
      have : sqrt (N : ℝ) + (α + 1/2) = θ+α := by unfold θ latticeTheta; ring
      rw [this,max_eq_right ha]
    simp only [hshape]
    rfl
  have hJoin : μ.map G = Measure.infinitePi V := by
    refine map_join_eq_infinitePi_of_indep V R B mR mB ?_ hRow ?_
    · exact (indepFun_prod measurable_id measurable_id).comp measurable_id hmB
    · change μ.map (bulkWeight ∘ Prod.snd) = _
      rw [← Measure.map_map hmB measurable_snd, measurePreserving_snd.map_eq, hBulk]
      rfl
  let I := wallTailRectangle T m
  let e (v : I) : ℕ ⊕ Site := if v.val.2 = 0 then .inl v.val.1.toNat else .inr v.val
  have he : Function.Injective e := by
    intro v w h
    apply Subtype.val_injective
    by_cases hv : v.val.2 = 0 <;> by_cases hw : w.val.2 = 0
    · have hv₁ : 0 ≤ v.val.1 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp v.property).1).1
      have hw₁ : 0 ≤ w.val.1 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp w.property).1).1
      have hnat : v.val.1.toNat = w.val.1.toNat := by
        simpa only [e,ite_eq_left hv,ite_eq_left hw,Sum.inl.injEq] using h
      have h' := congrArg (fun n : ℕ ↦ (n : ℤ)) hnat
      rw [Int.toNat_of_nonneg hv₁,Int.toNat_of_nonneg hw₁] at h'
      exact Prod.ext h' (hv.trans hw.symm)
    · simp [e,hv,hw] at h
    · simp [e,hv,hw] at h
    · simpa only [e,ite_eq_right hv,ite_eq_right hw,Sum.inr.injEq] using h
  let E (a : ℕ ⊕ Site → ℝ) (v : I) := a (e v)
  have mE : Measurable E := Measurable.of_eval fun v ↦ measurable_pi_apply (e v)
  have mG : Measurable G := by
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i => exact (measurable_pi_apply i).comp mR
    | inr i => exact (measurable_pi_apply i).comp mB
  have hEq : (fun z (v : I) ↦ replaceRowWeights (bulkWeight z.2) (fun i ↦ z.1 i.toNat) 0 v.val) =
      E ∘ G := by
    funext z v
    by_cases h : v.val.2 = 0 <;> simp [E,G,e,R,B,replaceRowWeights,h]
  change μ.map _ = _
  rw [hEq, ← Measure.map_map mE mG, hJoin, Measure.map_infinitePi_infinitePi_of_inj he,
    Measure.infinitePi_eq_pi]
  unfold wallTailRectangleLaw
  congr 1
  funext v
  by_cases h : v.val.2 = 0 <;> simp [e,V,h,θ]


private theorem measurable_extendFiniteWeights (S : Finset Site) (v : Site) :
    Measurable (fun w : S → ℝ ↦ extendFiniteWeights S w v) := by
  unfold extendFiniteWeights
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem measurable_wallTailTrapezoidObservable (T m : ℤ) :
    Measurable (wallTailTrapezoidObservable T m) := by
  unfold wallTailTrapezoidObservable
  refine Finset.measurable_fun_sum _ fun k _ ↦
    measurable_partition_of_measurable_weights _ (measurable_extendFiniteWeights _) _ _

theorem measurable_wallTailRectangleObservable (T m : ℤ) :
    Measurable (wallTailRectangleObservable T m) :=
  measurable_partition_of_measurable_weights _ (measurable_extendFiniteWeights _) _ _

/-- The raw half-space pushforward is computed on the finite trapezoid
product array at the aligned integer cutoff. -/
theorem map_unnormalizedRobinWallTailSum_eq_trapezoid {N : ℕ} {α : ℝ}
    (ha : 0 < latticeTheta N+α) (t x : ℝ) :
    (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N α t x) =
      let T := ⌊t*(N : ℝ)/2⌋
      let m := ⌊x*sqrt (N : ℝ)/2⌋
      (wallTailTrapezoidLaw T m (latticeTheta N) (latticeTheta N+α)).map
        (wallTailTrapezoidObservable T m) := by
  let θ := latticeTheta N
  let T := ⌊t*(N : ℝ)/2⌋
  let m := ⌊x*sqrt (N : ℝ)/2⌋
  let F (ω : Environment) (v : wallTailTrapezoid T m) :=
    halfWeights (bulkWeight ω) (boundaryWeight θ α ω) v.val
  have mF : Measurable F := Measurable.of_eval fun v ↦ by
    unfold F halfWeights
    split_ifs
    · exact measurable_environment_bulkWeight _
    · exact measurable_environment_boundaryWeight _ _ _
    · exact measurable_const
  have hθ : 0 < θ := by unfold θ latticeTheta; positivity
  have he : unnormalizedRobinWallTailSum N α t x = wallTailTrapezoidObservable T m ∘ F :=
    funext fun ω ↦ (wallTailTrapezoidObservable_restrict T m (bulkWeight ω) (boundaryWeight θ α ω)).symm
  change _ = _
  rw [he, ← Measure.map_map (measurable_wallTailTrapezoidObservable T m) mF]
  have hF := map_environment_to_wallTailTrapezoid hθ ha T m
  exact congrArg (fun μ : Measure (wallTailTrapezoid T m → ℝ) ↦
    μ.map (wallTailTrapezoidObservable T m)) hF

/-- The raw exceptional-row pushforward is computed on the corresponding
finite reflected rectangle, with the same exceptional shape. -/
theorem map_unnormalizedExceptionalWallRectangle_eq_rectangle {N : ℕ} {α : ℝ}
    (ha : 1 ≤ latticeTheta N+α) (t x : ℝ) :
    ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
      (unnormalizedExceptionalWallRectangle N t x) =
      let T := ⌊t*(N : ℝ)/2⌋
      let m := ⌊x*sqrt (N : ℝ)/2⌋
      (wallTailRectangleLaw T m (latticeTheta N) (latticeTheta N+α)).map
        (wallTailRectangleObservable T m) := by
  let θ := latticeTheta N
  let T := ⌊t*(N : ℝ)/2⌋
  let m := ⌊x*sqrt (N : ℝ)/2⌋
  let w (z : (ℕ → ℝ) × Environment) :=
    replaceRowWeights (bulkWeight z.2) (fun i ↦ z.1 i.toNat) 0
  let F (z : (ℕ → ℝ) × Environment) (v : wallTailRectangle T m) := w z v.val
  have mF : Measurable F := Measurable.of_eval fun v ↦ by
    unfold F w replaceRowWeights
    split_ifs
    · exact (measurable_pi_apply v.val.1.toNat).comp measurable_fst
    · exact (measurable_environment_bulkWeight _).comp measurable_snd
  have he : unnormalizedExceptionalWallRectangle N t x = wallTailRectangleObservable T m ∘ F :=
    funext fun z ↦ (wallTailRectangleObservable_restrict T m (w z)).symm
  change _ = _
  rw [he, ← Measure.map_map (measurable_wallTailRectangleObservable T m) mF]
  have hF := map_environment_to_wallTailRectangle ha T m
  exact congrArg (fun μ : Measure (wallTailRectangle T m → ℝ) ↦
    μ.map (wallTailRectangleObservable T m)) hF

/-- The exact remaining scalar comparison on finite product arrays. By the
two restriction results this is equivalent to the finite law at the
aligned cutoff, with no kernel or scaling limit involved. -/
theorem raw_map_eq_iff_finite_array_laplace {N : ℕ} {α : ℝ}
    (ha : 1 ≤ latticeTheta N+α) (t x : ℝ) :
    (environmentLaw (latticeTheta N)).map (unnormalizedRobinWallTailSum N α t x) =
      ((exceptionalRowLaw α N).prod (environmentLaw (latticeTheta N))).map
        (unnormalizedExceptionalWallRectangle N t x) ↔
    let T := ⌊t*(N : ℝ)/2⌋
    let m := ⌊x*sqrt (N : ℝ)/2⌋
    let θ := latticeTheta N
    ∀ n : ℕ,
      (∫ w, exp (-(n : ℝ)*wallTailTrapezoidObservable T m w) ∂wallTailTrapezoidLaw T m θ (θ+α)) =
      ∫ w, exp (-(n : ℝ)*wallTailRectangleObservable T m w) ∂wallTailRectangleLaw T m θ (θ+α) := by
  let T := ⌊t*(N : ℝ)/2⌋
  let m := ⌊x*sqrt (N : ℝ)/2⌋
  let θ := latticeTheta N
  have h₁ := map_unnormalizedRobinWallTailSum_eq_trapezoid (N := N) (zero_lt_one.trans_le ha) t x
  have h₂ := map_unnormalizedExceptionalWallRectangle_eq_rectangle (N := N) ha t x
  have mL : AEMeasurable (unnormalizedRobinWallTailSum N α t x) (environmentLaw θ) :=
    (measurable_unnormalizedRobinWallTailSum N α t x).aemeasurable
  have mR : AEMeasurable (unnormalizedExceptionalWallRectangle N t x)
      ((exceptionalRowLaw α N).prod (environmentLaw θ)) :=
    (measurable_unnormalizedExceptionalWallRectangle N t x).aemeasurable
  have mT : AEMeasurable (wallTailTrapezoidObservable T m) (wallTailTrapezoidLaw T m θ (θ+α)) :=
    (measurable_wallTailTrapezoidObservable T m).aemeasurable
  have mZ : AEMeasurable (wallTailRectangleObservable T m) (wallTailRectangleLaw T m θ (θ+α)) :=
    (measurable_wallTailRectangleObservable T m).aemeasurable
  rw [map_robinWallTailSum_eq_exceptionalRectangle_iff_laplace N (zero_lt_one.trans_le ha)]
  refine forall_congr' fun n ↦ ?_
  have hg : Measurable (fun r : ℝ ↦ exp (-(n : ℝ)*r)) := (measurable_id.const_mul _).exp
  rw [← integral_map mL hg.aestronglyMeasurable, ← integral_map mR hg.aestronglyMeasurable,
    ← integral_map mT hg.aestronglyMeasurable, ← integral_map mZ hg.aestronglyMeasurable, h₁,h₂]


private def trapezoidToRectangleSite (T m : ℤ) (v : Site) : Site :=
  let row := if v.1 - v.2 ≤ T+m then v.2 else T-m-v.2
  (row,v.1-row)

private def rectangleToTrapezoidSite (T m : ℤ) (v : Site) : Site :=
  let antiDiagonal := v.1+v.2
  let row := if antiDiagonal+v.1 ≤ 2*T then v.1 else T-m-v.1
  (antiDiagonal,row)

/-- The two shapes have equally many coordinates of each inverse-gamma
shape. This equivalence matches diagonal sites to bottom-row sites. -/
def wallTailTrapezoidEquivRectangle {T m : ℤ} (hm : 0 ≤ m) (_hT : m ≤ T) :
    wallTailTrapezoid T m ≃ wallTailRectangle T m where
  toFun v := ⟨trapezoidToRectangleSite T m v.val, by
    have hv := (mem_wallTailTrapezoid T m v.val).mp v.property
    simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc, trapezoidToRectangleSite]
    split_ifs <;> omega⟩
  invFun v := ⟨rectangleToTrapezoidSite T m v.val, by
    have hv := v.property
    simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc] at hv
    rw [mem_wallTailTrapezoid]
    simp only [rectangleToTrapezoidSite]
    split_ifs <;> omega⟩
  left_inv v := by
    apply Subtype.val_injective
    change rectangleToTrapezoidSite T m (trapezoidToRectangleSite T m v.val) = v.val
    have hv := (mem_wallTailTrapezoid T m v.val).mp v.property
    simp only [rectangleToTrapezoidSite,trapezoidToRectangleSite]
    apply Prod.ext <;> split_ifs <;> omega
  right_inv v := by
    apply Subtype.val_injective
    change trapezoidToRectangleSite T m (rectangleToTrapezoidSite T m v.val) = v.val
    have hv := v.property
    simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc] at hv
    simp only [rectangleToTrapezoidSite,trapezoidToRectangleSite]
    apply Prod.ext <;> split_ifs <;> omega

theorem wallTailTrapezoidEquivRectangle_bottom_iff {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    (v : wallTailTrapezoid T m) :
    ((wallTailTrapezoidEquivRectangle hm hT v).val.2 = 0) ↔ v.val.1 = v.val.2 := by
  have hv := (mem_wallTailTrapezoid T m v.val).mp v.property
  change (trapezoidToRectangleSite T m v.val).2 = 0 ↔ v.val.1 = v.val.2
  unfold trapezoidToRectangleSite
  change v.val.1 - (if v.val.1-v.val.2 ≤ T+m then v.val.2 else T-m-v.val.2) = 0 ↔
    v.val.1 = v.val.2
  split_ifs <;> omega


/-- Reindexing the trapezoid weights by the site equivalence preserves the
full finite product law, including the exceptional parameters. -/
theorem map_wallTailTrapezoidLaw_reindex {T m : ℤ} (hm : 0 ≤ m) (hT : m ≤ T)
    {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    (wallTailTrapezoidLaw T m θ a).map (fun w v ↦ w ((wallTailTrapezoidEquivRectangle hm hT).symm v)) =
      wallTailRectangleLaw T m θ a := by
  let V (v : wallTailTrapezoid T m) :=
    inverseGammaMeasure (if v.val.1 = v.val.2 then a else 2*θ)
  let _ (v : wallTailTrapezoid T m) : IsProbabilityMeasure (V v) :=
    isProbabilityMeasure_inverseGammaMeasure (by
      split_ifs
      · exact ha
      · positivity)
  let e := wallTailTrapezoidEquivRectangle hm hT
  change (Measure.pi V).map (fun w v ↦ w (e.symm v)) = _
  rw [← Measure.infinitePi_eq_pi, Measure.map_infinitePi_infinitePi_of_inj e.symm.injective,
    Measure.infinitePi_eq_pi]
  unfold wallTailRectangleLaw
  congr 1
  funext v
  have h := wallTailTrapezoidEquivRectangle_bottom_iff hm hT (e.symm v)
  change ((e (e.symm v)).val.2 = 0 ↔ (e.symm v).val.1 = (e.symm v).val.2) at h
  rw [e.apply_symm_apply] at h
  simp only [V, ← h]

/-- Swapping site coordinates and the weight field transposes the inclusive partition. -/
theorem partition_swap_weights (w : Site → ℝ) (p q : Site) :
    partition (fun v ↦ w v.swap) p.swap q.swap = partition w p q := by
  have hlen : stepCount p.swap q.swap = stepCount p q := by simp [stepCount,time,add_comm]
  have hstep (v : Site) (b : Bool) : step v.swap (!b) = (step v b).swap := by cases b <;> rfl
  have hend (p : Site) (u : List Bool) :
      endpoint p.swap (u.map (! ·)) = (endpoint p u).swap := by
    induction u generalizing p with
    | nil => rfl
    | cons b u ih =>
      change endpoint (step p.swap (!b)) (u.map (! ·)) = (endpoint (step p b) u).swap
      rw [hstep,ih]
  have hw (p : Site) (u : List Bool) :
      pathWeight (fun v ↦ w v.swap) p.swap (u.map (! ·)) = pathWeight w p u := by
    induction u generalizing p with
    | nil => simp
    | cons b u ih => simp [pathWeight_cons,hstep,ih]
  rw [partition, partition, hlen]
  let e : (Fin (stepCount p q) → Bool) ≃ (Fin (stepCount p q) → Bool) :=
    Equiv.piCongrRight (fun _ ↦ (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool))
  refine (Fintype.sum_equiv e _ _ fun u ↦ ?_).symm
  have hword : List.ofFn (e u) = (List.ofFn u).map (! ·) := by rw [List.map_ofFn]; rfl
  rw [hword,hend,hw]
  have heq : (endpoint p (List.ofFn u)).swap = q.swap ↔ endpoint p (List.ofFn u) = q :=
    ⟨fun h ↦ by simpa only [Prod.swap_swap] using congrArg Prod.swap h, congrArg Prod.swap⟩
  simp only [heq]

/-- At the extreme cutoff the trapezoid has one horizontal path, and the
rectangle has one vertical path. Transposition identifies their observables. -/
theorem wallTailRectangleObservable_reindex_extreme_cutoff {T : ℤ} (hT : 0 ≤ T)
    (w : wallTailTrapezoid T T → ℝ) :
    wallTailRectangleObservable T T (fun v ↦ w ((wallTailTrapezoidEquivRectangle hT le_rfl).symm v)) =
      wallTailTrapezoidObservable T T w := by
  let e := wallTailTrapezoidEquivRectangle hT (m := T) (T := T) le_rfl
  have hset (v : Site) : v ∈ wallTailRectangle T T ↔ v.swap ∈ wallTailTrapezoid T T := by
    simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc, mem_wallTailTrapezoid,
      Prod.fst_swap, Prod.snd_swap]
    omega
  have hsymm (v : wallTailRectangle T T) : (e.symm v).val = v.val.swap := by
    have hv := v.property
    simp only [wallTailRectangle, Finset.mem_product, Finset.mem_Icc] at hv
    change rectangleToTrapezoidSite T T v.val = _
    have h₀ : v.val.1 = 0 := by omega
    have hcut : v.val.2 ≤ 2*T := by omega
    simp only [rectangleToTrapezoidSite, Prod.swap, h₀, zero_add, add_zero, ite_eq_left hcut]
  have hw : extendFiniteWeights (wallTailRectangle T T) (fun v ↦ w (e.symm v)) =
      fun v ↦ extendFiniteWeights (wallTailTrapezoid T T) w v.swap := by
    funext v
    by_cases hv : v ∈ wallTailRectangle T T
    · unfold extendFiniteWeights
      rw [dite_eq_left hv, dite_eq_left ((hset v).mp hv)]
      apply congrArg w
      exact Subtype.val_injective (hsymm ⟨v,hv⟩)
    · unfold extendFiniteWeights
      rw [dite_eq_right hv, dite_eq_right (fun h ↦ hv ((hset v).mpr h))]
  unfold wallTailRectangleObservable wallTailTrapezoidObservable
  rw [show Finset.Icc T T = {T} by simp, Finset.sum_singleton, hw]
  have hp : ((0,0) : Site).swap = (0,0) := rfl
  have hq : ((2*T,0) : Site).swap = (T-T,T+T) := by simp [two_mul]
  rw [← hq, ← hp, partition_swap_weights]
  congr 1
  apply Prod.ext <;> simp [robinWallTailSite,two_mul]

/-- The finite product-array laws agree at the extreme single-path cutoff. -/
theorem map_wallTailTrapezoidLaw_eq_rectangle_extreme_cutoff {T : ℤ} (hT : 0 ≤ T)
    {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    (wallTailTrapezoidLaw T T θ a).map (wallTailTrapezoidObservable T T) =
      (wallTailRectangleLaw T T θ a).map (wallTailRectangleObservable T T) := by
  let F (w : wallTailTrapezoid T T → ℝ) (v : wallTailRectangle T T) :=
    w ((wallTailTrapezoidEquivRectangle hT le_rfl).symm v)
  have hm : Measurable F := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [← map_wallTailTrapezoidLaw_reindex hT le_rfl hθ ha,
    Measure.map_map (measurable_wallTailRectangleObservable T T) hm]
  congr 1
  exact funext fun w ↦ (wallTailRectangleObservable_reindex_extreme_cutoff hT w).symm

end HalfSpaceKPZ.Polymer
