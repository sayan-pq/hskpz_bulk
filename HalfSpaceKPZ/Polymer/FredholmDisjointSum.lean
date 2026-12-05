module

public import HalfSpaceKPZ.Polymer.FredholmFiniteAtomic
public import HalfSpaceKPZ.Polymer.FredholmCompactQuadrature

/-! # Factorization of Fredholm determinants on disjoint blocks -/

public section

open Filter MeasureTheory Set Matrix
open scoped ENNReal Topology

namespace HalfSpaceKPZ.Polymer

private instance {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] :
    MeasurableSingletonClass (X ⊕ Y) := ⟨fun i ↦ by
  rcases i with i | j
  · simpa only [image_singleton] using (measurableSet_singleton i).inl_image (β := Y)
  · simpa only [image_singleton] using (measurableSet_singleton j).inr_image (α := X)⟩

/-- The reference measure on two disjoint spaces. -/
@[expose] noncomputable def fredholmDisjointMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) : Measure (X ⊕ Y) :=
  μ.map Sum.inl + ν.map Sum.inr

/-- The kernel that preserves each component and has zero cross entries. -/
@[expose] def fredholmDisjointKernel {X Y : Type*} (A : X → X → ℝ) (B : Y → Y → ℝ) :
    (X ⊕ Y) → (X ⊕ Y) → ℝ
  | .inl x,.inl y => A x y
  | .inr x,.inr y => B x y
  | .inl _,.inr _ => 0
  | .inr _,.inl _ => 0

private theorem measure_map_dirac_finsetSum {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) {J : Type*} (s : Finset J) (w : J → ℝ≥0∞) (g : J → X) :
    (∑ i ∈ s, w i • Measure.dirac (g i)).map f = ∑ i ∈ s, w i • Measure.dirac (f (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha,Measure.map_add _ _ hf,
      Measure.map_smul _ hf.aemeasurable,Measure.map_dirac' hf,ih]

/-- Exact determinant factorization on two finite weighted
configurations. -/
theorem gramFredholmDet_disjoint_finiteAtomic {I J : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    (u : I → ℝ) (v : J → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (A : I → I → ℝ) (B : J → J → ℝ) :
    gramFredholmDet
      (fredholmDisjointMeasure (∑ i, ENNReal.ofReal (u i) • Measure.dirac i)
        (∑ j, ENNReal.ofReal (v j) • Measure.dirac j)) (fredholmDisjointKernel A B) =
      gramFredholmDet (∑ i, ENNReal.ofReal (u i) • Measure.dirac i) A *
        gramFredholmDet (∑ j, ENNReal.ofReal (v j) • Measure.dirac j) B := by
  classical
  let w : I ⊕ J → ℝ := Sum.elim u v
  have hw (i : I ⊕ J) : 0 ≤ w i := Sum.recOn i hu hv
  have hμ : fredholmDisjointMeasure (∑ i, ENNReal.ofReal (u i) • Measure.dirac i)
      (∑ j, ENNReal.ofReal (v j) • Measure.dirac j) = ∑ i, ENNReal.ofReal (w i) • Measure.dirac i := by
    rw [fredholmDisjointMeasure,measure_map_dirac_finsetSum measurable_inl,
      measure_map_dirac_finsetSum measurable_inr,Fintype.sum_sum_type]
    rfl
  rw [hμ,gramFredholmDet_finite_atomic w hw,gramFredholmDet_finite_atomic u hu,gramFredholmDet_finite_atomic v hv]
  have hM : (1-Matrix.of (fredholmDisjointKernel A B)*Matrix.diagonal w) =
      Matrix.fromBlocks (1-Matrix.of A*Matrix.diagonal u) 0 0 (1-Matrix.of B*Matrix.diagonal v) := by
    ext i j
    rcases i with (i|i) <;> rcases j with (j|j) <;>
      simp [Matrix.mul_diagonal,Matrix.one_apply,fredholmDisjointKernel,w]
  rw [hM, Matrix.det_fromBlocks_zero₂₁]

private theorem map_fredholmDisjointMeasure {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    (μ : Measure X) (ν : Measure Y) {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g) :
    (fredholmDisjointMeasure μ ν).map (Sum.map f g) = fredholmDisjointMeasure (μ.map f) (ν.map g) := by
  rw [fredholmDisjointMeasure,Measure.map_add _ _ (hf.sumMap hg),
    Measure.map_map (hf.sumMap hg) measurable_inl,Measure.map_map (hf.sumMap hg) measurable_inr,
    fredholmDisjointMeasure,Measure.map_map measurable_inl hf,Measure.map_map measurable_inr hg]
  rfl

private theorem map_simple_partition_eq_atomic {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) [IsFiniteMeasure μ] (q : SimpleFunc X X) :
    let _ := q.finite_range.fintype
    μ.map (fun x ↦ (⟨q x,mem_range_self x⟩ : range q)) =
      ∑ j : range q, ENNReal.ofReal (μ.real (q ⁻¹' {j.val})) • Measure.dirac j := by
  intro
  let p (x : X) : range q := ⟨q x,mem_range_self x⟩
  change μ.map p = _
  rw [Measure.map_eq_sum μ p q.measurable.subtype_mk,Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro j _
  have he : p ⁻¹' {j} = q ⁻¹' {j.val} := by ext x; simp [p,Subtype.ext_iff]
  rw [he,Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ _)]

private theorem gramFredholmDet_disjoint_simple {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (q : SimpleFunc X X) (r : SimpleFunc Y Y) (A : X → X → ℝ) (B : Y → Y → ℝ) :
    gramFredholmDet (fredholmDisjointMeasure μ ν)
      (fredholmDisjointKernel (fun x y ↦ A (q x) (q y)) (fun x y ↦ B (r x) (r y))) =
      gramFredholmDet μ (fun x y ↦ A (q x) (q y))*gramFredholmDet ν (fun x y ↦ B (r x) (r y)) := by
  classical
  let _ := q.finite_range.fintype
  let _ := r.finite_range.fintype
  let p (x : X) : range q := ⟨q x,mem_range_self x⟩
  let s (y : Y) : range r := ⟨r y,mem_range_self y⟩
  let U (i j : range q) := A i.val j.val
  let V (i j : range r) := B i.val j.val
  have mp : Measurable p := q.measurable.subtype_mk
  have ms : Measurable s := r.measurable.subtype_mk
  have hp : MeasurePreserving p μ (μ.map p) := ⟨mp,rfl⟩
  have hs : MeasurePreserving s ν (ν.map s) := ⟨ms,rfl⟩
  have hps : MeasurePreserving (Sum.map p s) (fredholmDisjointMeasure μ ν)
      (fredholmDisjointMeasure (μ.map p) (ν.map s)) := ⟨mp.sumMap ms,map_fredholmDisjointMeasure μ ν mp ms⟩
  have hfin : IsFiniteMeasure (fredholmDisjointMeasure (μ.map p) (ν.map s)) := by
    unfold fredholmDisjointMeasure
    infer_instance
  have hF : fredholmDisjointKernel (fun x y ↦ A (q x) (q y)) (fun x y ↦ B (r x) (r y)) =
        (fun x y ↦ fredholmDisjointKernel U V (Sum.map p s x) (Sum.map p s y)) := by
    funext x y
    rcases x with _ | _ <;> rcases y with _ | _ <;> rfl
  rw [hF]
  rw [gramFredholmDet_eq_of_measurePreserving hps _ (measurable_of_countable _)]
  change gramFredholmDet (fredholmDisjointMeasure (μ.map p) (ν.map s)) (fredholmDisjointKernel U V) =
    gramFredholmDet μ (fun x y ↦ U (p x) (p y))*gramFredholmDet ν (fun x y ↦ V (s x) (s y))
  rw [gramFredholmDet_eq_of_measurePreserving hp _ (measurable_of_countable _),
    gramFredholmDet_eq_of_measurePreserving hs _ (measurable_of_countable _),
    show μ.map p = _ from map_simple_partition_eq_atomic μ q,show ν.map s = _ from map_simple_partition_eq_atomic ν r]
  exact gramFredholmDet_disjoint_finiteAtomic _ _ (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) U V

/-- The determinant of a block-diagonal kernel on finite reference
measures supported on compact sets is the product of the two determinants. -/
theorem gramFredholmDet_disjoint_compact {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [T1Space X] [T1Space Y]
    [Nonempty X] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : Set X} {T : Set Y} (hS : IsCompact S) (hT : IsCompact T)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ y ∂ν, y ∈ T)
    (A : X → X → ℝ) (B : Y → Y → ℝ)
    (hA : ContinuousOn (Function.uncurry A) (S ×ˢ S)) (hB : ContinuousOn (Function.uncurry B) (T ×ˢ T)) :
    gramFredholmDet (fredholmDisjointMeasure μ ν) (fredholmDisjointKernel A B) =
      gramFredholmDet μ A * gramFredholmDet ν B := by
  classical
  obtain ⟨q,hq,hql⟩ := exists_mask_preserving_simpleFunc S univ MeasurableSet.univ
  obtain ⟨r,hr,hrl⟩ := exists_mask_preserving_simpleFunc T univ MeasurableSet.univ
  obtain ⟨a,ha⟩ := (hS.prod hS).exists_bound_of_continuousOn hA
  obtain ⟨b,hb⟩ := (hT.prod hT).exists_bound_of_continuousOn hB
  let C := max 0 (max a b)
  let M := fredholmDisjointMeasure μ ν
  have hMf : IsFiniteMeasure M := by
    dsimp only [M,fredholmDisjointMeasure]
    infer_instance
  let U : Set (X ⊕ Y) := Sum.inl '' S ∪ Sum.inr '' T
  have hUl (x : X) : Sum.inl x ∈ U ↔ x ∈ S := by simp [U]
  have hUr (y : Y) : Sum.inr y ∈ U ↔ y ∈ T := by simp [U]
  have mU : MeasurableSet U := hS.isClosed.measurableSet.inl_image.union hT.isClosed.measurableSet.inr_image
  have hU : ∀ᵐ z ∂M, z ∈ U := by
    change ∀ᵐ z ∂(μ.map Sum.inl + ν.map Sum.inr), z ∈ U
    rw [ae_add_measure_iff]
    exact ⟨(ae_map_iff measurable_inl.aemeasurable (p := fun z ↦ z ∈ U) mU).2
      (hμ.mono fun _ h ↦ (hUl _).2 h),
      (ae_map_iff measurable_inr.aemeasurable (p := fun z ↦ z ∈ U) mU).2
        (hν.mono fun _ h ↦ (hUr _).2 h)⟩
  let K (n : ℕ) := fredholmDisjointKernel (fun x y ↦ A (q n x) (q n y)) (fun x y ↦ B (r n x) (r n y))
  have mK (n : ℕ) : Measurable (Function.uncurry (K n)) := by
    let _ := (q n).finite_range.fintype
    let _ := (r n).finite_range.fintype
    let p := Sum.map (fun x ↦ (⟨q n x,mem_range_self x⟩ : range (q n)))
      (fun y ↦ (⟨r n y,mem_range_self y⟩ : range (r n)))
    have mp : Measurable p := (q n).measurable.subtype_mk.sumMap (r n).measurable.subtype_mk
    let L := fredholmDisjointKernel (fun (x y : range (q n)) ↦ A x.val y.val)
      (fun (x y : range (r n)) ↦ B x.val y.val)
    have hL : Measurable (Function.uncurry L) := measurable_of_countable _
    have he : Function.uncurry (K n) = Function.uncurry L ∘ Prod.map p p := by
      funext uv
      rcases uv with ⟨u,v⟩
      rcases u with x | x <;> rcases v with y | y <;> rfl
    exact he.symm ▸ hL.comp (mp.prodMap mp)
  have hK (n : ℕ) (u : X ⊕ Y) (hu : u ∈ U) (v : X ⊕ Y) (hv : v ∈ U) : ‖K n u v‖ ≤ C := by
    rcases u with x | x <;> rcases v with y | y
    · exact (ha (q n x,q n y) ⟨(hq n _ ((hUl _).1 hu)).1,(hq n _ ((hUl _).1 hv)).1⟩).trans
        ((le_max_left a b).trans (le_max_right 0 (max a b)))
    · exact (norm_zero (E := ℝ)).trans_le (le_max_left 0 _)
    · exact (norm_zero (E := ℝ)).trans_le (le_max_left 0 _)
    · exact (hb (r n x,r n y) ⟨(hr n _ ((hUr _).1 hu)).1,(hr n _ ((hUr _).1 hv)).1⟩).trans
        ((le_max_right a b).trans (le_max_right 0 (max a b)))
  have hL (u : X ⊕ Y) (hu : u ∈ U) (v : X ⊕ Y) (hv : v ∈ U) :
      Tendsto (fun n ↦ K n u v) atTop (𝓝 (fredholmDisjointKernel A B u v)) := by
    rcases u with x | x <;> rcases v with y | y
    · have hx := (hUl x).1 hu
      have hy := (hUl y).1 hv
      exact (hA (x,y) ⟨hx,hy⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(hql x hx).prodMk_nhds (hql y hy),Eventually.of_forall fun n ↦ ⟨(hq n x hx).1,(hq n y hy).1⟩⟩)
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · have hx := (hUr x).1 hu
      have hy := (hUr y).1 hv
      exact (hB (x,y) ⟨hx,hy⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(hrl x hx).prodMk_nhds (hrl y hy),Eventually.of_forall fun n ↦ ⟨(hr n x hx).1,(hr n y hy).1⟩⟩)
  have hD := tendsto_fredholmDet_of_rowEnvelope M K (fredholmDisjointKernel A B) (Eventually.of_forall mK)
    (g := fun _ ↦ C) (integrable_const _) (fun _ ↦ le_max_left _ _) hU (Eventually.of_forall hK) hL
  have hA' := tendsto_simpleFuncFredholmDet_of_compact μ hS hμ q (fun n x hx ↦ (hq n x hx).1) hql A hA
  have hB' := tendsto_simpleFuncFredholmDet_of_compact ν hT hν r (fun n x hx ↦ (hr n x hx).1) hrl B hB
  simp_rw [simpleFuncFredholmDet_eq_gramFredholmDet] at hA' hB'
  exact tendsto_nhds_unique hD ((hA'.mul hB').congr fun n ↦ (gramFredholmDet_disjoint_simple μ ν (q n) (r n) A B).symm)

private theorem measurableEmbedding_fredholm_inl {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
  ⟨Sum.inl_injective,measurable_inl,fun _ hs ↦ hs.inl_image⟩

private theorem measurableEmbedding_fredholm_inr {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] :
    MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
  ⟨Sum.inr_injective,measurable_inr,fun _ hs ↦ hs.inr_image⟩

private theorem restrict_fredholmDisjointMeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {P : Set X} {Q : Set Y}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) :
    (fredholmDisjointMeasure μ ν).restrict (Sum.inl '' P ∪ Sum.inr '' Q) =
      fredholmDisjointMeasure (μ.restrict P) (ν.restrict Q) := by
  have hL : Sum.inl ⁻¹' (Sum.inl '' P ∪ Sum.inr '' Q) = P := by ext x; simp
  have hR : Sum.inr ⁻¹' (Sum.inl '' P ∪ Sum.inr '' Q) = Q := by ext x; simp
  rw [fredholmDisjointMeasure,Measure.restrict_add,
    Measure.restrict_map measurable_inl (hP.inl_image.union hQ.inr_image),
    Measure.restrict_map measurable_inr (hP.inl_image.union hQ.inr_image),hL,hR,fredholmDisjointMeasure]

theorem measurable_fredholmDisjointKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X] [Nonempty Y]
    {A : X → X → ℝ} {B : Y → Y → ℝ} (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B)) :
    Measurable (Function.uncurry (fredholmDisjointKernel A B)) := by
  classical
  let l : X ⊕ Y → X := Sum.elim id (fun _ ↦ Classical.choice inferInstance)
  let r : X ⊕ Y → Y := Sum.elim (fun _ ↦ Classical.choice inferInstance) id
  have ml : Measurable l := measurable_id.sumElim measurable_const
  have mr : Measurable r := measurable_const.sumElim measurable_id
  let P : Set ((X ⊕ Y) × (X ⊕ Y)) := range Sum.inl ×ˢ range Sum.inl
  let Q : Set ((X ⊕ Y) × (X ⊕ Y)) := range Sum.inr ×ˢ range Sum.inr
  have mP : MeasurableSet P := measurableSet_range_inl.prod measurableSet_range_inl
  have mQ : MeasurableSet Q := measurableSet_range_inr.prod measurableSet_range_inr
  have h : Function.uncurry (fredholmDisjointKernel A B) =
      P.indicator (Function.uncurry A ∘ Prod.map l l) + Q.indicator (Function.uncurry B ∘ Prod.map r r) := by
    funext p
    rcases p with ⟨x,y⟩
    rcases x with x | x <;> rcases y with y | y <;>
      simp [fredholmDisjointKernel,P,Q,l,r,Function.comp_def]
  rw [h]
  exact ((hA.comp (ml.prodMap ml)).indicator mP).add ((hB.comp (mr.prodMap mr)).indicator mQ)

/-- The block-diagonal factorization extends along compact exhaustions
when both kernels have integrable row envelopes on their supports. -/
theorem gramFredholmDet_disjoint_of_exhaustion {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [T1Space X] [T1Space Y]
    [Nonempty X] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {S : Set X} {T : Set Y} (mS : MeasurableSet S) (mT : MeasurableSet T)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ y ∂ν, y ∈ T)
    (P : ℕ → Set X) (Q : ℕ → Set Y) (hP : ∀ n, IsCompact (P n)) (hQ : ∀ n, IsCompact (Q n))
    (hPl : ∀ x ∈ S, ∀ᶠ n in atTop, x ∈ P n) (hQl : ∀ y ∈ T, ∀ᶠ n in atTop, y ∈ Q n)
    (A : X → X → ℝ) (B : Y → Y → ℝ)
    (mA : Measurable (Function.uncurry A)) (mB : Measurable (Function.uncurry B))
    (hA : ∀ n, ContinuousOn (Function.uncurry A) (P n ×ˢ P n))
    (hB : ∀ n, ContinuousOn (Function.uncurry B) (Q n ×ˢ Q n))
    {g : X → ℝ} {h : Y → ℝ} (ig : Integrable g μ) (ih : Integrable h ν)
    (g₀ : ∀ x, 0 ≤ g x) (h₀ : ∀ y, 0 ≤ h y)
    (hg : ∀ x ∈ S, ∀ y ∈ S, ‖A x y‖ ≤ g x) (hh : ∀ x ∈ T, ∀ y ∈ T, ‖B x y‖ ≤ h x) :
    gramFredholmDet (fredholmDisjointMeasure μ ν) (fredholmDisjointKernel A B) =
      gramFredholmDet μ A * gramFredholmDet ν B := by
  let M := fredholmDisjointMeasure μ ν
  have embL : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) := measurableEmbedding_fredholm_inl
  have embR : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) := measurableEmbedding_fredholm_inr
  have : SigmaFinite (μ.map (Sum.inl : X → X ⊕ Y)) := embL.sigmaFinite_map
  have : SigmaFinite (ν.map (Sum.inr : Y → X ⊕ Y)) := embR.sigmaFinite_map
  have : SigmaFinite M := by dsimp only [M,fredholmDisjointMeasure]; infer_instance
  let G : X ⊕ Y → ℝ := Sum.elim g h
  have hGM : Integrable G M :=
    (embL.integrable_map_iff.2 (show Integrable (G ∘ Sum.inl) μ from ig)).add_measure
      (embR.integrable_map_iff.2 (show Integrable (G ∘ Sum.inr) ν from ih))
  let U : Set (X ⊕ Y) := Sum.inl '' S ∪ Sum.inr '' T
  let W (n : ℕ) : Set (X ⊕ Y) := Sum.inl '' P n ∪ Sum.inr '' Q n
  have mW (n : ℕ) : MeasurableSet (W n) :=
    (hP n).isClosed.measurableSet.inl_image.union (hQ n).isClosed.measurableSet.inr_image
  have mU : MeasurableSet U := mS.inl_image.union mT.inr_image
  have hUl (x : X) : Sum.inl x ∈ U ↔ x ∈ S := by simp [U]
  have hUr (y : Y) : Sum.inr y ∈ U ↔ y ∈ T := by simp [U]
  have hU : ∀ᵐ z ∂M, z ∈ U := by
    change ∀ᵐ z ∂(μ.map Sum.inl + ν.map Sum.inr), z ∈ U
    rw [ae_add_measure_iff]
    exact ⟨(ae_map_iff measurable_inl.aemeasurable (p := fun z ↦ z ∈ U) mU).2
      (hμ.mono fun _ hx ↦ (hUl _).2 hx),
      (ae_map_iff measurable_inr.aemeasurable (p := fun z ↦ z ∈ U) mU).2
        (hν.mono fun _ hy ↦ (hUr _).2 hy)⟩
  have eW (z : X ⊕ Y) (hz : z ∈ U) : ∀ᶠ n in atTop, z ∈ W n ↔ z ∈ univ := by
    rcases z with x | y
    · simpa [W] using hPl x ((hUl _).1 hz)
    · simpa [W] using hQl y ((hUr _).1 hz)
  have hG (u : X ⊕ Y) (hu : u ∈ U) (v : X ⊕ Y) (hv : v ∈ U) : ‖fredholmDisjointKernel A B u v‖ ≤ G u := by
    rcases u with x | x <;> rcases v with y | y
    · exact hg x ((hUl _).1 hu) y ((hUl _).1 hv)
    · exact (norm_zero (E := ℝ)).trans_le (g₀ _)
    · exact (norm_zero (E := ℝ)).trans_le (h₀ _)
    · exact hh x ((hUr _).1 hu) y ((hUr _).1 hv)
  have hD := tendsto_fredholmDet_restrict_of_eventually_mem_iff M (fredholmDisjointKernel A B)
    (measurable_fredholmDisjointKernel mA mB) hGM (fun z ↦ Sum.recOn z g₀ h₀) hU hG W mW
    univ MeasurableSet.univ eW
  have hA' := tendsto_fredholmDet_restrict_of_eventually_mem_iff μ A mA ig g₀ hμ hg P
    (fun n ↦ (hP n).isClosed.measurableSet) univ MeasurableSet.univ
    (fun x hx ↦ (hPl x hx).mono fun _ hn ↦ iff_of_true hn (mem_univ _))
  have hB' := tendsto_fredholmDet_restrict_of_eventually_mem_iff ν B mB ih h₀ hν hh Q
    (fun n ↦ (hQ n).isClosed.measurableSet) univ MeasurableSet.univ
    (fun y hy ↦ (hQl y hy).mono fun _ hn ↦ iff_of_true hn (mem_univ _))
  simp only [Measure.restrict_univ] at hD hA' hB'
  refine tendsto_nhds_unique hD ((hA'.mul hB').congr fun n ↦ ?_)
  have : IsFiniteMeasure (μ.restrict (P n)) := isFiniteMeasure_restrict.mpr (hP n).measure_lt_top.ne
  have : IsFiniteMeasure (ν.restrict (Q n)) := isFiniteMeasure_restrict.mpr (hQ n).measure_lt_top.ne
  change _ = gramFredholmDet ((fredholmDisjointMeasure μ ν).restrict (Sum.inl '' P n ∪ Sum.inr '' Q n)) _
  rw [restrict_fredholmDisjointMeasure μ ν (hP n).isClosed.measurableSet (hQ n).isClosed.measurableSet]
  exact (gramFredholmDet_disjoint_compact (μ.restrict (P n)) (ν.restrict (Q n)) (hP n) (hQ n)
    (ae_restrict_mem (hP n).isClosed.measurableSet) (ae_restrict_mem (hQ n).isClosed.measurableSet)
    A B (hA n) (hB n)).symm

end HalfSpaceKPZ.Polymer
