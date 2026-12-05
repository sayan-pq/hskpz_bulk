module

public import HalfSpaceKPZ.Polymer.AiryBridgeKernelComparison
import HalfSpaceKPZ.Probability.BrownianHardRankedProbeKernel

/-! # The hybrid preserves the upper marginal across a missing edge -/

noncomputable section
public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators

namespace HalfSpaceKPZ.Polymer

/-- The observed ranks on every slab, restricted to the prescribed time window. -/
@[expose] def airyBridgeTopReadout {n m k : ℕ} (hk : k ≤ n+1) (T : ℝ≥0)
    (p : AiryBridgeSlabs n m) : Fin m → Fin k → C(Iic T,ℝ) :=
  fun r i ↦ (p r (Fin.castLE hk i)).restrict (Iic T)

theorem measurable_airyBridgeTopReadout {n m k : ℕ} (hk : k ≤ n+1) (T : ℝ≥0) :
    Measurable (airyBridgeTopReadout (m := m) hk T) := by
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  exact Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp
      ((measurable_pi_apply (Fin.castLE hk i)).comp (measurable_pi_apply r))

private theorem map_airyBridgeReferenceKernel_uncurry (n m : ℕ) (σ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (z : AiryBridgeExterior n m) :
    (airyBridgeReferenceKernel n m σ hT z).map
      (MeasurableEquiv.curry (Fin m) (Fin (n+1)) C(ℝ≥0,ℝ)).symm =
        Measure.pi (fun p : Fin m × Fin (n+1) ↦
          scaledBrownianBridgeReferenceMeasure σ T (z.1 p.1.castSucc p.2) (z.1 p.1.succ p.2)) := by
  let e := MeasurableEquiv.curry (Fin m) (Fin (n+1)) C(ℝ≥0,ℝ)
  rw [airyBridgeReferenceKernel_apply_pi]
  simp_rw [brownianBridgeFamilyReferenceKernel_apply_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have he : e.symm ⁻¹' (univ.pi s) = univ.pi (fun r ↦ univ.pi (fun i ↦ s (r,i))) := by
    ext p
    simp only [mem_preimage,mem_univ_pi]
    exact Prod.forall
  rw [he,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Finset.prod_product',Finset.univ_product_univ]

private abbrev slabBlockIndex {n m d : ℕ} (r : Fin m) (e : Fin d ↪o Fin (n+1)) (i : Fin d) :
    Fin m × Fin (n+1) := (r,e i)

private def slabBlockSplit {n m d : ℕ} (r : Fin m) (e : Fin d ↪o Fin (n+1)) :
    AiryBridgeSlabs n m ≃ᵐ (BrownianBridgeFamily d ×
      ({a : Fin m × Fin (n+1) // a ∉ range (slabBlockIndex r e)} → C(ℝ≥0,ℝ))) := by
  classical
  let I := Fin m × Fin (n+1)
  let V := C(ℝ≥0,ℝ)
  let inc := slabBlockIndex r e
  let U := range inc
  let u := Equiv.ofInjective inc (fun _ _ h ↦ e.injective (congrArg Prod.snd h))
  let f := MeasurableEquiv.piCongrLeft (fun _ : U ↦ V) u
  exact ((MeasurableEquiv.curry (Fin m) (Fin (n+1)) V).symm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ V) (fun j ↦ j ∈ U))).trans
    (f.symm.prodCongr (.refl _))

private theorem slabBlockSplit_fst {n m d : ℕ} (r : Fin m) (e : Fin d ↪o Fin (n+1))
    (g : AiryBridgeSlabs n m) (j : Fin d) : (slabBlockSplit r e g).1 j = g r (e j) := rfl

private theorem slabBlockSplit_snd {n m d : ℕ} (r : Fin m) (e : Fin d ↪o Fin (n+1))
    (g : AiryBridgeSlabs n m) (a : {a : Fin m × Fin (n+1) // a ∉ range (slabBlockIndex r e)}) :
    (slabBlockSplit r e g).2 a = g a.val.1 a.val.2 := rfl

private theorem map_airyBridgeReferenceKernel_slabBlockSplit {n m d l u : ℕ}
    {T : ℝ≥0} (hT : 0 < T) (σ : ℝ) (z : AiryBridgeExterior n m)
    (r : Fin m) (e : Fin d ↪o Fin (n+1)) (lower : BrownianBridgeFamily l)
    (upper : BrownianBridgeFamily u) :
    let p : BrownianBridgeBandParameters d l u :=
      (z.1 r.castSucc ∘ e,z.1 r.succ ∘ e,lower,upper)
    let μ (j : Fin m × Fin (n+1)) := scaledBrownianBridgeReferenceMeasure σ T
      (z.1 j.1.castSucc j.2) (z.1 j.1.succ j.2)
    (airyBridgeReferenceKernel n m σ hT z).map (slabBlockSplit r e) =
      (brownianBridgeFamilyReferenceKernel σ hT p).prod
        (Measure.pi fun j : {a : Fin m × Fin (n+1) // a ∉ range (slabBlockIndex r e)} ↦ μ j) := by
  classical
  intro p μ
  let I := Fin m × Fin (n+1)
  let V := C(ℝ≥0,ℝ)
  let inc := slabBlockIndex r e
  let U := range inc
  let : Fintype U := Subtype.fintype (fun j ↦ j ∈ U)
  let e' := Equiv.ofInjective inc (fun _ _ h ↦ e.injective (congrArg Prod.snd h))
  let f := MeasurableEquiv.piCongrLeft (fun _ : U ↦ V) e'
  let E₀ := (MeasurableEquiv.curry (Fin m) (Fin (n+1)) V).symm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ V) (fun j ↦ j ∈ U))
  let R := airyBridgeReferenceKernel n m σ hT z
  let R₁ := brownianBridgeFamilyReferenceKernel σ hT p
  let R₂ := Measure.pi
    (fun j : {a : Fin m × Fin (n+1) // a ∉ range (slabBlockIndex r e)} ↦ μ j)
  have h₀ : R.map E₀ = (Measure.pi fun j : U ↦ μ j).prod R₂ := by
    change R.map ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ V) (fun j ↦ j ∈ U)) ∘
      (MeasurableEquiv.curry (Fin m) (Fin (n+1)) V).symm) = _
    rw [← Measure.map_map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ V) (fun j ↦ j ∈ U)).measurable
      (MeasurableEquiv.curry (Fin m) (Fin (n+1)) V).symm.measurable,
      map_airyBridgeReferenceKernel_uncurry]
    exact (measurePreserving_piEquivPiSubtypeProd μ (fun j ↦ j ∈ U)).map_eq
  have h₁ : R₁.map f = Measure.pi (fun j : U ↦ μ j) := by
    change (brownianBridgeFamilyReferenceKernel _ hT p).map f = _
    rw [brownianBridgeFamilyReferenceKernel_apply_pi]
    exact Measure.pi_map_piCongrLeft e' (fun j : U ↦ μ j)
  change R.map (Prod.map f.symm id ∘ E₀) = R₁.prod R₂
  rw [← Measure.map_map (f.symm.measurable.prodMap measurable_id) E₀.measurable,h₀,← h₁,
    ← Measure.map_prod_map _ _ f.symm.measurable measurable_id,Measure.map_id,
    Measure.map_map f.symm.measurable f.measurable]
  simp

private theorem gapAtCut_eq {n : ℕ} (a : Fin n) (c : Fin (n+1))
    (hU : ¬ a.succ < c) (hL : ¬ c ≤ a.castSucc) : a.succ = c := by
  apply Fin.ext
  change a.val+1 = c.val
  exact le_antisymm (Nat.succ_le_of_lt (lt_of_not_ge hL : a.val < c.val)) (le_of_not_gt hU)

/-- A consecutive component in a single slab has the law of its pinned
bridges conditioned on mutual order alone. Edges outside the component
are integrated out. -/
theorem map_airyCloseBridgeKernel_component_eq_ordered {n m d : ℕ}
    {T : ℝ≥0} (hT : 0 < T) (δ : ℝ) (z : AiryBridgeExterior n m)
    (r : Fin m) (e : Fin (d+1) ↪o Fin (n+1))
    (hAdj : ∀ j : Fin d, ∃ a : Fin n, e j.castSucc = a.castSucc ∧ e j.succ = a.succ ∧
      airyBridgeCloseEdge δ z.1 r a)
    (hSep : ∀ a : Fin n, airyBridgeCloseEdge δ z.1 r a →
      (a.castSucc ∈ range e ↔ a.succ ∈ range e))
    (hClose : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeCloseEvent n m T δ) ≠ 0) :
    (airyCloseBridgeKernel n m hT δ z).map (fun f j ↦ f r (e j)) =
      brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT
        ((z.1 r.castSucc ∘ e,z.1 r.succ ∘ e,Fin.elim0,Fin.elim0) :
          BrownianBridgeBandParameters (d+1) 0 0) := by
  classical
  let I := Fin m × Fin (n+1)
  let V := C(ℝ≥0,ℝ)
  let inc := slabBlockIndex r e
  let U := range inc
  let E := slabBlockSplit r e
  let μ (j : I) := scaledBrownianBridgeReferenceMeasure (Real.sqrt 2) T
    (z.1 j.1.castSucc j.2) (z.1 j.1.succ j.2)
  let p : BrownianBridgeBandParameters (d+1) 0 0 :=
    (z.1 r.castSucc ∘ e,z.1 r.succ ∘ e,Fin.elim0,Fin.elim0)
  let R := airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
  let R₁ := brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hT p
  let R₂ := Measure.pi (fun j : {a : I // ¬ a ∈ U} ↦ μ j)
  have hR : R.map E = R₁.prod R₂ :=
    map_airyBridgeReferenceKernel_slabBlockSplit hT (Real.sqrt 2) z r e Fin.elim0 Fin.elim0
  let A : Set (BrownianBridgeFamily (d+1)) := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
  have hOutside (s : Fin m) (a : Fin n) (h : airyBridgeCloseEdge δ z.1 s a) :
      ¬ (s,a.castSucc) ∈ U ↔ ¬ (s,a.succ) ∈ U := by
    by_cases hs : s = r
    · subst s
      have hr (i : Fin (n+1)) : (r,i) ∈ U ↔ i ∈ range e := by
        change (∃ j : Fin (d+1), (r,e j) = (r,i)) ↔ ∃ j : Fin (d+1), e j = i
        simp
      rw [hr,hr,hSep a h]
    · have hNo (i : Fin (n+1)) : ¬ (s,i) ∈ U := fun ⟨_,heq⟩ ↦ hs (congrArg Prod.fst heq).symm
      exact iff_of_true (hNo _) (hNo _)
  let B : Set ({a : I // ¬ a ∈ U} → V) := {y | ∀ s a (h : airyBridgeCloseEdge δ z.1 s a)
      (hout : ¬ (s,a.castSucc) ∈ U), ∀ t ≤ T,
      y ⟨(s,a.succ),(hOutside s a h).mp hout⟩ t < y ⟨(s,a.castSucc),hout⟩ t}
  have hE₁ (g : AiryBridgeSlabs n m) (j : Fin (d+1)) : (E g).1 j = g r (e j) :=
    slabBlockSplit_fst r e g j
  have hE₂ (g : AiryBridgeSlabs n m) (s : Fin m) (j : Fin (n+1)) (hout : ¬ (s,j) ∈ U) :
      (E g).2 ⟨(s,j),hout⟩ = g s j := slabBlockSplit_snd r e g _
  have hAB : Prod.mk z ⁻¹' airyBridgeCloseEvent n m T δ = E ⁻¹' (A ×ˢ B) := by
    ext g
    change airyBridgeCloseOrder T δ z.1 g ↔ (E g).1 ∈ A ∧ (E g).2 ∈ B
    constructor
    · intro h
      refine ⟨⟨fun i j hij t ht ↦ ?_,fun _ k ↦ k.elim0,fun _ k ↦ k.elim0⟩,?_⟩
      · have hOrd : StrictAnti (fun j ↦ (E g).1 j t) := Fin.strictAnti_iff_succ_lt.mpr fun j ↦ by
          obtain ⟨a,h₀,h₁,ha⟩ := hAdj j
          simpa only [hE₁,h₀,h₁] using h r a ha t ht
        exact hOrd hij
      · intro s a hs hout t ht
        exact h s a hs t ht
    · rintro ⟨hA,hB⟩ s a h t ht
      by_cases hout : ¬ (s,a.castSucc) ∈ U
      · simpa only [hE₂] using hB s a h hout t ht
      · obtain ⟨i,hi⟩ := not_not.mp hout
        obtain ⟨j,hj⟩ := not_not.mp (fun h' ↦ hout ((hOutside s a h).mpr h'))
        have h₀ : e i = a.castSucc := congrArg Prod.snd hi
        have h₁ : e j = a.succ := congrArg Prod.snd hj
        have hij : i < j := e.lt_iff_lt.mp (h₀.symm ▸ h₁.symm ▸ Fin.castSucc_lt_succ)
        have hr : r = s := congrArg Prod.fst hi
        simpa only [hE₁,h₀,h₁,hr] using hA.1 i j hij t ht
  have mA : MeasurableSet A := measurableSet_brownianBridgeBandEvent T _ _
  have mAB : MeasurableSet (A ×ˢ B) := E.measurableSet_preimage.mp (hAB ▸
    measurable_prodMk_left (measurableSet_airyBridgeCloseEvent n m T δ))
  have hNe : (E ⁻¹' (A ×ˢ B)).Nonempty := by
    rw [← ne_empty_iff_nonempty,← hAB]
    intro hc
    exact hClose (by rw [hc,measure_empty])
  obtain ⟨g,hg⟩ := hNe
  have mB : MeasurableSet B := by
    have hx : (E g).1 ∈ A := (show E g ∈ A ×ˢ B from hg).1
    simpa [hx] using measurable_prodMk_left (x := (E g).1) mAB
  have hMass : R₁ A*R₂ B ≠ 0 := by
    rw [hAB,← Measure.map_apply E.measurable mAB,hR,Measure.prod_prod] at hClose
    exact hClose
  rw [airyCloseBridgeKernel_apply hT δ z hClose,hAB]
  change (R[|E ⁻¹' (A ×ˢ B)]).map (id ∘ Prod.fst ∘ E) = brownianAvoidingBridgeFamilyKernel _ _ p
  rw [map_cond_prod_readout E E.measurable hR mA mB (right_ne_zero_of_mul hMass) id measurable_id,
    Measure.map_id,
    brownianAvoidingBridgeFamilyKernel_eq_cond_reference _ hT p (left_ne_zero_of_mul hMass).bot_lt]

/-- Given the pins and wall, the lower block on a hybrid slab has the
avoidance kernel with the actual lower Airy line as its wall. -/
theorem map_airyHybridBridgeKernel_lower_eq_avoiding {n m d : ℕ}
    {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (z : AiryBridgeExterior n m) (r : Fin m) (e : Fin (d+1) ↪o Fin (n+1))
    (hRange : ∀ i : Fin (n+1), i ∈ range e ↔ cut z r ≤ i)
    (hAdj : ∀ j : Fin d, ∃ a : Fin n, e j.castSucc = a.castSucc ∧ e j.succ = a.succ)
    (hLast : e (Fin.last d) = Fin.last n)
    (hHybrid : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut) ≠ 0) :
    (airyHybridBridgeKernel hT δ mc z).map (fun f j ↦ f r (e j)) =
      brownianAvoidingBridgeFamilyKernel (Real.sqrt 2) hT
        ((z.1 r.castSucc ∘ e,z.1 r.succ ∘ e,fun _ ↦ z.2 r,Fin.elim0) :
          BrownianBridgeBandParameters (d+1) 1 0) := by
  classical
  let I := Fin m × Fin (n+1)
  let V := C(ℝ≥0,ℝ)
  let U := range (slabBlockIndex r e)
  let E := slabBlockSplit r e
  let μ (j : I) := scaledBrownianBridgeReferenceMeasure (Real.sqrt 2) T
    (z.1 j.1.castSucc j.2) (z.1 j.1.succ j.2)
  let p : BrownianBridgeBandParameters (d+1) 1 0 :=
    (z.1 r.castSucc ∘ e,z.1 r.succ ∘ e,fun _ ↦ z.2 r,Fin.elim0)
  let R := airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
  let R₁ := brownianBridgeFamilyReferenceKernel (Real.sqrt 2) hT p
  let R₂ := Measure.pi (fun j : {a : I // a ∉ U} ↦ μ j)
  have hR : R.map E = R₁.prod R₂ :=
    map_airyBridgeReferenceKernel_slabBlockSplit hT (Real.sqrt 2) z r e _ _
  have hOutside (s : Fin m) (i : Fin (n+1)) (h : s ≠ r ∨ i < cut z s) : (s,i) ∉ U := by
    rintro ⟨j,hj⟩
    have h₁ : r = s := congrArg Prod.fst hj
    have h₂ : e j = i := congrArg Prod.snd hj
    rcases h with h | h
    · exact h h₁.symm
    · subst s
      exact h.not_ge ((hRange i).mp ⟨j,h₂⟩)
  let A : Set (BrownianBridgeFamily (d+1)) := brownianBridgeBandEvent T p.2.2.1 p.2.2.2
  let B : Set ({a : I // a ∉ U} → V) :=
    {y | (∀ (s : Fin m) (a : Fin n) (h : a.succ < cut z s), airyBridgeCloseEdge δ z.1 s a →
        ∀ t ≤ T, y ⟨(s,a.succ),hOutside s a.succ (.inr h)⟩ t <
          y ⟨(s,a.castSucc),hOutside s a.castSucc (.inr (Fin.castSucc_lt_succ.trans h))⟩ t) ∧
      (∀ (s : Fin m) (a : Fin n) (hs : s ≠ r), cut z s ≤ a.castSucc →
        ∀ t ≤ T, y ⟨(s,a.succ),hOutside s a.succ (.inl hs)⟩ t <
          y ⟨(s,a.castSucc),hOutside s a.castSucc (.inl hs)⟩ t) ∧
      ∀ (s : Fin m) (hs : s ≠ r) t, t ≤ T →
        z.2 s t < y ⟨(s,Fin.last n),hOutside s (Fin.last n) (.inl hs)⟩ t}
  have hE₁ (g : AiryBridgeSlabs n m) (j : Fin (d+1)) : (E g).1 j = g r (e j) :=
    slabBlockSplit_fst r e g j
  have hE₂ (g : AiryBridgeSlabs n m) (s : Fin m) (j : Fin (n+1)) (hout : (s,j) ∉ U) :
      (E g).2 ⟨(s,j),hout⟩ = g s j := slabBlockSplit_snd r e g _
  have hAB : Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut = E ⁻¹' (A ×ˢ B) := by
    ext g
    change airyBridgeHybridOrder T δ z.1 (cut z) z.2 g ↔ (E g).1 ∈ A ∧ (E g).2 ∈ B
    constructor
    · intro h
      have hOrd (t : ℝ≥0) (ht : t ≤ T) : StrictAnti (fun j ↦ (E g).1 j t) :=
        Fin.strictAnti_iff_succ_lt.mpr fun j ↦ by
          obtain ⟨a,h₀,h₁⟩ := hAdj j
          have ha : cut z r ≤ a.castSucc := (hRange _).mp ⟨j.castSucc,h₀⟩
          simpa only [hE₁,h₀,h₁] using h.2.1 r a ha t ht
      refine ⟨⟨fun i j hij t ht ↦ hOrd t ht hij,fun i _ t ht ↦ ?_,fun _ j ↦ j.elim0⟩,
        ⟨fun s a ha hc t ht ↦ by simpa only [hE₂] using h.1 s a ha hc t ht,
          fun s a _ ha t ht ↦ by simpa only [hE₂] using h.2.1 s a ha t ht,
          fun s _ t ht ↦ by simpa only [hE₂] using h.2.2 s t ht⟩⟩
      have hBot : z.2 r t < (E g).1 (Fin.last d) t := by
        simpa only [hE₁,hLast] using h.2.2 r t ht
      exact hBot.trans_le ((hOrd t ht).antitone (Fin.le_last i))
    · rintro ⟨hA,hB⟩
      refine ⟨fun s a ha hc t ht ↦ by simpa only [hE₂] using hB.1 s a ha hc t ht, ?_, ?_⟩
      · intro s a ha t ht
        by_cases hs : s = r
        · subst s
          obtain ⟨i,hi⟩ := (hRange _).mpr ha
          obtain ⟨j,hj⟩ := (hRange _).mpr (ha.trans (Fin.castSucc_le_succ a))
          have hij : i < j := e.lt_iff_lt.mp (hi.symm ▸ hj.symm ▸ Fin.castSucc_lt_succ)
          simpa only [hE₁,hi,hj] using hA.1 i j hij t ht
        · simpa only [hE₂] using hB.2.1 s a hs ha t ht
      · intro s t ht
        by_cases hs : s = r
        · subst s
          simpa only [hE₁,hLast] using hA.2.1 (Fin.last d) (0 : Fin 1) t ht
        · simpa only [hE₂] using hB.2.2 s hs t ht
  have mA : MeasurableSet A := measurableSet_brownianBridgeBandEvent T _ _
  have mAB : MeasurableSet (A ×ˢ B) := E.measurableSet_preimage.mp (hAB ▸
    measurable_prodMk_left (measurableSet_airyBridgeHybridEvent T δ mc))
  have hNe : (E ⁻¹' (A ×ˢ B)).Nonempty := by
    rw [← ne_empty_iff_nonempty,← hAB]
    intro hc
    exact hHybrid (by rw [hc,measure_empty])
  obtain ⟨g,hg⟩ := hNe
  have mB : MeasurableSet B := by
    have hx : (E g).1 ∈ A := (show E g ∈ A ×ˢ B from hg).1
    simpa [hx] using measurable_prodMk_left (x := (E g).1) mAB
  have hMass : R₁ A*R₂ B ≠ 0 := by
    rw [hAB,← Measure.map_apply E.measurable mAB,hR,Measure.prod_prod] at hHybrid
    exact hHybrid
  rw [airyHybridBridgeKernel_apply hT δ mc z hHybrid,hAB]
  change (R[|E ⁻¹' (A ×ˢ B)]).map (id ∘ Prod.fst ∘ E) = brownianAvoidingBridgeFamilyKernel _ _ p
  rw [map_cond_prod_readout E E.measurable hR mA mB (right_ne_zero_of_mul hMass) id measurable_id,
    Measure.map_id,
    brownianAvoidingBridgeFamilyKernel_eq_cond_reference _ hT p (left_ne_zero_of_mul hMass).bot_lt]

/-- Read each slab's bridges above its selected cut. -/
@[expose] def airyBridgeUpperReadout {n m : ℕ} (cut : Fin m → Fin (n+1))
    (p : AiryBridgeSlabs n m) (r : Fin m) (i : Fin (cut r).val) : C(ℝ≥0,ℝ) :=
  p r (Fin.castLE (Nat.le_of_lt (cut r).isLt) i)

theorem measurable_airyBridgeUpperReadout {n m : ℕ} (cut : Fin m → Fin (n+1)) :
    Measurable (airyBridgeUpperReadout cut) :=
  Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦
    (measurable_pi_apply (Fin.castLE (Nat.le_of_lt (cut r).isLt) i)).comp (measurable_pi_apply r)

/-- Given the pins and wall, replacing the lower slabs at cuts that avoid
close edges leaves the entire upper bridge law identical on each slab. -/
theorem map_airyHybridBridgeKernel_upper_eq_close {n m : ℕ}
    {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (z : AiryBridgeExterior n m)
    (hCut : ∀ (r : Fin m) (i : Fin n), i.succ = cut z r → ¬ airyBridgeCloseEdge δ z.1 r i)
    (hClose : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeCloseEvent n m T δ) ≠ 0)
    (hHybrid : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut) ≠ 0) :
    (airyHybridBridgeKernel hT δ mc z).map (airyBridgeUpperReadout (cut z)) =
      (airyCloseBridgeKernel n m hT δ z).map (airyBridgeUpperReadout (cut z)) := by
  classical
  let I := Fin m × Fin (n+1)
  let V := C(ℝ≥0,ℝ)
  let U (a : I) := a.2 < cut z a.1
  let e := (MeasurableEquiv.curry (Fin m) (Fin (n+1)) V).symm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ V) U)
  change MeasurableEquiv (AiryBridgeSlabs n m) ((Subtype U → V) × ({i : I // ¬ U i} → V)) at e
  let μ (p : I) := scaledBrownianBridgeReferenceMeasure (Real.sqrt 2) T (z.1 p.1.castSucc p.2) (z.1 p.1.succ p.2)
  let R := airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
  have he : R.map e = (Measure.pi fun i : Subtype U ↦ μ i).prod
      (Measure.pi fun i : {i : I // ¬ U i} ↦ μ i) := by
    change R.map ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ V) U) ∘
      (MeasurableEquiv.curry (Fin m) (Fin (n+1)) V).symm) = _
    rw [← Measure.map_map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I ↦ V) U).measurable
      (MeasurableEquiv.curry (Fin m) (Fin (n+1)) V).symm.measurable,
      map_airyBridgeReferenceKernel_uncurry]
    exact (measurePreserving_piEquivPiSubtypeProd μ U).map_eq
  have hUp (r : Fin m) (i : Fin n) (h : i.succ < cut z r) : i.castSucc < cut z r :=
    Fin.castSucc_lt_succ.trans h
  have hDown (r : Fin m) (i : Fin n) (h : cut z r ≤ i.castSucc) : cut z r ≤ i.succ :=
    h.trans (Fin.castSucc_le_succ i)
  let S : Set (Subtype U → V) := {p | ∀ (r : Fin m) (i : Fin n) (h : i.succ < cut z r),
    airyBridgeCloseEdge δ z.1 r i → ∀ s ≤ T, p ⟨(r,i.succ),h⟩ s < p ⟨(r,i.castSucc),hUp r i h⟩ s}
  let B : Set ({i : I // ¬ U i} → V) := {p | ∀ (r : Fin m) (i : Fin n) (h : cut z r ≤ i.castSucc),
    airyBridgeCloseEdge δ z.1 r i → ∀ s ≤ T,
      p ⟨(r,i.succ),(hDown r i h).not_gt⟩ s < p ⟨(r,i.castSucc),h.not_gt⟩ s}
  let D : Set ({i : I // ¬ U i} → V) := {p | (∀ (r : Fin m) (i : Fin n) (h : cut z r ≤ i.castSucc),
    ∀ s ≤ T, p ⟨(r,i.succ),(hDown r i h).not_gt⟩ s < p ⟨(r,i.castSucc),h.not_gt⟩ s) ∧
      ∀ r s, s ≤ T → z.2 r s < p ⟨(r,Fin.last n),(Fin.le_last _).not_gt⟩ s}
  have hE₁ (p : AiryBridgeSlabs n m) (r : Fin m) (i : Fin (n+1)) (h : i < cut z r) :
      (e p).1 ⟨(r,i),h⟩ = p r i := rfl
  have hE₂ (p : AiryBridgeSlabs n m) (r : Fin m) (i : Fin (n+1)) (h : ¬ i < cut z r) :
      (e p).2 ⟨(r,i),h⟩ = p r i := rfl
  have heD : Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut = e ⁻¹' (S ×ˢ D) := by
    ext p
    change airyBridgeHybridOrder T δ z.1 (cut z) z.2 p ↔ (e p).1 ∈ S ∧ (e p).2 ∈ D
    simp only [S,D,airyBridgeHybridOrder,mem_ofPred_eq,hE₁,hE₂]
  have heB : Prod.mk z ⁻¹' airyBridgeCloseEvent n m T δ = e ⁻¹' (S ×ˢ B) := by
    ext p
    change airyBridgeCloseOrder T δ z.1 p ↔ (e p).1 ∈ S ∧ (e p).2 ∈ B
    simp only [S,B,airyBridgeCloseOrder,mem_ofPred_eq,hE₁,hE₂]
    refine ⟨fun h ↦ ⟨fun r i _ ↦ h r i,fun r i _ ↦ h r i⟩,?_⟩
    rintro ⟨h₁,h₂⟩ r i hc
    by_cases hu : i.succ < cut z r
    · exact h₁ r i hu hc
    · by_cases hl : cut z r ≤ i.castSucc
      · exact h₂ r i hl hc
      · exact (hCut r i (gapAtCut_eq _ _ hu hl) hc).elim
  have mDProd : MeasurableSet (S ×ˢ D) := by
    apply e.measurableSet_preimage.mp
    rw [← heD]
    exact measurable_prodMk_left (measurableSet_airyBridgeHybridEvent T δ mc)
  have mBProd : MeasurableSet (S ×ˢ B) := by
    apply e.measurableSet_preimage.mp
    rw [← heB]
    exact measurable_prodMk_left (measurableSet_airyBridgeCloseEvent n m T δ)
  have hnClose : (e ⁻¹' (S ×ˢ B)).Nonempty := by
    rw [← heB,← ne_empty_iff_nonempty]
    intro he
    exact hClose (by rw [he,measure_empty])
  have hnB : B.Nonempty := by
    obtain ⟨p,hp⟩ := hnClose
    exact ⟨(e p).2,(show e p ∈ S ×ˢ B from hp).2⟩
  have hnD : D.Nonempty := by
    have h : (e ⁻¹' (S ×ˢ D)).Nonempty := by
      rw [← heD,← ne_empty_iff_nonempty]
      intro he
      exact hHybrid (by rw [he,measure_empty])
    obtain ⟨p,hp⟩ := h
    exact ⟨(e p).2,(show e p ∈ S ×ˢ D from hp).2⟩
  have hnS : S.Nonempty := by
    obtain ⟨p,hp⟩ := hnClose
    exact ⟨(e p).1,(show e p ∈ S ×ˢ B from hp).1⟩
  have mS : MeasurableSet S := by
    obtain ⟨y,hy⟩ := hnB
    simpa [hy] using measurable_prodMk_right (y := y) mBProd
  have mB : MeasurableSet B := by
    obtain ⟨x,hx⟩ := hnS
    simpa [hx] using measurable_prodMk_left (x := x) mBProd
  have mD : MeasurableSet D := by
    obtain ⟨x,hx⟩ := hnS
    simpa [hx] using measurable_prodMk_left (x := x) mDProd
  have hMassB : (Measure.pi fun i : {i : I // ¬ U i} ↦ μ i) B ≠ 0 := by
    rw [heB,← Measure.map_apply e.measurable mBProd,he,Measure.prod_prod] at hClose
    exact right_ne_zero_of_mul hClose
  have hMassD : (Measure.pi fun i : {i : I // ¬ U i} ↦ μ i) D ≠ 0 := by
    rw [heD,← Measure.map_apply e.measurable mDProd,he,Measure.prod_prod] at hHybrid
    exact right_ne_zero_of_mul hHybrid
  let iTop (r : Fin m) (i : Fin (cut z r).val) : Subtype U :=
    ⟨(r,Fin.castLE (Nat.le_of_lt (cut z r).isLt) i),show i.val < (cut z r).val from i.isLt⟩
  let g (p : Subtype U → V) (r : Fin m) (i : Fin (cut z r).val) := p (iTop r i)
  have mg : Measurable g := Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦
    measurable_pi_apply (iTop r i)
  rw [airyHybridBridgeKernel_apply hT δ mc z hHybrid,airyCloseBridgeKernel_apply hT δ z hClose,heD,heB]
  change (R[|e ⁻¹' (S ×ˢ D)]).map (g ∘ Prod.fst ∘ e) = (R[|e ⁻¹' (S ×ˢ B)]).map (g ∘ Prod.fst ∘ e)
  rw [map_cond_prod_readout e e.measurable he mS mD hMassD g mg,
    map_cond_prod_readout e e.measurable he mS mB hMassB g mg]

/-- The hybrid and close kernels agree on any fixed number of top ranks
lying above all chosen cuts. -/
theorem map_airyHybridBridgeKernel_top_eq_close {n m k : ℕ} (hk : k ≤ n+1)
    {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (z : AiryBridgeExterior n m)
    (hTop : ∀ r : Fin m, k ≤ (cut z r).val)
    (hCut : ∀ (r : Fin m) (i : Fin n), i.succ = cut z r → ¬ airyBridgeCloseEdge δ z.1 r i)
    (hClose : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeCloseEvent n m T δ) ≠ 0)
    (hHybrid : airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeHybridEvent T δ cut) ≠ 0) :
    (airyHybridBridgeKernel hT δ mc z).map (airyBridgeTopReadout hk T) =
      (airyCloseBridgeKernel n m hT δ z).map (airyBridgeTopReadout hk T) := by
  let : LocallyCompactSpace (Iic T : Set ℝ≥0) := isClosed_Iic.locallyCompactSpace
  let F (p : ∀ r : Fin m, Fin (cut z r).val → C(ℝ≥0,ℝ)) (r : Fin m) (i : Fin k) :=
    (p r (Fin.castLE (hTop r) i)).restrict (Iic T)
  have mF : Measurable F := Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦
    (ContinuousMap.continuous_precomp ⟨Subtype.val,continuous_subtypeVal⟩).measurable.comp
      ((measurable_pi_apply (Fin.castLE (hTop r) i)).comp (measurable_pi_apply r))
  have h := congrArg (Measure.map F) (map_airyHybridBridgeKernel_upper_eq_close hT δ mc z hCut hClose hHybrid)
  rw [Measure.map_map mF (measurable_airyBridgeUpperReadout (cut z)),
    Measure.map_map mF (measurable_airyBridgeUpperReadout (cut z))] at h
  exact h

/-- After integrating the random pins and wall, the hybrid rejection
probability and the probability of exceptional pins bound total variation
on the observed ranks. -/
theorem airyBridge_tvDist_full_close_le {n m k : ℕ} (hk : k ≤ n+1)
    {T : ℝ≥0} (hT : 0 < T) (δ : ℝ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (ν : Measure (AiryBridgeExterior n m)) [IsProbabilityMeasure ν]
    (hPos : ∀ᵐ z ∂ν, airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeFullEvent n m T) ≠ 0)
    {E : Set (AiryBridgeExterior n m)} (mE : MeasurableSet E)
    (hTop : ∀ᵐ z ∂ν, z ∉ E → ∀ r : Fin m, k ≤ (cut z r).val)
    (hCut : ∀ᵐ z ∂ν, z ∉ E → ∀ (r : Fin m) (i : Fin n), i.succ = cut z r →
      ¬ airyBridgeCloseEdge δ z.1 r i) :
    etvDist ((ν ⊗ₘ airyCloseBridgeKernel n m hT δ).map (airyBridgeTopReadout hk T ∘ Prod.snd))
      ((ν ⊗ₘ airyFullBridgeKernel n m hT).map (airyBridgeTopReadout hk T ∘ Prod.snd))
      ≤ 2*(ν E + (ν ⊗ₘ airyHybridBridgeKernel hT δ mc) (airyBridgeFullEvent n m T)ᶜ) := by
  let g := airyBridgeTopReadout (m := m) hk T
  have mg : Measurable g := measurable_airyBridgeTopReadout hk T
  have mf : Measurable (g ∘ (Prod.snd : AiryBridgeJoint n m → _)) := mg.comp measurable_snd
  have hMarginal : etvDist ((ν ⊗ₘ airyCloseBridgeKernel n m hT δ).map (g ∘ Prod.snd))
      ((ν ⊗ₘ airyHybridBridgeKernel hT δ mc).map (g ∘ Prod.snd)) ≤ 2*ν E := by
    apply etvDist_map_compProd_le_two_mul_exception ν _ _ mE g mg
    filter_upwards [hPos,hTop,hCut] with z hz htz hcz hzE
    have hc := (measure_pos_of_superset (preimage_mono (airyBridgeFullEvent_subset_close n m T δ)) hz).ne'
    have hh := (measure_pos_of_superset (preimage_mono (airyBridgeFullEvent_subset_hybrid T δ cut)) hz).ne'
    exact (map_airyHybridBridgeKernel_top_eq_close hk hT δ mc z (htz hzE) (hcz hzE) hc hh).symm
  rw [mul_add]
  exact (etvDist_triangle _ ((ν ⊗ₘ airyHybridBridgeKernel hT δ mc).map (g ∘ Prod.snd)) _).trans
    (add_le_add hMarginal (airyBridge_tvDist_full_hybrid_le hT δ mc ν hPos _ mf))

/-- In the hybrid law, estimating upper tube failure and failure of
clearance at the cut suffices to estimate all missing Gibbs constraints. -/
theorem airyBridge_hybrid_rejection_le {n m : ℕ} {T : ℝ≥0} (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ)
    {cut : AiryBridgeExterior n m → Fin m → Fin (n+1)} (mc : Measurable cut)
    (ν : Measure (AiryBridgeExterior n m)) [IsProbabilityMeasure ν]
    (hPos : ∀ᵐ z ∂ν, airyBridgeReferenceKernel n m (Real.sqrt 2) hT z
      (Prod.mk z ⁻¹' airyBridgeFullEvent n m T) ≠ 0)
    (hPins : ∀ᵐ z ∂ν, ∀ j, Antitone (z.1 j))
    (E F : Set (AiryBridgeJoint n m))
    (hTube : ∀ p ∉ E, ∀ (r : Fin m) (i : Fin (n+1)), i < cut p.1 r →
      bridgeStaysInTube T (p.1.1 r.castSucc i) (p.1.1 r.succ i) (δ/2) (p.2 r i))
    (hClear : ∀ p ∉ F, ∀ (r : Fin m) (i : Fin n), i.succ = cut p.1 r → ∀ s ≤ T,
      p.2 r i.succ s ≤ bridgePinLine T (p.1.1 r.castSucc i.castSucc) (p.1.1 r.succ i.castSucc) s-δ) :
    (ν ⊗ₘ airyHybridBridgeKernel hT δ mc) (airyBridgeFullEvent n m T)ᶜ ≤
      (ν ⊗ₘ airyHybridBridgeKernel hT δ mc) E + (ν ⊗ₘ airyHybridBridgeKernel hT δ mc) F := by
  let K := airyHybridBridgeKernel hT δ mc
  have hA : ∀ᵐ p ∂(ν ⊗ₘ K), p ∈ airyBridgeHybridEvent T δ cut := by
    rw [ae_iff]
    change (ν ⊗ₘ K) (airyBridgeHybridEvent T δ cut)ᶜ = 0
    rw [Measure.compProd_apply (measurableSet_airyBridgeHybridEvent T δ mc).compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hPos] with z hz
    have hh := (measure_pos_of_superset (preimage_mono (airyBridgeFullEvent_subset_hybrid T δ cut)) hz).ne'
    rw [airyHybridBridgeKernel_apply hT δ mc z hh,
      cond_apply (measurable_prodMk_left (measurableSet_airyBridgeHybridEvent T δ mc)),
      preimage_compl,inter_compl_self,measure_empty,mul_zero]
    rfl
  have hP : ∀ᵐ p ∂(ν ⊗ₘ K), ∀ j, Antitone (p.1.1 j) := by
    have hFst : (ν ⊗ₘ K).map Prod.fst = ν := Measure.fst_compProd ν K
    rw [← hFst] at hPins
    exact ae_of_ae_map measurable_fst.aemeasurable hPins
  calc
    _ ≤ (ν ⊗ₘ K) (E ∪ F) := by
      apply measure_mono_ae
      filter_upwards [hA,hP] with p hp hpin hbad
      by_contra h
      exact hbad (airyBridgeFullOrder_of_hybrid_tubes hT hδ hpin hp
        (hTube p (fun hE ↦ h (Or.inl hE))) (hClear p (fun hF ↦ h (Or.inr hF))))
    _ ≤ _ := measure_union_le _ _

end HalfSpaceKPZ.Polymer
