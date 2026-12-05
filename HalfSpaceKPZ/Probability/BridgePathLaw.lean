module

public import HalfSpaceKPZ.Probability.BridgeConsistency
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Data.Finset.Sort

/-! # Bridge path laws from consistent heat-kernel densities -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ

variable {I : Type*} [LinearOrder I]

@[expose] def bridgeCoordinates (J : Finset I) : (Fin J.card → ℝ) ≃ᵐ (J → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : J ↦ ℝ) (J.orderIsoOfFin rfl).toEquiv

/-- A heat-kernel bridge law on a finite set of dated coordinates. -/
@[expose] def bridgeFiniteLaw (p : ℝ → ℝ → ℝ → ℝ) (a b : SpaceTime) (time : I → ℝ)
    (J : Finset I) : Measure (J → ℝ) :=
  (bridgeSkeletonLaw (p := p) a b (fun j ↦ time (J.orderIsoOfFin rfl j).val)).map (bridgeCoordinates J)

theorem isProbabilityMeasure_bridgeFiniteLaw {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p) (a b : SpaceTime)
    (hab : a.2 < b.2) (hpos : 0 < p (b.2-a.2) a.1 b.1) (time : I → ℝ) (htime : StrictMono time)
    (hbetween : ∀ i, time i ∈ Ioo a.2 b.2) (J : Finset I) :
    IsProbabilityMeasure (bridgeFiniteLaw p a b time J) := by
  let t (j : Fin J.card) := time (J.orderIsoOfFin rfl j).val
  let _ : IsProbabilityMeasure (bridgeSkeletonLaw (p := p) a b t) :=
    isProbabilityMeasure_bridgeSkeletonLaw H hp a b hab t
      (htime.comp (J.orderIsoOfFin rfl).strictMono) (fun j ↦ hbetween _) hpos
  constructor
  change ((bridgeSkeletonLaw (p := p) a b t).map (bridgeCoordinates J)) univ = 1
  rw [Measure.map_apply (bridgeCoordinates J).measurable MeasurableSet.univ, preimage_univ, measure_univ]

/-- The bridge laws on finite sets of dates form a projective family. -/
theorem isProjectiveMeasureFamily_bridgeFiniteLaw {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    (a b : SpaceTime) (hab : a.2 < b.2) (hpos : 0 < p (b.2-a.2) a.1 b.1)
    (time : I → ℝ) (htime : StrictMono time) (hbetween : ∀ i, time i ∈ Ioo a.2 b.2) :
    IsProjectiveMeasureFamily (α := fun _ : I ↦ ℝ) (bridgeFiniteLaw p a b time) := by
  intro U V hVU
  let eU : Fin U.card ≃o U := U.orderIsoOfFin rfl
  let eV : Fin V.card ≃o V := V.orderIsoOfFin rfl
  let i (v : V) : U := ⟨v.val,hVU v.property⟩
  let k (j : Fin V.card) := eU.symm (i (eV j))
  have hi : StrictMono i := fun _ _ h ↦ h
  have hk : StrictMono k := eU.symm.strictMono.comp (hi.comp eV.strictMono)
  let τ (j : Fin U.card) := time (eU j).val
  have hτ : StrictMono τ := htime.comp eU.strictMono
  have ht : (fun j : Fin V.card ↦ time (eV j).val) = τ ∘ k := by
    funext j
    exact congrArg (fun u : U ↦ time u.val) (eU.apply_symm_apply (i (eV j))).symm
  have hmap := map_bridgeSkeletonLaw_restrict H hp hInt a b hab hpos τ hτ (fun j ↦ hbetween _) k hk
  let f (z : Fin U.card → ℝ) : Fin V.card → ℝ := z ∘ k
  have hf : Measurable f := Measurable.of_eval fun j ↦ measurable_pi_apply (k j)
  have heq : (bridgeCoordinates V) ∘ f = (Finset.restrict₂ (π := fun _ : I ↦ ℝ) hVU) ∘ (bridgeCoordinates U) := by
    funext z v
    obtain ⟨j,rfl⟩ := eV.surjective v
    have hV (z : Fin V.card → ℝ) :
        bridgeCoordinates V z (eV j) = z j :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : V ↦ ℝ) (eV.toEquiv) z j
    have hU : bridgeCoordinates U z (eU (k j)) = z (k j) :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : U ↦ ℝ) (eU.toEquiv) z (k j)
    have hh : eU (k j) = i (eV j) := eU.apply_symm_apply _
    change bridgeCoordinates V (f z) (eV j) = bridgeCoordinates U z (i (eV j))
    rw [hV, ← hh, hU]
    rfl
  change (bridgeSkeletonLaw (p := p) a b (fun j ↦ time (eV j).val)).map (bridgeCoordinates V) =
    ((bridgeSkeletonLaw (p := p) a b τ).map (bridgeCoordinates U)).map (Finset.restrict₂ (π := fun _ : I ↦ ℝ) hVU)
  have hR : Measurable (Finset.restrict₂ (π := fun _ : I ↦ ℝ) hVU) := Finset.measurable_restrict₂ hVU
  rw [ht, ← hmap, Measure.map_map (bridgeCoordinates V).measurable hf,
    Measure.map_map hR (bridgeCoordinates U).measurable, heq]

/-- The finite-time bridge laws extend to a probability measure on paths
indexed by the observation dates, with the prescribed finite marginals. -/
theorem exists_projectiveLimit_bridgeFiniteLaw {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (hp : HasHeatSemigroup p)
    (hInt : ∀ s t x y, 0 < s → 0 < t → Integrable (fun w ↦ p s x w * p t w y))
    (a b : SpaceTime) (hab : a.2 < b.2) (hpos : 0 < p (b.2-a.2) a.1 b.1)
    (time : I → ℝ) (htime : StrictMono time) (hbetween : ∀ i, time i ∈ Ioo a.2 b.2) :
    ∃ P : Measure (I → ℝ), IsProbabilityMeasure P ∧
      IsProjectiveLimit (α := fun _ : I ↦ ℝ) P (bridgeFiniteLaw p a b time) := by
  let _ (J : Finset I) : IsProbabilityMeasure (bridgeFiniteLaw p a b time J) :=
    isProbabilityMeasure_bridgeFiniteLaw H hp a b hab hpos time htime hbetween J
  have h := isProjectiveMeasureFamily_bridgeFiniteLaw H hp hInt a b hab hpos time htime hbetween
  exact ⟨projectiveLimit (bridgeFiniteLaw p a b time) h,inferInstance,isProjectiveLimit_projectiveLimit h⟩

private theorem map_bridgeFiniteLaw_orderIso (p : ℝ → ℝ → ℝ → ℝ) (a b : SpaceTime)
    (time : I → ℝ) (J : Finset I) {n : ℕ} (e : Fin n ≃o J) :
    (bridgeFiniteLaw p a b time J).map (fun z j ↦ z (e j)) =
      bridgeSkeletonLaw (p := p) a b (fun j ↦ time (e j).val) := by
  have hn : n = J.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e.toEquiv
  subst n
  let e' : Fin J.card ≃o J := J.orderIsoOfFin rfl
  have hE : e = e' := by
    have h := (e'.symm.strictMono.comp e.strictMono).eq_id
    apply DFunLike.ext
    intro j
    exact (e'.apply_symm_apply (e j)).symm.trans (congrArg e' (congrFun h j))
  subst e
  rw [bridgeFiniteLaw, Measure.map_map (Measurable.of_eval fun j ↦ measurable_pi_apply (e' j))
    (bridgeCoordinates J).measurable]
  have heq : (fun z : J → ℝ ↦ fun j ↦ z (e' j)) ∘ bridgeCoordinates J = id := by
    funext z j
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ ℝ) e'.toEquiv z j
  rw [heq, Measure.map_id]

/-- Any finite ordered list of positions of the bridge path has exactly the
normalized heat-chain density in those coordinates. -/
theorem map_bridgePathLaw_coordinates {p : ℝ → ℝ → ℝ → ℝ} (a b : SpaceTime) (time : I → ℝ)
    {P : Measure (I → ℝ)} (hP : IsProjectiveLimit (α := fun _ : I ↦ ℝ) P (bridgeFiniteLaw p a b time))
    {n : ℕ} (σ : Fin n → I) (hσ : StrictMono σ) :
    P.map (fun x ↦ x ∘ σ) = bridgeSkeletonLaw (p := p) a b (time ∘ σ) := by
  classical
  let J := Finset.univ.image σ
  let g (j : Fin n) : J := ⟨σ j,Finset.mem_image_of_mem σ (Finset.mem_univ j)⟩
  have hg : StrictMono g := fun _ _ h ↦ hσ h
  have hs : Function.Surjective g := by
    intro v
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp v.property
    exact ⟨j,Subtype.ext hj⟩
  let e : Fin n ≃o J := ⟨Equiv.ofBijective g ⟨hg.injective,hs⟩, fun {_ _} ↦ hg.le_iff_le⟩
  have h := map_bridgeFiniteLaw_orderIso p a b time J e
  have hm : Measurable (fun z : J → ℝ ↦ fun j ↦ z (e j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (e j)
  rw [← hP J, Measure.map_map hm (J.measurable_restrict (X := fun _ : I ↦ ℝ))] at h
  exact h

end HalfSpaceKPZ
