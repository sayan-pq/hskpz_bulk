module

public import HalfSpaceKPZ.Polymer.AiryRankedProjectivity
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Data.Finset.Sort

/-! # The ranked Airy process on the cylinder sigma-algebra -/

noncomputable section
public section

open MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

@[expose] def rankedTimeSet (S : Finset (ℕ × ℝ)) : Finset ℝ :=
  insert 0 (S.image Prod.snd)

private theorem rankedTimeSet_nonempty (S : Finset (ℕ × ℝ)) : (rankedTimeSet S).Nonempty :=
  ⟨0,Finset.mem_insert_self _ _⟩

abbrev rankedTimeSize (S : Finset (ℕ × ℝ)) : ℕ := (rankedTimeSet S).card-1

@[expose] def rankedTimeIso (S : Finset (ℕ × ℝ)) : Fin (rankedTimeSize S+1) ≃o rankedTimeSet S :=
  (rankedTimeSet S).orderIsoOfFin (by
    have hp := Finset.card_pos.mpr (rankedTimeSet_nonempty S)
    unfold rankedTimeSize
    omega)

@[expose] def rankedTimes (S : Finset (ℕ × ℝ)) (j : Fin (rankedTimeSize S+1)) : ℝ :=
  (rankedTimeIso S j).val

theorem strictMono_rankedTimes (S : Finset (ℕ × ℝ)) : StrictMono (rankedTimes S) :=
  (rankedTimeIso S).strictMono

@[expose] def rankedTimeLabel (S : Finset (ℕ × ℝ)) (p : S) : Fin (rankedTimeSize S+1) :=
  (rankedTimeIso S).symm ⟨p.val.2, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩)⟩

@[expose] def rankedQueries (S : Finset (ℕ × ℝ)) (a : Fin S.card) : Fin (rankedTimeSize S+1) :=
  rankedTimeLabel S (S.equivFin.symm a)

@[expose] def rankedRanks (S : Finset (ℕ × ℝ)) (a : Fin S.card) : ℕ :=
  (S.equivFin.symm a).val.1

/-- The ranked Airy law on a finite set of rank and time pairs. -/
@[expose] def airyRankedFinsetLaw (S : Finset (ℕ × ℝ)) : ProbabilityMeasure (S → ℝ) :=
  (airyRankedFiniteLaw (rankedTimes S) (strictMono_rankedTimes S) (rankedQueries S) (rankedRanks S)).map
    (fun x p ↦ x (S.equivFin p))

@[expose] def rankedTimeEmbedding {I J : Finset (ℕ × ℝ)} (hJI : J ⊆ I) :
    Fin (rankedTimeSize J+1) ↪o Fin (rankedTimeSize I+1) := by
  let hT : rankedTimeSet J ⊆ rankedTimeSet I := Finset.insert_subset_insert _ (Finset.image_subset_image hJI)
  let f : rankedTimeSet J ↪o rankedTimeSet I :=
    ⟨⟨fun t ↦ ⟨t.val,hT t.property⟩,fun _ _ h ↦ Subtype.ext
      (congrArg (fun u : rankedTimeSet I ↦ u.val) h)⟩,Iff.rfl⟩
  exact ((rankedTimeIso J).toOrderEmbedding.trans f).trans (rankedTimeIso I).symm.toOrderEmbedding

theorem rankedTimes_comp_embedding {I J : Finset (ℕ × ℝ)} (hJI : J ⊆ I) :
    rankedTimes I ∘ rankedTimeEmbedding hJI = rankedTimes J := by
  funext j
  change (rankedTimeIso I ((rankedTimeIso I).symm _)).val = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem rankedTimeLabel_comp_embedding {I J : Finset (ℕ × ℝ)} (hJI : J ⊆ I) (p : J) :
    rankedTimeLabel I ⟨p.val,hJI p.property⟩ = rankedTimeEmbedding hJI (rankedTimeLabel J p) := by
  unfold rankedTimeEmbedding rankedTimeLabel
  simp only [RelEmbedding.trans_apply,OrderIso.coe_toOrderEmbedding,OrderIso.apply_symm_apply]
  rfl

private theorem airyRankedFiniteLaw_congr_times {k q : ℕ} {t t' : Fin (k+1) → ℝ}
    {ht : StrictMono t} {ht' : StrictMono t'} (h : t=t') (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) :
    airyRankedFiniteLaw t ht s i = airyRankedFiniteLaw t' ht' s i := by
  subst t'
  rfl

/-- The finite ranked Airy laws form a projective family on all rank
and time pairs. -/
theorem isProjectiveMeasureFamily_airyRankedFinsetLaw :
    IsProjectiveMeasureFamily (α := fun _ : ℕ × ℝ ↦ ℝ)
      (fun S ↦ (airyRankedFinsetLaw S : Measure (S → ℝ))) := by
  intro I J hJI
  let f (p : J) : I := ⟨p.val,hJI p.property⟩
  let q (a : Fin J.card) := I.equivFin (f (J.equivFin.symm a))
  let e := rankedTimeEmbedding hJI
  have hS : rankedQueries I ∘ q = e ∘ rankedQueries J := by
    funext a
    change rankedTimeLabel I (I.equivFin.symm (I.equivFin (f (J.equivFin.symm a)))) =
      e (rankedTimeLabel J (J.equivFin.symm a))
    rw [Equiv.symm_apply_apply]
    exact rankedTimeLabel_comp_embedding hJI _
  have hR : rankedRanks I ∘ q = rankedRanks J := by
    funext a
    change (I.equivFin.symm (I.equivFin (f (J.equivFin.symm a)))).val.1 = _
    rw [Equiv.symm_apply_apply]
    rfl
  have h := airyRankedFiniteLaw_map_queries (rankedTimes I) (strictMono_rankedTimes I)
    (rankedQueries I) (rankedRanks I) q
  rw [hS,hR,airyRankedFiniteLaw_embed_times] at h
  have h' := h.trans (airyRankedFiniteLaw_congr_times (ht' := strictMono_rankedTimes J)
    (rankedTimes_comp_embedding hJI) _ _)
  have mR : Measurable (Finset.restrict₂ (π := fun _ : ℕ × ℝ ↦ ℝ) hJI) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  simp only [airyRankedFinsetLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map mR (Measurable.of_eval fun _ ↦ measurable_pi_apply _)]
  have h'' := congrArg (fun p : ProbabilityMeasure (Fin J.card → ℝ) ↦ (p : Measure (Fin J.card → ℝ))) h'
  have mQ : Measurable (fun x : Fin I.card → ℝ ↦ x ∘ q) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [← h'',ProbabilityMeasure.toMeasure_map,Measure.map_map (Measurable.of_eval fun _ ↦ measurable_pi_apply _) mQ]
  congr 1
  funext x p
  change x (I.equivFin (f (J.equivFin.symm (J.equivFin p)))) = x (I.equivFin (f p))
  rw [Equiv.symm_apply_apply]

/-- The projective ranked Airy process law on all ranks and real times. -/
def airyRankedProcessLaw : Measure (ℕ × ℝ → ℝ) :=
  projectiveLimit (α := fun _ : ℕ × ℝ ↦ ℝ)
    (fun S ↦ (airyRankedFinsetLaw S : Measure (S → ℝ))) isProjectiveMeasureFamily_airyRankedFinsetLaw

instance : IsProbabilityMeasure airyRankedProcessLaw := by
  unfold airyRankedProcessLaw
  infer_instance

/-- Every finite rank and time restriction has its prescribed Airy law. -/
theorem airyRankedProcessLaw_map_finset (S : Finset (ℕ × ℝ)) :
    airyRankedProcessLaw.map S.restrict = (airyRankedFinsetLaw S : Measure (S → ℝ)) :=
  isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_airyRankedFinsetLaw S

/-- The canonical process has the exact ranked finite law for arbitrary
finite observations, including repeated rank and time pairs. -/
theorem airyRankedProcessLaw_map_eval {k q : ℕ} (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) :
    airyRankedProcessLaw.map (fun x j ↦ x (i j,t (s j))) =
      (airyRankedFiniteLaw t ht s i : Measure (Fin q → ℝ)) := by
  classical
  let R : Finset (ℕ × ℝ) :=
    (Finset.univ.image fun j ↦ (i j,t (s j))) ∪ (Finset.univ.image fun j ↦ (0,t j))
  let p (j : Fin q) : R := ⟨(i j,t (s j)),Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
  let p₀ (j : Fin (k+1)) : R := ⟨(0,t j),Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)⟩
  let e : Fin (k+1) ↪o Fin (rankedTimeSize R+1) :=
    OrderEmbedding.ofStrictMono (fun j ↦ rankedTimeLabel R (p₀ j)) <| by
      intro j j' hj
      exact (rankedTimeIso R).symm.strictMono (ht hj)
  let a (j : Fin q) := R.equivFin (p j)
  have he : rankedTimes R ∘ e = t := by
    funext j
    change (rankedTimeIso R ((rankedTimeIso R).symm _)).val = _
    rw [OrderIso.apply_symm_apply]
  have hs : rankedQueries R ∘ a = e ∘ s := by
    funext j
    change rankedTimeLabel R (R.equivFin.symm (R.equivFin (p j))) = rankedTimeLabel R (p₀ (s j))
    rw [Equiv.symm_apply_apply]
    rfl
  have hi : rankedRanks R ∘ a = i := by
    funext j
    change (R.equivFin.symm (R.equivFin (p j))).val.1 = _
    rw [Equiv.symm_apply_apply]
  let g (x : R → ℝ) : Fin q → ℝ := fun j ↦ x (p j)
  have mg : Measurable g := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  change airyRankedProcessLaw.map (g ∘ R.restrict) = _
  rw [← Measure.map_map mg R.measurable_restrict,airyRankedProcessLaw_map_finset]
  simp only [airyRankedFinsetLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map mg (Measurable.of_eval fun _ ↦ measurable_pi_apply _)]
  have h := airyRankedFiniteLaw_map_queries (rankedTimes R) (strictMono_rankedTimes R)
    (rankedQueries R) (rankedRanks R) a
  rw [hs,hi,airyRankedFiniteLaw_embed_times] at h
  have h' := h.trans (airyRankedFiniteLaw_congr_times (ht' := ht) he s i)
  exact congrArg (fun A : ProbabilityMeasure (Fin q → ℝ) ↦ (A : Measure (Fin q → ℝ))) h'

end HalfSpaceKPZ.Polymer
