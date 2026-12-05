module

public import HalfSpaceKPZ.Polymer.AiryRankedProcess
public import HalfSpaceKPZ.Polymer.NoncollidingOUCoarsening

/-! # Projective stationary Hermite edge laws for all real observation times -/

noncomputable section

public section

open Filter MeasureTheory Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

private theorem hermiteSoftEdgeRankedLaw_map_queries {k q p : ℕ}
    (n : ℕ) (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) (e : Fin p → Fin q) :
    (hermiteSoftEdgeRankedLaw n t ht s i).map (fun x ↦ x ∘ e) =
      hermiteSoftEdgeRankedLaw n t ht (s ∘ e) (i ∘ e) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  let μ := noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)
  change (μ.map (hermiteSoftEdgeRankedObservation n s i)).map (fun x ↦ x ∘ e) =
    μ.map (hermiteSoftEdgeRankedObservation n (s ∘ e) (i ∘ e))
  have me : Measurable (fun x : Fin q → ℝ ↦ x ∘ e) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (e a)
  rw [Measure.map_map me (measurable_hermiteSoftEdgeRankedObservation n s i)]
  rfl

private theorem hermiteSoftEdgeRankedLaw_embed_times {j k q : ℕ}
    (n : ℕ) (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (e : Fin (j+1) ↪o Fin (k+1)) (s : Fin q → Fin (j+1)) (i : Fin q → ℕ) :
    hermiteSoftEdgeRankedLaw n t ht (e ∘ s) i =
      hermiteSoftEdgeRankedLaw n (t ∘ e) (ht.comp e.strictMono) s i := by
  let F (x : Fin (j+1) → Fin (n+1) → ℝ) (a : Fin q) :=
    if h : i a < n+1 then orderedConfiguration
      (fun p ↦ (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ *
        (x (s a) p-2*Real.sqrt ((n+1:ℕ):ℝ))) ⟨i a,h⟩ else 0
  have mF : Measurable F := by
    apply Measurable.of_eval
    intro a
    by_cases h : i a < n+1
    · simp only [F,h,dite_true]
      change Measurable ((fun x : Fin (n+1) → ℝ ↦ x ⟨i a,h⟩) ∘ orderedConfiguration ∘
        (fun x : Fin (j+1) → Fin (n+1) → ℝ ↦ fun p ↦ (hermiteSoftEdgeSpatialMesh (n+1))⁻¹ *
          (x (s a) p-2*Real.sqrt ((n+1:ℕ):ℝ))))
      apply (measurable_pi_apply _).comp (measurable_orderedConfiguration.comp ?_)
      apply Measurable.of_eval
      intro p
      have mx : Measurable (fun x : Fin (j+1) → Fin (n+1) → ℝ ↦ x (s a)) := measurable_pi_apply (s a)
      exact (((measurable_pi_apply p).comp mx).sub_const _).const_mul _
    · simp only [F,h,dite_false,measurable_const]
  let R (x : ℕ → Fin (n+1) → ℝ) (a : Fin (j+1)) := x (e a).val
  let Q (x : ℕ → Fin (n+1) → ℝ) (a : Fin (j+1)) := x a.val
  have mR : Measurable R := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have mQ : Measurable Q := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  apply ProbabilityMeasure.toMeasure_injective
  change (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n t ht)).map (F ∘ R) =
    (noncollidingOUChain (n+1) (hermiteSoftEdgeCorrelations n (t ∘ e) (ht.comp e.strictMono))).map (F ∘ Q)
  rw [← Measure.map_map mF mR,← Measure.map_map mF mQ]
  exact congrArg (fun M : Measure (Fin (j+1) → Fin (n+1) → ℝ) ↦ M.map F)
    (hermiteSoftEdgeOUChain_map_subgrid (n+1) n t ht e)

private theorem hermiteSoftEdgeRankedLaw_congr_times {k q : ℕ} (n : ℕ) {t t' : Fin (k+1) → ℝ}
    {ht : StrictMono t} {ht' : StrictMono t'} (h : t=t') (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) :
    hermiteSoftEdgeRankedLaw n t ht s i = hermiteSoftEdgeRankedLaw n t' ht' s i := by
  subst t'
  rfl

/-- The actual finite Hermite edge cylinder law on any finite rank and time set. -/
def hermiteRankedFinsetLaw (n : ℕ) (S : Finset (ℕ × ℝ)) : ProbabilityMeasure (S → ℝ) :=
  (hermiteSoftEdgeRankedLaw n (rankedTimes S) (strictMono_rankedTimes S)
    (rankedQueries S) (rankedRanks S)).map (fun x p ↦ x (S.equivFin p))

/-- The ranked Hermite cylinders are weakly convergent to the exact ranked
Airy cylinders. -/
theorem tendsto_hermiteRankedFinsetLaw (S : Finset (ℕ × ℝ)) :
    Tendsto (fun n ↦ hermiteRankedFinsetLaw n S) atTop (𝓝 (airyRankedFinsetLaw S)) := by
  rw [airyRankedFinsetLaw]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_hermiteSoftEdgeRankedLaw (rankedTimes S) (strictMono_rankedTimes S)
      (rankedQueries S) (rankedRanks S))
    (continuous_pi fun p ↦ continuous_apply (S.equivFin p))

/-- The finite ranked Hermite edge laws form a projective family on all rank
and time pairs. -/
theorem isProjectiveMeasureFamily_hermiteRankedFinsetLaw (n : ℕ) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ × ℝ ↦ ℝ)
      (fun S ↦ (hermiteRankedFinsetLaw n S : Measure (S → ℝ))) := by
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
  have h := hermiteSoftEdgeRankedLaw_map_queries n (rankedTimes I) (strictMono_rankedTimes I)
    (rankedQueries I) (rankedRanks I) q
  rw [hS,hR,hermiteSoftEdgeRankedLaw_embed_times] at h
  have h' := h.trans (hermiteSoftEdgeRankedLaw_congr_times n (ht' := strictMono_rankedTimes J)
    (rankedTimes_comp_embedding hJI) _ _)
  have mR : Measurable (Finset.restrict₂ (π := fun _ : ℕ × ℝ ↦ ℝ) hJI) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  simp only [hermiteRankedFinsetLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map mR (Measurable.of_eval fun _ ↦ measurable_pi_apply _)]
  have h'' := congrArg (fun p : ProbabilityMeasure (Fin J.card → ℝ) ↦ (p : Measure (Fin J.card → ℝ))) h'
  have mQ : Measurable (fun x : Fin I.card → ℝ ↦ x ∘ q) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  rw [← h'',ProbabilityMeasure.toMeasure_map,Measure.map_map (Measurable.of_eval fun _ ↦ measurable_pi_apply _) mQ]
  congr 1
  funext x p
  change x (I.equivFin (f (J.equivFin.symm (J.equivFin p)))) = x (I.equivFin (f p))
  rw [Equiv.symm_apply_apply]

/-- The projective ranked Hermite edge process law on all ranks and real times. -/
def hermiteRankedProcessLaw (n : ℕ) : Measure (ℕ × ℝ → ℝ) :=
  projectiveLimit (α := fun _ : ℕ × ℝ ↦ ℝ)
    (fun S ↦ (hermiteRankedFinsetLaw n S : Measure (S → ℝ))) (isProjectiveMeasureFamily_hermiteRankedFinsetLaw n)

instance (n : ℕ) : IsProbabilityMeasure (hermiteRankedProcessLaw n) := by
  unfold hermiteRankedProcessLaw
  infer_instance

/-- Every finite rank and time restriction has its prescribed Hermite edge law. -/
theorem hermiteRankedProcessLaw_map_finset (n : ℕ) (S : Finset (ℕ × ℝ)) :
    (hermiteRankedProcessLaw n).map S.restrict = (hermiteRankedFinsetLaw n S : Measure (S → ℝ)) :=
  isProjectiveLimit_projectiveLimit (isProjectiveMeasureFamily_hermiteRankedFinsetLaw n) S

/-- The canonical process has the exact ranked finite law for arbitrary
finite observations, including repeated rank and time pairs. -/
theorem hermiteRankedProcessLaw_map_eval {k q : ℕ} (n : ℕ) (t : Fin (k+1) → ℝ) (ht : StrictMono t)
    (s : Fin q → Fin (k+1)) (i : Fin q → ℕ) :
    (hermiteRankedProcessLaw n).map (fun x j ↦ x (i j,t (s j))) =
      (hermiteSoftEdgeRankedLaw n t ht s i : Measure (Fin q → ℝ)) := by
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
  change (hermiteRankedProcessLaw n).map (g ∘ R.restrict) = _
  rw [← Measure.map_map mg R.measurable_restrict,hermiteRankedProcessLaw_map_finset]
  simp only [hermiteRankedFinsetLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map mg (Measurable.of_eval fun _ ↦ measurable_pi_apply _)]
  have h := hermiteSoftEdgeRankedLaw_map_queries n (rankedTimes R) (strictMono_rankedTimes R)
    (rankedQueries R) (rankedRanks R) a
  rw [hs,hi,hermiteSoftEdgeRankedLaw_embed_times] at h
  have h' := h.trans (hermiteSoftEdgeRankedLaw_congr_times n (ht' := ht) he s i)
  exact congrArg (fun A : ProbabilityMeasure (Fin q → ℝ) ↦ (A : Measure (Fin q → ℝ))) h'

end HalfSpaceKPZ.Polymer
