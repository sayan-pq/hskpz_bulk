import AggarwalHuang.HermiteMultiSlicePositivity

/-!
# Factorial factors in a full Hermite marginal

The vacancy multipliers over the omitted sites at each fixed time
are precisely the consecutive integers up to the number omitted.
-/

namespace AggarwalHuang

open MeasureTheory ProbabilityTheory

noncomputable section

private theorem prod_rankWithin_finset {ι : Type*} [LinearOrder ι] (S : Finset ι) :
    (∏ i ∈ S, (S.filter fun j => j ≤ i).card) = S.card.factorial := by
  refine Finset.induction_on_max S (by simp) ?_
  intro a s hs ih
  have ha : a ∉ s := fun h => (lt_irrefl a) (hs a h)
  rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,Nat.factorial_succ]
  have hAll : (insert a s).filter (fun j => j ≤ a) = insert a s := by
    apply Finset.filter_eq_self.mpr
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_rfl
    · exact (hs j hj).le
  rw [hAll,Finset.card_insert_of_notMem ha,← ih]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.filter_insert,if_neg (not_le_of_gt (hs i hi))]

private theorem deletion_multiplier_eq_rank {ι : Type*} [Fintype ι]
    {m n q : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (τ : ι → Fin (m+1)) (η : Fin q → Fin (m+1))
    (hFull : ∀ i, siteCount (t ∘ τ) (t i)+siteCount (t ∘ η) (t i) = n)
    (i : Fin q) :
    (n:ℝ) - (siteCount (t ∘ τ) (t (η i)):ℝ) -
      ((Finset.univ.filter fun j : Fin q => i < j ∧ t (η j) = t (η i)).card:ℝ) =
      ((((Finset.univ.filter fun j => η j = η i).filter fun j => j ≤ i).card:ℕ):ℝ) := by
  let S := Finset.univ.filter fun j => η j = η i
  have hC : siteCount (t ∘ η) (t (η i)) = S.card := by
    simp [siteCount,S,ht.injective.eq_iff]
  have hLater : (Finset.univ.filter fun j : Fin q => i < j ∧ t (η j) = t (η i)) =
      S.filter (fun j => ¬j ≤ i) := by
    ext j
    simp [S,ht.injective.eq_iff,not_le,And.comm]
  have hF := hFull (η i)
  rw [hC] at hF
  have hCount := Finset.card_filter_add_card_filter_not (s := S) (fun j => j ≤ i)
  rw [hLater]
  change (n:ℝ) - (siteCount (t ∘ τ) (t (η i)):ℝ) -
    ((S.filter fun j => ¬j ≤ i).card:ℝ) = ((S.filter fun j => j ≤ i).card:ℝ)
  have hF' : (siteCount (t ∘ τ) (t (η i)):ℝ)+(S.card:ℝ) = n := by exact_mod_cast hF
  have hCount' : ((S.filter fun j => j ≤ i).card:ℝ) +
      ((S.filter fun j => ¬j ≤ i).card:ℝ) = S.card := by exact_mod_cast hCount
  linarith only [hF',hCount']

theorem prod_deletion_multiplier_factorial {ι : Type*} [Fintype ι]
    {m n q : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (τ : ι → Fin (m+1)) (η : Fin q → Fin (m+1))
    (hFull : ∀ i, siteCount (t ∘ τ) (t i)+siteCount (t ∘ η) (t i) = n) :
    (∏ i : Fin q, ((n:ℝ) - (siteCount (t ∘ τ) (t (η i)):ℝ) -
      ((Finset.univ.filter fun j : Fin q => i < j ∧ t (η j) = t (η i)).card:ℝ))) =
    (∏ j : Fin (m+1), ((siteCount (t ∘ η) (t j)).factorial:ℝ)) := by
  simp_rw [deletion_multiplier_eq_rank ht τ η hFull]
  rw [← Finset.prod_fiberwise Finset.univ η]
  apply Finset.prod_congr rfl
  intro j _
  let S := Finset.univ.filter fun i => η i = j
  have hC : siteCount (t ∘ η) (t j) = S.card := by
    simp [siteCount,S,ht.injective.eq_iff]
  rw [hC]
  have hE (i : Fin q) (hi : i ∈ S) :
      (Finset.univ.filter fun k => η k = η i) = S := by
    have he : η i = j := (Finset.mem_filter.mp hi).2
    simp [S,he]
  change (∏ i ∈ S, (((Finset.univ.filter fun k => η k = η i).filter
    fun k => k ≤ i).card:ℝ)) = (S.card.factorial:ℝ)
  calc
    _ = ∏ i ∈ S, ((S.filter fun k => k ≤ i).card:ℝ) :=
      Finset.prod_congr rfl fun i hi => by rw [hE i hi]
    _ = _ := by exact_mod_cast prod_rankWithin_finset S

/-- The marginal of the full determinant has the factorial of the
number of omitted sites at each observed time. -/
theorem hermiteSiteDet_full_marginal_factorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n q : ℕ} {t : Fin (m+1) → ℝ} (ht : StrictMono t)
    (τ : ι → Fin (m+1)) (η : Fin q → Fin (m+1))
    (hFull : ∀ i, siteCount (t ∘ τ) (t i)+siteCount (t ∘ η) (t i) = n)
    (x : ι → ℝ) :
    let F := fun y => hermiteSiteDet n (t ∘ Sum.elim τ η) (Sum.elim x y)
    let μ := Measure.pi fun _ : Fin q => gaussianReal 0 1
    Integrable F μ ∧ (∫ y, F y ∂μ) =
      (∏ i : Fin (m+1), ((siteCount (t ∘ η) (t i)).factorial:ℝ)) *
        hermiteSiteDet n (t ∘ τ) x := by
  simpa only [prod_deletion_multiplier_factorial ht τ η hFull] using
    hermiteSiteDet_full_marginal ht τ η hFull x

end

end AggarwalHuang
