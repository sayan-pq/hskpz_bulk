module

public import HalfSpaceKPZ.Polymer.OConnellYorJumpHistoryWeight
public import HalfSpaceKPZ.Polymer.OConnellYorOrderedOverlap

/-! # Configurations seen at fixed cuts of a finite jump history -/

noncomputable section

public section

open Finset MeasureTheory Set
open scoped Classical

namespace HalfSpaceKPZ.Polymer

namespace OYJumpHistory

variable {m : ℕ} {a b : OYParticleConfiguration m}

theorem oyLeftJumpCount_le {k : ℕ} (u : Fin k → ℝ) (q : ℝ) :
    oyLeftJumpCount u q ≤ k := by
  unfold oyLeftJumpCount
  exact (Finset.card_le_card (filter_subset _ _)).trans_eq (card_univ.trans (Fintype.card_fin _))

private theorem oyLeftJumpCount_eq_sum {k : ℕ} (u : Fin k → ℝ) (q : ℝ) :
    oyLeftJumpCount u q = ∑ i : Fin k, if u i < q then 1 else 0 := by
  exact (Finset.sum_boole (fun i : Fin k ↦ u i < q) univ).symm

/-- The occupied configuration at a cut, using the state before a
jump when the cut coincides with its time. -/
@[expose] def configurationAt (p : OYJumpHistory a b) (u : Fin p.length → ℝ) (q : ℝ) :
    OYParticleConfiguration m :=
  p.states ⟨oyLeftJumpCount u q, Nat.lt_succ_of_le (oyLeftJumpCount_le u q)⟩

theorem configurationAt_of_end_le (p : OYJumpHistory a b) {s t q : ℝ}
    (u : Fin p.length → ℝ) (hu : u ∈ oyJumpSimplex p.length s t) (ht : t ≤ q) :
    p.configurationAt u q = b := by
  have hAll : (Finset.univ : Finset (Fin p.length)).filter (fun i ↦ u i < q) = Finset.univ :=
    filter_true_of_mem (fun i _ ↦ (hu.2 i).2.trans_le ht)
  have hCount : oyLeftJumpCount u q = p.length := by simp [oyLeftJumpCount,hAll]
  have hIndex : (⟨oyLeftJumpCount u q, Nat.lt_succ_of_le (oyLeftJumpCount_le u q)⟩ :
      Fin (p.length+1)) = Fin.last p.length := Fin.ext hCount
  exact (congrArg p.states hIndex).trans p.states_last

private theorem oyLeftJumpCount_snoc {k : ℕ} (u : Fin k → ℝ) {q v : ℝ} :
    oyLeftJumpCount (Fin.snoc (α := fun _ ↦ ℝ) u v) q = oyLeftJumpCount u q + (if v < q then 1 else 0) := by
  simp only [oyLeftJumpCount_eq_sum]
  conv_lhs => rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

theorem configurationAt_snoc_of_le (j : Fin m) (h : oyAllowedPredecessor b j)
    (p : OYJumpHistory a (oyPredecessor b j h)) (u : Fin p.length → ℝ) {q v : ℝ} (hq : q ≤ v) :
    (OYJumpHistory.snoc j h p).configurationAt (Fin.snoc (α := fun _ ↦ ℝ) u v) q =
      p.configurationAt u q := by
  let i : Fin (p.length+1) := ⟨oyLeftJumpCount u q, Nat.lt_succ_of_le (oyLeftJumpCount_le u q)⟩
  have he : (⟨oyLeftJumpCount (Fin.snoc (α := fun _ ↦ ℝ) u v) q,
       Nat.lt_succ_of_le (oyLeftJumpCount_le (Fin.snoc (α := fun _ ↦ ℝ) u v) q)⟩ :
       Fin (p.length+1+1)) = i.castSucc := by
    apply Fin.ext
    simp [i,oyLeftJumpCount_snoc,not_lt_of_ge hq]
  change (Fin.snoc (α := fun _ ↦ OYParticleConfiguration m) p.states b
    (⟨oyLeftJumpCount (Fin.snoc (α := fun _ ↦ ℝ) u v) q,_⟩ : Fin (p.length+1+1))) =
      p.states i
  rw [he,Fin.snoc_castSucc]

private theorem measurable_oyLeftJumpCount (k : ℕ) (q : ℝ) :
    Measurable (fun u : Fin k → ℝ ↦ oyLeftJumpCount u q) := by
  simp only [oyLeftJumpCount_eq_sum]
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.ite
  · exact (isOpen_lt (continuous_apply i) continuous_const).measurableSet
  · exact measurable_const
  · exact measurable_const

/-- A history contributes one to the event that it occupies every prescribed
configuration at the corresponding cut time. -/
@[expose] def cutIndicator {r : ℕ} (p : OYJumpHistory a b) (c : Fin r → OYParticleConfiguration m)
    (q : Fin r → ℝ) (u : Fin p.length → ℝ) : ℝ :=
  ∏ j : Fin r, if p.configurationAt u (q j) = c j then 1 else 0

theorem measurable_cutIndicator {r : ℕ} (p : OYJumpHistory a b)
    (c : Fin r → OYParticleConfiguration m) (q : Fin r → ℝ) :
    Measurable (p.cutIndicator c q) := by
  unfold cutIndicator
  apply Finset.measurable_fun_prod
  intro j _
  let g (n : ℕ) : ℝ := if h : n < p.length+1 then
    if p.states ⟨n,h⟩ = c j then 1 else 0 else 0
  have hg : Measurable g := Measurable.of_discrete
  convert hg.comp (measurable_oyLeftJumpCount p.length (q j)) using 1
  funext u
  have hi : oyLeftJumpCount u (q j) < p.length+1 := Nat.lt_succ_of_le (oyLeftJumpCount_le u (q j))
  simp only [g,configurationAt,dite_eq_left hi,Function.comp_apply]
  rfl

theorem cutIndicator_nonneg {r : ℕ} (p : OYJumpHistory a b)
    (c : Fin r → OYParticleConfiguration m) (q : Fin r → ℝ) (u : Fin p.length → ℝ) :
    0 ≤ p.cutIndicator c q u := by
  apply prod_nonneg
  intro j _
  split <;> positivity

theorem cutIndicator_le_one {r : ℕ} (p : OYJumpHistory a b)
    (c : Fin r → OYParticleConfiguration m) (q : Fin r → ℝ) (u : Fin p.length → ℝ) :
    p.cutIndicator c q u ≤ 1 := by
  apply prod_le_one₀
  · intro j _
    split <;> norm_num
  · intro j _
    split <;> norm_num

/-- The indicator of visiting the prescribed configurations is integrable
on the time simplex. -/
theorem integrableOn_cutIndicator {r : ℕ} (p : OYJumpHistory a b)
    (c : Fin r → OYParticleConfiguration m) (q : Fin r → ℝ) (s t : ℝ) :
    IntegrableOn (p.cutIndicator c q) (oyJumpSimplex p.length s t) := by
  let Q := Set.pi Set.univ (fun _ : Fin p.length ↦ Icc s t)
  have hc : IsCompact Q := isCompact_univ_pi (fun _ ↦ isCompact_Icc)
  have hI : Integrable (fun _ : Fin p.length → ℝ ↦ (1:ℝ)) ((volume : Measure (Fin p.length → ℝ)).restrict Q) :=
    (continuous_const.continuousOn.integrableOn_compact hc)
  have hCut : IntegrableOn (p.cutIndicator c q) Q :=
    hI.mono' (p.measurable_cutIndicator c q).aestronglyMeasurable (ae_of_all _ fun u ↦ by
      rw [Real.norm_of_nonneg (p.cutIndicator_nonneg c q u)]
      exact p.cutIndicator_le_one c q u)
  exact hCut.mono_set (fun u hu i _ ↦ Ioo_subset_Icc_self (hu.2 i))

theorem cutIndicator_snoc_of_le {r : ℕ} (j : Fin m) (h : oyAllowedPredecessor b j)
    (p : OYJumpHistory a (oyPredecessor b j h)) (c : Fin r → OYParticleConfiguration m) (q : Fin r → ℝ)
    (u : Fin p.length → ℝ) {v : ℝ} (hQ : ∀ i, q i ≤ v) :
    (OYJumpHistory.snoc j h p).cutIndicator c q (Fin.snoc (α := fun _ ↦ ℝ) u v) = p.cutIndicator c q u := by
  unfold cutIndicator
  apply prod_congr rfl
  intro i _
  rw [configurationAt_snoc_of_le j h p u (hQ i)]

end OYJumpHistory

/-- The number of coincident particle levels of two configurations. -/
@[expose] def oyParticleCollisionMultiplicity {m : ℕ} (a b : OYParticleConfiguration m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, if a.level i = b.level j then 1 else 0

theorem oyParticleCollisionMultiplicity_nonneg {m : ℕ} (a b : OYParticleConfiguration m) :
    0 ≤ oyParticleCollisionMultiplicity a b := by
  unfold oyParticleCollisionMultiplicity
  exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by split <;> positivity

end HalfSpaceKPZ.Polymer
