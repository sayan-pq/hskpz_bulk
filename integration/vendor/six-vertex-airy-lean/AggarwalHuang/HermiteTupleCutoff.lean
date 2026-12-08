import AggarwalHuang.FiniteRankTupleTests
import AggarwalHuang.HermiteWeightedCorrelation

/-!
# Uniform truncation of factorial tests by rank

When a selected tuple above the threshold uses a rank outside the
retained set, there are many points in the same region. One extra
factorial moment controls the discarded mass.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams Brownian Dyson Airy LineEnsemble
open scoped ENNReal Topology BoundedContinuousFunction

noncomputable section

def finiteRankRegionCount (T : Finset ℝ) (n : ℕ) (A : Set (T × ℝ)) (L : Ensemble) : ℕ :=
  Nat.card {z : T × Fin n // (z.1,L z.2.val z.1.val) ∈ A}

theorem finiteRankRegionCount_eq_prelimit {T : Finset ℝ} {m n : ℕ}
    (e : Fin (m+1) ≃ T) (A : Set (T × ℝ)) (p : BridgeFamily n) :
    finiteRankRegionCount T n A (softEdgeEnsemble n p) = softEdgeRegionCount e A
      (observeSoftEdgeDysonList n (fun i => (e i).val) p) := by
  let E : (Fin (m+1) × Fin n) ≃ (T × Fin n) := Equiv.prodCongr e Fin.revPerm
  have h (i : Fin (m+1) × Fin n) :
      softEdgeEnsemble n p (E i).2.val (E i).1.val =
        observeSoftEdgeDysonList n (fun i => (e i).val) p i.1 i.2 := by
    change softEdgeTopRankObservation n (e i.1).val (i.2.rev.val+1) p
      ⟨i.2.rev.val,Nat.lt_succ_self _⟩ = _
    rw [softEdgeTopRankObservation,dif_pos i.2.rev.isLt]
    have h' : Fin.rev ⟨i.2.rev.val,i.2.rev.isLt⟩ = i.2 := Fin.rev_rev _
    rw [h']
    rfl
  unfold finiteRankRegionCount softEdgeRegionCount
  symm
  apply Nat.card_congr
  apply E.subtypeEquiv
  intro i
  rw [h]
  rfl

private theorem rank_lt_of_finiteRankRegionCount_le {T : Finset ℝ} {n r : ℕ}
    {a : ℝ} {L : Ensemble} (hL : ∀ t : T, Antitone (fun j : Fin n => L j.val t.val))
    (hC : finiteRankRegionCount T n (verticalRegionAbove T a) L ≤ r)
    (t : T) (j : Fin n) (hj : a ≤ L j.val t.val) : j.val < r := by
  by_contra! h
  let C := {z : T × Fin n // (z.1,L z.2.val z.1.val) ∈ verticalRegionAbove T a}
  let F (i : Fin (r+1)) : C :=
    ⟨(t,⟨i.val,i.isLt.trans_le (Nat.succ_le_of_lt (h.trans_lt j.isLt))⟩),
      hj.trans (hL t (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) h))⟩
  have hF : Function.Injective F := fun i j he =>
    Fin.ext (congrArg (fun w : C => w.val.2.val) he)
  have hc : r+1 ≤ Nat.card C := by simpa using Nat.card_le_card_of_injective F hF
  exact (Nat.not_succ_le_self r) (hc.trans hC)

private theorem rankTupleSum_eq_of_regionCount_le {T : Finset ℝ} {n r k : ℕ}
    {a : ℝ} {g : (Fin k → T × ℝ) → ℝ} (hSupport : ∀ z,
      z ∉ Set.univ.pi (fun _ : Fin k => verticalRegionAbove T a) → g z = 0)
    {L : Ensemble} (hL : ∀ t : T, Antitone (fun j : Fin n => L j.val t.val))
    (hr : r ≤ n) (hC : finiteRankRegionCount T n (verticalRegionAbove T a) L ≤ r) :
    rankTupleSum n g L = rankTupleSum r g L := by
  symm
  apply Finset.sum_subset (rankTupleFinset_mono T k hr)
  intro z hz hrz
  apply hSupport
  intro hMem
  apply hrz
  refine mem_rankTupleFinset.mpr ⟨(mem_rankTupleFinset.mp hz).1,?_⟩
  intro i
  exact rank_lt_of_finiteRankRegionCount_le hL hC (z i).1
    ⟨(z i).2,(mem_rankTupleFinset.mp hz).2 i⟩ (hMem i (mem_univ _))

private def finiteRegionTest {T : Finset ℝ} (A : Set (T × ℝ)) (k : ℕ) :
    (Fin k → T × ℝ) → ℝ := (Set.univ.pi (fun _ : Fin k => A)).indicator (fun _ => 1)

private theorem finiteRegionTest_nonneg {T : Finset ℝ} (A : Set (T × ℝ)) (k : ℕ) (z : Fin k → T × ℝ) :
    0 ≤ finiteRegionTest A k z := Set.indicator_nonneg (fun _ _ => zero_le_one) _

private theorem ofReal_finiteRegionTest {T : Finset ℝ} (A : Set (T × ℝ)) (k : ℕ) :
    ENNReal.ofReal ∘ finiteRegionTest A k = regionTupleTest T A k := by
  funext z
  unfold finiteRegionTest regionTupleTest
  by_cases h : z ∈ Set.univ.pi (fun _ : Fin k => A) <;> simp [h]

private theorem rankTupleSum_regionTest_eq_descFactorial {T : Finset ℝ} {m n : ℕ}
    (e : Fin (m+1) ≃ T) (A : Set (T × ℝ)) (k : ℕ) (p : BridgeFamily n) :
    rankTupleSum n (finiteRegionTest A k) (softEdgeEnsemble n p) =
      ((finiteRankRegionCount T n A (softEdgeEnsemble n p)).descFactorial k:ℝ) := by
  have h := rankTupleSum_ofReal_eq_prelimit e (finiteRegionTest_nonneg A k) p
  rw [ofReal_finiteRegionTest,softEdgeTupleMass_region_eq_descFactorial,
    ← finiteRankRegionCount_eq_prelimit e] at h
  have hN : 0 ≤ rankTupleSum n (finiteRegionTest A k) (softEdgeEnsemble n p) :=
    Finset.sum_nonneg fun z _ => finiteRegionTest_nonneg A k _
  simpa only [ENNReal.toReal_ofReal hN,ENNReal.toReal_natCast] using congrArg ENNReal.toReal h

theorem ae_antitone_softEdgeEnsemble_prefix {n : ℕ} (hn : 0 < n) (T : Finset ℝ) :
    ∀ᵐ p : BridgeFamily n ∂hermitianBridgeFamilyMeasure n,
      ∀ t : T, Antitone (fun j : Fin n => softEdgeEnsemble n p j.val t.val) := by
  have hM : ∀ᵐ p : BridgeFamily n ∂hermitianBridgeFamilyMeasure n,
      ∀ t : T, Monotone (observeSoftEdgeDysonAt n t.val p) :=
    ae_all_iff.mpr fun t => ae_monotone_observeSoftEdgeDysonAt hn t.val
  filter_upwards [hM] with p hp
  intro t i j hij
  change softEdgeTopRankObservation n t.val (j.val+1) p ⟨j.val,Nat.lt_succ_self _⟩ ≤
    softEdgeTopRankObservation n t.val (i.val+1) p ⟨i.val,Nat.lt_succ_self _⟩
  simp only [softEdgeTopRankObservation,dif_pos i.isLt,dif_pos j.isLt]
  exact hp t (Fin.rev_le_rev.mpr hij)

theorem rankTupleSum_sub_le_descFactorial {T : Finset ℝ} {m n k r : ℕ}
    (e : Fin (m+1) ≃ T) {a B : ℝ} {g : (Fin k → T × ℝ) → ℝ}
    (hB : 0 ≤ B) (hg : ∀ z, 0 ≤ g z) (hG : ∀ z, g z ≤ B)
    (hSupport : ∀ z, z ∉ Set.univ.pi (fun _ : Fin k => verticalRegionAbove T a) → g z = 0)
    (hkr : k < r) (hr : r ≤ n) (p : BridgeFamily n)
    (hP : ∀ t : T, Antitone (fun j : Fin n => softEdgeEnsemble n p j.val t.val)) :
    rankTupleSum n g (softEdgeEnsemble n p) - rankTupleSum r g (softEdgeEnsemble n p) ≤
      (B/((r:ℝ)-k)) *
        ((finiteRankRegionCount T n (verticalRegionAbove T a) (softEdgeEnsemble n p)).descFactorial (k+1):ℝ) := by
  let A := verticalRegionAbove T a
  let L := softEdgeEnsemble n p
  let N := finiteRankRegionCount T n A L
  have hDenom : 0 < (r:ℝ)-k := sub_pos.mpr (by exact_mod_cast hkr)
  by_cases hN : N ≤ r
  · rw [rankTupleSum_eq_of_regionCount_le hSupport hP hr hN,sub_self]
    exact mul_nonneg (div_nonneg hB hDenom.le) (Nat.cast_nonneg _)
  have hNr : r < N := lt_of_not_ge hN
  have hR : 0 ≤ rankTupleSum r g L := Finset.sum_nonneg fun z _ => hg _
  have hUpper : rankTupleSum n g L ≤ B*(N.descFactorial k:ℝ) := by
    rw [← rankTupleSum_regionTest_eq_descFactorial e A k p]
    unfold rankTupleSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z _
    change g (evaluateRankTuple z L) ≤ B*finiteRegionTest A k (evaluateRankTuple z L)
    by_cases hz : evaluateRankTuple z L ∈ Set.univ.pi (fun _ : Fin k => A)
    · rw [finiteRegionTest,indicator_of_mem hz,mul_one]
      exact hG _
    · rw [hSupport _ hz,finiteRegionTest,indicator_of_notMem hz,mul_zero]
  have hFactor : (N.descFactorial (k+1):ℝ) = ((N:ℝ)-k)*(N.descFactorial k:ℝ) := by
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (hkr.le.trans hNr.le)]
  have hCoeff : 1 ≤ ((N:ℝ)-k)/((r:ℝ)-k) := by
    apply (le_div_iff₀ hDenom).mpr
    rw [one_mul]
    exact sub_le_sub_right (by exact_mod_cast hNr.le) _
  calc
    _ ≤ rankTupleSum n g L := sub_le_self _ hR
    _ ≤ B*(N.descFactorial k:ℝ) := hUpper
    _ ≤ (((N:ℝ)-k)/((r:ℝ)-k))*(B*(N.descFactorial k:ℝ)) :=
      le_mul_of_one_le_left (mul_nonneg hB (Nat.cast_nonneg _)) hCoeff
    _ = _ := by rw [hFactor]; ring

end

end AggarwalHuang
