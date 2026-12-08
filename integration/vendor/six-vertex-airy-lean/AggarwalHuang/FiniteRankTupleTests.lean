import AggarwalHuang.HermiteEdgePaths

/-!
# Factorial tuple tests on finitely many ordered ranks
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams Brownian Dyson Airy LineEnsemble
open scoped ENNReal BoundedContinuousFunction

noncomputable section

def rankSiteEmbedding (T : Finset ℝ) (r : ℕ) : (T × Fin r) ↪ (T × ℕ) :=
  ⟨fun z => (z.1,z.2.val),fun _ _ h =>
    Prod.ext (congrArg (fun w : T × ℕ => w.1) h) (Fin.ext (congrArg (fun w : T × ℕ => w.2) h))⟩

private def rankTupleEmbedding (T : Finset ℝ) (k r : ℕ) :
    (Fin k ↪ (T × Fin r)) ↪ (Fin k → T × ℕ) :=
  ⟨fun z i => rankSiteEmbedding T r (z i), fun _ _ h =>
    Function.Embedding.ext fun i => (rankSiteEmbedding T r).injective (congrFun h i)⟩

def rankTupleFinset (T : Finset ℝ) (k r : ℕ) : Finset (Fin k → T × ℕ) :=
  Finset.univ.map (rankTupleEmbedding T k r)

theorem mem_rankTupleFinset {T : Finset ℝ} {k r : ℕ} {z : Fin k → T × ℕ} :
    z ∈ rankTupleFinset T k r ↔ Function.Injective z ∧ ∀ i, (z i).2 < r := by
  constructor
  · intro h
    obtain ⟨z',_,rfl⟩ := Finset.mem_map.mp h
    exact ⟨(rankSiteEmbedding T r).injective.comp z'.injective,fun i => (z' i).2.isLt⟩
  · rintro ⟨hz,hR⟩
    let Q : Fin k ↪ (T × Fin r) :=
      ⟨fun i => ((z i).1,⟨(z i).2,hR i⟩),fun i j h => hz
        (Prod.ext (congrArg (fun q : T × Fin r => q.1) h) (congrArg (fun q : T × Fin r => q.2.val) h))⟩
    exact Finset.mem_map.mpr ⟨Q,Finset.mem_univ _,by funext i; exact Prod.eta _⟩

theorem rankTupleFinset_mono (T : Finset ℝ) (k : ℕ) : Monotone (rankTupleFinset T k) :=
  fun _ _ h _ hz => mem_rankTupleFinset.mpr
    ⟨(mem_rankTupleFinset.mp hz).1,fun i => ((mem_rankTupleFinset.mp hz).2 i).trans_le h⟩

def evaluateRankTuple {T : Finset ℝ} {k : ℕ} (z : Fin k → T × ℕ) (L : Ensemble) :
    Fin k → T × ℝ :=
  fun i => ((z i).1,L (z i).2 (z i).1.val)

theorem continuous_evaluateRankTuple {T : Finset ℝ} {k : ℕ} (z : Fin k → T × ℕ) :
    Continuous (evaluateRankTuple z) := by
  unfold evaluateRankTuple
  refine continuous_pi fun i => continuous_const.prodMk ?_
  exact (continuous_eval_const (x := (z i).1.val)).comp (continuous_apply (z i).2)

def rankTupleSum {T : Finset ℝ} {k : ℕ} (r : ℕ)
    (g : (Fin k → T × ℝ) → ℝ) (L : Ensemble) : ℝ :=
  ∑ z ∈ rankTupleFinset T k r, g (evaluateRankTuple z L)

def rankTupleSumBCF {T : Finset ℝ} {k : ℕ} (r : ℕ)
    (g : (Fin k → T × ℝ) →ᵇ ℝ) : Ensemble →ᵇ ℝ :=
  ∑ z ∈ rankTupleFinset T k r, g.compContinuous ⟨evaluateRankTuple z,continuous_evaluateRankTuple z⟩

@[simp]
theorem rankTupleSumBCF_apply {T : Finset ℝ} {k : ℕ} (r : ℕ)
    (g : (Fin k → T × ℝ) →ᵇ ℝ) (L : Ensemble) :
    rankTupleSumBCF r g L = rankTupleSum r g L := by
  simp [rankTupleSumBCF,rankTupleSum]

theorem rankTupleSum_ofReal_eq_prelimit {T : Finset ℝ} {m n k : ℕ}
    (e : Fin (m+1) ≃ T) {g : (Fin k → T × ℝ) → ℝ} (hg : ∀ z, 0 ≤ g z) (p : BridgeFamily n) :
    ENNReal.ofReal (rankTupleSum n g (softEdgeEnsemble n p)) =
      softEdgeTupleMass e (ENNReal.ofReal ∘ g)
        (observeSoftEdgeDysonList n (fun i => (e i).val) p) := by
  let E : (Fin (m+1) × Fin n) ≃ (T × Fin n) := Equiv.prodCongr e Fin.revPerm
  let F : (Fin k ↪ (Fin (m+1) × Fin n)) ≃ (Fin k ↪ (T × Fin n)) :=
    (Equiv.refl (Fin k)).embeddingCongr E
  unfold rankTupleSum rankTupleFinset softEdgeTupleMass
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hg _),Finset.sum_map,← Equiv.sum_comp F]
  apply Finset.sum_congr rfl
  intro z _
  congr 2
  funext i
  apply Prod.ext
  · rfl
  · change softEdgeTopRankObservation n (e (z i).1).val ((z i).2.rev.val+1) p
      ⟨(z i).2.rev.val,Nat.lt_succ_self _⟩ =
      observeSoftEdgeDysonList n (fun i => (e i).val) p (z i).1 (z i).2
    rw [softEdgeTopRankObservation,dif_pos (z i).2.rev.isLt]
    have h : Fin.rev ⟨(z i).2.rev.val,(z i).2.rev.isLt⟩ = (z i).2 := Fin.rev_rev _
    rw [h]
    rfl

theorem rankTupleSum_ofReal_iSup {T : Finset ℝ} {k : ℕ}
    {g : (Fin k → T × ℝ) → ℝ} (hg : ∀ z, 0 ≤ g z) (L : Ensemble) :
    (⨆ r : ℕ, ENNReal.ofReal (rankTupleSum r g L)) =
      sumDistinctPoints T k L (ENNReal.ofReal ∘ g) := by
  classical
  let f (z : Fin k → T × ℕ) := if Function.Injective z then
    ENNReal.ofReal (g (evaluateRankTuple z L)) else 0
  have hSum (r : ℕ) : ENNReal.ofReal (rankTupleSum r g L) =
      ∑ z ∈ rankTupleFinset T k r, f z := by
    rw [rankTupleSum,ENNReal.ofReal_sum_of_nonneg (fun _ _ => hg _)]
    exact Finset.sum_congr rfl fun z hz => (if_pos (mem_rankTupleFinset.mp hz).1).symm
  simp_rw [hSum]
  change (⨆ r : ℕ, ∑ z ∈ rankTupleFinset T k r, f z) = ∑' z, f z
  rw [ENNReal.tsum_eq_iSup_sum]
  apply le_antisymm
  · exact iSup_le fun r => le_iSup (fun s : Finset (Fin k → T × ℕ) => ∑ z ∈ s, f z) _
  · apply iSup_le
    intro s
    let C := s.filter Function.Injective
    have hC (z : Fin k → T × ℕ) (hz : z ∈ C) : Function.Injective z :=
      (Finset.mem_filter.mp hz).2
    let r : ℕ := 1 + C.sup (fun z => Finset.univ.sup (fun i => (z i).2))
    have hSub : C ⊆ rankTupleFinset T k r := fun z hz => mem_rankTupleFinset.mpr
      ⟨hC z hz,fun i => by
        have h₁ : (z i).2 ≤ Finset.univ.sup (fun j : Fin k => (z j).2) :=
          Finset.le_sup (f := fun j : Fin k => (z j).2) (Finset.mem_univ i)
        have h₂ : Finset.univ.sup (fun j : Fin k => (z j).2) ≤
            C.sup (fun q => Finset.univ.sup (fun j => (q j).2)) :=
          Finset.le_sup (f := fun q : Fin k → T × ℕ => Finset.univ.sup (fun j => (q j).2)) hz
        unfold r
        omega⟩
    have hF : (∑ z ∈ s, f z) = ∑ z ∈ C, f z := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : Function.Injective z <;> simp [f,hz]
    rw [hF]
    exact (Finset.sum_le_sum_of_subset hSub).trans (le_iSup (fun r => ∑ z ∈ rankTupleFinset T k r, f z) r)

end

end AggarwalHuang
