import AggarwalHuang.PolynomialAlternatingSignRoots

/-!
# The sign on each interval between consecutive simple roots
-/

namespace AggarwalHuang

open Set Polynomial

noncomputable section

def realRootCut {n : ℕ} (r : Fin n → ℝ) (i : Fin (n+1)) : Set ℝ :=
  {y | (∀ j : Fin n, j.val < i.val → r j < y) ∧
      (∀ j : Fin n, i.val ≤ j.val → y < r j)}

theorem ordConnected_realRootCut {n : ℕ} (r : Fin n → ℝ) (i : Fin (n+1)) :
    (realRootCut r i).OrdConnected := Set.ordConnected_iff.mpr <| by
  intro a ha b hb _ y hy
  exact ⟨fun j hi => (ha.1 j hi).trans_le hy.1,fun j hi => hy.2.trans_lt (hb.2 j hi)⟩

/-- A collection of exactly `n` distinct roots excludes all further
zeros of a nonzero polynomial of degree at most `n`. -/
theorem roots_eq_of_full_labels {n : ℕ} {p : Polynomial ℝ} (hp : p ≠ 0) (hD : p.natDegree ≤ n)
    {r : Fin n → ℝ} (hr : StrictMono r) (hR : ∀ j, p.eval (r j) = 0) :
    ∀ y, p.eval y=0 ↔ ∃ j, y=r j := by
  classical
  let T := Finset.univ.image r
  have hS : T ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).2 (hR i))
  have hCard : T.card = n := by simp [T,Finset.card_image_of_injective _ hr.injective]
  have hEq : T=p.roots.toFinset := Finset.eq_of_subset_of_card_le hS
    (p.roots.toFinset_card_le.trans (p.card_roots'.trans (hD.trans_eq hCard.symm)))
  intro y
  change p.IsRoot y ↔ _
  rw [← mem_roots hp,← Multiset.mem_toFinset,← hEq]
  simp [T,eq_comm]

/-- On each root-free interval, the sign agrees with the sign at the
corresponding sample endpoint of the original brackets. -/
theorem exists_interlacing_roots_with_cut_signs {n : ℕ} {p : Polynomial ℝ}
    (hD : p.natDegree ≤ n) (e : Fin (n+1) → ℝ) (he : StrictMono e)
    (hSign : ∀ i : Fin (n+1), 0 < (-1:ℝ)^i.val*p.eval (e i)) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ (∀ i, r i ∈ Ioo (e i.castSucc) (e i.succ)) ∧
      (∀ j, p.eval (r j) = 0) ∧
      (∀ i (y : ℝ), y ∈ realRootCut r i → 0 < (-1:ℝ)^i.val*p.eval y) ∧
      p.roots.Nodup ∧ p.Splits := by
  obtain ⟨r,hr,hBracket,hR,hDeg,hN,hSp⟩ := exists_interlacing_roots_of_alternating hD e he hSign
  have hp : p ≠ 0 := by
    intro h
    have hz := hSign (0 : Fin (n+1))
    rw [h,eval_zero,mul_zero] at hz
    exact (lt_irrefl 0) hz
  have hAll := roots_eq_of_full_labels hp hD hr hR
  refine ⟨r,hr,hBracket,hR,fun i y hy => ?_,hN,hSp⟩
  have hCut : e i ∈ realRootCut r i := by
    constructor
    · intro j hj
      exact (hBracket j).2.trans_le (he.monotone (show j.succ ≤ i from hj))
    · intro j hj
      exact (he.monotone (show i ≤ j.castSucc from hj)).trans_lt (hBracket j).1
  by_contra! h
  let f (z : ℝ) := (-1:ℝ)^i.val*p.eval z
  have hf : Continuous f := continuous_const.mul p.continuous
  obtain ⟨z,hz,hz'⟩ := (ordConnected_realRootCut r i).isPreconnected.intermediate_value hy hCut
    hf.continuousOn (show (0:ℝ) ∈ Icc (f y) (f (e i)) from ⟨h,(hSign i).le⟩)
  have hz0 : p.eval z=0 := (mul_eq_zero.mp hz').resolve_left (pow_ne_zero _ (by norm_num))
  obtain ⟨j,rfl⟩ := (hAll z).mp hz0
  rcases lt_or_ge j.val i.val with hLt | hLe
  · exact (lt_irrefl _) (hz.1 j hLt)
  · exact (lt_irrefl _) (hz.2 j hLe)

/-- Adjoin the interval endpoints to an increasing list of roots. -/
def unitRootEdges {n : ℕ} (r : Fin n → ℝ) : Fin (n+2) → ℝ :=
  Fin.cons 0 (Fin.snoc r 1)

@[simp]
theorem unitRootEdges_zero {n : ℕ} (r : Fin n → ℝ) : unitRootEdges r 0 = 0 := rfl

@[simp]
theorem unitRootEdges_last {n : ℕ} (r : Fin n → ℝ) :
    unitRootEdges r (Fin.last (n+1)) = 1 := by
  rw [show Fin.last (n+1) = (Fin.last n).succ from rfl]
  simp [unitRootEdges]

@[simp]
theorem unitRootEdges_middle {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    unitRootEdges r i.castSucc.succ = r i := by simp [unitRootEdges]

theorem strictMono_unitRootEdges {n : ℕ} {r : Fin n → ℝ} (hr : StrictMono r)
    (hU : ∀ i, r i ∈ Ioo (0:ℝ) 1) : StrictMono (unitRootEdges r) := by
  have hS : StrictMono (Fin.snoc r 1 : Fin (n+1) → ℝ) := by
    intro i j h
    refine Fin.lastCases ?_ (fun j => ?_) j h
    · refine Fin.lastCases ?_ (fun i _ => ?_) i
      · exact fun h => (lt_irrefl _ h).elim
      · simpa only [Fin.snoc_last,Fin.snoc_castSucc] using (hU i).2
    · refine Fin.lastCases ?_ (fun i h => ?_) i
      · exact fun h => ((not_lt_of_ge (Fin.le_last _)) h).elim
      · simpa only [Fin.snoc_castSucc] using hr (Fin.castSucc_lt_castSucc_iff.mp h)
  have hP (j : Fin (n+1)) : 0 < (Fin.snoc r 1 : Fin (n+1) → ℝ) j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simpa only [Fin.snoc_castSucc] using (hU i).1
  intro i j h
  refine Fin.cases ?_ (fun j => ?_) j h
  · exact fun h => ((not_lt_of_ge (Fin.zero_le _)) h).elim
  · refine Fin.cases (fun _ => ?_) (fun i h => ?_) i
    · exact hP j
    · exact hS (Fin.succ_lt_succ_iff.mp h)

end
end AggarwalHuang
