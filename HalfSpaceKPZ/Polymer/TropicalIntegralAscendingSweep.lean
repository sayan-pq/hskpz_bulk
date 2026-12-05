module

public import HalfSpaceKPZ.Polymer.TropicalIntegralAdjacentRouting
public import HalfSpaceKPZ.Polymer.TropicalRankThreeWordSweep

/-! # Unit-letter routing under an ascending sequence of Pitman pairs -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

/-- Apply the adjacent Pitman pairs at the first k indices in ascending order. -/
@[expose] def tropicalAscendingSweep (f : ℕ → C(ℝ,ℝ)) (a : ℝ) : ℕ → (ℕ → C(ℝ,ℝ))
  | 0 => f
  | k+1 => lineEnsembleTropicalPitmanPair (tropicalAscendingSweep f a k) k a

theorem tropicalAscendingSweep_apply_of_gt (f : ℕ → C(ℝ,ℝ)) (a : ℝ) {i k : ℕ}
    (hki : k < i) : tropicalAscendingSweep f a k i = f i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tropicalAscendingSweep,lineEnsembleTropicalPitmanPair_off _ _ (by omega) (by omega)]
    exact ih (by omega)

theorem tropicalAscendingSweep_apply_of_lt (f : ℕ → C(ℝ,ℝ)) (a : ℝ) {i k n : ℕ}
    (hik : i < k) (hkn : k ≤ n) :
    tropicalAscendingSweep f a n i = tropicalAscendingSweep f a k i := by
  induction hkn with
  | refl => rfl
  | @step n hn ih =>
    have hi : i < n := hik.trans_le hn
    rw [tropicalAscendingSweep,lineEnsembleTropicalPitmanPair_off (base:=n) (n:=i) _ _
      (by omega) (by omega),ih]

/-- Track the index of a unit ramp after each Pitman pair. -/
@[expose] def integralSweepLetter (x y : ℕ → ℤ) (source : ℕ) : ℕ → ℕ
  | 0 => source
  | k+1 => tropicalPitmanLetterDestination k (integralSweepLetter x y source k) (x k = y k)

/-- The final slope index is the combinatorial forward route. -/
theorem integralSweepLetter_eq_route {n : ℕ} (x y : ℕ → ℤ) (j : Option (Fin n)) :
    integralSweepLetter x y (j.elim 0 (fun i ↦ i.val+1)) n =
      (integralAdjacentRoute x y j).val := by
  cases j with
  | none =>
    induction n with
    | zero => rfl
    | succ n ih =>
      change integralSweepLetter x y 0 (n+1) = 0
      rw [integralSweepLetter,show integralSweepLetter x y 0 n = 0 from ih,
        tropicalPitmanLetterDestination,ite_eq_right (by intro h; have := h.1; omega)]
  | some j =>
    let s := j.val+1
    have hInit : ∀ k ≤ j.val, integralSweepLetter x y s k = s := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [integralSweepLetter,ih (by omega),tropicalPitmanLetterDestination]
        exact ite_eq_right (by intro h; have := h.1; dsimp [s] at *; omega)
    have hAt : integralSweepLetter x y s (j.val+1) = (integralAdjacentRoute x y (some j)).val := by
      rw [integralSweepLetter,hInit _ le_rfl]
      simp only [s,tropicalPitmanLetterDestination,integralAdjacentRoute,true_and]
      split_ifs <;> rfl
    have hBound : integralSweepLetter x y s (j.val+1) ≤ j.val+1 := by
      rw [hAt]
      by_cases he : x j.val = y j.val <;> simp [integralAdjacentRoute,he]
    have hStable : ∀ k ≥ j.val+1, integralSweepLetter x y s k =
        integralSweepLetter x y s (j.val+1) := by
      intro k hk
      induction hk with
      | refl => rfl
      | @step k hk ih =>
        have hPast : integralSweepLetter x y s (j.val+1) ≤ k := hBound.trans hk
        rw [integralSweepLetter,ih,tropicalPitmanLetterDestination]
        exact ite_eq_right (by intro h; rw [h.1] at hPast; omega)
    exact (hStable n (by have := j.isLt; omega)).trans hAt

/-- When the sweep meets integral interlacing rows at the left endpoint, one
unit ramp follows the same route as the combinatorial insertion. -/
theorem tropicalAscendingSweep_unitLetter (f : ℕ → C(ℝ,ℝ)) {a s : ℝ} (has : a ≤ s)
    {n : ℕ} {x y : ℕ → ℤ} (hxy : integralAdjacentInterlaces n x y) (j : Option (Fin n))
    (hx : ∀ i < n+1, tropicalAscendingSweep f a n i s = (x i:ℝ))
    (hy : ∀ i < n, f (i+1) s = (y i:ℝ))
    (hf : ∀ i t, t ∈ Icc (0:ℝ) 1 →
      f i (s+t) = f i s+(if i=j.elim 0 (fun k ↦ k.val+1) then t else 0)) :
    ∀ i t, t ∈ Icc (0:ℝ) 1 →
      tropicalAscendingSweep f a n i (s+t) = tropicalAscendingSweep f a n i s+
        (if i=(integralAdjacentRoute x y j).val then t else 0) := by
  let source := j.elim 0 (fun k ↦ k.val+1)
  have hStage (k : ℕ) (hk : k ≤ n) :
      ∀ i t, t ∈ Icc (0:ℝ) 1 →
        tropicalAscendingSweep f a k i (s+t) = tropicalAscendingSweep f a k i s+
          (if i=integralSweepLetter x y source k then t else 0) := by
    induction k with
    | zero => exact hf
    | succ k ih =>
      let g := tropicalAscendingSweep f a k
      let v (i : ℕ) := g i s
      let gShift (i : ℕ) := (g i).comp ⟨fun t ↦ s+t,continuous_const.add continuous_id⟩
      let old := pitmanRunningMaximum (g (k+1)-g k) a s
      have hLower : v (k+1) = (y k:ℝ) := by
        change tropicalAscendingSweep f a k (k+1) s = _
        rw [tropicalAscendingSweep_apply_of_gt f a (by omega)]
        exact hy k (by omega)
      have hUpper : v k+old = (x k:ℝ) := by
        have he : tropicalAscendingSweep f a n k = tropicalAscendingSweep f a (k+1) k :=
          tropicalAscendingSweep_apply_of_lt f a (by omega) hk
        have hh := hx k (by omega)
        rw [he,tropicalAscendingSweep] at hh
        simpa only [lineEnsembleTropicalPitmanPair,ContinuousMap.coe_mk,ite_true] using hh
      have hGapEq : v (k+1)-v k = old ↔ x k = y k := by
        constructor
        · intro hh
          have he : (x k:ℝ) = (y k:ℝ) := by linarith only [hh,hLower,hUpper]
          exact_mod_cast he
        · intro hh
          rw [hh] at hUpper
          linarith only [hLower,hUpper]
      have hGap : v (k+1)-v k = old ∨ v (k+1)-v k+1 ≤ old := by
        by_cases hh : x k = y k
        · exact Or.inl (hGapEq.mpr hh)
        · right
          have hI : y k+1 ≤ x k := by have := (hxy k (by omega)).2; omega
          have hR : (y k:ℝ)+1 ≤ x k := by exact_mod_cast hI
          linarith only [hR,hLower,hUpper]
      have hIn (i t) (ht : t ∈ Icc (0:ℝ) 1) :
          gShift i t = v i+(if i=integralSweepLetter x y source k then t else 0) :=
        ih (by omega) i t ht
      intro i t ht
      have hCut : tropicalPitmanPairFromMaximum gShift k old i t =
          lineEnsembleTropicalPitmanPair g k a i (s+t) :=
        tropicalPitmanPairFromMaximum_cut_of_shifts has ht.1 (by intros; rfl) (by intros; rfl) rfl
      rw [tropicalAscendingSweep,← hCut,tropicalPitmanPairFromMaximum_unitLetter _ v _ _ _ hIn hGap i t ht]
      simp only [integralSweepLetter,tropicalPitmanLetterDestination,hGapEq]
      rfl
  intro i t ht
  simpa only [source,integralSweepLetter_eq_route] using hStage n le_rfl i t ht

end HalfSpaceKPZ.Polymer
