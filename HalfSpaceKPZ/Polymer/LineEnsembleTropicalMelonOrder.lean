module

public import HalfSpaceKPZ.Polymer.TropicalMelonSuffixSchedule

/-! # Ordering of the lines of a tropical melon -/

noncomputable section
public section

open Set

namespace HalfSpaceKPZ.Polymer

theorem lineEnsembleTropicalPitmanPair_zero_at_start (f : ℕ → C(ℝ,ℝ)) (b : ℕ) (a : ℝ)
    (hf : ∀ i, f i a = 0) (i : ℕ) :
    lineEnsembleTropicalPitmanPair f b a i a = 0 := by
  have hm : pitmanRunningMaximum (f (b+1)-f b) a a = 0 := by
    rw [pitmanRunningMaximum_eq_sSup _ le_rfl]
    simp [hf]
  simp [lineEnsembleTropicalPitmanPair,hf,hm]

theorem lineEnsembleTropicalPitmanSequence_zero_at_start (f : ℕ → C(ℝ,ℝ)) (a : ℝ)
    (order : List ℕ) (hf : ∀ i, f i a = 0) (i : ℕ) :
    lineEnsembleTropicalPitmanSequence f a order i a = 0 := by
  induction order generalizing f with
  | nil => exact hf i
  | cons b order ih =>
    exact ih _ (lineEnsembleTropicalPitmanPair_zero_at_start f b a hf)

theorem lineEnsembleTropicalMelon_zero_at_start (f : ℕ → C(ℝ,ℝ)) (b d : ℕ) (a : ℝ)
    (hf : ∀ i, f i a = 0) (i : ℕ) : lineEnsembleTropicalMelon f b d a i a = 0 :=
  lineEnsembleTropicalPitmanSequence_zero_at_start f a _ hf i

private theorem ascendingSweep_off (f : ℕ → C(ℝ,ℝ)) (a : ℝ) (b n i : ℕ) (hi : i < b) :
    lineEnsembleTropicalPitmanSequence f a (tropicalAscendingOrder b n) i = f i := by
  induction n generalizing b f with
  | zero => rfl
  | succ n ih =>
    rw [tropicalAscendingOrder_succ]
    change lineEnsembleTropicalPitmanSequence (lineEnsembleTropicalPitmanPair f b a) a
      (tropicalAscendingOrder (b+1) n) i = f i
    rw [ih _ _ (by omega)]
    exact lineEnsembleTropicalPitmanPair_off f a (by omega) (by omega)

private theorem ascendingSweep_ordered (f : ℕ → C(ℝ,ℝ)) (a : ℝ) (b n : ℕ)
    (hf : ∀ i, f i a = 0)
    (hTail : ∀ (t : ℝ), a ≤ t → ∀ j, b < j → j < b+n → f (j+1) t ≤ f j t)
    {t : ℝ} (ht : a ≤ t) (j : ℕ) (hb : b ≤ j) (hj : j < b+n) :
    lineEnsembleTropicalPitmanSequence f a (tropicalAscendingOrder b n) (j+1) t ≤
      lineEnsembleTropicalPitmanSequence f a (tropicalAscendingOrder b n) j t := by
  induction n generalizing b f j t with
  | zero => omega
  | succ n ih =>
    let g := lineEnsembleTropicalPitmanPair f b a
    rw [tropicalAscendingOrder_succ]
    change lineEnsembleTropicalPitmanSequence g a (tropicalAscendingOrder (b+1) n) (j+1) t ≤
      lineEnsembleTropicalPitmanSequence g a (tropicalAscendingOrder (b+1) n) j t
    by_cases h : j = b
    · subst j
      rw [ascendingSweep_off g a (b+1) n b (by omega)]
      let D : C(ℝ,ℝ) := f (b+1)-f b
      let M := pitmanRunningMaximum D a
      have hTop (s : ℝ) : g b s = f b s+M s := by simp [g,D,M,lineEnsembleTropicalPitmanPair]
      have hNext (s : ℝ) : g (b+1) s = f (b+1) s-M s := by
        simp [g,D,M,lineEnsembleTropicalPitmanPair,sub_eq_add_neg]
      have hMax : f (b+1) t-f b t ≤ M t := (exists_pitmanRunningMaximum_eq D ht).2 t ⟨ht,le_rfl⟩
      cases n with
      | zero =>
        change g (b+1) t ≤ g b t
        have hNonneg : 0 ≤ M t := by
          have hm := (exists_pitmanRunningMaximum_eq D ht).2 a ⟨le_rfl,ht⟩
          simpa [D,hf,M] using hm
        rw [hTop,hNext]
        linarith
      | succ n =>
        let G := lineEnsembleTropicalPitmanPair g (b+1) a
        rw [tropicalAscendingOrder_succ]
        change lineEnsembleTropicalPitmanSequence G a (tropicalAscendingOrder (b+1+1) n) (b+1) t ≤ _
        rw [ascendingSweep_off G a (b+1+1) n (b+1) (by omega)]
        let E : C(ℝ,ℝ) := g (b+1+1)-g (b+1)
        obtain ⟨⟨s,hs,hM⟩,-⟩ := exists_pitmanRunningMaximum_eq E ht
        have hG : G (b+1) t = g (b+1) t+E s := by
          simp [G,lineEnsembleTropicalPitmanPair,← hM,E]
        have hE : E s ≤ M t := by
          have hOff : g (b+1+1) = f (b+1+1) :=
            lineEnsembleTropicalPitmanPair_off f a (by omega) (by omega)
          have hOrd := hTail s hs.1 (b+1) (by omega) (by omega)
          have hMono : M s ≤ M t := pitmanRunningMaximum_mono D hs.1 hs.2
          change g (b+1+1) s-g (b+1) s ≤ M t
          rw [hOff,hNext]
          linarith
        rw [hG,hNext,hTop]
        linarith
    · apply ih g (b+1) (lineEnsembleTropicalPitmanPair_zero_at_start f b a hf) _ ht j (by omega) (by omega)
      intro s hs i hi hik
      have h₁ : g i = f i := lineEnsembleTropicalPitmanPair_off f a (by omega) (by omega)
      have h₂ : g (i+1) = f (i+1) := lineEnsembleTropicalPitmanPair_off f a (by omega) (by omega)
      rw [h₁,h₂]
      exact hTail s hs i (by omega) (by omega)

/-- The active lines of the triangular melon are ordered from top to bottom
when the input lines start at zero. -/
theorem lineEnsembleTropicalMelon_ordered (f : ℕ → C(ℝ,ℝ)) (b d : ℕ) (a : ℝ)
    (hf : ∀ i, f i a = 0) {t : ℝ} (ht : a ≤ t) ⦃i j : ℕ⦄ (hb : b ≤ i) (hij : i ≤ j)
    (hj : j ≤ b+d) :
    lineEnsembleTropicalMelon f b d a j t ≤ lineEnsembleTropicalMelon f b d a i t := by
  have hAdjacent : ∀ (d b : ℕ) (t : ℝ), a ≤ t → ∀ i, b ≤ i → i < b+d →
      lineEnsembleTropicalMelon f b d a (i+1) t ≤ lineEnsembleTropicalMelon f b d a i t := by
    intro d
    induction d with
    | zero => intro b t ht i hi hu; omega
    | succ d ih =>
      intro b t ht i hi hu
      rw [lineEnsembleTropicalMelon_succ_suffix]
      exact ascendingSweep_ordered _ a b (d+1) (lineEnsembleTropicalMelon_zero_at_start f (b+1) d a hf)
        (fun s hs j hj hj' ↦ ih (b+1) s hs j (by omega) (by omega)) ht i hi hu
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hij
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (hAdjacent d b t ht (i+n) (by omega) (by omega)).trans (ih (by omega) (by omega))

end HalfSpaceKPZ.Polymer
