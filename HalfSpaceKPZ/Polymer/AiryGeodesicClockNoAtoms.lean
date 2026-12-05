module

public import HalfSpaceKPZ.Polymer.AiryGapEndpointOscillation
public import HalfSpaceKPZ.Polymer.LineEnsembleLastPassageLineCut
public import HalfSpaceKPZ.Polymer.LineEnsembleInfiniteGeodesic
public import HalfSpaceKPZ.Polymer.LineEnsemblePitmanClock

/-! # Avoidance of deterministic clock values by Airy geodesics -/

noncomputable section
public section

open Filter MeasureTheory Set

namespace HalfSpaceKPZ.Polymer

/-- Left oscillations of the adjacent gaps prevent any interior jump of
a maximizing clock from taking the specified value after the start. -/
theorem lineEnsembleGeodesic_clock_ne_of_left_gap_oscillation
    (f : ℕ → C(ℝ,ℝ)) (a : ℝ)
    (hGap : ∀ r : ℕ, ∀ b < a, ∃ w ∈ Ioo b a, f (r+1) a-f r a < f (r+1) w-f r w)
    {base n : ℕ} {s t : ℝ} (hs : s < a) {p : Fin (n+2) → ℝ}
    (hp : p ∈ lineEnsembleGeodesicSet f base n s t)
    (i : Fin n) : p i.castSucc.succ ≠ a := by
  intro hi
  let P (j : ℕ) := ∃ hj : j < n+2, a ≤ p ⟨j,hj⟩
  have hP : ∃ j, P j := ⟨i.val+1,by omega,hi.ge⟩
  let j := Nat.find hP
  obtain ⟨hj,hAt⟩ := Nat.find_spec hP
  have hLe : j ≤ i.val+1 := Nat.find_min' hP ⟨by omega,hi.ge⟩
  have hPos : 0 < j := by
    by_contra! h0
    have he : (⟨j,hj⟩ : Fin (n+2)) = 0 := Fin.ext (by simpa using h0.antisymm (Nat.zero_le _))
    rw [he,hp.1.2.1] at hAt
    exact hs.not_ge hAt
  let k : Fin n := ⟨j-1,by omega⟩
  have hJ : k.val+1 = j := by unfold k; simp only; omega
  have he : k.castSucc.succ = (⟨j,hj⟩ : Fin (n+2)) := Fin.ext hJ
  have hEq : p k.castSucc.succ = a := by
    rw [he]
    exact le_antisymm ((hp.1.1 (show (⟨j,hj⟩ : Fin (n+2)) ≤ i.castSucc.succ from hLe)).trans_eq hi) hAt
  have hPrev : p k.castSucc.castSucc < a := by
    by_contra! hPrev
    exact Nat.find_min hP (show k.val < j by omega) ⟨by omega,hPrev⟩
  let r := base+(n-k.succ.val)
  let D := f (r+1)-f r
  obtain ⟨w,hw,hW⟩ := hGap r (p k.castSucc.castSucc) hPrev
  have hNext : a ≤ p k.succ.succ := hEq ▸ hp.1.1 (show k.castSucc.succ ≤ k.succ.succ by
    change k.val+1 ≤ k.val+1+1
    omega)
  have hxy : p k.castSucc.castSucc ≤ p k.succ.succ := hPrev.le.trans hNext
  have hBound := (exists_pitmanRunningMaximum_eq D hxy).2
  have hMax := lineEnsembleGeodesic_clock_maximizes_gap f hp k
  change D (p k.castSucc.succ) = _ at hMax
  rw [hEq] at hMax
  have hContra : D w ≤ D a := (hBound w ⟨hw.1.le,hw.2.le.trans hNext⟩).trans_eq hMax.symm
  exact hW.not_ge hContra

/-- At a deterministic time, almost surely no finite Airy geodesic started
strictly earlier has an interior jump there. The event works for all starts,
targets, and finite rank blocks. -/
theorem ae_airyFiniteGeodesic_clock_ne (a : ℝ) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ {base n : ℕ} {s t : ℝ}, s < a →
      ∀ p ∈ lineEnsembleGeodesicSet f base n s t,
        ∀ i : Fin n, p i.castSucc.succ ≠ a := by
  have h (r : ℕ) := ae_parabolicAiryGap_oscillates_from_left (r+1) r (by omega) a
  filter_upwards [ae_all_iff.mpr h] with f hf
  intro base n s t hs p hp i
  exact lineEnsembleGeodesic_clock_ne_of_left_gap_oscillation
    f a (fun r b hb ↦ (hf r b hb).2) hs hp i

/-- An infinite optimizing clock can equal a fixed deterministic time only
if it never visits an earlier time. -/
theorem ae_airyInfiniteGeodesic_clock_ne_of_earlier (a : ℝ) :
    ∀ᵐ f ∂parabolicAiryRankedPathLaw, ∀ (base : ℕ) (y : ℝ) (c : ℕ → ℝ),
      IsInfiniteLineEnsembleGeodesic f base y c →
        (∃ v : ℕ, c v < a) → ∀ r : ℕ, c (r+1) ≠ a := by
  filter_upwards [ae_airyFiniteGeodesic_clock_ne a] with f hf
  rintro base y c hc ⟨v,hv⟩ r
  let n := max (r+1) v
  let i : Fin n := ⟨n-(r+1),by
    have hn : r+1 ≤ n := le_max_left _ _
    omega⟩
  have hs : c (n+1) < a := (hc.2.1 ((le_max_right (r+1) v).trans (Nat.le_succ _))).trans_lt hv
  have he := hf hs (lineEnsembleSuffixFromReverse n c) (hc.2.2 n) i
  have hIdx : n+1-i.castSucc.succ.val = r+1 := by
    have hn : r+1 ≤ n := le_max_left _ _
    simp only [Fin.val_succ,Fin.val_castSucc,i]
    omega
  rwa [lineEnsembleSuffixFromReverse,hIdx] at he

end HalfSpaceKPZ.Polymer
