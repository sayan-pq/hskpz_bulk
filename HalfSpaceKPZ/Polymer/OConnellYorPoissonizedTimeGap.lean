module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonizedOccupation
public import HalfSpaceKPZ.Heat.TimeSimplexProduct

/-! # Integrating the terminal spatial increment envelope -/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem oyPathTimes_cons_split {m : ℕ} (s t : ℝ) (a : Fin (m+1) → ℝ) :
    oyPathTimes s t a = Fin.cons s (oyPathTimes (a 0) t (a ∘ Fin.succ)) := by
  have h : a = Fin.cons (a 0) (a ∘ Fin.succ) := (Fin.cons_self_tail a).symm
  conv_lhs => rw [h]
  simp only [oyPathTimes,Fin.cons_snoc_eq_snoc_cons]

private def oyOrderGaps {m : ℕ} (s t : ℝ) (q : Fin m → ℝ) (j : Fin (m+1)) : ℝ :=
  oyPathTimes s t q j.succ-oyPathTimes s t q j.castSucc

private theorem oyOrderGaps_first {m : ℕ} (s t : ℝ) (q : Fin (m+1) → ℝ) :
    oyOrderGaps s t q 0 = q 0-s := by simp [oyOrderGaps,oyPathTimes]

private theorem oyOrderGaps_tail {m : ℕ} (s t : ℝ) (q : Fin (m+1) → ℝ) (i : Fin (m+1)) :
    oyOrderGaps s t q i.succ = oyOrderGaps (q 0) t (q ∘ Fin.succ) i := by
  conv_lhs => unfold oyOrderGaps; rw [oyPathTimes_cons_split]
  simp only [Fin.cons_succ,Fin.castSucc_succ,oyOrderGaps]

/-- The inverse square-root weights on the intermediate links and the
terminal exponent `-3/4` are the standard time-gap chain at `β=1/4`. -/
theorem timeGapChain_quarter_eq_oyNoiseGapWeight {m : ℕ} {t : ℝ} (ht : 0 < t)
    {z : Fin m → ℝ × ℝ} (hO : z ∈ orderedSimplex m) (hI : ∀ j, (z j).2 ∈ Ioo 0 t) :
    timeGapChain (1/4) m 0 t (Prod.snd ∘ z) =
      (∏ j : Fin m, (√(oyNoiseGaps t z j.castSucc))⁻¹)*
        oyNoiseGaps t z (Fin.last m)^(-(3/4:ℝ)) := by
  suffices h : ∀ (m : ℕ) (s t : ℝ) (hst : s < t) (q : Fin m → ℝ),
      q ∈ oyJumpSimplex m s t → timeGapChain (1/4) m s t q =
        (∏ j : Fin m, (√(oyOrderGaps s t q j.castSucc))⁻¹)*
          oyOrderGaps s t q (Fin.last m)^(-(3/4:ℝ)) by
    exact h m 0 t ht (Prod.snd ∘ z) ⟨hO,hI⟩
  intro n s t hst q hq
  induction n generalizing s with
  | zero =>
    rw [timeGapChain_zero _ _ _ hst,Fin.prod_univ_zero,one_mul]
    have hE : oyOrderGaps s t q (Fin.last 0) = t-s := by
      unfold oyOrderGaps
      change Fin.snoc (α := fun _ ↦ ℝ) q t (Fin.last 0)-s = _
      rw [Fin.snoc_last]
    rw [hE]
    norm_num
  | succ n ih =>
    have hTail : q ∘ Fin.succ ∈ oyJumpSimplex n (q 0) t :=
      ⟨fun i j hij ↦ hq.1 (Fin.succ_lt_succ_iff.mpr hij),
        fun j ↦ ⟨hq.1 (Fin.succ_pos j),(hq.2 j.succ).2⟩⟩
    rw [timeGapChain_succ _ _ _ n q (hq.2 0),ih (q 0) (hq.2 0).2 (q ∘ Fin.succ) hTail,
      Fin.prod_univ_succ,Fin.castSucc_zero,oyOrderGaps_first,← Fin.succ_last,oyOrderGaps_tail]
    simp_rw [Fin.castSucc_succ,oyOrderGaps_tail]
    rw [Real.sqrt_eq_rpow,← Real.rpow_neg (sub_nonneg.mpr (hq.2 0).1.le)]
    have hh : (1/2:ℝ)-1 = -(1/2:ℝ) := by norm_num
    rw [hh,mul_assoc]

end HalfSpaceKPZ.Polymer
