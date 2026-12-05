module

public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedLaw
public import HalfSpaceKPZ.Polymer.OConnellYorCoalescingRankedLimit

/-! # Exact finite-query law for a single ranked Brownian system -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Set

namespace HalfSpaceKPZ.Polymer

/-- Any finite set of positive-time, admissible ranked queries in the same
ambient system is obtained by evaluating its original OY ranked path law. -/
theorem hasLaw_oyCenteredCoalescingRankedLog_finite {r n N : ℕ} (hN : 0 < N)
    (ranks : Fin r → ℕ) (times : Fin r → ℝ) (hr : ∀ j, ranks j ≤ n) (ht : ∀ j, 0 < times j) :
    HasLaw (fun ω j ↦ oyCenteredCoalescingRankedLog (ranks j) n N (times j) ω)
      ((oyRankedPathLaw n (oyDiffusiveTemperature N)).map
        (fun z j ↦ z ⟨ranks j,Nat.lt_succ_of_le (hr j)⟩ ⟨times j,ht j⟩ +
          oyCoalescingRankedLogCenter N (n-ranks j) (times j))) whiteNoiseLaw := by
  let K (p : Fin (n+1) → C(Ioi (0:ℝ),ℝ)) (j : Fin r) :=
    p ⟨ranks j,Nat.lt_succ_of_le (hr j)⟩ ⟨times j,ht j⟩ + oyCoalescingRankedLogCenter N (n-ranks j) (times j)
  have hK : Measurable K := by
    apply Measurable.of_eval
    intro j
    exact ((continuous_eval_const (⟨times j,ht j⟩ : Ioi (0:ℝ))).measurable.comp
      (measurable_pi_apply (⟨ranks j,Nat.lt_succ_of_le (hr j)⟩ : Fin (n+1)))).add_const _
  have hLaw : HasLaw K ((oyRankedPathLaw n (oyDiffusiveTemperature N)).map K)
      (oyRankedPathLaw n (oyDiffusiveTemperature N)) := ⟨hK.aemeasurable,rfl⟩
  apply (hLaw.fun_comp (hasLaw_oyRankedPath_shiftedCommonNoise hN n (N^2-n) (oyDiffusiveTemperature N))).congr
  apply ae_of_all
  intro ω
  funext j
  change oyCenteredCoalescingRankedLog (ranks j) n N (times j) ω = _
  rw [oyCenteredCoalescingRankedLog,dite_eq_left (hr j)]
  rfl

end HalfSpaceKPZ.Polymer
