module

public import HalfSpaceKPZ.Probability.SHEChaos
import Mathlib.Tactic.Ring

/-! # Joint time reversal of the coupled stochastic heat kernels -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ

theorem reflectTime_snd_lt {a b : ℝ × ℝ} (hab : a.2 < b.2) :
    (reflectTime b).2 < (reflectTime a).2 := neg_lt_neg hab

/-- The reversed deterministic chain has the same weight for any spatially
symmetric heat kernel. -/
theorem kernelChain_reflectTime {p : ℝ → ℝ → ℝ → ℝ}
    (hp : ∀ d x y, p d x y = p d y x) (n : ℕ) (a b : ℝ × ℝ) (z : Fin n → ℝ × ℝ) :
    kernelChain p n (reflectTime b) (reflectTime a) (permuteOrderedPoints reflectTime Fin.revPerm z) =
      kernelChain p n a b z := by
  induction n generalizing a b with
  | zero =>
    simp only [kernelChain, reflectTime, neg_sub_neg]
    exact hp _ _ _
  | succ n ih =>
    let w := z (Fin.last n)
    have h₀ : permuteOrderedPoints reflectTime Fin.revPerm z 0 = reflectTime w := by
      change reflectTime (z (0 : Fin (n + 1)).rev) = reflectTime w
      rw [Fin.rev_zero_eq_top]
      rfl
    have ht : permuteOrderedPoints reflectTime Fin.revPerm z ∘ Fin.succ =
        permuteOrderedPoints reflectTime Fin.revPerm (Fin.init z) := by
      funext i
      change reflectTime (z i.succ.rev) = reflectTime (z i.rev.castSucc)
      rw [Fin.rev_succ]
    have hsnoc : kernelChain p (n + 1) a b z =
        if w.2 ∈ Ioo a.2 b.2 then kernelChain p n a w (Fin.init z) * p (b.2 - w.2) w.1 b.1 else 0 := by
      have h := kernelChain_snoc p n a b w (Fin.init z)
      change kernelChain p (n + 1) a b (Fin.snoc (Fin.init z) (z (Fin.last n))) = _ at h
      rwa [Fin.snoc_init_self] at h
    rw [hsnoc, kernelChain, h₀, ht]
    have htime : (reflectTime w).2 ∈ Ioo (reflectTime b).2 (reflectTime a).2 ↔
        w.2 ∈ Ioo a.2 b.2 := by
      simp only [reflectTime, mem_Ioo, neg_lt_neg_iff, and_comm]
    by_cases h : w.2 ∈ Ioo a.2 b.2
    · rw [ite_eq_left h, ite_eq_left (htime.mpr h), ih a w]
      simp only [reflectTime, neg_sub_neg]
      rw [hp (b.2 - w.2) b.1 w.1, mul_comm]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (htime.mp h')]

/-- The time-reversed random series is the original series with time-reversed noise. -/
theorem sheChaosKernel_reflectTime {p : ℝ → ℝ → ℝ → ℝ} (H : ∀ T, GaussianKernelBound p T)
    (hp : ∀ d x y, p d x y = p d y x) (a b : ℝ × ℝ) (hab : a.2 < b.2) :
    Lp.compMeasurePreserving (reindexWhiteNoise measurePreserving_reflectTime)
      (measurePreserving_reindexWhiteNoise measurePreserving_reflectTime)
      (sheChaosKernel (a := reflectTime b) (b := reflectTime a)
        (H ((reflectTime a).2 - (reflectTime b).2)) (reflectTime_snd_lt hab)) =
      sheChaosKernel (H (b.2 - a.2)) hab := by
  have h := sheChaosKernel_transport_of_chain_eq (a := a) (b := b)
    (a' := reflectTime b) (b' := reflectTime a) (c := 1) measurePreserving_reflectTime
    (fun _ ↦ permuteOrderedPoints reflectTime Fin.revPerm)
    (fun _ ↦ measurePreserving_permuteOrderedPoints measurePreserving_reflectTime Fin.revPerm)
    (fun n ↦ permuteOrderedWienerTests measurePreserving_reflectTime Fin.revPerm (reverseOrderedPoints_supported n))
    (fun n ↦ coeFn_permuteOrderedWienerTests measurePreserving_reflectTime Fin.revPerm
      (reverseOrderedPoints_supported n))
    (fun _ ↦ orderedWienerIntegral_reflectTime) (H (b.2 - a.2)) hab
    (H ((reflectTime a).2 - (reflectTime b).2)) (reflectTime_snd_lt hab)
    (fun n z ↦ (kernelChain_reflectTime hp n a b z).trans (one_mul _).symm)
  simpa only [one_smul] using h

/-- A countable list of symmetric SHE kernels is jointly invariant in law
under swapping the endpoints and negating the endpoint times. -/
theorem map_sheChaosKernel_reflectTime {J : Type*} [Countable J]
    (p : J → ℝ → ℝ → ℝ → ℝ) (H : ∀ j T, GaussianKernelBound (p j) T)
    (hp : ∀ j d x y, p j d x y = p j d y x)
    (a b : J → ℝ × ℝ) (hab : ∀ j, (a j).2 < (b j).2) :
    whiteNoiseLaw.map (fun ω j ↦ sheChaosKernel (a := reflectTime (b j)) (b := reflectTime (a j))
      (H j ((reflectTime (a j)).2 - (reflectTime (b j)).2)) (reflectTime_snd_lt (hab j)) ω) =
    whiteNoiseLaw.map (fun ω j ↦ sheChaosKernel (H j ((b j).2 - (a j).2)) (hab j) ω) := by
  let he := measurePreserving_reflectTime
  let X (j : J) := sheChaosKernel (a := reflectTime (b j)) (b := reflectTime (a j))
    (H j ((reflectTime (a j)).2 - (reflectTime (b j)).2)) (reflectTime_snd_lt (hab j))
  let Y (j : J) := sheChaosKernel (H j ((b j).2 - (a j).2)) (hab j)
  let F (ω : NoiseTests → ℝ) (j : J) := X j ω
  let G (ω : NoiseTests → ℝ) (j : J) := Y j ω
  have hmp := measurePreserving_reindexWhiteNoise he
  have hmF : Measurable F := Measurable.of_eval fun j ↦ (Lp.stronglyMeasurable (X j)).measurable
  have hAe (j : J) : (fun ω ↦ F (reindexWhiteNoise he ω) j) =ᵐ[whiteNoiseLaw]
      (fun ω ↦ G ω j) := by
    have h := sheChaosKernel_reflectTime (H j) (hp j) (a j) (b j) (hab j)
    change (fun ω ↦ X j (reindexWhiteNoise he ω)) =ᵐ[whiteNoiseLaw] ⇑(Y j)
    rw [← show Lp.compMeasurePreserving (reindexWhiteNoise he) hmp (X j) = Y j from h]
    exact (Lp.coeFn_compMeasurePreserving (X j) hmp).symm
  have hFG : F ∘ reindexWhiteNoise he =ᵐ[whiteNoiseLaw] G :=
    (ae_all_iff.mpr hAe).mono fun _ h ↦ funext h
  change whiteNoiseLaw.map F = whiteNoiseLaw.map G
  calc
    _ = (whiteNoiseLaw.map (reindexWhiteNoise he)).map F :=
      congrArg (fun μ ↦ μ.map F) hmp.map_eq.symm
    _ = _ := by
      rw [Measure.map_map hmF hmp.measurable]
      exact Measure.map_congr hFG

theorem fullChainKernel_symm (d x y : ℝ) :
    fullChainKernel d x y = fullChainKernel d y x := by
  rw [fullChainKernel, fullChainKernel, show y - x = -(x - y) by ring, heatKernel_neg]

/-- Spatial symmetry passes through the zero extension from the half-line. -/
theorem halfLineChainKernel_symm {p : NNReal → NNReal → NNReal → ℝ}
    (h : ∀ d x y, p d x y = p d y x) (d x y : ℝ) :
    halfLineChainKernel p d x y = halfLineChainKernel p d y x := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp only [halfLineChainKernel, hx, hy, and_self, false_and, and_false, ite_true, ite_false]
  exact h _ _ _

theorem dirichletChainKernel_symm (d x y : ℝ) :
    halfLineChainKernel dirichletHeatKernel d x y = halfLineChainKernel dirichletHeatKernel d y x := by
  apply halfLineChainKernel_symm
  intro d x y
  rw [dirichletHeatKernel, dirichletHeatKernel, add_comm (y:ℝ) (x:ℝ),
    show (y:ℝ)-x = -((x:ℝ)-y) by ring, heatKernel_neg]

theorem robinChainKernel_symm (α d x y : ℝ) :
    halfLineChainKernel (robinHeatKernel α) d x y = halfLineChainKernel (robinHeatKernel α) d y x := by
  apply halfLineChainKernel_symm
  intro d x y
  rw [robinHeatKernel, robinHeatKernel, neumannHeatKernel, neumannHeatKernel,
    show (y:ℝ)-x = -((x:ℝ)-y) by ring, heatKernel_neg, add_comm (y:ℝ) (x:ℝ)]

end HalfSpaceKPZ
