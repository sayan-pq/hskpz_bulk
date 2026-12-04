module

public import HalfSpaceKPZ.Probability.SHEChaos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Joint time translation of the full and half-space SHE kernels -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ

/-- Translate only the time of a space-time point. -/
@[expose] def shiftTime (δ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.2 + δ)

theorem measurePreserving_shiftTime (δ : ℝ) :
    MeasurePreserving (shiftTime δ) volume volume := by
  change MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1, z.2 + δ)) volume volume
  simpa only [add_zero] using measurePreserving_spaceTimeTranslate 0 δ

theorem snd_shiftTime_lt {a b : ℝ × ℝ} (δ : ℝ) (hab : a.2 < b.2) :
    (shiftTime δ a).2 < (shiftTime δ b).2 := by
  simpa only [shiftTime, add_lt_add_iff_right] using hab

private theorem kernelChain_shiftTime (p : ℝ → ℝ → ℝ → ℝ) (δ : ℝ)
    (n : ℕ) (a b : ℝ × ℝ) (z : Fin n → ℝ × ℝ) :
    kernelChain p n (shiftTime δ a) (shiftTime δ b) (reindexOrderedPoints (shiftTime δ) n z) =
      kernelChain p n a b z := by
  induction n generalizing a b with
  | zero =>
    simp only [kernelChain, shiftTime, add_sub_add_right_eq_sub]
  | succ n ih =>
    have h (c d : ℝ) : (c + δ) - (d + δ) = c - d := by ring
    have hT : (reindexOrderedPoints (shiftTime δ) (n + 1) z 0).2 ∈
        Ioo (shiftTime δ a).2 (shiftTime δ b).2 ↔ (z 0).2 ∈ Ioo a.2 b.2 := by
      simp [reindexOrderedPoints, shiftTime, mem_Ioo]
    by_cases hz : (z 0).2 ∈ Ioo a.2 b.2
    · rw [kernelChain, kernelChain, ite_eq_left hz, ite_eq_left (hT.mpr hz)]
      change p (((z 0).2 + δ) - (a.2 + δ)) a.1 (z 0).1 *
        kernelChain p n (shiftTime δ (z 0)) (shiftTime δ b)
          (reindexOrderedPoints (shiftTime δ) n (z ∘ Fin.succ)) = _
      rw [h, ih]
    · rw [kernelChain, kernelChain, ite_eq_right hz, ite_eq_right fun h ↦ hz (hT.mp h)]

/-- Translating the time endpoints and the noise together preserves the SHE
series for any time-homogeneous deterministic kernel. -/
theorem sheChaosKernel_shiftTime {p : ℝ → ℝ → ℝ → ℝ}
    (H : ∀ T, GaussianKernelBound p T) (δ : ℝ) (a b : ℝ × ℝ) (hab : a.2 < b.2) :
    let e := shiftTime δ
    let he := measurePreserving_shiftTime δ
    Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
      (sheChaosKernel (a := e a) (b := e b) (H ((e b).2 - (e a).2))
        (snd_shiftTime_lt δ hab)) = sheChaosKernel (H (b.2 - a.2)) hab := by
  intro e he
  have h := sheChaosKernel_reindex_of_chain_eq (a := a) (b := b) (a' := e a) (b' := e b)
    (c := (1 : ℝ)) he (δ := δ) (fun _ ↦ rfl)
    (H (b.2 - a.2)) hab (H ((e b).2 - (e a).2)) (snd_shiftTime_lt δ hab)
    (fun n z ↦ (kernelChain_shiftTime p δ n a b z).trans (one_mul _).symm)
  simpa only [one_smul] using h

/-- Joint time-translation invariance for a countable list of kernels on the
same noise. The entries can use distinct boundary conditions and parameters. -/
theorem map_sheChaosKernel_shiftTime {J : Type*} [Countable J]
    (p : J → ℝ → ℝ → ℝ → ℝ) (H : ∀ j T, GaussianKernelBound (p j) T)
    (δ : ℝ) (a b : J → ℝ × ℝ) (hab : ∀ j, (a j).2 < (b j).2) :
    let e := shiftTime δ
    whiteNoiseLaw.map (fun ω j ↦ sheChaosKernel (a := e (a j)) (b := e (b j))
      (H j ((e (b j)).2 - (e (a j)).2)) (snd_shiftTime_lt δ (hab j)) ω) =
      whiteNoiseLaw.map (fun ω j ↦ sheChaosKernel (H j ((b j).2 - (a j).2)) (hab j) ω) := by
  intro e
  let he := measurePreserving_shiftTime δ
  let X (j : J) := sheChaosKernel (a := e (a j)) (b := e (b j))
    (H j ((e (b j)).2 - (e (a j)).2)) (snd_shiftTime_lt δ (hab j))
  let Y (j : J) := sheChaosKernel (H j ((b j).2 - (a j).2)) (hab j)
  let F (ω : NoiseTests → ℝ) (j : J) := X j ω
  let G (ω : NoiseTests → ℝ) (j : J) := Y j ω
  have hmp := measurePreserving_reindexWhiteNoise he
  have hmF : Measurable F := Measurable.of_eval fun j ↦ (Lp.stronglyMeasurable (X j)).measurable
  have hAe (j : J) : (fun ω ↦ F (reindexWhiteNoise he ω) j) =ᵐ[whiteNoiseLaw]
      (fun ω ↦ G ω j) := by
    have h₀ : Lp.compMeasurePreserving (reindexWhiteNoise he) hmp (X j) = Y j :=
      sheChaosKernel_shiftTime (H j) δ (a j) (b j) (hab j)
    change (fun ω ↦ X j (reindexWhiteNoise he ω)) =ᵐ[whiteNoiseLaw] ⇑(Y j)
    rw [← h₀]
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

end HalfSpaceKPZ
