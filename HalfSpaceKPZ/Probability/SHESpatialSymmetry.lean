module

public import HalfSpaceKPZ.Probability.SHEChaos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint spatial symmetries and the parabolic shear of the full SHE series -/

noncomputable section

public section

open MeasureTheory Set

namespace HalfSpaceKPZ

/-- A spatial isometry with a constant spatial translation and velocity.
The sign is encoded by `ε = 1` or `ε = -1`. -/
@[expose] def spatialAffineOnTime (ε v a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (ε * z.1 + v * z.2 + a, z.2)

theorem measurePreserving_spatialAffineOnTime {ε : ℝ} (hε : ε ^ 2 = 1) (v a : ℝ) :
    MeasurePreserving (spatialAffineOnTime ε v a) volume volume := by
  have hsign : ε = 1 ∨ ε = -1 := by
    have h : (ε - 1) * (ε + 1) = 0 := by nlinarith only [hε]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have h₀ : MeasurePreserving (fun z : ℝ × ℝ ↦ (ε * z.1, z.2)) volume volume := by
    rcases hsign with rfl | rfl
    · simp only [one_mul, Prod.mk.eta]
      exact MeasurePreserving.id (volume : Measure (ℝ × ℝ))
    · simpa only [neg_one_mul] using measurePreserving_spaceReflect
  have h := measurePreserving_spaceShear (a := fun t : ℝ ↦ v * t + a) (by fun_prop)
  convert h.comp h₀ using 1
  funext z
  exact Prod.ext (by change _ + _ + _ = _ + (_ + _); ring) rfl

/-- The product of the parabolic factors along an ordered Gaussian chain
telescopes to a single factor at the two endpoints. -/
theorem kernelChain_full_spatialAffineOnTime {ε : ℝ} (hε : ε ^ 2 = 1)
    (v r : ℝ) (n : ℕ) (a b : ℝ × ℝ) (hab : a.2 < b.2) (z : Fin n → ℝ × ℝ) :
    kernelChain fullChainKernel n (spatialAffineOnTime ε v r a) (spatialAffineOnTime ε v r b)
      (reindexOrderedPoints (spatialAffineOnTime ε v r) n z) =
        Real.exp (-ε * v * (b.1 - a.1) - v ^ 2 * (b.2 - a.2) / 2) *
          kernelChain fullChainKernel n a b z := by
  let e := spatialAffineOnTime ε v r
  have hgap (c d : ℝ × ℝ) (hcd : c.2 < d.2) :
      fullChainKernel (d.2 - c.2) (e c).1 (e d).1 =
        Real.exp (-ε * v * (d.1 - c.1) - v ^ 2 * (d.2 - c.2) / 2) *
          fullChainKernel (d.2 - c.2) c.1 d.1 := by
    let τ := (d.2 - c.2).toNNReal
    have hτ : (τ : ℝ) = d.2 - c.2 := Real.coe_toNNReal _ (sub_nonneg.mpr hcd.le)
    have hτ' : τ ≠ 0 := (Real.toNNReal_pos.mpr (sub_pos.mpr hcd)).ne'
    have hsq (x : ℝ) : heatKernel τ (ε * x) = heatKernel τ x := by
      rw [heatKernel_apply, heatKernel_apply, mul_pow, hε, one_mul]
    change heatKernel τ (ε * d.1 + v * d.2 + r - (ε * c.1 + v * c.2 + r)) =
      Real.exp _ * heatKernel τ (d.1 - c.1)
    rw [show ε * d.1 + v * d.2 + r - (ε * c.1 + v * c.2 + r) =
        ε * (d.1 - c.1) + v * (τ : ℝ) by rw [hτ]; ring,
      heatKernel_add_drift hτ', hsq, hτ]
    congr 2
    ring
  change kernelChain fullChainKernel n (e a) (e b) (reindexOrderedPoints e n z) = _
  induction n generalizing a b with
  | zero => exact hgap a b hab
  | succ n ih =>
    by_cases h : (z 0).2 ∈ Ioo a.2 b.2
    · have h' : (reindexOrderedPoints e (n + 1) z 0).2 ∈ Ioo (e a).2 (e b).2 := h
      rw [kernelChain, kernelChain, ite_eq_left h, ite_eq_left h']
      change fullChainKernel ((z 0).2 - a.2) (e a).1 (e (z 0)).1 *
          kernelChain fullChainKernel n (e (z 0)) (e b) (reindexOrderedPoints e n (z ∘ Fin.succ)) = _
      rw [hgap a (z 0) h.1, ih (z 0) b h.2 (z ∘ Fin.succ),
        mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      ring
    · have h' : (reindexOrderedPoints e (n + 1) z 0).2 ∉ Ioo (e a).2 (e b).2 := h
      rw [kernelChain, kernelChain, ite_eq_right h, ite_eq_right h', mul_zero]

/-- The full SHE series after a spatial translation, reflection, or constant
velocity shear agrees in (L²) with the parabolic rescaling on reindexed noise. -/
theorem fullSHEKernel_spatialAffineOnTime {ε : ℝ} (hε : ε ^ 2 = 1) (v r s x t y : ℝ)
    (hst : s < t) :
    let e := spatialAffineOnTime ε v r
    let he := measurePreserving_spatialAffineOnTime hε v r
    Lp.compMeasurePreserving (reindexWhiteNoise he) (measurePreserving_reindexWhiteNoise he)
      (fullSHEKernel s (e (x,s)).1 t (e (y,t)).1 hst) =
        Real.exp (-ε * v * (y - x) - v ^ 2 * (t - s) / 2) • fullSHEKernel s x t y hst := by
  intro e he
  rw [fullSHEKernel, fullSHEKernel]
  exact sheChaosKernel_reindex_of_chain_eq he (δ := 0) (fun z ↦ (add_zero z.2).symm)
    (fullSHEKernelBound (t - s)) hst (fullSHEKernelBound (t - s)) hst
    (fun n z ↦ kernelChain_full_spatialAffineOnTime hε v r n (x,s) (y,t) hst z)

/-- The parabolic transformation holds jointly for every countable list of full
SHE kernels. Setting the velocity to zero gives spatial translation and reflection. -/
theorem map_fullSHEKernel_spatialAffineOnTime {J : Type*} [Countable J]
    {ε : ℝ} (hε : ε ^ 2 = 1) (v r : ℝ) (s x t y : J → ℝ)
    (hst : ∀ j, s j < t j) :
    whiteNoiseLaw.map (fun ω j ↦ fullSHEKernel (s j) (ε * x j + v * s j + r)
      (t j) (ε * y j + v * t j + r) (hst j) ω) =
    whiteNoiseLaw.map (fun ω j ↦ Real.exp (-ε * v * (y j - x j) - v ^ 2 * (t j - s j) / 2) *
      fullSHEKernel (s j) (x j) (t j) (y j) (hst j) ω) := by
  let he := measurePreserving_spatialAffineOnTime hε v r
  let F (ω : NoiseTests → ℝ) (j : J) := fullSHEKernel (s j) (ε * x j + v * s j + r)
    (t j) (ε * y j + v * t j + r) (hst j) ω
  let G (ω : NoiseTests → ℝ) (j : J) :=
    Real.exp (-ε * v * (y j - x j) - v ^ 2 * (t j - s j) / 2) *
      fullSHEKernel (s j) (x j) (t j) (y j) (hst j) ω
  have hmp := measurePreserving_reindexWhiteNoise he
  have hmF : Measurable F := Measurable.of_eval fun j ↦ (Lp.stronglyMeasurable _).measurable
  have hAe (j : J) : (fun ω ↦ F (reindexWhiteNoise he ω) j) =ᵐ[whiteNoiseLaw]
      (fun ω ↦ G ω j) := by
    have h₁ := Lp.coeFn_compMeasurePreserving
      (fullSHEKernel (s j) (ε * x j + v * s j + r) (t j) (ε * y j + v * t j + r) (hst j)) hmp
    have h₂ := Lp.coeFn_smul (Real.exp (-ε * v * (y j - x j) - v ^ 2 * (t j - s j) / 2))
      (fullSHEKernel (s j) (x j) (t j) (y j) (hst j))
    exact h₁.symm.trans ((fullSHEKernel_spatialAffineOnTime hε v r (s j) (x j) (t j) (y j) (hst j))
      ▸ h₂)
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
