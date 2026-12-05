module

public import HalfSpaceKPZ.Polymer.OConnellYorHistoryPoissonBridge

/-! # Finite configuration observables under the exact history bridge law -/

noncomputable section

public section

open Finset MeasureTheory
open scoped NNReal Classical

namespace HalfSpaceKPZ.Polymer

variable {m r : ℕ} {a b : OYParticleConfiguration m}

/-- The configuration occupied by a history lies within the same finite
level bound as the terminal configuration. -/
theorem OYJumpHistory.configurationAt_mem (p : OYJumpHistory a b) (u : Fin p.length → ℝ)
    (q : ℝ) {L : ℕ} (hB : ∀ i, b.level i ≤ L) :
    p.configurationAt u q ∈ oyBoundedConfigurations m L := by
  rw [mem_oyBoundedConfigurations]
  intro i
  exact (p.states_level_le _ i).trans (hB i)

private theorem prod_observables_eq_sum_cutIndicators {L : ℕ} (hB : ∀ i, b.level i ≤ L)
    (p : OYJumpHistory a b) (q : Fin r → ℝ) (w : Fin r → OYParticleConfiguration m → ℝ)
    (u : Fin p.length → ℝ) :
    (∏ j, w j (p.configurationAt u (q j))) =
      ∑ c : Fin r → ↥(oyBoundedConfigurations m L),
        (∏ j, w j (c j).val)*p.cutIndicator (fun j ↦ (c j).val) q u := by
  let d (j : Fin r) : ↥(oyBoundedConfigurations m L) :=
    ⟨p.configurationAt u (q j),p.configurationAt_mem u (q j) hB⟩
  rw [sum_eq_single d]
  · simp [OYJumpHistory.cutIndicator,d]
  · intro c _ hc
    have hne : ∃ j, (c j).val ≠ p.configurationAt u (q j) := by
      by_contra! he
      exact hc (funext fun j ↦ Subtype.ext (he j))
    obtain ⟨j,hj⟩ := hne
    have hzero : p.cutIndicator (fun j ↦ (c j).val) q u = 0 := by
      unfold OYJumpHistory.cutIndicator
      apply prod_eq_zero (mem_univ j)
      exact ite_eq_right hj.symm
    rw [hzero,mul_zero]
  · simp

/-- The average of a product of configuration observables over the actual
legal history time-simplexes is the corresponding expectation against the
pinned nonintersecting Poisson bridge cylinder law. -/
theorem oyHistoryClock_observables_eq_poissonBridge {m r L : ℕ} {rate : ℝ≥0} (hR : 0 < rate)
    (a b : OYParticleConfiguration m) (hB : ∀ i, b.level i ≤ L)
    (q : Fin (r+1) → ℝ) (hq : Monotone q) {t : ℝ} (h₀ : 0 ≤ q 0) (hT : q (Fin.last r) ≤ t)
    (w : Fin (r+1) → OYParticleConfiguration m → ℝ) :
    ((∑ p : OYJumpHistory a b, ∫ u in oyJumpSimplex p.length 0 t, ∏ j, w j (p.configurationAt u (q j))) /
      oyNonintersectingClockVolume a b L 0 t) =
    ∑ c : Fin (r+1) → ↥(oyBoundedConfigurations m L),
      (∏ j, w j (c j).val) *
        oyPoissonNonintersectingBridgeCylinderMass rate q t a b (fun j ↦ (c j).val) := by
  let S := Fin (r+1) → ↥(oyBoundedConfigurations m L)
  let W (c : S) := ∏ j, w j (c j).val
  let C (c : S) := fun j ↦ (c j).val
  have hI (p : OYJumpHistory a b) :
      (∫ u in oyJumpSimplex p.length 0 t, ∏ j, w j (p.configurationAt u (q j))) =
        ∑ c : S, W c * p.cutVolume (C c) q 0 t := by
    simp_rw [prod_observables_eq_sum_cutIndicators hB]
    change (∫ u in oyJumpSimplex p.length 0 t, ∑ c : S, W c*p.cutIndicator (C c) q u) = _
    have hInt (c : S) : IntegrableOn (fun u ↦ W c*p.cutIndicator (C c) q u) (oyJumpSimplex p.length 0 t) :=
      (p.integrableOn_cutIndicator (C c) q 0 t).const_mul _
    rw [integral_finsetSum _ (fun c _ ↦ hInt c)]
    simp only [integral_const_mul,OYJumpHistory.cutVolume]
  simp_rw [hI]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,Finset.sum_div,mul_div_assoc]
  apply sum_congr rfl
  intro c _
  exact congrArg (W c * ·)
    (oyHistoryCutVolume_div_clockVolume_eq_poissonBridgeCylinder hR a b (C c) q hq h₀ hT hB
      (fun j ↦ mem_oyBoundedConfigurations.mp (c j).property))

end HalfSpaceKPZ.Polymer
