module

public import HalfSpaceKPZ.Polymer.OConnellYorConsecutiveEndpointIncrement
import HalfSpaceKPZ.Polymer.OConnellYorDiffusiveFirstChaos
import Mathlib.Topology.Order.Compact

/-! # Compact-uniform lower bounds on the coalescing pin normalization -/

noncomputable section

public section

open Filter Finset Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Diffusive displacement from the deterministic Poisson drift. -/
@[expose] def oyConsecutivePinCenter (N : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  ((k:ℝ)-(N:ℝ)*t)/√(N:ℝ)

theorem dist_oyConsecutivePinCenter {N : ℕ} (hN : 0 < N) (t : ℝ) (k l : ℕ) :
    dist (oyConsecutivePinCenter N t k) (oyConsecutivePinCenter N t l) =
      |(k:ℝ)-(l:ℝ)|/√(N:ℝ) := by
  unfold oyConsecutivePinCenter
  rw [Real.dist_eq,← sub_div,show (k:ℝ)-(N:ℝ)*t-((l:ℝ)-(N:ℝ)*t) = (k:ℝ)-(l:ℝ) by ring,
    abs_div, abs_of_pos (sqrt_pos.mpr (Nat.cast_pos.mpr hN))]

/-- The exact diffusive pin determinant stays uniformly bounded away from
zero for all grid endpoints in any fixed compact spatial window. -/
theorem exists_eventually_oyConsecutiveScaledPinWeight_lower {m : ℕ} {t : ℝ}
    (ht : 0 < t) {R : ℝ} (hR : 0 ≤ R) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      |oyConsecutivePinCenter N t k| ≤ R → a ≤ oyConsecutiveScaledPinWeight m N t k := by
  obtain ⟨C,hC,hLip⟩ := exists_oyConsecutiveScaledPinWeight_sub_le (m := m) ht
  let K := Icc (-R) R
  let g := oyGaussianConsecutiveNormalizer m t
  have hK : IsCompact K := isCompact_Icc
  have h0 : (0:ℝ) ∈ K := ⟨by linarith,hR⟩
  have hg : Continuous g := by
    unfold g oyGaussianConsecutiveNormalizer
    exact continuous_const.mul ((continuous_heatKernel t.toNNReal).pow m)
  obtain ⟨x,hx,hMin⟩ := hK.exists_isMinOn ⟨0,h0⟩ hg.continuousOn
  let a := g x/4
  have ha : 0 < a := div_pos (oyGaussianConsecutiveNormalizer_pos m ht x) (by norm_num)
  let η := a/(2*(C+1))
  have hη : 0 < η := by unfold η; positivity
  let U (z : K) := Metric.ball (z:ℝ) η
  have hU : K ⊆ ⋃ z, U z := fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self hη⟩
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) hU
  let i (z : ℝ) (N : ℕ) := oyDiffusiveCount N 0 0 t (-z)
  have hRay (z : ℝ) : Tendsto (fun N ↦ (i z N:ℝ)/N) atTop (𝓝 t) ∧
      Tendsto (fun N ↦ oyConsecutivePinCenter N t (i z N)) atTop (𝓝 z) := by
    have h := oyDiffusiveCount_scaling (s := 0) (t := t) (x := 0) (y := -z) ht
    simpa only [i,oyConsecutivePinCenter,sub_zero,zero_sub,neg_neg] using h.2
  have hPin (z : ℝ) : Tendsto (fun N ↦ oyConsecutiveScaledPinWeight m N t (i z N)) atTop (𝓝 (g z)) := by
    simpa only [g,oyConsecutiveScaledPinWeight,oyConsecutivePinScale,oyGaussianConsecutiveNormalizer,
      oyPoissonNonintersectingTransition,oyConsecutiveParticleConfiguration,zero_add,NNReal.coe_natCast] using
      tendsto_det_oyPoissonAtom_consecutiveBlocks (m := m) ht (hRay z).1 (hRay z).2
  have hRef : ∀ᶠ N : ℕ in atTop, ∀ z ∈ S, 2*a ≤ oyConsecutiveScaledPinWeight m N t (i (z:ℝ) N) ∧
      dist (oyConsecutivePinCenter N t (i (z:ℝ) N)) (z:ℝ) < η := by
    apply (eventually_all_finset S).mpr
    intro z _
    have hz : g x ≤ g z := hMin z.property
    have h2 : 2*a < g z := by unfold a; linarith [oyGaussianConsecutiveNormalizer_pos m ht x]
    exact (((hPin z).eventually_const_lt h2).mono fun _ h ↦ h.le).and
      ((hRay z).2.eventually (Metric.ball_mem_nhds _ hη))
  refine ⟨a,ha,?_⟩
  filter_upwards [hRef,eventually_gt_atTop (0:ℕ)] with N hRefN hN
  intro k hk
  let y := oyConsecutivePinCenter N t k
  have hy : y ∈ K := abs_le.mp hk
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hS hy)
  obtain ⟨hzS,hBall⟩ := mem_iUnion.mp hz
  have hRz := hRefN z hzS
  have hDist : dist y (oyConsecutivePinCenter N t (i (z:ℝ) N)) ≤ 2*η :=
    (dist_triangle _ (z:ℝ) _).trans (by rw [dist_comm (z:ℝ)]; linarith [Metric.mem_ball.mp hBall,hRz.2])
  have hIncrement := hLip hN k (i (z:ℝ) N)
  rw [← dist_oyConsecutivePinCenter hN t k (i (z:ℝ) N)] at hIncrement
  have hSmall : C*(2*η) ≤ a := by
    unfold η
    have hPos : 0 < C+1 := by positivity
    rw [show C*(2*(a/(2*(C+1)))) = (C/(C+1))*a by field_simp [hPos.ne']]
    exact mul_le_of_le_one_left ha.le ((div_le_one hPos).mpr (by linarith))
  have hBound := hIncrement.trans ((mul_le_mul_of_nonneg_left hDist hC.le).trans hSmall)
  have hLower := (abs_le.mp hBound).1
  linarith [hRz.1]

/-- Compact-uniform Lipschitz control of the early pinned cylinder measures
with respect to the diffusive terminal parameter. -/
theorem exists_eventually_oyPoissonBridgeCylinderMass_terminal_sub_le_dyson {m : ℕ} {t : ℝ}
    (ht : 0 < t) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ k l : ℕ, |oyConsecutivePinCenter N t k| ≤ R → |oyConsecutivePinCenter N t l| ≤ R →
        ∀ {r : ℕ} (q : Fin (r+1) → ℝ) (c : Fin (r+1) → OYParticleConfiguration m),
          Monotone q → 0 ≤ q 0 → q (Fin.last r) ≤ t-δ →
          |oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t
              (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m k) c-
            oyPoissonNonintersectingBridgeCylinderMass (N:ℝ≥0) q t
              (oyConsecutiveParticleConfiguration m 0) (oyConsecutiveParticleConfiguration m l) c| ≤
          (C/δ^(oyConsecutiveExitExponent m+1))*(|(k:ℝ)-(l:ℝ)|/√(N:ℝ))*
            oyPoissonDysonCylinderMass (N:ℝ≥0) q (oyConsecutiveParticleConfiguration m 0) c := by
  obtain ⟨a,ha,hLow⟩ := exists_eventually_oyConsecutiveScaledPinWeight_lower (m := m) ht hR
  obtain ⟨C,hC,hBound⟩ := exists_oyPoissonBridgeCylinderMass_terminal_sub_le_dyson (m := m) ht ha
  refine ⟨C,hC,?_⟩
  filter_upwards [hLow,eventually_gt_atTop (0:ℕ)] with N hL hN
  intro δ hδ hδ₁ k l hk hl
  exact hBound hN hδ hδ₁ k l (hL k hk) (hL l hl)

end HalfSpaceKPZ.Polymer
