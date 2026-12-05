module

public import HalfSpaceKPZ.Polymer.WalkPrefixIncrementMoment
public import HalfSpaceKPZ.Polymer.WalkChaosTails
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Bounded higher moments for the bulk-driven walk prefixes -/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The Gamma estimate for the squared coefficients also gives bounds at
every fixed even moment on compact positive duration windows. -/
theorem walkModelPrefix_lpNorm_sq_uniform (A : ℝ) {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, 2* |A| ≤ sqrt N →
      ∀ (kind : WalkKind) (p q : Site), time p ≤ time q →
        τ*N ≤ (stepCount p q:ℝ) → (stepCount p q:ℝ) ≤ T*N →
        let m := sqrt (N:ℝ)/(sqrt N+A)
        lpNorm (fun ω ↦ walkModelPrefix N kind m p q ω ^ 2) (r:ℝ≥0∞)
          (environmentLaw (latticeTheta N)) ≤ C := by
  obtain ⟨M,hM,hMoment⟩ := bulkNoise_even_moment_uniform r
  obtain ⟨B,hB,hGamma⟩ := walkOrderedWienerKernel_sq_le_gamma A hτ hT
  let D : ℝ := (1+M)*2^(2*r)
  have hD : 0 ≤ D := by unfold D; positivity
  let E := (1+D)*B
  have hE : 0 ≤ E := by unfold E; positivity
  let g := walkChaosOrderEnvelope (E/2)
  have hg := summable_walkChaosOrderEnvelope (div_nonneg hE (by norm_num : (0:ℝ) ≤ 2))
  have hg₀ (k : ℕ) : 0 ≤ g k := sqrt_nonneg _
  let C := (∑' k, g k)^2
  refine ⟨C,sq_nonneg _,?_⟩
  have hsN := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hMoment,eventually_gt_atTop 0,hsN.eventually_ge_atTop 3] with N hMoment hN hs
  change (3:ℝ) ≤ sqrt (N:ℝ) at hs
  intro hlarge kind p q hpq hlow hhigh m
  classical
  let U := robinDepartureUniverse p q
  let S := U.powerset.filter (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v)
  let a (M : Finset Site) := walkModelEndpointFactor N kind q *
    (bulkWalkNoiseCoefficient N)^M.card * walkConstrainedPrefix kind (walkModelMean kind m) p q M
  have hp (ω : Environment) : walkModelPrefix N kind m p q ω = discreteChaos (bulkNoise N) S a ω := by
    rw [walkModelPrefix_eq_discreteChaos]
    unfold discreteChaos
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun M _ ↦ by unfold a; ring
  simp_rw [hp]
  have hcenter (v : Site) := (bulkNoise_moments (N := N) (by linarith : 6 ≤ 2*sqrt (N:ℝ)) v).2.1
  refine (lpNorm_discreteChaos_sq_le_of_subset (bulkNoise N) (measurable_bulkNoise N)
    (iIndepFun_bulkNoise N) hcenter r hr hM (fun v ↦ (hMoment v).1) (fun v ↦ (hMoment v).2)
    U S (Finset.filter_subset _ _) a).trans ?_
  change (∑ M ∈ S, D^M.card*(a M)^2) ≤ _
  have hsplit : (∑ M ∈ S, D^M.card*(a M)^2) =
      ∑ k ∈ Finset.range (U.card+1), ∑ M ∈ (U.powersetCard k).filter
        (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v), D^k*(a M)^2 := by
    simp only [S,Finset.sum_filter]
    rw [Finset.powerset_card_biUnion,Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun M hM ↦ by
        rw [(Finset.mem_powersetCard.mp hM).2]
    · intro k _ l _ hkl
      exact Finset.disjoint_left.mpr fun M hk hl ↦
        hkl ((Finset.mem_powersetCard.mp hk).2.symm.trans (Finset.mem_powersetCard.mp hl).2)
  have hOrder (k : ℕ) : (∑ M ∈ (U.powersetCard k).filter
      (fun M ↦ ∀ v ∈ M, walkNoiseMark kind v), (a M)^2) =
      ‖walkOrderedWienerKernel N kind m p q k‖^2 := by
    rw [sq_norm_walkOrderedWienerKernel_eq_markSets hN kind m hpq]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    simp only [a,(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hM).1).2]
  rw [hsplit]
  calc
    _ ≤ ∑ k ∈ Finset.range (U.card+1), (g k)^2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← Finset.mul_sum,hOrder]
      refine (mul_le_mul_of_nonneg_left (hGamma N hN hlarge kind p q hpq hlow hhigh k)
        (by positivity)).trans ?_
      have hΓ : 0 < Gamma (((k:ℝ)+1)/2) := Gamma_pos_of_pos (by positivity)
      unfold g walkChaosOrderEnvelope
      rw [show 2*(E/2) = E by ring,sq_sqrt (by positivity),← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hΓ.le
      change D^k*B^(k+1) ≤ E^(k+1)
      unfold E
      rw [mul_pow (1+D) B]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (pow_le_pow_left₀ hD (le_add_of_nonneg_left zero_le_one) k).trans ?_
      exact pow_le_pow_right₀ (le_add_of_nonneg_right hD) (Nat.le_succ _)
    _ ≤ (∑ k ∈ Finset.range (U.card+1), g k)^2 := Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ hg₀ k
    _ ≤ C := pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ hg₀ k)
      (hg.sum_le_tsum _ fun k _ ↦ hg₀ k) _

end HalfSpaceKPZ.Polymer
