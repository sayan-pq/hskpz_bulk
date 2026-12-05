module

public import HalfSpaceKPZ.Polymer.OConnellYorFiniteCollisionBound
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonBridgeReflection
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonDysonBounds

/-! # All-rank collision cylinder bounds for the coalescing Poisson bridge -/

noncomputable section

public section

open Filter Finset Real
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem sum_attach_oyPoissonDysonTransition_le_one {m L : ℕ} (hm : 0 < m)
    (rate : ℝ≥0) {d : ℝ} (hd : 0 ≤ d) (a : ↥(oyBoundedConfigurations m L)) :
    ∑ b : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition rate d a.val b.val ≤ 1 := by
  simpa only [← Finset.sum_attach (oyBoundedConfigurations m L),Finset.attach_eq_univ] using
    sum_oyPoissonDysonTransition_le_one hm rate hd a.val (oyBoundedConfigurations m L)

/-- Uniform all-particle site bound on the actual finite restriction of
the unpinned Doob transition. At zero duration the finite mass bound suffices. -/
theorem exists_sum_attach_oyPoissonDysonTransition_occupation_le {m : ℕ} (hm : 0 < m) :
    ∃ E : ℝ, 0 < E ∧ ∀ (rate : ℝ≥0), 0 < rate → ∀ {d : ℝ}, 0 ≤ d → ∀ {L : ℕ}
      (a : ↥(oyBoundedConfigurations m L)) (y : ℕ),
      (∑ b : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition rate d a.val b.val *
        (∑ j : Fin m, if y = b.val.level j then 1 else 0)) ≤
        if 0 < d then (m:ℝ)*E/√((rate:ℝ)*d) else (m:ℝ) := by
  obtain ⟨E,hE,hSite⟩ := exists_sum_oyPoissonDysonTransition_atLevel_le_inv_sqrt hm
  refine ⟨E,hE,?_⟩
  intro rate hRate d hd L a y
  by_cases h : 0 < d
  · rw [ite_eq_left h]
    have hEach (j : Fin m) : (∑ b : ↥(oyBoundedConfigurations m L),
        oyPoissonDysonTransition rate d a.val b.val *
          (if y = b.val.level j then (1:ℝ) else 0)) ≤ E/√((rate:ℝ)*d) := by
      simpa only [← Finset.sum_attach (oyBoundedConfigurations m L),Finset.attach_eq_univ,oyDysonAtLevel,eq_comm] using
        hSite rate hRate h a.val (oyBoundedConfigurations m L) j y
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset ↥(oyBoundedConfigurations m L)))
      (t := (univ : Finset (Fin m)))]
    exact (Finset.sum_le_sum (fun j _ ↦ hEach j)).trans_eq (by
      rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring)
  · rw [ite_eq_right h]
    have hOcc (b : ↥(oyBoundedConfigurations m L)) :
        (∑ j : Fin m, if y = b.val.level j then (1:ℝ) else 0) ≤ (m:ℝ) := by
      calc
        _ ≤ ∑ _j : Fin m, (1:ℝ) := Finset.sum_le_sum fun j _ ↦ by split <;> norm_num
        _ = _ := by simp
    calc
      _ ≤ ∑ b : ↥(oyBoundedConfigurations m L), oyPoissonDysonTransition rate d a.val b.val * (m:ℝ) :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hOcc b)
          (oyPoissonDysonTransition_nonneg rate hd a.val b.val)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (Nat.cast_nonneg m) (sum_attach_oyPoissonDysonTransition_le_one hm rate hd a)

/-- Uniform two-replica collision estimates for cuts wholly in either half
of the coalescing Poisson bridge. The same constants work in both halves,
at every cylinder order. -/
theorem eventually_oyPoissonBridgeCollisionCylinderSum_le
    {m : ℕ} (hm : 0 < m) {t x : ℝ} {k : ℕ → ℕ} (ht : 0 < t)
    (hk : Tendsto (fun N : ℕ ↦ (k N:ℝ)/N) atTop (𝓝 t))
    (hx : Tendsto (fun N : ℕ ↦ ((k N:ℝ)-(N:ℝ)*t)/√(N:ℝ)) atTop (𝓝 x)) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      let S := ↥(oyBoundedConfigurations m (k N+(m-1)))
      ∀ (a b : S), a.val = oyConsecutiveParticleConfiguration m 0 →
        b.val = oyConsecutiveParticleConfiguration m (k N) →
        ∀ (r : ℕ) (q : Fin (r+1) → ℝ), StrictMono q →
          (0 < q 0 → q (Fin.last r) ≤ t/2 →
            oyPoissonBridgeCollisionCylinderSum (N:ℝ≥0) t q a b ≤
              C^2 * ((D/√((N:ℝ)*q 0)) * ∏ j : Fin r, D/√((N:ℝ)*(q j.succ-q j.castSucc)))) ∧
          (t/2 ≤ q 0 → q (Fin.last r) < t →
            oyPoissonBridgeCollisionCylinderSum (N:ℝ≥0) t q a b ≤
              C^2 * ((D/√((N:ℝ)*(t-q (Fin.last r)))) *
                ∏ j : Fin r, D/√((N:ℝ)*(q j.succ-q j.castSucc)))) := by
  obtain ⟨C,hC,hPrefix⟩ := eventually_sum_oyPoissonBridgeCylinder_collisionProduct_prefix_le
    (m := m) ht hk hx
  obtain ⟨E,hE,hSite⟩ := exists_sum_attach_oyPoissonDysonTransition_occupation_le hm
  let D := (m:ℝ)*((m:ℝ)*E)
  have hD : 0 < D := mul_pos (Nat.cast_pos.mpr hm) (mul_pos (Nat.cast_pos.mpr hm) hE)
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [hPrefix, eventually_gt_atTop (0:ℕ)] with N hPrefix hN
  dsimp only
  intro a b ha hb r q hq
  have hRate : 0 < (N:ℝ≥0) := Nat.cast_pos.mpr hN
  let B (d : ℝ) := if 0 < d then (m:ℝ)*E/√((N:ℝ)*d) else (m:ℝ)
  have hB (d : ℝ) : 0 ≤ B d := by
    unfold B
    split
    · positivity
    · exact Nat.cast_nonneg _
  have hBEq (d : ℝ) (hd : 0 < d) : (m:ℝ)*B d = D/√((N:ℝ)*d) := by
    dsimp only [B,D]
    rw [ite_eq_left hd]
    ring
  have hFirst (Q : Fin (r+1) → ℝ) (hQ : StrictMono Q)
      (h₀ : 0 < Q 0) (hT : Q (Fin.last r) ≤ t/2) :
      oyPoissonBridgeCollisionCylinderSum (N:ℝ≥0) t Q a b ≤
        C^2 * ((D/√((N:ℝ)*Q 0)) * ∏ j : Fin r, D/√((N:ℝ)*(Q j.succ-Q j.castSucc))) := by
    have h := hPrefix r Q hQ.monotone h₀.le hT B hB
      (fun _ hd c ↦ sum_attach_oyPoissonDysonTransition_le_one hm _ hd c)
      (fun _ hd c i ↦ by simpa only [NNReal.coe_natCast] using hSite _ hRate hd c i)
    have hBEqGap (j : Fin r) := hBEq _ (sub_pos.mpr (hQ j.castSucc_lt_succ))
    simp only [hBEq _ h₀, hBEqGap] at h
    simpa only [oyPoissonBridgeCollisionCylinderSum,ha,hb] using h
  refine ⟨hFirst q hq,?_⟩
  intro h₀ hT
  let Q := oyReflectCutTimes t q
  have hQ : StrictMono Q := by
    intro i j hij
    apply sub_lt_sub_left (hq ?_)
    rw [← Fin.val_fin_lt] at hij ⊢
    simp only [Fin.val_rev]
    omega
  have hQ₀ : 0 < Q 0 := by simpa [Q,oyReflectCutTimes,Fin.rev_zero] using sub_pos.mpr hT
  have hQT : Q (Fin.last r) ≤ t/2 := (oyReflectCutTimes_prefix q hq.monotone h₀ hT.le).2.2
  have hab : oyReflectConfiguration a = b :=
    Subtype.ext ((oyReflectConfiguration_consecutive (k N) a ha).trans hb.symm)
  have hba : oyReflectConfiguration b = a := by rw [← hab,oyReflectConfiguration_involution]
  have hEq := oyPoissonBridgeCollisionCylinderSum_reflect (N:ℝ≥0) t q a b
  rw [hab,hba] at hEq
  rw [← hEq]
  have hFirstQ := hFirst Q hQ hQ₀ hQT
  change oyPoissonBridgeCollisionCylinderSum (N:ℝ≥0) t (oyReflectCutTimes t q) a b ≤ _ at hFirstQ
  rw [show Q 0 = t-q (Fin.last r) by simp [Q,oyReflectCutTimes,Fin.rev_zero],
    prod_oyReflectCutTimes_gaps t q (fun u ↦ D/√((N:ℝ)*u))] at hFirstQ
  exact hFirstQ

end HalfSpaceKPZ.Polymer
