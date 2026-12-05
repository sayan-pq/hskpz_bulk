module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoOccupation

/-! # Rank-two collision mass on a cut -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

private theorem rankTwoCutOccupation_nonneg (rate : ℝ≥0) {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t)
    (b k n : ℕ) : 0 ≤ oyRankTwoCutOccupation rate u t b k n := by
  unfold oyRankTwoCutOccupation
  refine sum_nonneg fun c _ ↦ div_nonneg (mul_nonneg ?_ ?_) ?_
  · simpa only [sub_zero] using oyPoissonNonintersectingTransition_nonneg rate hu
      (oyConsecutiveParticleConfiguration 2 b) c
  · exact oyPoissonNonintersectingTransition_nonneg rate hut c (oyConsecutiveParticleConfiguration 2 (b+k))
  · simpa only [sub_zero] using oyPoissonNonintersectingTransition_nonneg rate (hu.trans hut)
      (oyConsecutiveParticleConfiguration 2 b) (oyConsecutiveParticleConfiguration 2 (b+k))

/-- Each rank-two bridge cut has exactly two occupied sites. The sum of the
one-site probabilities is two, using the exact normalized bridge law. -/
theorem sum_oyRankTwoCutOccupation_eq_two {rate : ℝ≥0} (hRate : 0 < rate) {u t : ℝ}
    (hu : 0 ≤ u) (hut : u ≤ t) (ht : 0 < t) (b k : ℕ) :
    (∑ n ∈ range (b+k+2), oyRankTwoCutOccupation rate u t b k n) = 2 := by
  classical
  let A := oyConsecutiveParticleConfiguration 2 b
  let B := oyConsecutiveParticleConfiguration 2 (b+k)
  let C := oyBoundedConfigurations 2 (b+k+1)
  let M := oyPoissonNonintersectingBridgeCutMass rate u t A B
  let S := range (b+k+2)
  have hT (c : OYParticleConfiguration 2) (hc : c ∈ C) :
      (∑ n ∈ S, if (∃ q, c.level q = n) then M c else 0) = 2*M c := by
    have h₀ : c.level 0 ∈ S := mem_range.mpr (Nat.lt_succ_of_le (mem_oyBoundedConfigurations.mp hc 0))
    have h₁ : c.level 1 ∈ S := mem_range.mpr (Nat.lt_succ_of_le (mem_oyBoundedConfigurations.mp hc 1))
    have hNe : c.level 0 ≠ c.level 1 := (c.strictMono (by decide : (0:Fin 2) < 1)).ne
    have hSplit (n : ℕ) : (if (∃ q, c.level q = n) then M c else 0) =
        (if n = c.level 0 then M c else 0)+(if n = c.level 1 then M c else 0) := by
      have hE : (∃ q, c.level q = n) ↔ n = c.level 0 ∨ n = c.level 1 := by
        constructor
        · rintro ⟨q,hq⟩; fin_cases q
          · exact Or.inl hq.symm
          · exact Or.inr hq.symm
        · rintro (h | h)
          · exact ⟨0,h.symm⟩
          · exact ⟨1,h.symm⟩
      by_cases h₀ : n = c.level 0 <;> by_cases h₁ : n = c.level 1
      · exact (hNe (h₀.symm.trans h₁)).elim
      · rw [ite_eq_left (hE.mpr (Or.inl h₀)),ite_eq_left h₀,ite_eq_right h₁,add_zero]
      · rw [ite_eq_left (hE.mpr (Or.inr h₁)),ite_eq_right h₀,ite_eq_left h₁,zero_add]
      · rw [ite_eq_right (fun h ↦ (hE.mp h).elim h₀ h₁),ite_eq_right h₀,ite_eq_right h₁,add_zero]
    simp_rw [hSplit,sum_add_distrib,sum_ite_eq',ite_eq_left h₀,ite_eq_left h₁,two_mul]
  have hTotal : (∑ c ∈ C, M c) = 1 :=
    sum_oyPoissonNonintersectingBridgeCutMass hRate hu hut ht A B
      (fun q ↦ by dsimp [B,oyConsecutiveParticleConfiguration]; have := q.isLt; omega)
      (fun q ↦ by dsimp [A,B,oyConsecutiveParticleConfiguration]; omega)
  change (∑ n ∈ S, ∑ c ∈ C.filter (fun c ↦ ∃ q, c.level q = n), M c) = _
  simp_rw [sum_filter]
  rw [sum_comm]
  rw [sum_congr rfl (fun c hc ↦ hT c hc),← mul_sum,hTotal,mul_one]

/-- The expected number of common sites of two independent rank-two pinned
bridges at one cut. It is expressed using their exact marginal masses. -/
@[expose] noncomputable def oyRankTwoExpectedSharedSites (rate : ℝ≥0) (u t : ℝ) (b k : ℕ) : ℝ :=
  ∑ n ∈ range (b+k+2), (oyRankTwoCutOccupation rate u t b k n)^2

/-- The rank-two cut collision has the same diffusive square-root envelope
as its one-site occupation mass. -/
theorem exists_oyRankTwoExpectedSharedSites_le_inv_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ {rate : ℝ≥0}, 0 < rate → ∀ {u t : ℝ}, 0 < u → u < t →
      ∀ b k : ℕ, oyRankTwoExpectedSharedSites rate u t b k ≤
        C/√(((k+1:ℕ):ℝ)*(u/t)*(1-u/t)) := by
  obtain ⟨C,hC,hB⟩ := exists_oyRankTwoCutOccupation_le_inv_sqrt
  refine ⟨2*C,by positivity,?_⟩
  intro rate hRate u t hu hut b k
  let V := ((k+1:ℕ):ℝ)*(u/t)*(1-u/t)
  let g := oyRankTwoCutOccupation rate u t b k
  unfold oyRankTwoExpectedSharedSites
  calc
    _ ≤ ∑ n ∈ range (b+k+2), (C/√V)*g n := by
      apply sum_le_sum
      intro n _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hB hRate hu hut b k n) (rankTwoCutOccupation_nonneg rate hu.le hut.le b k n)
    _ = _ := by
      rw [← mul_sum,show (∑ n ∈ range (b+k+2), g n) = 2 from
        sum_oyRankTwoCutOccupation_eq_two hRate hu.le hut.le (hu.trans hut) b k]
      ring

/-- Under the exact diffusive count regime, the rank-two expected collision
after multiplying by the strip intensity has a common integrable time bound. -/
theorem exists_eventually_oyRankTwoExpectedSharedSites_diffusive_le {t : ℝ} (ht : 0 < t)
    (k : ℕ → ℕ) (hk : Tendsto (fun N : ℕ ↦ ((k N:ℕ):ℝ)/N) atTop (𝓝 t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, ∀ u ∈ Set.Ioo 0 t,
      √(N:ℝ)*oyRankTwoExpectedSharedSites (N:ℝ≥0) u t b (k N) ≤ C/(√u*√(t-u)) := by
  obtain ⟨D,hD,hB⟩ := exists_oyRankTwoExpectedSharedSites_le_inv_sqrt
  let C := D*t/√(t/2)
  refine ⟨C,by positivity,?_⟩
  filter_upwards [hk.eventually_const_lt (half_lt_self ht),eventually_gt_atTop (0:ℕ)] with N hNt hN
  intro b u hu
  have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hK : 0 < ((k N+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let Q := ((k N+1:ℕ):ℝ)/N
  have hQ : t/2 ≤ Q := by
    exact hNt.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k N)) hN₀.le)
  have hQ₀ : 0 < Q := (half_pos ht).trans_le hQ
  have hV : √((k N+1:ℕ):ℝ)*(√u*√(t-u))/t = √(((k N+1:ℕ):ℝ)*(u/t)*(1-u/t)) := by
    rw [show 1-u/t = (t-u)/t by field_simp [ht.ne'],mul_assoc ((k N+1:ℕ):ℝ),Real.sqrt_mul hK.le,
      Real.sqrt_mul (div_nonneg hu.1.le ht.le),Real.sqrt_div hu.1.le,
      Real.sqrt_div (sub_nonneg.mpr hu.2.le),← mul_div_mul_comm,← pow_two,Real.sq_sqrt ht.le]
    ring
  have hR : √(N:ℝ)/√(((k N+1:ℕ):ℝ)) ≤ (√(t/2))⁻¹ := by
    rw [show √(N:ℝ)/√(((k N+1:ℕ):ℝ)) = (√Q)⁻¹ by
      dsimp [Q]; rw [Real.sqrt_div hK.le,inv_div]]
    exact inv_anti₀ (Real.sqrt_pos.mpr (half_pos ht)) (Real.sqrt_le_sqrt hQ)
  calc
    _ ≤ √(N:ℝ)*(D/√(((k N+1:ℕ):ℝ)*(u/t)*(1-u/t))) :=
      mul_le_mul_of_nonneg_left (hB (Nat.cast_pos.mpr hN) hu.1 hu.2 b (k N)) (Real.sqrt_nonneg _)
    _ = (√(N:ℝ)/√(((k N+1:ℕ):ℝ)))*(D*t/(√u*√(t-u))) := by
      rw [← hV]
      field_simp [(Real.sqrt_pos.mpr hK).ne',(Real.sqrt_pos.mpr hu.1).ne',
        (Real.sqrt_pos.mpr (sub_pos.mpr hu.2)).ne',ht.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_right hR (by positivity)).trans_eq (by unfold C; ring)

end HalfSpaceKPZ.Polymer
