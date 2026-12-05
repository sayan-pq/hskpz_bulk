module

public import HalfSpaceKPZ.Polymer.OConnellYorRankTwoBridgeCut

/-! # One-site occupation of the consecutive two-particle bridge -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace HalfSpaceKPZ.Polymer

/-- Probability that at least one particle occupies the specified absolute
level at the cut. The sum uses the normalized killed Poisson bridge. -/
@[expose] noncomputable def oyRankTwoCutOccupation (rate : ℝ≥0) (u t : ℝ) (b k n : ℕ) : ℝ := by
  classical
  exact ∑ c ∈ (oyBoundedConfigurations 2 (b+k+1)).filter (fun c ↦ ∃ q, c.level q = n),
    oyPoissonNonintersectingBridgeCutMass rate u t (oyConsecutiveParticleConfiguration 2 b)
      (oyConsecutiveParticleConfiguration 2 (b+k)) c

private theorem rankTwo_occ (c : OYParticleConfiguration 2) (n : ℕ) :
    (∃ q, c.level q = n) ↔ c.level 0 = n ∨ c.level 1 = n := by
  constructor
  · rintro ⟨q,hq⟩; fin_cases q
    · exact Or.inl hq
    · exact Or.inr hq
  · rintro (h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

private def oyRankTwoPair (u v : ℕ) (h : u < v) : OYParticleConfiguration 2 where
  level := ![u,v]
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact h

private theorem oyRankTwoBridgeCutMass_zero_of_lower {rate : ℝ≥0} (hRate : 0 < rate)
    {u t : ℝ} (hu : 0 < u) (b k : ℕ) (c : OYParticleConfiguration 2) (h : ¬ ∀ i, b ≤ c.level i) :
    oyPoissonNonintersectingBridgeCutMass rate u t (oyConsecutiveParticleConfiguration 2 b)
      (oyConsecutiveParticleConfiguration 2 (b+k)) c = 0 := by
  let a := oyConsecutiveParticleConfiguration 2 b
  have hNon : 0 ≤ oyPoissonNonintersectingTransition rate u a c := by
    simpa only [sub_zero] using oyPoissonNonintersectingTransition_nonneg rate hu.le a c
  have hZero : oyPoissonNonintersectingTransition rate u a c = 0 := by
    refine le_antisymm (le_of_not_gt ?_) hNon
    intro H
    have hP : 0 < oyPoissonNonintersectingTransition rate (u-0) a c := by simpa only [sub_zero] using H
    exact h (fun i ↦ (Nat.le_add_right b i.val).trans
      ((oyPoissonNonintersectingTransition_pos_iff hRate hu a c).mp hP i))
  unfold oyPoissonNonintersectingBridgeCutMass
  change oyPoissonNonintersectingTransition rate u a c * _ / _ = 0
  rw [hZero,zero_mul,zero_div]

/-- Every occupied site has an exact one-binomial-atom formula. The second
term is the squared displacement divided by the binomial variance. -/
theorem oyRankTwoCutOccupation_eq_quadratic {rate : ℝ≥0} (hRate : 0 < rate) {u t : ℝ}
    (hu : 0 < u) (hut : u < t) (b k i : ℕ) (hi : i ≤ k+1) :
    let K := k+1
    let p := u/t
    oyRankTwoCutOccupation rate u t b k (b+i) =
      oyBinomialCutAtom K i p*(1+((i:ℝ)-(K:ℝ)*p)^2/((K:ℝ)*p*(1-p))) := by
  classical
  intro K p
  let A := oyConsecutiveParticleConfiguration 2 b
  let B := oyConsecutiveParticleConfiguration 2 (b+k)
  let M := oyPoissonNonintersectingBridgeCutMass rate u t A B
  let S := (oyBoundedConfigurations 2 (b+K)).filter (fun c ↦ ∃ q, c.level q = b+i)
  let S' := S.filter (fun c ↦ ∀ q, b ≤ c.level q)
  let T := (range (K+1)).erase i
  let V := (K:ℝ)*p*(1-p)
  let ξ (j : ℕ) := oyBinomialCutAtom K j p
  let f (c : OYParticleConfiguration 2) := if c.level 0 = b+i then c.level 1-b else c.level 0-b
  have hRange (c : OYParticleConfiguration 2) (hc : c ∈ S') :
      (∀ q, b ≤ c.level q ∧ c.level q ≤ b+K) ∧ (c.level 0 = b+i ∨ c.level 1 = b+i) := by
    have h := (mem_filter.mp hc)
    have hS := mem_filter.mp h.1
    exact ⟨fun j ↦ ⟨h.2 j,mem_oyBoundedConfigurations.mp hS.1 j⟩,(rankTwo_occ c _).mp hS.2⟩
  have hSum : oyRankTwoCutOccupation rate u t b k (b+i) = ∑ c ∈ S', M c := by
    change (∑ c ∈ S, M c) = _
    symm
    refine sum_subset (filter_subset _ _) fun c hc h' ↦ ?_
    exact oyRankTwoBridgeCutMass_zero_of_lower hRate hu b k c (fun h ↦ h' (mem_filter.mpr ⟨hc,h⟩))
  have hf (c : OYParticleConfiguration 2) (hc : c ∈ S') : f c ∈ T := by
    obtain ⟨hB,h⟩ := hRange c hc
    have hLt : c.level 0 < c.level 1 := c.strictMono (by decide)
    rw [mem_erase,Finset.mem_range,Nat.lt_succ_iff]
    rcases h with h | h
    · dsimp only [f]; rw [ite_eq_left h]
      have h₀ := (hB 1).2
      exact ⟨by omega,by omega⟩
    · have h' : c.level 0 ≠ b+i := by omega
      dsimp only [f]; rw [ite_eq_right h']
      have h₀ := (hB 0).2
      exact ⟨by have := (hB 0).1; omega,by omega⟩
  have hPair (c : OYParticleConfiguration 2) (hc : c ∈ S') :
      (c.level 0 = b+i ∧ c.level 1 = b+f c ∧ i < f c) ∨
      (c.level 0 = b+f c ∧ c.level 1 = b+i ∧ f c < i) := by
    obtain ⟨hB,h⟩ := hRange c hc
    have hLt : c.level 0 < c.level 1 := c.strictMono (by decide)
    rcases h with h | h
    · left
      dsimp only [f]; rw [ite_eq_left h]
      have := (hB 1).1
      exact ⟨h,by omega,by omega⟩
    · right
      have h' : c.level 0 ≠ b+i := by omega
      dsimp only [f]; rw [ite_eq_right h']
      have := (hB 0).1
      exact ⟨by omega,h,by omega⟩
  have hInj : (S' : Set (OYParticleConfiguration 2)).InjOn f := by
    intro c hc d hd he
    rcases hPair c hc with hc' | hc' <;> rcases hPair d hd with hd' | hd'
    · apply OYParticleConfiguration.ext
      funext q
      fin_cases q
      · change c.level 0 = d.level 0; rw [hc'.1,hd'.1]
      · change c.level 1 = d.level 1; rw [hc'.2.1,hd'.2.1,he]
    · omega
    · omega
    · apply OYParticleConfiguration.ext
      funext q
      fin_cases q
      · change c.level 0 = d.level 0; rw [hc'.1,hd'.1,he]
      · change c.level 1 = d.level 1; rw [hc'.2.1,hd'.2.1]
  have hSurj : (S' : Set (OYParticleConfiguration 2)).SurjOn f T := by
    intro j hj
    have hj' : j ∈ T := hj
    rw [mem_erase,Finset.mem_range,Nat.lt_succ_iff] at hj'
    have hjK := hj'.2
    have hi' : i ≤ K := hi
    by_cases hij : i < j
    · let c := oyRankTwoPair (b+i) (b+j) (by omega)
      have h₀ : c.level 0 = b+i := rfl
      have h₁ : c.level 1 = b+j := rfl
      refine ⟨c,?_ ,?_⟩
      · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_oyBoundedConfigurations.mpr ?_,⟨0,h₀⟩⟩,?_⟩
        · intro q; fin_cases q
          · change c.level 0 ≤ b+K; rw [h₀]; omega
          · change c.level 1 ≤ b+K; rw [h₁]; omega
        · intro q; fin_cases q
          · change b ≤ c.level 0; rw [h₀]; omega
          · change b ≤ c.level 1; rw [h₁]; omega
      · dsimp only [f]; rw [ite_eq_left h₀,h₁,Nat.add_sub_cancel_left]
    · have hji : j < i := by omega
      let c := oyRankTwoPair (b+j) (b+i) (by omega)
      have h₀ : c.level 0 = b+j := rfl
      have h₁ : c.level 1 = b+i := rfl
      have h₀' : c.level 0 ≠ b+i := by omega
      refine ⟨c,?_ ,?_⟩
      · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_oyBoundedConfigurations.mpr ?_,⟨1,h₁⟩⟩,?_⟩
        · intro q; fin_cases q
          · change c.level 0 ≤ b+K; rw [h₀]; omega
          · change c.level 1 ≤ b+K; rw [h₁]; omega
        · intro q; fin_cases q
          · change b ≤ c.level 0; rw [h₀]; omega
          · change b ≤ c.level 1; rw [h₁]; omega
      · dsimp only [f]; rw [ite_eq_right h₀',h₀,Nat.add_sub_cancel_left]
  have hReindex : (∑ c ∈ S', M c) = ∑ j ∈ T, (((j:ℝ)-(i:ℝ))^2/V)*ξ i*ξ j := by
    refine sum_nbij f hf hInj hSurj fun c hc ↦ ?_
    obtain ⟨hB,_⟩ := hRange c hc
    have hm := oyPoissonNonintersectingBridgeCutMass_rankTwo_consecutiveBlocks hRate hu hut b k c
      (fun q ↦ (hB q).1) (fun q ↦ (hB q).2)
    change M c = (((f c:ℝ)-(i:ℝ))^2/V)*ξ i*ξ (f c)
    rw [show M c = _ from hm]
    rcases hPair c hc with h | h
    · rw [h.1,h.2.1,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    · rw [h.1,h.2.1,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
      change (((i:ℝ)-(f c:ℝ))^2/V)*ξ (f c)*ξ i = _
      ring
  have hSelf : (((i:ℝ)-(i:ℝ))^2/V)*ξ i*ξ i = 0 := by simp
  have hFull : (∑ j ∈ T, (((j:ℝ)-(i:ℝ))^2/V)*ξ i*ξ j) =
      ∑ j ∈ range (K+1), (((j:ℝ)-(i:ℝ))^2/V)*ξ i*ξ j := by
    apply sum_subset (erase_subset _ _)
    intro j hj hn
    have he : j = i := by
      by_contra h
      exact hn (mem_erase.mpr ⟨h,hj⟩)
    rw [he,hSelf]
  have hV : 0 < V := by
    have hp : 0 < p := div_pos hu (hu.trans hut)
    have hp' : 0 < 1-p := sub_pos.mpr ((div_lt_one (hu.trans hut)).mpr hut)
    unfold V
    exact mul_pos (mul_pos (by dsimp [K]; positivity) hp) hp'
  rw [hSum,hReindex,hFull]
  have hFactor (j : ℕ) : (((j:ℝ)-(i:ℝ))^2/V)*ξ i*ξ j = (ξ i/V)*(((j:ℝ)-(i:ℝ))^2*ξ j) := by ring
  simp only [hFactor,← mul_sum]
  have hMoment : (∑ j ∈ range (K+1), ((j:ℝ)-(i:ℝ))^2*ξ j) = ((i:ℝ)-(K:ℝ)*p)^2+V :=
    sum_sq_sub_mul_oyBinomialCutAtom K p i
  rw [hMoment]
  change (ξ i/V)*(((i:ℝ)-(K:ℝ)*p)^2+V) = ξ i*(1+((i:ℝ)-(K:ℝ)*p)^2/V)
  field_simp [hV.ne']
  ring

/-- Uniform local occupation bound for the actual rank-two killed bridge with
consecutive endpoints, including cuts approaching either endpoint. -/
theorem exists_oyRankTwoCutOccupation_le_inv_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ {rate : ℝ≥0}, 0 < rate → ∀ {u t : ℝ}, 0 < u → u < t →
      ∀ b k n : ℕ, oyRankTwoCutOccupation rate u t b k n ≤
        C/√(((k+1:ℕ):ℝ)*(u/t)*(1-u/t)) := by
  obtain ⟨C,hC,hB⟩ := exists_oyBinomialCutAtom_quadratic_le_inv_sqrt
  refine ⟨C,hC,?_⟩
  intro rate hRate u t hu hut b k n
  have ht := hu.trans hut
  have hp : u/t ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hu ht,(div_lt_one ht).mpr hut⟩
  by_cases hn₀ : b ≤ n
  · by_cases hn₁ : n ≤ b+k+1
    · let i := n-b
      have hi : i ≤ k+1 := by dsimp [i]; omega
      rw [show n = b+i by dsimp [i]; omega,oyRankTwoCutOccupation_eq_quadratic hRate hu hut b k i hi]
      exact hB (Nat.succ_pos k) hp i
    · have hEmpty : (oyBoundedConfigurations 2 (b+k+1)).filter (fun c ↦ ∃ q, c.level q = n) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
        obtain ⟨h,⟨q,hq⟩⟩ := mem_filter.mp hc
        exact hn₁ (hq ▸ mem_oyBoundedConfigurations.mp h q)
      rw [oyRankTwoCutOccupation,hEmpty,sum_empty]
      positivity
  · classical
    unfold oyRankTwoCutOccupation
    have hZero : (∑ c ∈ (oyBoundedConfigurations 2 (b+k+1)).filter (fun c ↦ ∃ q, c.level q = n),
        oyPoissonNonintersectingBridgeCutMass rate u t (oyConsecutiveParticleConfiguration 2 b)
          (oyConsecutiveParticleConfiguration 2 (b+k)) c) = 0 := by
      apply sum_eq_zero
      intro c hc
      obtain ⟨_,⟨q,hq⟩⟩ := mem_filter.mp hc
      exact oyRankTwoBridgeCutMass_zero_of_lower hRate hu b k c (fun h ↦ hn₀ (hq ▸ h q))
    rw [hZero]
    positivity

end HalfSpaceKPZ.Polymer
