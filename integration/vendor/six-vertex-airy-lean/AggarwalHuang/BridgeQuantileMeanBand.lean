import AggarwalHuang.BridgeRankFromCounts

/-!
# Simultaneous bridge rank bands from the true count means

This is the count-concentration step of Corollary 11.3. The profile is
deterministic, and its count-mean approximation is retained explicitly.
Brackets outside the rank range impose no condition.
-/

namespace AggarwalHuang

open Set MeasureTheory
open SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

private theorem quantileBand_chernoff_exponent
    {M r d J C ℓ : ℝ} (hJ : 1 ≤ J) (hM : M ≤ 3*J)
    (hr : 0 ≤ r) (hr' : r ≤ 6*J) (hd : 0 ≤ d) (hdr : d/2 ≤ r)
    (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hScale : C*ℓ*Real.sqrt J ≤ d) :
    let θ := r/(6*J)
    θ ∈ Icc (0:ℝ) 1 ∧ θ^2*M-θ*r ≤ -C^2*ℓ^2/48 := by
  intro θ
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  have hθ : θ ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hr (by positivity),(div_le_one (by positivity : 0 < 6*J)).mpr hr'⟩
  have hScaleNon : 0 ≤ C*ℓ*Real.sqrt J := by positivity
  have hScaleSq := mul_self_le_mul_self hScaleNon hScale
  have hSqrt := Real.sq_sqrt hJp.le
  have hScaleSq' : C^2*ℓ^2*J ≤ d^2 := by
    calc
      _ = (C*ℓ*Real.sqrt J)^2 := by rw [mul_pow,mul_pow,hSqrt]
      _ ≤ d^2 := by simpa only [pow_two] using hScaleSq
  have hRSq : d^2 ≤ 4*r^2 := by nlinarith only [hdr,hr,hd,sq_nonneg (r-d/2)]
  have hEq : θ^2*(3*J)-θ*r= -r^2/(12*J) := by
    dsimp only [θ]
    field_simp
    ring
  refine ⟨hθ,((sub_le_sub_right (mul_le_mul_of_nonneg_left hM (sq_nonneg θ))
    (θ*r)).trans_eq hEq).trans ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 12*J)).mpr
  nlinarith only [hScaleSq',hRSq]

/-- The upper rank bracket uses the count mean at the profile rank shifted
towards the top. Its padding gives the Gaussian exponent uniformly in rank. -/
theorem bridge_upper_rank_tail_of_quantile_mean_band
    {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (Γ : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hMean : ∀ j < n,|(heatPairCountCompression t u x y (Γ j)).trace-((j:ℝ)+1/2)| ≤ E)
    (i : Fin n) (d : ℕ) (hLower : d ≤ i.val)
    {J C ℓ : ℝ} (hJ : 1 ≤ J) (hiJ : (i.val:ℝ)+1 ≤ J)
    (hdJ : (d:ℝ) ≤ J) (hEd : E ≤ (d:ℝ)/2)
    (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hScale : C*ℓ*Real.sqrt J ≤ d) :
    (dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩).real
      {z | Γ (i.val-d) < z i.rev} ≤ Real.exp (-C^2*ℓ^2/48) := by
  let r := (d:ℝ)+1/2-E
  have hr : 0 ≤ r := by dsimp only [r]; linarith only [hEd,Nat.cast_nonneg (α := ℝ) d]
  have hdr : (d:ℝ)/2 ≤ r := by dsimp only [r]; linarith only [hEd]
  have hr' : r ≤ 6*J := by dsimp only [r]; linarith only [hE,hdJ,hJ]
  have hMean' := abs_le.mp (hMean (i.val-d) (by omega))
  rw [Nat.cast_sub hLower] at hMean'
  have hM : (heatPairCountCompression t u x y (Γ (i.val-d))).trace ≤ 3*J := by
    linarith only [hMean'.2,hiJ,hEd,Nat.cast_nonneg (α := ℝ) d,hJ]
  have hR : (heatPairCountCompression t u x y (Γ (i.val-d))).trace+r ≤ (i.val:ℝ)+1 := by
    dsimp only [r]
    linarith only [hMean'.2]
  obtain ⟨hθ,hExponent⟩ := quantileBand_chernoff_exponent hJ hM hr hr'
    (Nat.cast_nonneg d) hdr hC hℓ hScale
  have h := (bridge_upper_rank_tail_of_count hn ht hu hx hy i (Γ (i.val-d)) r hR hθ).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExponent))
  exact (ENNReal.toReal_mono (by simp) h).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))

/-- The lower rank bracket uses the count mean at the profile rank shifted
towards the bottom, with the same exponent as the upper bracket. -/
theorem bridge_lower_rank_tail_of_quantile_mean_band
    {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (Γ : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hMean : ∀ j < n,|(heatPairCountCompression t u x y (Γ j)).trace-((j:ℝ)+1/2)| ≤ E)
    (i : Fin n) (d : ℕ) (hUpper : i.val+d < n)
    {J C ℓ : ℝ} (hJ : 1 ≤ J) (hiJ : (i.val:ℝ)+1 ≤ J)
    (hdJ : (d:ℝ) ≤ J) (hEd : E ≤ (d:ℝ)/2)
    (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ) (hScale : C*ℓ*Real.sqrt J ≤ d) :
    (dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩).real
      {z | z i.rev < Γ (i.val+d)} ≤ Real.exp (-C^2*ℓ^2/48) := by
  let r := (d:ℝ)+1/2-E
  have hr : 0 ≤ r := by dsimp only [r]; linarith only [hEd,Nat.cast_nonneg (α := ℝ) d]
  have hdr : (d:ℝ)/2 ≤ r := by dsimp only [r]; linarith only [hEd]
  have hr' : r ≤ 6*J := by dsimp only [r]; linarith only [hE,hdJ,hJ]
  have hMean' := abs_le.mp (hMean (i.val+d) hUpper)
  rw [Nat.cast_add] at hMean'
  have hM : (heatPairCountCompression t u x y (Γ (i.val+d))).trace ≤ 3*J := by
    linarith only [hMean'.2,hiJ,hdJ,hEd,hJ]
  have hR : (i.val:ℝ)+r ≤ (heatPairCountCompression t u x y (Γ (i.val+d))).trace := by
    dsimp only [r]
    linarith only [hMean'.1]
  obtain ⟨hθ,hExponent⟩ := quantileBand_chernoff_exponent hJ hM hr hr'
    (Nat.cast_nonneg d) hdr hC hℓ hScale
  have h := (bridge_lower_rank_tail_of_count hn ht hu hx hy i (Γ (i.val+d)) r hR hθ).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExponent))
  exact (ENNReal.toReal_mono (by simp) h).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))

/-- Simultaneous rank bands from a deterministic count-mean profile. The
brackets past either end of the rank interval are vacuous. -/
theorem bridge_rank_band_failure_of_quantile_mean_control
    {n : ℕ} (hn : 2 ≤ n) {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (Γ : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hMean : ∀ j < n,|(heatPairCountCompression t u x y (Γ j)).trace-((j:ℝ)+1/2)| ≤ E)
    (k : ℕ) (hk : 1 ≤ k) (d : Fin n → ℕ) {C ℓ : ℝ} (hC : 0 ≤ C) (hℓ : 0 ≤ ℓ)
    (hd : ∀ i,(d i:ℝ) ≤ max ((i.val:ℝ)+1) (k:ℝ))
    (hEd : ∀ i,E ≤ (d i:ℝ)/2)
    (hScale : ∀ i,C*ℓ*Real.sqrt (max ((i.val:ℝ)+1) (k:ℝ)) ≤ d i) :
    (dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩).real
      {z | ¬ ∀ i : Fin n,
        (d i ≤ i.val → z i.rev ≤ Γ (i.val-d i)) ∧
        (i.val+d i < n → Γ (i.val+d i) ≤ z i.rev)} ≤
      2*(n:ℝ)*Real.exp (-C^2*ℓ^2/48) := by
  classical
  let μ := dysonBridgeMarginalMeasure t u ⟨x,hx.monotone⟩ ⟨y,hy.monotone⟩
  haveI : IsProbabilityMeasure μ := dysonBridgeMarginalMeasure_isProbabilityMeasure ht hu _ _
  let F (i : Fin n) : Set (Fin n → ℝ) :=
    {z | (d i ≤ i.val ∧ Γ (i.val-d i) < z i.rev) ∨
      (i.val+d i < n ∧ z i.rev < Γ (i.val+d i))}
  have hJ (i : Fin n) : 1 ≤ max ((i.val:ℝ)+1) (k:ℝ) :=
    (show (1:ℝ) ≤ k by exact_mod_cast hk).trans (le_max_right _ _)
  have hF (i : Fin n) : μ.real (F i) ≤ 2*Real.exp (-C^2*ℓ^2/48) := by
    let A := {z : Fin n → ℝ | d i ≤ i.val ∧ Γ (i.val-d i) < z i.rev}
    let B := {z : Fin n → ℝ | i.val+d i < n ∧ z i.rev < Γ (i.val+d i)}
    have hA : μ.real A ≤ Real.exp (-C^2*ℓ^2/48) := by
      by_cases hRank : d i ≤ i.val
      · simpa only [A,hRank,true_and] using
          bridge_upper_rank_tail_of_quantile_mean_band hn ht hu hx hy Γ hE hMean i (d i) hRank
            (hJ i) (le_max_left _ _) (hd i) (hEd i) hC hℓ (hScale i)
      · simp only [A,hRank,false_and,setOf_false,measureReal_empty]
        positivity
    have hB : μ.real B ≤ Real.exp (-C^2*ℓ^2/48) := by
      by_cases hRank : i.val+d i < n
      · simpa only [B,hRank,true_and] using
          bridge_lower_rank_tail_of_quantile_mean_band hn ht hu hx hy Γ hE hMean i (d i) hRank
            (hJ i) (le_max_left _ _) (hd i) (hEd i) hC hℓ (hScale i)
      · simp only [B,hRank,false_and,setOf_false,measureReal_empty]
        positivity
    have hUnion : F i=A ∪ B := rfl
    rw [hUnion]
    exact (measureReal_union_le A B).trans ((add_le_add hA hB).trans_eq (by ring))
  have hSub : {z : Fin n → ℝ | ¬ ∀ i : Fin n,
      (d i ≤ i.val → z i.rev ≤ Γ (i.val-d i)) ∧
      (i.val+d i < n → Γ (i.val+d i) ≤ z i.rev)} ⊆ ⋃ i,F i := by
    intro z hz
    by_contra hNot
    apply hz
    intro i
    constructor
    · intro hRank
      by_contra hFail
      exact hNot (mem_iUnion.mpr ⟨i,Or.inl ⟨hRank,lt_of_not_ge hFail⟩⟩)
    · intro hRank
      by_contra hFail
      exact hNot (mem_iUnion.mpr ⟨i,Or.inr ⟨hRank,lt_of_not_ge hFail⟩⟩)
  refine (measureReal_mono (μ := μ) hSub).trans
    ((measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum fun i _ => hF i).trans_eq ?_))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end
end AggarwalHuang
