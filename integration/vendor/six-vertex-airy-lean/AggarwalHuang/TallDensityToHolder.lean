import AggarwalHuang.TallDensityMeshInterpolation

/-!
# The density-to-Hölder implication of Proposition 14.5
-/

namespace AggarwalHuang

open Filter Set MeasureTheory SixVertexJams SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

theorem tallHolderRank_le_outer {q : ℕ} (hq : 1 ≤ q) (r k : ℕ) :
    tallHolderRank q r k ≤ (tallExactAspectRoot q)^3*k := by
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  have hRoot : tallExactAspectRoot q = q^((2:ℕ)^4000) := by
    with_unfolding_all rfl
  rw [tallHolderAspectRoot,hRoot]
  have hExponent : (2:ℕ)^(4000-250*r) ≤ (2:ℕ)^4000 :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  exact pow_le_pow_right₀ hq hExponent

private theorem tallHolderTime_le_initial (r : ℕ) : tallHolderTime r ≤ tallHolderTime 0 := by
  have h := tallHolderShrink_bounds
  have hp : 0 < tallHolderShrink := (by norm_num : (0:ℝ)<3/4).trans h.1
  unfold tallHolderTime
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_iff_right_of_lt_one₀ hp h.2).mpr (Nat.succ_le_succ (Nat.zero_le r))) (by norm_num)

private theorem tallHolderCutoff_ge_four (r : ℕ) : 4 ≤ tallHolderCutoff r :=
  le_self_pow₀ (by norm_num) (by omega : r+1 ≠ 0)

/-- The six applications of Proposition 14.5 used in the proof of
Proposition 12.13. The Brownian Gibbs and Airy reference laws also
supply the first and coarse Hölder estimates used in the mesh step. -/
theorem hasTallDensityToHolder_of_Airy
    {μ : Measure Ensemble} [IsProbabilityMeasure μ] (hG : HasBrownianGibbs 1 μ)
    {𝒜 : ProbabilityMeasure Ensemble} (hA : Airy.IsStationaryAiryLaw (𝒜 : Measure Ensemble))
    (hAG : HasBrownianGibbs 1 ((𝒜 : Measure Ensemble).map scaledParabolicAiry)) :
    HasTallDensityToHolder μ := by
  intro B hB r hr R hR
  let A := tallHolderTime (r+1)
  let β := 2*tallHolderExponent r-7/8
  let S := tallHolderCutoff (r+1)
  let R' := tallDensityHolderConstant R
  have hA' := tallHolderTime_bounds (r := r+1) (by omega)
  have hA₀ : A ∈ Ioo (0:ℝ) 4 := ⟨(by norm_num : (0:ℝ)<2).trans_le hA'.1,hA'.2⟩
  have hA₁ : A ∈ Icc (0:ℝ) 4 := ⟨hA₀.1.le,hA₀.2.le⟩
  have hβ : 0 ≤ β := (tallHolderExponent_density_bounds hr).1
  have hS : 4 ≤ S := tallHolderCutoff_ge_four (r+1)
  obtain ⟨C₁,hC₁,M₁,hM₁,c₁,hc₁,hFirst⟩ := hasTallFirstHolderEstimate_of_Airy hG hA hAG B hB
  obtain ⟨M₂,hM₂,c₂,hc₂,hComplete⟩ := eventually_tallRectangle_fullLocation_of_Airy hG hA hAG
  obtain ⟨M₃,hM₃,hCoarse⟩ := eventually_tallCoarseHolder_on_completed hG hA₀
  let θ := tallRectangleChi/2
  let η := 2*tallRectangleChi
  have hθ : 0 < θ := div_pos tallRectangleChi_pos zero_lt_two
  have hη : 0 < η := mul_pos zero_lt_two tallRectangleChi_pos
  let c := min c₁ (min c₂ 1)
  let C := max C₁ (max ((192*B^3)^θ⁻¹) ((4:ℝ)^η⁻¹))
  have hR' : 4 ≤ R' := (by norm_num : (4:ℝ) ≤ 100).trans (le_max_left _ _)
  refine ⟨R',hR',C,hC₁.trans_le (le_max_left _ _),M₁+M₂+M₃+1,by positivity,c,
    lt_min hc₁ (lt_min hc₂ zero_lt_one),?_⟩
  intro q hq hqC
  let L := tallExactAspect q
  let P := (tallExactAspectRoot q)^3
  have hP : 0 < P := pow_pos (tallExactAspectRoot_pos hq) _
  have hL : 1 ≤ L := tallExactAspect_one_le hq
  have hLarge : 192*B^3 ≤ L^θ := by
    have hB₀ : 0 ≤ 192*B^3 := by positivity
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hB₀ θ⁻¹)
      ((le_max_left _ _).trans ((le_max_right _ _).trans hqC)) hθ.le
    rwa [← Real.rpow_mul hB₀,inv_mul_cancel₀ hθ.ne',Real.rpow_one] at h
  have hWide : 4 ≤ L^η := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : 0 ≤ (4:ℝ)) η⁻¹)
      ((le_max_right _ _).trans ((le_max_right _ _).trans hqC)) hη.le
    rwa [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 4),inv_mul_cancel₀ hη.ne',Real.rpow_one] at h
  filter_upwards [hFirst q hq ((le_max_left _ _).trans hqC),hComplete P hP B hB,hCoarse P B hB,
    eventually_tallDensityMeshBudgets hP hR,eventually_tallDensity_mesh_rounding P hR hβ,
    eventually_holderMesh_rounding hP (zero_le_one.trans hL),eventually_tallDensityMesh_rate P,
    eventually_log_squared_le_half_rank]
    with k hFirst hComplete hCoarse hBudget hRound hCoarseErr hRate hLog
  let n := tallHolderRank q (r+1) k
  let N := P*k
  let E := boundaryTallRectangleEvent N k 4 B L
  let G := tallDensityEvent k N n L A β R S
  let J := tallDensityMeshEvent k n L A β R S
  let F := tallFirstHolderEvent k N L 1 (tallHolderTime 0)
  let H := completeTallRectangleEvent N k 4 (192*B^3) L
  let K := tallCoarseHolderEvent k N A
  let Z := tallHolderIterationEvent q k (r+1) R'
  have hn : n ≤ N := tallHolderRank_le_outer hq (r+1) k
  have hk : 0 < k := by have := hBudget.1; omega
  have hN : 0 < N := Nat.mul_pos hP hk
  have hCE : 2*(k:ℝ)^5*(holderMeshSize k*onScaleTime k)^(1/3:ℝ) ≤ onScaleTime k^2/(k:ℝ) := by
    have h := hCoarseErr 0 hN
    dsimp only at h
    have hn₀ : 0 ≤ (L^tallRectangleChi/2)*onScaleTime (max (0+1) k)*
        (2*(holderMeshSize k*onScaleTime k)) := by
      have hL' : 0 ≤ L^tallRectangleChi := Real.rpow_nonneg (zero_le_one.trans hL) _
      have hScale : 0 ≤ onScaleTime (max (0+1) k) :=
        (onScaleTime_pos (hk.trans_le (le_max_right _ _))).le
      have hε : 0 ≤ holderMeshSize k := (holderMeshSize_pos hk).le
      have hK : 0 ≤ onScaleTime k := (onScaleTime_pos hk).le
      positivity
    have hSqrt : 0 ≤ (63/16)*Real.sqrt (2*((max (0+1) k:ℕ):ℝ)*(holderMeshSize k*onScaleTime k)) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    exact (le_add_of_nonneg_left (add_nonneg (add_nonneg hn₀ hSqrt)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans h
  have hIHR {X : Ensemble} (hF : X ∈ F) (hJ : X ∈ J) (hK : X ∈ K) : X ∈ Z := by
    have hF' := tallFirstHolderEvent_mono hn (tallHolderTime_le_initial (r+1)) hF
    intro i hi s hs t ht
    have hOne := hF' i hi s hs t ht
    change _ ≤ onScaleTime k^2*tallImprovedHolderAllowance k i L 1
      (tallHolderExponent (r+1)) R' S (t-s)
    unfold tallImprovedHolderAllowance
    split_ifs with hI
    · rw [mul_min_of_nonneg _ _ (sq_nonneg (onScaleTime k))]
      refine le_min hOne ?_
      rw [← tallHolderExponent_step r]
      exact tallSecondHolder_of_density_mesh_and_coarse hk hn hL hS hR hA₁
        hRound.1 hRound.2 hCE hJ hK hi hI hs ht
    · exact hOne
  have hSub : (E ∩ G) \ Z ⊆ ((E \ F) ∪ (E \ H)) ∪ (((E ∩ H) \ K) ∪ (((E ∩ H) ∩ G) \ J)) := by
    rintro X ⟨hX,hZ⟩
    by_cases hF : X ∈ F
    · by_cases hH : X ∈ H
      · by_cases hK : X ∈ K
        · exact Or.inr (Or.inr ⟨⟨⟨hX.1,hH⟩,hX.2⟩,fun hJ => hZ (hIHR hF hJ hK)⟩)
        · exact Or.inr (Or.inl ⟨⟨hX.1,hH⟩,hK⟩)
      · exact Or.inl (Or.inr ⟨hX.1,hH⟩)
    · exact Or.inl (Or.inl ⟨hX.1,hF⟩)
  have hMesh := (measure_tallDensityMesh_failure hG hBudget.1 hn hB hL hA₁ hβ hR hS
    hLarge hWide hBudget.2).trans (ENNReal.ofReal_le_ofReal hRate)
  have hCo : μ ((E ∩ H) \ K) ≤ ENNReal.ofReal (M₃*Real.exp (-(Real.log (k:ℝ))^2)) := by
    refine (hCoarse L).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hM₃.le))
    exact Real.exp_le_exp.mpr (by linarith only [hLog,Nat.cast_nonneg (α := ℝ) k])
  have hExp (d : ℝ) (hd : c ≤ d) :
      Real.exp (-d*(Real.log (k:ℝ))^2) ≤ Real.exp (-c*(Real.log (k:ℝ))^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (sq_nonneg _))
  have hFirst' := hFirst.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (hExp c₁ (min_le_left ..)) hM₁.le))
  have hComp' := (hComplete L).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (hExp c₂ ((min_le_right ..).trans (min_le_left ..))) hM₂.le))
  have hExp₁ : Real.exp (-(Real.log (k:ℝ))^2) ≤ Real.exp (-c*(Real.log (k:ℝ))^2) := by
    simpa only [neg_one_mul] using hExp 1 ((min_le_right ..).trans (min_le_right ..))
  have hCo' := hCo.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hExp₁ hM₃.le))
  have hMesh' := hMesh.trans (ENNReal.ofReal_le_ofReal hExp₁)
  refine (measure_mono hSub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (measure_union_le _ _) (measure_union_le _ _)).trans ?_
  refine (add_le_add (add_le_add hFirst' hComp') (add_le_add hCo' hMesh')).trans_eq ?_
  repeat' rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end

end AggarwalHuang
