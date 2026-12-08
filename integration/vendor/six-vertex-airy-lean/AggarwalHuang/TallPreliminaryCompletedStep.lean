import AggarwalHuang.TallPreliminaryFloorExtension

/-!
# The one-step coupling from the paper's lower-floor hypothesis

The completed initial coupling event includes the fixed original lower
boundary, so its location and time-shift estimates give the wall order
required by the compressed comparison.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

theorem exists_tallUnitBridge_oneStep_of_completedICE
    {k m r : ℕ} {L L' D B β R S α c J : ℝ}
    (hk : 0 < k) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hLK : L' ≤ (k:ℝ)^D)
    (hAspect : L^(3*S*tallRectangleChi) ≤ L')
    (hCount : ((m+2:ℕ):ℝ)/(k:ℝ) ≤ L'^(3/2:ℝ))
    (hFloorDepth : L'*onScaleTime k^2 ≤ onScaleRankHeight (m+1))
    (hB : 1 ≤ B) (hS : 1 ≤ S) (hR : 4 ≤ R)
    (hLarge : 2*B^2 ≤ L')
    (hβ : 3/8 ≤ β) (hα : 2*β-9/10 ≤ α) (hc : 0 < c)
    (hJ : 0 ≤ J) (hDepth : ∀ i : Fin (m+1), i.val < r →
      onScaleRankHeight i.val ≤ J*onScaleTime k^2)
    (hθ' : tallPreliminaryContraction B L' α < 1/10)
    {x y : Fin (m+1) → ℝ} (hx : StrictAnti x) (hy : StrictAnti y)
    (f g : UnitPath)
    (hP : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)))
    (hQ : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)))
    (hGap : ∀ t : UnitTime, f t-L'^α*(onScaleTime k^2/c) ≤ g t) :
    let μ := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
    let ν := normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
    let θ := tallPreliminaryContraction B L' α
    let E := tallPreliminaryTimeError L' β θ
    let K := onScaleTime k^2/c
    ∃ π : ProbabilityMeasure (Block m × Block m),
      π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧
      π.toMeasure {p | ¬∀ (i : Fin (m+1)), i.val < r → ∀ t : UnitTime,
        p.1 i t-K*(2*(8*R^2+B)*E+2*θ*B*(1+J)) ≤ p.2 i t} ≤
        2*μ (tallUnitCompletedInitialCouplingEvent k m L D B β R S c f)ᶜ := by
  intro μ ν θ E K
  let I := tallUnitCompletedInitialCouplingEvent k m L D B β R S c f
  have hI : MeasurableSet I := measurableSet_tallUnitCompletedInitialCouplingEvent ..
  haveI : IsProbabilityMeasure μ := normalizedRestriction_isProbability _ hP
  haveI : IsProbabilityMeasure ν := normalizedRestriction_isProbability _ hQ
  haveI : IsFiniteMeasure ν := inferInstance
  haveI : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  haveI : SFinite ν := inferInstance
  by_cases hZero : μ I=0
  · let π : ProbabilityMeasure (Block m × Block m) := ⟨μ.prod ν,inferInstance⟩
    have hMass : μ Iᶜ=1 := by
      have h := measure_add_measure_compl (μ := μ) hI
      rw [hZero,zero_add,measure_univ] at h
      exact h
    refine ⟨π,Measure.fst_prod,Measure.snd_prod,?_⟩
    rw [hMass]
    exact ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := π.toMeasure))).trans
      (by norm_num)
  · obtain ⟨p,hp⟩ := nonempty_of_measure_ne_zero hZero
    have hθ : 0 < θ := tallPreliminaryContraction_pos (zero_lt_one.trans_le hB) (zero_lt_one.trans_le hL')
    have hθ₁ : θ < 1 := hθ'.trans (by norm_num)
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    let j := Fin.last (m+1)
    have hFLoc (t : UnitTime) : f t ≤ (B-B⁻¹*L')*K := by
      have h := (tallInitialCouplingBlock_scaled_location hk hp j t).2
      simp only [appendUnitFloor_last,j,Fin.val_last] at h
      have hDepth' := mul_le_mul_of_nonneg_left hFloorDepth (inv_nonneg.mpr (zero_le_one.trans hB))
      have hScaled : c*f t ≤ (B-B⁻¹*L')*onScaleTime k^2 := by
        linarith only [h,hDepth']
      have hh := (le_div_iff₀ hc).mpr (show f t*c ≤ (B-B⁻¹*L')*onScaleTime k^2 by
        simpa only [mul_comm c] using hScaled)
      exact hh.trans_eq (by dsimp only [K]; ring)
    have hMove (t : UnitTime) :=
      tallInitialCouplingBlock_contracted_modulus hk hL hL' hLK hAspect hCount hB hS hR hβ hα hc hθ' hp j t
    have hWall (t : UnitTime) :
        f (bridgeCutTime (tallPreliminaryCutLeft θ) (tallPreliminaryCutRight θ)
          (tallPreliminaryCut_lt hθ.le hθ₁).le t) ≤
          (1-θ)*g t+K*((4*R^2+B)*E) := by
      have hMv := hMove t
      simp only [appendUnitFloor_last,j] at hMv
      have h := tallPreliminary_floor_order (zero_lt_one.trans_le hB) hK hLarge hθ₁.le
        (hFLoc t) (hGap t) hMv
      exact h
    have hCountTop : ((m+1:ℕ):ℝ)/(k:ℝ) ≤ L'^(3/2:ℝ) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_succ (m+1))) (by positivity)).trans hCount
    obtain ⟨π,hLπ,hRπ,hπ⟩ := exists_tallUnitBridge_oneStep_coupling hk hL hL' hLK hAspect
      hCountTop hB hS hR hβ hα hc hJ hDepth hθ' hx hy f g hP hQ hWall
    refine ⟨π,hLπ,hRπ,hπ.trans ?_⟩
    apply mul_le_mul_right
    exact measure_mono (compl_subset_compl.mpr (tallUnitCompletedInitialCouplingEvent_subset f))

end
end AggarwalHuang
