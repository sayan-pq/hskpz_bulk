import AggarwalHuang.TallPreliminaryUniformProposition129
import AggarwalHuang.TallPreliminaryRoughFloor

/-!
# Removing the lower-floor discrepancy assumption

The free bottom curve provides a random lower wall for the retained
top ranks. The completed conditional ICE event integrates back to the
original full ICE event.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

set_option exponentiation.threshold 64
set_option maxRecDepth 2000

theorem exists_tallUnitBridge_free_comparison_uniform_cutoff_with_exponent_bound
    {B R : ℝ} (hB : 1 ≤ B) (hR : 4 ≤ R) :
    ∃ C > 0, ∃ M₀ : ℕ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ β : ℝ, 3/8 ≤ β → β ≤ 7/8 →
      ∃ ζ ∈ Icc ((2:ℝ)^(-(250:ℤ))) (19/20),
      ∀ L' : ℝ, C₀ ≤ L' →
      ∀ (k N : ℕ), 0 < k → M₀ ≤ N →
      ((N+1:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ) →
      ∀ (L D S : ℝ), 1 ≤ L → 0 ≤ D → L' ≤ (k:ℝ)^D →
      L^(4*S*tallRectangleChi/ζ) ≤ L' → 1 ≤ S →
      ∀ {x y : Fin (N+1) → ℝ}, StrictAnti x → StrictAnti y →
      ∀ f : UnitPath,
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) →
      let μ := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      ∃ π : ProbabilityMeasure (Block N × Block N),
        π.toMeasure.fst=μ ∧ π.toMeasure.snd=freeOrderedBridgeMeasure x y ∧
        π.toMeasure (finiteBridgeNearOrder (N+1) ⌈(L'^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊
          ((onScaleTime k^2/tallBridgeUnitScale k)*(L'^ζ)^(2*β-7/8)))ᶜ ≤
          ((3:ℝ≥0∞)^(250:ℕ)+1)*
            μ (tallUnitInitialCouplingEvent k N L D B β R S (tallBridgeUnitScale k))ᶜ+
            ENNReal.ofReal (C*Real.exp (-(1/5)*((N+1:ℕ):ℝ))) := by
  obtain ⟨Cpre,hCpre,hUniform⟩ := exists_tallUnitBridge_preliminary_uniform_cutoff hB hR
  obtain ⟨C,hC,M₀,hRough⟩ := exists_tallBridge_roughFloor_coupling hR
  have hAll := hRough.and (eventually_tallPreliminaryNextRank_lt.and (eventually_ge_atTop (2:ℝ)))
  obtain ⟨C₁,hC₁⟩ := eventually_atTop.mp hAll
  refine ⟨C,hC,M₀,max Cpre C₁,hCpre.trans (le_max_left ..),?_⟩
  intro β hβ hβ'
  have hα : 2*β-9/10 ≤ (8/9:ℝ) := by linarith only [hβ']
  obtain ⟨ζ,hζ,hζBound,hLocal⟩ :=
    hUniform (8/9) β hβ hα (by norm_num : (8/9:ℝ)≤9/10)
  have hζp : 0 < ζ := (by positivity : 0 < (2:ℝ)^(-(250:ℤ))).trans_le hζ.1
  have hζ' : ζ ≤ 19/20 := hζBound (by linarith only [hβ'])
  refine ⟨ζ,⟨hζ.1,hζ'⟩,?_⟩
  intro L' hLarge
  have hLocal := hLocal L' ((le_max_left ..).trans hLarge)
  obtain ⟨hRough,hRank,hLarge⟩ := hC₁ L' ((le_max_right ..).trans hLarge)
  intro k N hk hN hCount L D S hL hD hLK hAspect hS x y hx hy f hP
  intro μ
  have hL' : 1 ≤ L' := by linarith only [hLarge]
  have hKp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hK₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hNpos : 1 ≤ N := by
    have hPow : 2 ≤ L'^(3/2:ℝ) := hLarge.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL' (by norm_num : (1:ℝ)≤3/2))
    have hMul := le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hL') (3/2)) hK₁
    have hCast : (2:ℝ) ≤ ((N+1:ℕ):ℝ) := by rw [hCount]; exact hPow.trans hMul
    have hNat : 2 ≤ N+1 := by exact_mod_cast hCast
    omega
  let m := N-1
  have hm : m+1=N := by dsimp only [m]; omega
  have hTop : m+1 < N+1 := by omega
  have hEq : ((m+2:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ) := by
    rw [show m+2=N+1 by omega]
    exact hCount
  let r := ⌈(L'^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊
  have hr : r ≤ m+1 := by
    have hMon := tallPreliminaryNextRank_mono_exponent (k := k) hL' hζ'
    have hStrict := hRank k hk (19/20) (by norm_num) le_rfl (N+1) hCount
    change tallPreliminaryNextRank k L' ζ ≤ m+1
    omega
  have hStrong : L^(3*S*tallRectangleChi/2)*(k:ℝ) ≤ (N:ℝ)+1 := by
    have hChi : 0 ≤ tallRectangleChi := by unfold tallRectangleChi; positivity
    have hSP : 0 ≤ S*tallRectangleChi := mul_nonneg (zero_le_one.trans hS) hChi
    have hExp : S*tallRectangleChi ≤ 4*S*tallRectangleChi/ζ := by
      apply (le_div_iff₀ hζp).mpr
      have hh := mul_le_mul_of_nonneg_left hζ.2 hSP
      nlinarith only [hh,hSP]
    have hBase : L^(S*tallRectangleChi) ≤ L' :=
      (Real.rpow_le_rpow_of_exponent_le hL hExp).trans hAspect
    have hPow := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _) hBase
      (by norm_num : 0 ≤ (3/2:ℝ))
    rw [← Real.rpow_mul (zero_le_one.trans hL),
      show S*tallRectangleChi*(3/2:ℝ)=3*S*tallRectangleChi/2 by ring] at hPow
    rw [show (N:ℝ)+1=((N+1:ℕ):ℝ) by norm_num,hCount]
    exact mul_le_mul_of_nonneg_right hPow (Nat.cast_nonneg _)
  obtain ⟨ρ,hρL,hρR,hρ⟩ := hRough k N hk hN hCount L D B β S hD
    (by linarith only [hβ]) hβ' hStrong hx hy f hP
  let K := onScaleTime k^2/tallBridgeUnitScale k
  let eOld := K*L'^(8/9:ℝ)
  let eNew := K*(L'^ζ)^(2*β-7/8)
  let ν := freeOrderedBridgeMeasure x y
  have hFree : normalizedRestriction (independentUnitBridges x y)
      (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤))=ν := by
    dsimp only [ν,freeOrderedBridgeMeasure,normalizedRestriction]
    rw [Measure.restrict_apply_univ]
  have hQ : 0 < independentUnitBridges x y
      (unitBridgeAvoidanceEvent (fun _ => ⊥) (fun _ => ⊤)) := freeBridgeOrdered_mass_pos hx hy
  let Cold := bridgeBottomProximityEvent N eOld
  have hGap (z : Block N × Block N) (hz : z ∈ Cold) (t : UnitTime) :
      z.1 (topBridgeLowerIndex hTop) t-eOld ≤ z.2 (topBridgeLowerIndex hTop) t := by
    have hIndex : topBridgeLowerIndex hTop=Fin.last N := Fin.ext hm
    rw [hIndex]
    have h := (abs_le.mp (hz t)).2
    linarith only [h]
  have hStep (f' g' : UnitPath)
      (hP' : 0 < independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i))
        (unitBridgeAvoidanceEvent (fun t => (f' t : EReal)) (fun _ => ⊤)))
      (hQ' : 0 < independentUnitBridges (fun i => x (topBridgePick hTop i)) (fun i => y (topBridgePick hTop i))
        (unitBridgeAvoidanceEvent (fun t => (g' t : EReal)) (fun _ => ⊤)))
      (hGap' : ∀ t : UnitTime, f' t-eOld ≤ g' t) := by
    have hx' : StrictAnti (fun i => x (topBridgePick hTop i)) := fun _ _ h => hx h
    have hy' : StrictAnti (fun i => y (topBridgePick hTop i)) := fun _ _ h => hy h
    have hGap'' (t : UnitTime) : f' t-L'^(8/9:ℝ)*K ≤ g' t := by
      simpa only [eOld,mul_comm (L'^(8/9:ℝ))] using hGap' t
    exact hLocal k m hk hEq L D S (tallBridgeUnitScale k) hL hLK hAspect hS
      (tallBridgeUnitScale_pos hk) hx' hy' f' g' hP' hQ' hGap''
  have hCost (n : ℕ) : (3 : ℝ≥0∞)^n ≠ ⊤ :=
    WithTop.pow_ne_top (show (3 : ℝ≥0∞) ≠ ⊤ from ENNReal.coe_ne_top)
  obtain ⟨π,hπL,hπR,hπ⟩ := exists_topBridge_resampling_improvement_extendedWalls hTop hr
    L D B β R S (tallBridgeUnitScale k) eOld eNew ((3:ℝ≥0∞)^(250:ℕ)) (hCost 250)
    (fun t => (f t : EReal)) (fun _ => ⊥)
    (continuous_coe_real_ereal.comp f.continuous) continuous_const
    Cold (isClosed_bridgeBottomProximityEvent ..).measurableSet hGap hP hQ hStep ρ hρL (hρR.trans hFree.symm)
  refine ⟨π,hπL,hπR.trans hFree,?_⟩
  have hρ' : ρ.toMeasure Coldᶜ ≤
      μ (tallUnitInitialCouplingEvent k N L D B β R S (tallBridgeUnitScale k))ᶜ+
        ENNReal.ofReal (C*Real.exp (-(1/5)*((N+1:ℕ):ℝ))) := by
    simpa only [Cold,eOld,mul_comm K] using hρ
  change π.toMeasure (finiteBridgeNearOrder (N+1) r eNew)ᶜ ≤ _
  refine hπ.trans ((add_le_add_left hρ' _).trans_eq ?_)
  dsimp only [finiteBridgeInitialCouplingEvent,tallUnitInitialCouplingEvent,μ]
  ring

theorem exists_tallUnitBridge_free_comparison_uniform_cutoff
    {B R : ℝ} (hB : 1 ≤ B) (hR : 4 ≤ R) :
    ∃ C > 0, ∃ M₀ : ℕ, ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ β : ℝ, 3/8 ≤ β → β ≤ 7/8 →
      ∃ ζ ∈ Icc ((2:ℝ)^(-(250:ℤ))) 1,
      ∀ L' : ℝ, C₀ ≤ L' →
      ∀ (k N : ℕ), 0 < k → M₀ ≤ N →
      ((N+1:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ) →
      ∀ (L D S : ℝ), 1 ≤ L → 0 ≤ D → L' ≤ (k:ℝ)^D →
      L^(4*S*tallRectangleChi/ζ) ≤ L' → 1 ≤ S →
      ∀ {x y : Fin (N+1) → ℝ}, StrictAnti x → StrictAnti y →
      ∀ f : UnitPath,
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) →
      let μ := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      ∃ π : ProbabilityMeasure (Block N × Block N),
        π.toMeasure.fst=μ ∧ π.toMeasure.snd=freeOrderedBridgeMeasure x y ∧
        π.toMeasure (finiteBridgeNearOrder (N+1) ⌈(L'^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊
          ((onScaleTime k^2/tallBridgeUnitScale k)*(L'^ζ)^(2*β-7/8)))ᶜ ≤
          ((3:ℝ≥0∞)^(250:ℕ)+1)*
            μ (tallUnitInitialCouplingEvent k N L D B β R S (tallBridgeUnitScale k))ᶜ+
            ENNReal.ofReal (C*Real.exp (-(1/5)*((N+1:ℕ):ℝ))) := by
  obtain ⟨C,hC,M₀,C₀,hC₀,hCor⟩ := exists_tallUnitBridge_free_comparison_uniform_cutoff_with_exponent_bound hB hR
  refine ⟨C,hC,M₀,C₀,hC₀,?_⟩
  intro β hβ hβ'
  obtain ⟨ζ,hζ,hζCor⟩ := hCor β hβ hβ'
  exact ⟨ζ,⟨hζ.1,hζ.2.trans (by norm_num)⟩,hζCor⟩

end
end AggarwalHuang
