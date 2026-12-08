import AggarwalHuang.TallPreliminaryBottomModulus
import AggarwalHuang.FreeBridgeBottomRoughCoupling

/-!
# The actual rough floor coupling in Lemma 13.1
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

def bridgeBottomProximityEvent (N : ℕ) (e : ℝ) : Set (Block N × Block N) :=
  {p | ∀ t : UnitTime, |p.1 (Fin.last N) t-p.2 (Fin.last N) t| ≤ e}

theorem isClosed_bridgeBottomProximityEvent (N : ℕ) (e : ℝ) :
    IsClosed (bridgeBottomProximityEvent N e) := by
  unfold bridgeBottomProximityEvent
  simp only [setOf_forall]
  exact isClosed_iInter fun t => isClosed_le (by fun_prop) continuous_const

private theorem physicalScale_bottom_chord_radius {k N : ℕ} (hk : 0 < k)
    {L' : ℝ} (hL' : 0 ≤ L') (hCount : ((N+1:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ)) :
    6*Real.sqrt ((N+1:ℕ):ℝ)=12*L'^(3/4:ℝ)*(onScaleTime k^2/tallBridgeUnitScale k) := by
  have hHeight := tallBridgeHeightScale_sq hk
  have hScale : 2*(onScaleTime k^2/tallBridgeUnitScale k)=Real.sqrt (k:ℝ) := by
    rw [← hHeight,Real.sqrt_sq (tallBridgeHeightScale_pos hk).le]
    unfold tallBridgeHeightScale
    ring
  rw [hCount,Real.sqrt_mul (Real.rpow_nonneg hL' _),Real.sqrt_eq_rpow (L'^(3/2:ℝ)),
    ← Real.rpow_mul hL',show (3/2:ℝ)*(1/2)=3/4 by norm_num,← hScale]
  ring

/-- The original bottom curve and the free bottom curve differ by at
most ((L')^{8/9}k^{2/3}), with the original ICE failure and an
exponential-in-rank error as the only probability costs. -/
theorem exists_tallBridge_roughFloor_coupling {R : ℝ} (hR : 4 ≤ R) :
    ∃ C > 0, ∃ M₀ : ℕ, ∀ᶠ L' : ℝ in atTop,
      ∀ (k N : ℕ), 0 < k → M₀ ≤ N →
      ((N+1:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ) →
      ∀ L D B β S : ℝ, 0 ≤ D → 0 ≤ β → β ≤ 7/8 →
      L^(3*S*tallRectangleChi/2)*(k:ℝ) ≤ (N:ℝ)+1 →
      ∀ {x y : Fin (N+1) → ℝ}, StrictAnti x → StrictAnti y →
      ∀ f : UnitPath,
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) →
      let μ := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      ∃ π : ProbabilityMeasure (Block N × Block N),
        π.toMeasure.fst=μ ∧ π.toMeasure.snd=freeOrderedBridgeMeasure x y ∧
        π.toMeasure (bridgeBottomProximityEvent N
          (L'^(8/9:ℝ)*(onScaleTime k^2/tallBridgeUnitScale k)))ᶜ ≤
          μ (tallUnitInitialCouplingEvent k N L D B β R S (tallBridgeUnitScale k))ᶜ+
            ENNReal.ofReal (C*Real.exp (-(1/5)*((N+1:ℕ):ℝ))) := by
  obtain ⟨C,hC,M₀,hRough⟩ := exists_freeBridge_bottom_rough_coupling
  refine ⟨C,hC,M₀,?_⟩
  filter_upwards [(tendsto_rpow_atTop (by norm_num : 0 < (1/72:ℝ))).eventually_ge_atTop (70*R^2+12),
    eventually_ge_atTop (1:ℝ)] with L' hLarge hL'
  intro k N hk hN hCount L D B β S hD hβ hβ' hRank x y hx hy f hP
  intro μ
  haveI : IsProbabilityMeasure μ := normalizedRestriction_isProbability _ hP
  let μP : ProbabilityMeasure (Block N) := ⟨μ,inferInstance⟩
  let K := onScaleTime k^2/tallBridgeUnitScale k
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) (tallBridgeUnitScale_pos hk).le
  let I := tallUnitInitialCouplingEvent k N L D B β R S (tallBridgeUnitScale k)
  let F : Set (Block N) := {p | (fun i => p i unitTimeZero)=x ∧ (fun i => p i unitTimeOne)=y}
  let G := I ∩ F
  let M := 35*R^2*L'^(7/8:ℝ)*K
  have hF : MeasurableSet F :=
    (measurableSet_eq_fun (Measurable.of_eval fun i =>
      (continuous_eval_const unitTimeZero).measurable.comp (measurable_pi_apply i)) measurable_const).inter
      (measurableSet_eq_fun (Measurable.of_eval fun i =>
        (continuous_eval_const unitTimeOne).measurable.comp (measurable_pi_apply i)) measurable_const)
  have hG : MeasurableSet G := (measurableSet_tallUnitInitialCouplingEvent ..).inter hF
  have hGood (p : Block N) (hp : p ∈ G) :
      p (Fin.last N) unitTimeZero=x (Fin.last N) ∧ p (Fin.last N) unitTimeOne=y (Fin.last N) ∧
      ∀ t : UnitTime, |p (Fin.last N) t-x (Fin.last N)| ≤ M := by
    refine ⟨congrFun hp.2.1 _,congrFun hp.2.2 _,fun t => ?_⟩
    rw [← congrFun hp.2.1 (Fin.last N)]
    exact tallUnitInitialCouplingEvent_bottom_displacement hk hL' hD hR hβ hβ'
      (tallBridgeUnitScale_pos hk) hCount hRank hp.1 t
  obtain ⟨π,hπL,hπR,hπ⟩ := hRough N hN hx hy μP M G hG hGood
  have hFae : ∀ᵐ p ∂μ, p ∈ F :=
    cond_absolutelyContinuous.ae_le (independentUnitBridges_endpoints_ae x y)
  have hFail : μ Gᶜ=μ Iᶜ := by
    apply measure_congr
    filter_upwards [hFae] with p hp
    change (p ∉ I ∩ F) ↔ (p ∉ I)
    simp only [mem_inter_iff,hp,and_true]
  have hRadius : 2*M+6*Real.sqrt ((N+1:ℕ):ℝ) ≤ L'^(8/9:ℝ)*K := by
    rw [physicalScale_bottom_chord_radius hk (zero_le_one.trans hL') hCount]
    change 2*M+12*L'^(3/4:ℝ)*K ≤ L'^(8/9:ℝ)*K
    have hPow : L'^(3/4:ℝ) ≤ L'^(7/8:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL' (by norm_num)
    have hTerm := mul_le_mul_of_nonneg_right hPow (show 0 ≤ 12*K by positivity)
    have hBound := mul_le_mul_of_nonneg_right hLarge (show 0 ≤ L'^(7/8:ℝ)*K by positivity)
    have hProd : L'^(1/72:ℝ)*L'^(7/8:ℝ)=L'^(8/9:ℝ) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hL')]
      congr 1
      norm_num
    dsimp only [M]
    rw [← mul_assoc (L'^(1/72:ℝ)) (L'^(7/8:ℝ)) K,hProd] at hBound
    nlinarith only [hTerm,hBound]
  refine ⟨π,hπL,hπR,?_⟩
  change π.toMeasure (bridgeBottomProximityEvent N (L'^(8/9:ℝ)*K))ᶜ ≤ μ Iᶜ+_
  rw [← hFail]
  apply (measure_mono ?_).trans hπ
  intro p hp
  have hNot : ¬∀ t : UnitTime, |p.1 (Fin.last N) t-p.2 (Fin.last N) t| ≤ L'^(8/9:ℝ)*K := hp
  obtain ⟨t,ht⟩ := not_forall.mp hNot
  exact ⟨t,hRadius.trans_lt (lt_of_not_ge ht)⟩

end
end AggarwalHuang
