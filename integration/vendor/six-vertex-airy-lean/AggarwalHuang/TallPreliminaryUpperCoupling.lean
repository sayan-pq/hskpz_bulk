import AggarwalHuang.TallPreliminaryCorollary1210
import AggarwalHuang.TallPreliminaryPhysicalNormalization
import AggarwalHuang.TallPreliminaryFailureRate
import AggarwalHuang.TallRectanglePreliminaryReduction
import SixVertexJams.BrownianBlockAcceptance

/-!
# The preliminary upper coupling required by Theorem 12.4
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

set_option exponentiation.threshold 64 in
set_option maxRecDepth 10000 in
/-- Corollary 12.10(1) at the exact aspects and parameters used in §12.4. -/
theorem hasTallPreliminaryUpperCoupling : HasTallPreliminaryUpperCoupling := by
  intro B hB R hR
  obtain ⟨ζ,hζ,C₀,hC₀,M₀,hCor⟩ := exists_tallUnitBridge_free_comparison
    (β := 3/8) hB hR (by norm_num) (by norm_num)
  obtain ⟨A,hA⟩ := eventually_atTop.mp hCor
  obtain ⟨C,hC,hCut⟩ := tallExactReferenceAspect_eventually_ge
    (C := max 1 A) (zero_lt_one.trans_le (le_max_left ..))
  refine ⟨ζ,hζ,?_⟩
  intro ξ hξ Ξ hΞ
  let Λ : ℝ := (3:ℝ)^(250:ℕ)+1
  let M := Λ*Ξ+C₀+1
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨C,hC,1,zero_lt_one,M,hM,ξ,hξ.1,?_⟩
  intro q hq hqC hAspect
  let L := tallExactAspect q
  let L' := tallExactReferenceAspect q
  let S : ℝ := (2:ℝ)^14
  have hL : 1 ≤ L := tallExactAspect_one_le hq
  have hL' : 1 ≤ L' := tallExactReferenceAspect_one_le hq
  have hCut' : A ≤ L' := (le_max_right ..).trans (hCut q hqC)
  have hCor' := hA L' hCut'
  have hPow : 1 ≤ q^((2:ℕ)^1001) := one_le_pow₀ hq
  filter_upwards [eventually_rankExp_le_logSquare hξ.1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop L',
    eventually_ge_atTop (M₀+2)] with k hExp hLK hkLarge
  have hk : 0 < k := by omega
  intro m hm X hX
  dsimp only
  intro hFail
  let a := -2*onScaleTime k
  let b := 2*onScaleTime k
  let d := tallBridgeUnitScale k
  let x (i : Fin (m+1)) := X i.val a/d
  let y (i : Fin (m+1)) := X i.val b/d
  let f : UnitPath := d⁻¹ • (X (m+1)).comp (physicalTime a b)
  let P := normalizedRestriction (independentUnitBridges x y)
    (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
  let κ := avoidanceBlockMeasure 1 a b 0 m X
  have hab : a < b := by dsimp only [a,b]; linarith only [onScaleTime_pos hk]
  have hd : 0 < d := tallBridgeUnitScale_pos hk
  have hD : Real.sqrt (b-a)=d := by unfold d tallBridgeUnitScale; congr 1; dsimp only [a,b]; ring
  have hEnd (s : ℝ) : normalizedEndpoint a b 0 s m X=fun i => X i.val s/d := by
    funext i
    simp only [normalizedEndpoint,sub_zero,hD]
  have hFloor : normalizedFloor a b 0 m X=fun t => (f t : EReal) := by
    funext t
    simp only [normalizedFloor,sub_zero,hD,f,ContinuousMap.smul_apply,smul_eq_mul,
      ContinuousMap.comp_apply,div_eq_inv_mul]
  have hx : StrictAnti x := Fin.strictAnti_iff_succ_lt.mpr fun i => by
    simpa only [x,Fin.val_succ,Fin.coe_castSucc,div_lt_div_iff_of_pos_right hd] using hX i.val a
  have hy : StrictAnti y := Fin.strictAnti_iff_succ_lt.mpr fun i => by
    simpa only [y,Fin.val_succ,Fin.coe_castSucc,div_lt_div_iff_of_pos_right hd] using hX i.val b
  have hAcc := blockBridgeMeasure_acceptance_pos zero_lt_one hab 0 m X hX
  haveI : IsProbabilityMeasure κ := avoidanceBlockMeasure_isProbability 1 a b 0 m X hAcc
  have hP := normalizedTopBridge_pos hab 0 m X hAcc
  rw [hEnd a,hEnd b,hFloor] at hP
  have hkn : k ≤ m+1 := by
    rw [hm]
    simpa only [one_mul] using Nat.mul_le_mul_right k hPow
  have hM₀ : M₀ ≤ m := by omega
  have hCount : ((m+1:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ) := by
    rw [hm,Nat.cast_mul,tallExactReferenceAspect_mass]
  obtain ⟨ρ,hρL,hρR,hρ⟩ := hCor' k m hk hM₀ hCount L 1 S hL (by norm_num)
    (by simpa only [Real.rpow_one] using hLK) hAspect (by norm_num [S]) hx hy f hP
  have hLaw : P.map (scaleBridgeFamily d)=κ := tallAvoidanceBlockMeasure_eq_scaled_unitLaw hk m X
  have hIMass : P (tallUnitInitialCouplingEvent k m L 1 B (3/8) R S d)ᶜ =
      κ (tallInitialCouplingBlockEvent k m L 1 B (3/8) R S)ᶜ :=
    tallInitialCouplingBlockEvent_unit_failure hk m X L 1 B (3/8) R S
  let rate := Real.exp (-ξ*(Real.log (k:ℝ))^2)
  have hRate : 0 ≤ rate := (Real.exp_pos _).le
  have hFail' : κ.real (tallInitialCouplingBlockEvent k m L 1 B (3/8) R S)ᶜ ≤ Ξ*rate := hFail
  have hUnit : P (tallUnitInitialCouplingEvent k m L 1 B (3/8) R S d)ᶜ ≤ ENNReal.ofReal (Ξ*rate) := by
    rw [hIMass,← ENNReal.ofReal_toReal (measure_ne_top κ _)]
    exact ENNReal.ofReal_le_ofReal hFail'
  have hGauss : Real.exp (-(1/5)*((m+1:ℕ):ℝ)) ≤ rate := hExp (m+1) hkn
  have hPower : (L'^ζ)^(2*(3/8:ℝ)-7/8)=L'^(-ζ/8:ℝ) := by
    rw [← Real.rpow_mul (zero_le_one.trans hL')]
    congr 1
    ring
  have hRankEq : ⌈(L'^ζ)^(3/2:ℝ)*(k:ℝ)⌉₊=⌈L'^(3*ζ/2:ℝ)*(k:ℝ)⌉₊ := by
    rw [← Real.rpow_mul (zero_le_one.trans hL')]
    congr 2
    ring
  rw [hPower,hRankEq] at hρ
  let r := ⌈L'^(3*ζ/2:ℝ)*(k:ℝ)⌉₊
  let e := L'^(-ζ/8:ℝ)
  have hCoeff : (3:ℝ≥0∞)^(250:ℕ)+1=ENNReal.ofReal Λ := by
    dsimp only [Λ]
    rw [ENNReal.ofReal_add (pow_nonneg (by norm_num) _) zero_le_one,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
  have hBound : ρ.toMeasure (finiteBridgeNearOrder (m+1) r ((onScaleTime k^2/d)*e))ᶜ ≤
      ENNReal.ofReal (M*rate) := by
    refine hρ.trans ?_
    calc
      _ ≤ ((3:ℝ≥0∞)^(250:ℕ)+1)*ENNReal.ofReal (Ξ*rate)+
          ENNReal.ofReal (C₀*Real.exp (-(1/5)*((m+1:ℕ):ℝ))) :=
        add_le_add (mul_le_mul_right hUnit _) le_rfl
      _ ≤ ENNReal.ofReal (Λ*(Ξ*rate))+ENNReal.ofReal (C₀*rate) := by
        rw [hCoeff,← ENNReal.ofReal_mul hΛ]
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hGauss hC₀.le))
      _ = ENNReal.ofReal ((Λ*Ξ+C₀)*rate) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hRate)
  let H (p : Block m × Block m) : BridgeFamily (m+1) × Block m := (p.2,scaleBridgeFamily d p.1)
  have hH : Measurable H := measurable_snd.prodMk ((continuous_scaleBridgeFamily d).measurable.comp measurable_fst)
  let γ := ρ.map H
  refine ⟨γ,?_,?_,?_⟩
  · change (ρ.toMeasure.map H).map Prod.fst=_
    rw [Measure.map_map measurable_fst hH]
    change ρ.toMeasure.map Prod.snd=_
    exact hρR
  · change (ρ.toMeasure.map H).map Prod.snd=κ
    rw [Measure.map_map measurable_snd hH]
    change ρ.toMeasure.map (scaleBridgeFamily d ∘ Prod.fst)=κ
    rw [← Measure.map_map (continuous_scaleBridgeFamily d).measurable measurable_fst,← Measure.fst,hρL,hLaw]
  · change γ.toMeasure.real {p | tallBlockUpperRelation k r (1*e) p}ᶜ ≤ M*rate
    have hENN : γ.toMeasure {p | tallBlockUpperRelation k r e p}ᶜ ≤ ENNReal.ofReal (M*rate) := by
      change ρ.toMeasure.map H {p | tallBlockUpperRelation k r e p}ᶜ ≤ _
      rw [Measure.map_apply hH (isClosed_tallBlockUpperRelation ..).measurableSet.compl,preimage_compl,
        tallBlockUpperRelation_unit_preimage hk e]
      exact hBound
    have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ M*rate)] at hReal
    simpa only [one_mul,measureReal_def] using hReal

end
end AggarwalHuang
