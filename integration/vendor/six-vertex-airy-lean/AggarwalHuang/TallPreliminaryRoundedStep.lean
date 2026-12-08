import AggarwalHuang.TallPreliminaryCompletedStep
import AggarwalHuang.TallPreliminaryRankRounding
import AggarwalHuang.TallPreliminaryRoundedAspect

/-!
# The one-step preliminary coupling at its actual rounded aspect

The source rank relation retains the final deterministic lower curve.
The error is expressed using the actual rounded aspect for the next step.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem eventually_exists_tallUnitBridge_rounded_preliminary_step
    {B R α β : ℝ} (hB : 1 ≤ B) (hR : 4 ≤ R)
    (hβ : 3/8 ≤ β) (hα : 2*β-9/10 ≤ α) (hMax : α ≤ 9/10) :
    ∀ᶠ L' : ℝ in atTop,
      ∀ (k m : ℕ), 0 < k → ((m+2:ℕ):ℝ)=L'^(3/2:ℝ)*(k:ℝ) →
      ∀ (L D S c : ℝ), 1 ≤ L → L' ≤ (k:ℝ)^D →
      L^(3*S*tallRectangleChi) ≤ L' → 1 ≤ S → 0 < c →
      ∀ {x y : Fin (m+1) → ℝ}, StrictAnti x → StrictAnti y →
      ∀ f g : UnitPath,
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤)) →
      0 < independentUnitBridges x y
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤)) →
      (∀ t : UnitTime, f t-L'^α*(onScaleTime k^2/c) ≤ g t) →
      let μ := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (f t : EReal)) (fun _ => ⊤))
      let ν := normalizedRestriction (independentUnitBridges x y)
        (unitBridgeAvoidanceEvent (fun t => (g t : EReal)) (fun _ => ⊤))
      let d := tallPreliminaryScaleExponent α β
      let r := tallPreliminaryNextRank k L' d
      r ≤ m+1 ∧ ∃ π : ProbabilityMeasure (Block m × Block m),
        π.toMeasure.fst=μ ∧ π.toMeasure.snd=ν ∧
        π.toMeasure {p | ¬∀ (i : Fin (m+1)), i.val < r → ∀ t : UnitTime,
          p.1 i t-(onScaleTime k^2/c)*(tallPreliminaryNextAspect k L' d)^(α-1/250) ≤ p.2 i t} ≤
          2*μ (tallUnitCompletedInitialCouplingEvent k m L D B β R S c f)ᶜ := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hA : α < 1 := hMax.trans_lt (by norm_num)
  filter_upwards [eventually_tallPreliminary_error_le_roundedAspect (R := R) hBp hβ hα hMax,
    tallPreliminaryContraction_small (B := B) hA (by norm_num : (0:ℝ)<1/10),
    eventually_tallPreliminaryNextRank_lt,eventually_ge_atTop (max 1 (2*B^2))]
      with L' hBudget hθ hRank hLarge
  intro k m hk hEq L D S c hL hLK hAspect hS hc x y hx hy f g hP hQ hGap
  intro μ ν d r
  have hL' : 1 ≤ L' := (le_max_left ..).trans hLarge
  have hLp : 0 < L' := zero_lt_one.trans_le hL'
  have hKp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd := tallPreliminaryScaleExponent_bounds hα
  have hr : r ≤ m+1 := Nat.le_of_lt_succ (hRank k hk d hd.1 hd.2 (m+2) hEq)
  refine ⟨hr,?_⟩
  have hCount : ((m+2:ℕ):ℝ)/(k:ℝ) ≤ L'^(3/2:ℝ) := by
    rw [hEq,mul_div_cancel_right₀ _ hKp.ne']
  have hFloorDepth : L'*onScaleTime k^2 ≤ onScaleRankHeight (m+1) := by
    rw [onScaleRankHeight,show ((m+1:ℕ):ℝ)+1=((m+2:ℕ):ℝ) by push_cast; ring,hEq,
      Real.mul_rpow (Real.rpow_nonneg hLp.le _) hKp.le,
      ← Real.rpow_mul hLp.le,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one,onScaleTime_sq]
  have hDepth (i : Fin (m+1)) (hi : i.val < r) :
      onScaleRankHeight i.val ≤ (2*L'^d)*onScaleTime k^2 :=
    tallPreliminaryNextRank_depth hk hL' (by linarith only [hd.1]) hi
  obtain ⟨π,hLπ,hRπ,hπ⟩ := exists_tallUnitBridge_oneStep_of_completedICE hk hL hL' hLK hAspect
    hCount hFloorDepth hB hS hR ((le_max_right ..).trans hLarge) hβ hα hc
    (by positivity : 0 ≤ 2*L'^d) hDepth hθ hx hy f g hP hQ hGap
  refine ⟨π,hLπ,hRπ,(measure_mono ?_).trans hπ⟩
  intro p hp
  change ¬(∀ i : Fin (m+1), i.val < r → ∀ t : UnitTime,
      p.1 i t-(onScaleTime k^2/c)*
        (2*(8*R^2+B)*tallPreliminaryTimeError L' β (tallPreliminaryContraction B L' α)+
          2*tallPreliminaryContraction B L' α*B*(1+2*L'^d)) ≤ p.2 i t)
  intro h
  apply hp
  intro i hi t
  have hErr := mul_le_mul_of_nonneg_left (hBudget k hk) (show 0 ≤ onScaleTime k^2/c by positivity)
  have hEach := h i hi t
  linarith only [hErr,hEach]

end
end AggarwalHuang
