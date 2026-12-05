module

public import HalfSpaceKPZ.Probability.OrderedChaosMoment
public import HalfSpaceKPZ.Probability.LpIncrementTails
public import HalfSpaceKPZ.Probability.WickBridgeAverage

/-! # Hypercontractive increments from geometric ordered coefficient bounds -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace HalfSpaceKPZ

/-- A squared geometric bound at every positive chaos, with matching zero
chaos, lifts to an increment bound at any even moment. -/
theorem exists_lpIncrement_of_geometric_orderedCoefficients (p : ℕ) (hp : p ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {C : ℝ}, 0 < C → ∃ B : ℝ, 0 < B ∧
      ∀ {F G : Lp ℝ 2 whiteNoiseLaw} {d β : ℝ}, 0 ≤ d →
        HasSum (fun n ↦ orderedWienerIntegral n (orderedWienerCoefficient n F)) F →
        HasSum (fun n ↦ orderedWienerIntegral n (orderedWienerCoefficient n G)) G →
        orderedWienerCoefficient 0 F = orderedWienerCoefficient 0 G →
        (∀ r, ‖orderedWienerCoefficient (r+1) F-orderedWienerCoefficient (r+1) G‖^2 ≤ C*ρ^r*d^β) →
        HasLpIncrement whiteNoiseLaw ((2*p : ℕ) : ℝ≥0∞) F G (B*d^(β/2)) := by
  obtain ⟨D,hD,hLift⟩ := exists_lp_tsum_orderedWienerIntegral_le p hp
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  let q : ℝ := (1/2)/D
  let ρ := q^2
  have hq : 0 < q := by unfold q; positivity
  refine ⟨ρ,sq_pos_of_pos hq,?_⟩
  intro C hC
  let K := 2*D*√C
  have hK : 0 < K := by unfold K; positivity
  refine ⟨2*K,by positivity,?_⟩
  intro F G d β hd hF hG hZero hCoeff
  let g (n : ℕ) := orderedWienerCoefficient n F-orderedWienerCoefficient n G
  let U (n : ℕ) := K*d^(β/2)*(1/2:ℝ)^n
  have hU : Summable U := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left _
  have hWeight (n : ℕ) : D^n*‖g n‖ ≤ U n := by
    cases n with
    | zero => simp only [g,hZero,sub_self,norm_zero,mul_zero]; unfold U; positivity
    | succ r =>
      have hBound := sqrt_le_sqrt (hCoeff r)
      have hE : √(d^β) = d^(β/2) := by rw [sqrt_eq_rpow,← Real.rpow_mul hd]; congr 1; ring
      rw [Real.sqrt_sq (norm_nonneg _),sqrt_mul (by positivity : 0 ≤ C*ρ^r),
        sqrt_mul hC.le,hE] at hBound
      have hR : √(ρ^r) = q^r := by
        unfold ρ
        rw [← pow_mul,Nat.mul_comm 2 r,pow_mul,Real.sqrt_sq (pow_nonneg hq.le _)]
      rw [hR] at hBound
      have hDq : D*q = 1/2 := by unfold q; field_simp [hD₀.ne']
      refine (mul_le_mul_of_nonneg_left hBound (pow_nonneg hD₀.le _)).trans_eq ?_
      change D^(r+1)*(√C*q^r*d^(β/2)) = K*d^(β/2)*(1/2:ℝ)^(r+1)
      have hPow : D^r*q^r = (1/2:ℝ)^r := by rw [← mul_pow,hDq]
      calc
        D^(r+1)*(√C*q^r*d^(β/2)) = D*√C*d^(β/2)*(D^r*q^r) := by rw [pow_succ D r]; ring
        _ = _ := by rw [hPow,pow_succ (1/2:ℝ) r]; unfold K; ring
  obtain ⟨Z,hZ,hZU⟩ := hLift g U hU hWeight
  have he : (∑' n, orderedWienerIntegral n (g n)) = F-G := by
    simpa only [g,map_sub] using (hF.sub hG).tsum_eq
  refine ⟨Z,hZ.trans ?_,?_⟩
  · rw [he]
    exact Lp.coeFn_sub F G
  · refine hZU.trans_eq ?_
    unfold U
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)]
    ring

end HalfSpaceKPZ
