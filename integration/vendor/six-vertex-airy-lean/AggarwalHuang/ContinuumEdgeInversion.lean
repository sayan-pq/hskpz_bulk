import AggarwalHuang.TallRectangleEmpirical

/-!
# Inverting the square-root edge mass in Corollary 10.9

The cumulative mass in (10.55) has leading power `3/2`. Its inverse
has a `2/3` power. The inverse estimate below retains the temporal
error and the linear-in-rank spatial error.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private theorem abs_rpow_twoThirds_sub_one_le {q : ℝ} (hq : 0 ≤ q) :
    |q^(2/3:ℝ)-1| ≤ |q-1| := by
  by_cases hq1 : q ≤ 1
  · have h0 : q^(2/3:ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hq hq1 (by norm_num : (0:ℝ)≤2/3)
    have h1 : q ≤ q^(2/3:ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hq hq1 (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)≤1)
    rw [abs_of_nonpos (sub_nonpos.mpr h0),abs_of_nonpos (sub_nonpos.mpr hq1)]
    linarith only [h1]
  · have hq1' := (lt_of_not_ge hq1).le
    have h0 : 1 ≤ q^(2/3:ℝ) := Real.one_le_rpow hq1' (by norm_num)
    have h1 : q^(2/3:ℝ) ≤ q := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hq1' (by norm_num : (2/3:ℝ)≤1)
    rw [abs_of_nonneg (sub_nonneg.mpr h0),abs_of_nonneg (sub_nonneg.mpr hq1')]
    linarith only [h1]

/-- The quantitative inverse estimate for (10.55), when the radius and
time error are small. The expression `w` is the depth below the edge. -/
theorem edgeDepth_error_from_cumulativeMass
    {A K τ y w : ℝ} (hA : 0 < A) (hK : 0 ≤ K) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hSmall : K*(|τ| + Real.sqrt w) ≤ A/2)
    (hMass : |y - A*w^(3/2:ℝ)| ≤ K*(|τ| * w^(3/2:ℝ) + w^2)) :
    |w - (y/A)^(2/3:ℝ)| ≤ (K/A)*(2*|τ| * (y/A)^(2/3:ℝ) + 4*(y/A)) := by
  rcases hw.eq_or_lt with rfl | hw'
  · norm_num at hMass
    have hy0 : y = 0 := by
      have hh := abs_nonneg y
      nlinarith only [hMass,hy,abs_of_nonneg hy]
    simp [hy0]
  let W := w^(3/2:ℝ)
  let q := y/(A*W)
  let yA := y/A
  have hW : 0 < W := Real.rpow_pos_of_pos hw' _
  have hAW : 0 < A*W := mul_pos hA hW
  have hq : 0 ≤ q := div_nonneg hy hAW.le
  have hyA : 0 ≤ yA := div_nonneg hy hA.le
  have hWS : W*Real.sqrt w = w^2 := by
    unfold W
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hw',show (3/2:ℝ)+(1/2)=2 by norm_num,Real.rpow_two]
  have hS : w*Real.sqrt w = W := by
    unfold W
    rw [Real.sqrt_eq_rpow]
    nth_rewrite 1 [← Real.rpow_one w]
    rw [← Real.rpow_add hw']
    norm_num
  have hMass' : |y - A*W| ≤ K*(|τ| + Real.sqrt w)*W := by
    change |y - A*W| ≤ K*(|τ| * W + w^2) at hMass
    rw [← hWS] at hMass
    convert hMass using 1
    ring
  have hqErr : |q-1| ≤ K/A*(|τ| + Real.sqrt w) := by
    have hEq : q-1 = (y - A*W)/(A*W) := by
      dsimp [q]
      field_simp
    rw [hEq,abs_div,abs_of_pos hAW]
    apply (div_le_iff₀ hAW).mpr
    have ht : K/A*(|τ| + Real.sqrt w)*(A*W) = K*(|τ| + Real.sqrt w)*W := by field_simp
    exact hMass'.trans_eq ht.symm
  have hqW : q*W = yA := by
    dsimp [q,yA]
    field_simp
  have hExpW : W^(2/3:ℝ) = w := by
    unfold W
    rw [← Real.rpow_mul hw,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one]
  have hP : yA^(2/3:ℝ) = q^(2/3:ℝ)*w := by
    rw [← hqW,Real.mul_rpow hq hW.le,hExpW]
  have hRel : |w-yA^(2/3:ℝ)| ≤ (K/A)*(|τ| * w + W) := by
    rw [hP]
    have hE : w - q^(2/3:ℝ)*w = -(q^(2/3:ℝ)-1)*w := by ring
    rw [hE,abs_mul,abs_neg,abs_of_nonneg hw]
    calc
      _ ≤ (K/A*(|τ|+Real.sqrt w))*w :=
        mul_le_mul_of_nonneg_right ((abs_rpow_twoThirds_sub_one_le hq).trans hqErr) hw
      _ = _ := by rw [← hS]; ring
  have hHalf : K/A*(|τ|+Real.sqrt w) ≤ 1/2 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hA).mpr (by linarith only [hSmall])
  have hWBound : w ≤ 2*yA^(2/3:ℝ) := by
    have hQBound := mul_le_mul_of_nonneg_right hHalf hw
    have he : K/A*(|τ| * w+W) = (K/A*(|τ|+Real.sqrt w))*w := by rw [← hS]; ring
    rw [he] at hRel
    linarith only [(abs_le.mp hRel).2,hQBound]
  have hWBound' : W ≤ 4*yA := by
    have hB := Real.rpow_le_rpow hw hWBound (by norm_num : (0:ℝ)≤3/2)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hyA _), ← Real.rpow_mul hyA,
      show (2/3:ℝ)*(3/2)=1 by norm_num, Real.rpow_one] at hB
    refine hB.trans (mul_le_mul_of_nonneg_right ?_ hyA)
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (3/2:ℝ)≤2)
    simpa only [Real.rpow_two] using h2.trans_eq (by norm_num)
  exact hRel.trans (mul_le_mul_of_nonneg_left
    (add_le_add (by nlinarith only [mul_le_mul_of_nonneg_left hWBound (abs_nonneg τ)]) hWBound')
    (div_nonneg hK hA.le))

/-- The cumulative coefficient at curvature `c=-γ''/2` in (10.55). -/
def continuumEdgeTailCoefficient (c : ℝ) : ℝ := 4*Real.sqrt c/(3*Real.pi)

theorem continuumEdgeTailCoefficient_pos {c : ℝ} (hc : 0 < c) :
    0 < continuumEdgeTailCoefficient c := by unfold continuumEdgeTailCoefficient; positivity

theorem localAiryDepth_eq_inverseTailCoefficient (c : ℝ) :
    localAiryDepth c = (continuumEdgeTailCoefficient c)⁻¹^(2/3:ℝ) := by
  unfold localAiryDepth continuumEdgeTailCoefficient
  rw [inv_div]

/-- The Airy coefficient in the inverse profile is determined by the
cumulative square-root mass coefficient. -/
theorem normalized_inverseEdge_error {c K τ y w : ℝ} (hc : 0 < c)
    (hK : 0 ≤ K) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hSmall : K*(|τ| + Real.sqrt w) ≤ continuumEdgeTailCoefficient c/2)
    (hMass : |y - continuumEdgeTailCoefficient c*w^(3/2:ℝ)| ≤
      K*(|τ| * w^(3/2:ℝ) + w^2)) :
    |w - localAiryDepth c*y^(2/3:ℝ)| ≤
      (K/continuumEdgeTailCoefficient c) *
        (2*|τ| * localAiryDepth c*y^(2/3:ℝ) + 4*(y/continuumEdgeTailCoefficient c)) := by
  have hA := continuumEdgeTailCoefficient_pos hc
  have h := edgeDepth_error_from_cumulativeMass hA hK hy hw hSmall hMass
  have hR : (y/continuumEdgeTailCoefficient c)^(2/3:ℝ) = localAiryDepth c*y^(2/3:ℝ) := by
    rw [div_eq_mul_inv,mul_comm,Real.mul_rpow (inv_nonneg.mpr hA.le) hy,
      localAiryDepth_eq_inverseTailCoefficient c]
  rw [hR] at h
  convert h using 1
  ring

theorem upperTailQuantile_rightTail {T : ℝ → ℝ} (hT : Continuous T)
    {y : ℝ} (hNonempty : ({z : ℝ | y ≤ T z}).Nonempty)
    (hBdd : BddAbove {z : ℝ | y ≤ T z}) : T (upperTailQuantile T y) = y := by
  let Q := upperTailQuantile T y
  have hS : IsClosed {z : ℝ | y ≤ T z} := isClosed_le continuous_const hT
  have hq : y ≤ T Q := by
    have hh := csSup_mem_closure hNonempty hBdd
    rwa [hS.closure_eq] at hh
  refine le_antisymm ?_ hq
  by_contra! h
  have hOpen : IsOpen {z : ℝ | y < T z} := isOpen_lt continuous_const hT
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hOpen Q h
  have hz : Q+ε/2 ∈ Metric.ball Q ε := by
    rw [Metric.mem_ball,Real.dist_eq,show Q+ε/2-Q = ε/2 by ring,abs_of_pos (by positivity)]
    linarith
  have hy' : y < T (Q+ε/2) := hBall hz
  have hq' : Q+ε/2 ≤ Q := le_csSup hBdd hy'.le
  linarith

set_option maxHeartbeats 1200000 in
/-- The local cumulative mass estimate (10.55) and the Taylor estimate
for the edge curve give the full profile (10.1). For positive ranks
the height is the generalized inverse of the right-tail mass. -/
theorem continuumEdgeExpansion_of_cumulativeMass
    {T G : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {a b c W₀ ε₀ K V : ℝ}
    (hc : 0 < c) (hW₀ : 0 < W₀) (hε₀ : 0 < ε₀) (hK : 0 ≤ K) (hV : 0 ≤ V)
    (hT : ∀ τ ∈ Icc (-ε₀) ε₀, Continuous (T τ))
    (hZero : ∀ τ ∈ Icc (-ε₀) ε₀, ∀ z > γ τ, T τ z = 0)
    (hG₀ : ∀ τ ∈ Icc (-ε₀) ε₀, G (1/2+τ) 0 = γ τ)
    (hG : ∀ τ ∈ Icc (-ε₀) ε₀, ∀ y > 0, G (1/2+τ) y = upperTailQuantile (T τ) y)
    (hMass : ∀ τ ∈ Icc (-ε₀) ε₀, ∀ w ∈ Icc 0 W₀,
      |T τ (γ τ-w) - continuumEdgeTailCoefficient c*w^(3/2:ℝ)| ≤
        K*(|τ| * w^(3/2:ℝ) + w^2))
    (hTaylor : ∀ τ ∈ Icc (-ε₀) ε₀, |γ τ - (a+b*τ-c*τ^2)| ≤ V*|τ|^3) :
    ∃ ε > 0, ∃ C > 0, ∀ τ ∈ Icc (-ε) ε, ∀ y ∈ Icc 0 ε,
      |G (1/2+τ) y - normalizedAiryProfile a b c τ y| ≤
        C*(|τ|^3 + |τ| * y^(2/3:ℝ) + y) := by
  let A := continuumEdgeTailCoefficient c
  have hA : 0 < A := continuumEdgeTailCoefficient_pos hc
  let d := A/(4*(K+1))
  have hd : 0 < d := div_pos hA (mul_pos (by norm_num) (by linarith))
  let W := min W₀ (d^2)
  have hW : 0 < W := lt_min hW₀ (sq_pos_of_pos hd)
  have hW₀' : W ≤ W₀ := min_le_left _ _
  have hSqrtW : Real.sqrt W ≤ d := by
    have hh := Real.sqrt_le_sqrt (min_le_right W₀ (d^2))
    rwa [Real.sqrt_sq hd.le] at hh
  let ε := min ε₀ (min d (A/2*W^(3/2:ℝ)))
  have hε : 0 < ε := lt_min hε₀ (lt_min hd (mul_pos (half_pos hA) (Real.rpow_pos_of_pos hW _)))
  let C := V + K/A*(2*localAiryDepth c + 4/A) + 1
  have hC : 0 < C := by
    unfold C
    have h := localAiryDepth_nonneg (c := c)
    positivity
  have hCV : V ≤ C := by
    have hDiv := div_nonneg hK hA.le
    have hDepth := localAiryDepth_nonneg (c := c)
    have hAdd : 0 ≤ (K/A)*(2*localAiryDepth c + 4/A) := by positivity
    unfold C
    linarith only [hAdd]
  refine ⟨ε,hε,C,hC,?_⟩
  intro τ hτ y hy
  have hτabs : |τ| ≤ ε := abs_le.mpr hτ
  have hτ₀ : τ ∈ Icc (-ε₀) ε₀ := abs_le.mp (hτabs.trans (min_le_left _ _))
  have hτd : |τ| ≤ d := hτabs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmall (w : ℝ) (hw : w ≤ W) : K*(|τ|+Real.sqrt w) ≤ A/2 := by
    have hϕ := (Real.sqrt_le_sqrt hw).trans hSqrtW
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hτd hϕ) hK
    have h3 : K*(d+d) ≤ A/2 := by
      have hKp : 0 < K+1 := by linarith only [hK]
      have hEq : d+d = A/2 / (K+1) := by
        unfold d
        field_simp
        ring
      rw [hEq,← mul_div_assoc]
      apply (div_le_iff₀ hKp).mpr
      nlinarith only [hA]
    exact h2.trans h3
  obtain rfl | hyp := hy.1.eq_or_lt
  · rw [hG₀ τ hτ₀]
    simp only [normalizedAiryProfile,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0),
      mul_zero,sub_zero,add_zero]
    exact (hTaylor τ hτ₀).trans
      (mul_le_mul_of_nonneg_right hCV (pow_nonneg (abs_nonneg τ) 3))
  have hY : y ≤ A/2*W^(3/2:ℝ) := hy.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTail : y ≤ T τ (γ τ-W) := by
    have hM := abs_le.mp (hMass τ hτ₀ W ⟨hW.le,hW₀'⟩)
    have hh := mul_le_mul_of_nonneg_right (hsmall W le_rfl) (Real.rpow_nonneg hW.le (3/2:ℝ))
    have hW2 : W^(3/2:ℝ)*Real.sqrt W = W^2 := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hW, show (3/2:ℝ)+(1/2)=2 by norm_num, Real.rpow_two]
    change -_ ≤ T τ (γ τ-W) - A*W^(3/2:ℝ) ∧ _ at hM
    rw [← hW2] at hM
    nlinarith only [hY,hh,hM.1]
  have hNonempty : ({z : ℝ | y ≤ T τ z}).Nonempty := ⟨γ τ-W,hTail⟩
  have hUp (z : ℝ) (hz : y ≤ T τ z) : z ≤ γ τ := by
    by_contra! h
    change y ≤ T τ z at hz
    rw [hZero τ hτ₀ z h] at hz
    exact hyp.not_ge hz
  have hBdd : BddAbove {z : ℝ | y ≤ T τ z} := ⟨γ τ,fun z hz => hUp z hz⟩
  let q := upperTailQuantile (T τ) y
  have hq₁ : γ τ-W ≤ q := le_csSup hBdd hTail
  have hq₂ : q ≤ γ τ := csSup_le hNonempty fun z hz => hUp z hz
  let w := γ τ-q
  have hw : 0 ≤ w := sub_nonneg.mpr hq₂
  have hw' : w ≤ W := by dsimp [w]; linarith only [hq₁]
  have hmass := hMass τ hτ₀ w ⟨hw,hw'.trans hW₀'⟩
  have hval : T τ (γ τ-w) = y := by
    have hId : γ τ-w = q := by dsimp [w]; ring
    rw [hId]
    exact upperTailQuantile_rightTail (hT τ hτ₀) hNonempty hBdd
  rw [hval] at hmass
  have hE := normalized_inverseEdge_error hc hK hyp.le hw (hsmall w hw') hmass
  have hEq : G (1/2+τ) y - normalizedAiryProfile a b c τ y =
      (γ τ - (a+b*τ-c*τ^2)) - (w-localAiryDepth c*y^(2/3:ℝ)) := by
    rw [hG τ hτ₀ y hyp]
    unfold normalizedAiryProfile w q
    ring
  rw [hEq]
  refine (abs_sub _ _).trans ?_
  have hY0 : 0 ≤ y^(2/3:ℝ) := Real.rpow_nonneg hyp.le _
  have hDepth := localAiryDepth_nonneg (c := c)
  have hCoef : 0 ≤ K/A := div_nonneg hK hA.le
  have hh := add_le_add (hTaylor τ hτ₀) hE
  refine hh.trans ?_
  dsimp only [C]
  change V*|τ|^3 + (K/A)*(2*|τ| * localAiryDepth c*y^(2/3:ℝ) + 4*(y/A)) ≤ _
  have hZ : 0 ≤ |τ|^3 + |τ| * y^(2/3:ℝ) + y :=
    add_nonneg (add_nonneg (pow_nonneg (abs_nonneg τ) 3) (mul_nonneg (abs_nonneg τ) hY0)) hyp.le
  have h₁ := mul_nonneg hV (add_nonneg (mul_nonneg (abs_nonneg τ) hY0) hyp.le)
  have h₂ := mul_nonneg (mul_nonneg hCoef (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hDepth))
    (add_nonneg (pow_nonneg (abs_nonneg τ) 3) hyp.le)
  have h₃ := mul_nonneg (mul_nonneg hCoef (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hA.le))
    (add_nonneg (pow_nonneg (abs_nonneg τ) 3) (mul_nonneg (abs_nonneg τ) hY0))
  ring_nf at hZ h₁ h₂ h₃ ⊢
  linarith only [hZ,h₁,h₂,h₃]

end

end AggarwalHuang
