import AggarwalHuang.TallRectangleBoundary
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The profile transfer in Section 16.3

The centered continuum expansion is rewritten in physical bridge
coordinates. An integer shift uses the two one-sided quantile bounds;
GAP pays for shifting back to the original rank in the upper bound.
-/

namespace AggarwalHuang

open Filter MeasureTheory Set
open SixVertexJams SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal Topology

noncomputable section

theorem localAiryDepth_div_eight {c : ℝ} (hc : 0 < c) :
    localAiryDepth (c/8) = 2*localAiryDepth c := by
  unfold localAiryDepth
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have h8 : 0 < Real.sqrt 8 := by positivity
  rw [Real.sqrt_div hc.le]
  have h : 3*Real.pi/(4*(Real.sqrt c / Real.sqrt 8)) =
      (3*Real.pi/(4*Real.sqrt c))*Real.sqrt 8 := by
    field_simp
  rw [h,Real.mul_rpow (by positivity) h8.le]
  have h8' : Real.sqrt 8 ^ (2/3:ℝ) = 2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8),
      show (8:ℝ) = (2:ℝ)^(3:ℝ) by rw [Real.rpow_ofNat]; norm_num,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [h8',mul_comm]

/-- The expression for the continuum edge in (16.33), after dilating time. -/
def normalizedAiryProfile (a b c t y : ℝ) : ℝ :=
  a + b*t - c*t^2 - localAiryDepth c * y^(2/3:ℝ)

/-- The rescaling from Eq. (10.1) to (16.33). -/
theorem normalizedAiryProfile_rescale {a b c t y : ℝ} (hc : 0 < c) :
    normalizedAiryProfile (2*a) (b/2) (c/8) t y =
      2*normalizedAiryProfile a b c (t/4) y := by
  unfold normalizedAiryProfile
  rw [localAiryDepth_div_eight hc]
  ring

private theorem twoThirds_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^(2/3:ℝ) ≤ x^(2/3:ℝ) + y^(2/3:ℝ) := by
  exact NNReal.coe_le_coe.mpr
    (NNReal.rpow_add_le_add_rpow ⟨x,hx⟩ ⟨y,hy⟩ (by norm_num) (by norm_num))

/-- The remainder in Theorem 10.1 gives the uniform small-rectangle bound
used in Eq. (16.33). -/
theorem normalizedAiryProfile_local_bound
    {G : ℝ → ℝ → ℝ} {a b c ε C θ : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (hε : θ ≤ ε)
    (hExpansion : ∀ τ ∈ Icc (-ε) ε, ∀ y ∈ Icc 0 ε,
      |G (1/2+τ) y - normalizedAiryProfile a b c τ y| ≤
        C * (|τ|^3 + |τ| * y^(2/3:ℝ) + y)) :
    ∀ t ∈ Icc (-θ) θ, ∀ y ∈ Icc 0 (2*θ^3),
      |2*G ((t+2)/4) y - normalizedAiryProfile (2*a) (b/2) (c/8) t y| ≤ 6*C*θ^3 := by
  intro t ht y hy
  have ht' : |t| ≤ θ := abs_le.mpr ht
  have hta : |t/4| ≤ θ/4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]; linarith
  have hθ2 : θ^2 ≤ 1/4 := by
    nlinarith only [mul_nonneg hθ.1.le (sub_nonneg.mpr hθ.2.le),
      mul_nonneg (sub_nonneg.mpr hθ.2.le) (show 0 ≤ θ+1/2 by linarith [hθ.1])]
  have hyε : y ≤ ε := by
    have h := mul_le_mul_of_nonneg_right hθ2 hθ.1.le
    linarith only [hy.2,hε,h,hθ.1]
  have hExp := hExpansion (t/4) (abs_le.mp (hta.trans (by linarith [hθ.1]))) y ⟨hy.1,hyε⟩
  have hyR : y^(2/3:ℝ) ≤ 2*θ^2 := by
    calc
      _ ≤ (2*θ^3)^(2/3:ℝ) := Real.rpow_le_rpow hy.1 hy.2 (by norm_num)
      _ = (2:ℝ)^(2/3:ℝ)*θ^2 := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (pow_nonneg hθ.1.le 3),← Real.rpow_natCast,
          ← Real.rpow_mul hθ.1.le]
        norm_num [Real.rpow_two]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (2/3:ℝ)≤1))
        (sq_nonneg θ)
  have htCube := pow_le_pow_left₀ (abs_nonneg (t/4)) hta 3
  have hty := mul_le_mul hta hyR (Real.rpow_nonneg hy.1 _) (div_nonneg hθ.1.le (by norm_num))
  have hSum : |t/4|^3 + |t/4| * y^(2/3:ℝ) + y ≤ 3*θ^3 := by
    nlinarith only [htCube,hty,hy.2,pow_nonneg hθ.1.le 3]
  rw [normalizedAiryProfile_rescale hc,
    show (t+2)/4 = 1/2+t/4 by ring, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ 2*(C*(|t/4|^3+|t/4| * y^(2/3:ℝ)+y)) := by gcongr
    _ ≤ 2*(C*(3*θ^3)) := by gcongr
    _ = _ := by ring

/-- The normalized rank corresponding to zero-based line `i`. -/
def tallRectangleRank (k i : ℕ) : ℝ := ((i:ℝ)+1)/k

theorem tallRectangleRank_power {k : ℕ} (hk : 0 < k) (i : ℕ) :
    tallRectangleRank k i ^ (2/3:ℝ) * onScaleTime k^2 = onScaleRankHeight i := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [tallRectangleRank,onScaleTime_sq,Real.div_rpow (by positivity) hk'.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hk' _).ne',onScaleRankHeight]

/-- The two one-sided bounds in (16.40). The profile `H` represents
`2 G ((t+2)/4, y)`. A rank outside the allowed range imposes no constraint
on its associated side of the bound. -/
def TallRectangleQuantileBounds (X : Ensemble) (H : ℝ → ℝ → ℝ)
    (k M : ℕ) (θ e : ℝ) : Prop :=
  let d := ⌊θ^6*(k:ℝ)⌋₊
  ∀ i : ℕ, i+d < M → ∀ t ∈ Icc (-2:ℝ) 2,
    X (i+d) (t*onScaleTime k)/onScaleTime k^2 - (θ^6+e) ≤ H t (tallRectangleRank k i) ∧
    (d ≤ i → H t (tallRectangleRank k i) ≤
      X (i-d) (t*onScaleTime k)/onScaleTime k^2 + θ^6)

private theorem rank_shift_bound {k i d : ℕ} (hk : 0 < k) {θ : ℝ} (hθ : 0 ≤ θ)
    (hd : d ≤ θ^6*(k:ℝ)) :
    tallRectangleRank k (i+d) ^ (2/3:ℝ) -
      tallRectangleRank k i ^ (2/3:ℝ) ≤ θ^4 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hid : tallRectangleRank k (i+d) = tallRectangleRank k i + (d:ℝ)/k := by
    unfold tallRectangleRank
    push_cast
    ring
  have hd' : (d:ℝ)/k ≤ θ^6 := (div_le_iff₀ hk').mpr hd
  calc
    _ ≤ ((d:ℝ)/k)^(2/3:ℝ) := by
      rw [hid]
      linarith only [twoThirds_add_le (show 0 ≤ tallRectangleRank k i from by unfold tallRectangleRank; positivity)
        (show 0 ≤ (d:ℝ)/k from by positivity)]
    _ ≤ (θ^6)^(2/3:ℝ) := Real.rpow_le_rpow (by positivity) hd' (by norm_num)
    _ = θ^4 := by rw [← Real.rpow_natCast,← Real.rpow_mul hθ]; norm_num [Real.rpow_ofNat]

set_option maxHeartbeats 1300000 in
/-- The GAP bound and the two quantile inequalities give the stronger
single-rank profile estimate at the end of Section 16.3. -/
theorem localAiryProfile_of_quantileBounds_of_localGap
    {k N M : ℕ} {θ e U R a b c : ℝ} {X : Ensemble} {H : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hMN : M ≤ N) (hM : k ≤ M)
    (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (he : e ≤ θ^4) (hR : 0 ≤ R)
    (hEdge : ∀ t ∈ Icc (-θ) θ, ∀ y ∈ Icc 0 (2*θ^3),
      |H t y - normalizedAiryProfile a b c t y| ≤ U*θ^3)
    (hQuant : TallRectangleQuantileBounds X H k M θ e)
    (hGAP : ∀ i j : ℕ, i < j → j < M → ∀ t ∈ onScaleInterval k θ,
      X i t-X j t ≤ gapAllowance N R i j)
    (hLog : (Real.log (N:ℝ))^25 ≤ θ^4*onScaleTime k^2) :
    ∀ i : Fin ⌊θ^3*(k:ℝ)⌋₊, ∀ t ∈ onScaleInterval k θ,
      |X i.val t - localAiryProfile k a b c i.val t| ≤
        (U + (R + 3) + localAiryDepth c)*θ^3*onScaleTime k^2 := by
  intro i t ht
  let τ := t / onScaleTime k
  let d := ⌊θ^6*(k:ℝ)⌋₊
  let s := onScaleTime k ^ 2
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hTime := onScaleTime_pos hk
  have hs : 0 < s := sq_pos_of_pos hTime
  have hτ : τ*onScaleTime k = t := div_mul_cancel₀ _ hTime.ne'
  have ht' : τ ∈ Icc (-θ) θ := by
    constructor
    · apply (le_div_iff₀ hTime).mpr
      exact ht.1
    · apply (div_le_iff₀ hTime).mpr
      exact ht.2
  have hτ2 : τ ∈ Icc (-2:ℝ) 2 := ⟨by linarith [ht'.1,hθ.2], by linarith [ht'.2,hθ.2]⟩
  have hθle : θ ≤ 1 := by linarith [hθ.2]
  have h3 : θ^3 ≤ 1/8 := by exact (pow_le_pow_left₀ hθ.1.le hθ.2.le 3).trans (by norm_num)
  have h6 : θ^6 ≤ θ^3 := by
    have hθ' := pow_le_pow_left₀ hθ.1.le hθle 3
    nlinarith only [mul_nonneg (pow_nonneg hθ.1.le 3) (sub_nonneg.mpr hθ')]
  have h64 : θ^6 ≤ θ^4 := by
    have hθ' := pow_le_pow_left₀ hθ.1.le hθle 2
    nlinarith only [mul_nonneg (pow_nonneg hθ.1.le 4) (sub_nonneg.mpr hθ')]
  have h43 : θ^4 ≤ θ^3 := by
    nlinarith only [mul_nonneg (pow_nonneg hθ.1.le 3) (sub_nonneg.mpr hθle)]
  have hi : ((i.val:ℝ)+1) ≤ θ^3*(k:ℝ) := by
    have hh : ((i.val+1:ℕ):ℝ) ≤ (⌊θ^3*(k:ℝ)⌋₊:ℝ) := by exact_mod_cast i.isLt
    push_cast at hh
    exact hh.trans (Nat.floor_le (mul_nonneg (pow_nonneg hθ.1.le _) hk'.le))
  have hd : (d:ℝ) ≤ θ^6*(k:ℝ) := Nat.floor_le (mul_nonneg (pow_nonneg hθ.1.le _) hk'.le)
  have hiM : i.val+d+d < M := by
    have hbound := mul_le_mul_of_nonneg_right (show θ^3+2*θ^6 ≤ 1 by linarith only [h3,h6]) hk'.le
    have hindex : ((i.val+d+d+1:ℕ):ℝ) ≤ (k:ℝ) := by push_cast; nlinarith only [hbound,hi,hd]
    exact (Nat.cast_le.mp hindex).trans hM
  have hir : tallRectangleRank k i.val ∈ Icc 0 (2*θ^3) := by
    refine ⟨by unfold tallRectangleRank; positivity,?_⟩
    have hh : tallRectangleRank k i.val ≤ θ^3 := (div_le_iff₀ hk').mpr hi
    linarith only [hh,pow_nonneg hθ.1.le 3]
  have hidr : tallRectangleRank k (i.val+d) ∈ Icc 0 (2*θ^3) := by
    refine ⟨by unfold tallRectangleRank; positivity,?_⟩
    apply (div_le_iff₀ hk').mpr
    push_cast
    have h6' := mul_le_mul_of_nonneg_right h6 hk'.le
    linarith only [hi,hd,h6']
  have hRankErr := rank_shift_bound (i := i.val) hk hθ.1.le hd
  have hQ₁ := (hQuant i.val (by omega) τ hτ2).1
  have hQ₂ := (hQuant (i.val+d) hiM τ hτ2).2 (by omega)
  rw [hτ] at hQ₁ hQ₂
  change X (i.val+d) t/s - (θ^6+e) ≤ H τ (tallRectangleRank k i.val) at hQ₁
  change H τ (tallRectangleRank k (i.val+d)) ≤ X (i.val+d-d) t/s + θ^6 at hQ₂
  rw [Nat.add_sub_cancel] at hQ₂
  have hGapTr : X i.val t/s - X (i.val+d) t/s ≤ (R+1)*θ^4 := by
    by_cases hd0 : d = 0
    · rw [hd0,Nat.add_zero,sub_self]
      positivity
    have hG := hGAP i.val (i.val+d) (by omega) (by omega) t ht
    have hInv : onScaleInverseRank i.val ≤ 1 := by
      have hbase : (1:ℝ) ≤ (i.val:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
      unfold onScaleInverseRank
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1) hbase
        (by norm_num : -(1/3:ℝ) ≤ 0)
    have hLog0 : 0 ≤ Real.log (N:ℝ)^25 := by
      have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      exact pow_nonneg (Real.log_nonneg hN) _
    have hLog' := (mul_le_of_le_one_right hLog0 hInv).trans hLog
    unfold gapAllowance at hG
    rw [← tallRectangleRank_power hk i.val,← tallRectangleRank_power hk (i.val+d)] at hG
    rw [← sub_div]
    apply (div_le_iff₀ hs).mpr
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRankErr hR) hs.le
    dsimp [s] at hh ⊢
    nlinarith only [hG,hLog',hh]
  have hEdge₁ := abs_le.mp (hEdge τ ht' _ hir)
  have hEdge₂ := abs_le.mp (hEdge τ ht' _ hidr)
  have hProfileErr :
      normalizedAiryProfile a b c τ (tallRectangleRank k i.val) -
        normalizedAiryProfile a b c τ (tallRectangleRank k (i.val+d)) ≤
      localAiryDepth c * θ^4 := by
    have hh := mul_le_mul_of_nonneg_left hRankErr (localAiryDepth_nonneg (c := c))
    unfold normalizedAiryProfile
    nlinarith only [hh]
  have hProfile : normalizedAiryProfile a b c τ (tallRectangleRank k i.val)*s =
      localAiryProfile k a b c i.val t := by
    have hT2 : τ^2 * onScaleTime k^2 = t^2 := by rw [← mul_pow,hτ]
    unfold normalizedAiryProfile localAiryProfile s
    calc
      _ = a*onScaleTime k^2 + b*onScaleTime k*(τ*onScaleTime k) -
          c*(τ^2*onScaleTime k^2) -
          localAiryDepth c*(tallRectangleRank k i.val^(2/3:ℝ)*onScaleTime k^2) := by ring
      _ = _ := by rw [hτ,hT2,tallRectangleRank_power hk i.val,onScaleRankHeight]
  suffices h :
      |X i.val t/s - normalizedAiryProfile a b c τ (tallRectangleRank k i.val)| ≤
        (U + (R+3) + localAiryDepth c)*θ^3 by
    have hh := mul_le_mul_of_nonneg_right h hs.le
    have habs : |X i.val t/s - normalizedAiryProfile a b c τ (tallRectangleRank k i.val)| * s =
        |(X i.val t/s - normalizedAiryProfile a b c τ (tallRectangleRank k i.val))*s| := by
      rw [abs_mul, abs_of_nonneg hs.le]
    rw [habs] at hh
    convert hh using 1
    congr 1
    rw [sub_mul,div_mul_cancel₀ _ hs.ne',hProfile]
  have hPos : 0 ≤ localAiryDepth c := localAiryDepth_nonneg
  apply abs_le.mpr
  constructor
  · have h := mul_le_mul_of_nonneg_left h43 hPos
    nlinarith only [hQ₂,hEdge₂.1,hProfileErr,h64,h43,h,
      mul_nonneg hR (pow_nonneg hθ.1.le 3),pow_nonneg hθ.1.le 3]
  · have h := mul_le_mul_of_nonneg_left h43 (show 0 ≤ R+1 by positivity)
    nlinarith only [hQ₁,hEdge₁.2,hGapTr,he,h64,h43,h,
      mul_nonneg hPos (pow_nonneg hθ.1.le 3)]

theorem localAiryProfile_of_quantileBounds
    {k N M : ℕ} {θ e U R a b c : ℝ} {X : Ensemble} {H : ℝ → ℝ → ℝ}
    (hk : 0 < k) (hMN : M ≤ N) (hM : k ≤ M)
    (hθ : θ ∈ Ioo (0:ℝ) (1/2)) (he : e ≤ θ^4) (hR : 0 ≤ R)
    (hEdge : ∀ t ∈ Icc (-θ) θ, ∀ y ∈ Icc 0 (2*θ^3),
      |H t y - normalizedAiryProfile a b c t y| ≤ U*θ^3)
    (hQuant : TallRectangleQuantileBounds X H k M θ e)
    (hGAP : X ∈ onScaleGapEvent N (onScaleInterval k 4) R)
    (hLog : (Real.log (N:ℝ))^25 ≤ θ^4*onScaleTime k^2) :
    ∀ i : Fin ⌊θ^3*(k:ℝ)⌋₊, ∀ t ∈ onScaleInterval k θ,
      |X i.val t - localAiryProfile k a b c i.val t| ≤
        (U + (R + 3) + localAiryDepth c)*θ^3*onScaleTime k^2 := by
  refine localAiryProfile_of_quantileBounds_of_localGap hk hMN hM hθ he hR hEdge hQuant ?_ hLog
  intro i j hij hj t ht
  apply hGAP i j hij (hj.trans_le hMN) t
  have hT := onScaleTime_pos hk
  have hθ4 := mul_le_mul_of_nonneg_right (show θ ≤ 4 by linarith only [hθ.2]) hT.le
  change -θ*onScaleTime k ≤ t ∧ t ≤ θ*onScaleTime k at ht
  exact ⟨by linarith only [hθ4,ht.1],ht.2.trans hθ4⟩

end

end AggarwalHuang
