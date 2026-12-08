import AggarwalHuang.TallRectangleExactAspect
import AggarwalHuang.TallRectangleConditionalLimit

/-!
# Admissible inner endpoints in Section 16.3

The location bounds and the exterior endpoint GAP event give the
location and rank spacing hypotheses of Proposition 16.3. The logarithm
of the original rank can be replaced by that of the smaller rank for
fixed aspect ratio.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams SixVertexJams.LineEnsemble
open scoped Topology ENNReal

noncomputable section

theorem tallExactAspect_count_le {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    q^2*k ≤ q^((2:ℕ)^1001)*k ∧
      q^((2:ℕ)^1001)*k ≤ (tallExactAspectRoot q)^3*k := by
  refine ⟨Nat.mul_le_mul_right k ?_,Nat.mul_le_mul_right k ?_⟩
  · apply pow_le_pow_right₀ hq
    exact pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (by decide : (1:ℕ) ≤ 1001)
  · have hRoot : 1 ≤ tallExactAspectRoot q :=
      tallExactAspectRoot_pos (zero_lt_one.trans_le hq)
    exact (pow_le_tallExactAspectRoot (n := 1001) hq (by decide)).trans
      (le_self_pow₀ hRoot (by decide))

theorem tallRectangleLocation_mono {k i : ℕ} {B C : ℝ} (hB : 0 < B)
    (hBC : B ≤ C) :
    tallRectangleLocation k i B ⊆ tallRectangleLocation k i C := by
  have hRank : 0 ≤ onScaleRankHeight i := by unfold onScaleRankHeight; positivity
  have hTime := sq_nonneg (onScaleTime k)
  have hInv := inv_anti₀ hB hBC
  have hL₁ := mul_le_mul_of_nonneg_right hBC hRank
  have hL₂ := mul_le_mul_of_nonneg_right hBC hTime
  have hU := mul_le_mul_of_nonneg_right hInv hRank
  intro x hx
  obtain ⟨h₁,h₂⟩ := hx
  exact ⟨by linarith only [h₁,hL₁,hL₂],by linarith only [h₂,hL₂,hU]⟩

theorem eventually_log25_le_log30 {P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    ∀ᶠ k : ℕ in atTop, (Real.log ((P*k:ℕ):ℝ))^25 ≤ (Real.log ((Q*k:ℕ):ℝ))^30 := by
  have hT := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hT.eventually_ge_atTop (max (Real.log (P:ℝ)) (32:ℝ)),
    eventually_gt_atTop (0:ℕ)] with k hk hkPos
  change max (Real.log (P:ℝ)) 32 ≤ Real.log (k:ℝ) at hk
  have hK0 : 0 < (k:ℝ) := by exact_mod_cast hkPos
  have hP0 : 0 < (P:ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hQ0 : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ1 : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have h32 : (32:ℝ) ≤ Real.log (k:ℝ) := (le_max_right _ _).trans hk
  have hA : Real.log (P:ℝ)+Real.log (k:ℝ) ≤ 2*Real.log (k:ℝ) := by
    linarith only [(le_max_left (Real.log (P:ℝ)) (32:ℝ)).trans hk]
  have hB : 0 ≤ Real.log (P:ℝ)+Real.log (k:ℝ) :=
    add_nonneg (Real.log_nonneg (by exact_mod_cast hP)) (by linarith only [h32])
  push_cast
  rw [Real.log_mul hP0.ne' hK0.ne',Real.log_mul hQ0.ne' hK0.ne']
  calc
    _ ≤ (2*Real.log (k:ℝ))^25 := pow_le_pow_left₀ hB hA 25
    _ = (32:ℝ)^5 * (Real.log (k:ℝ))^25 := by rw [mul_pow]; norm_num
    _ ≤ (Real.log (k:ℝ))^5 * (Real.log (k:ℝ))^25 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h32 5) (by positivity)
    _ = (Real.log (k:ℝ))^30 := (pow_add _ 5 25).symm
    _ ≤ _ := pow_le_pow_left₀ (by linarith only [h32])
      (le_add_of_nonneg_left (Real.log_nonneg hQ1)) 30

theorem tallRectangleEndpointData_of_GAP_and_location
    {N M k : ℕ} {X : Ensemble} {t B R : ℝ}
    (hMN : M ≤ N) (hB : 1 ≤ B) (hR : 0 ≤ R)
    (hLog : (Real.log (N:ℝ))^25 ≤ (Real.log (M:ℝ))^30)
    (hG : X ∈ onScaleGapEvent N {t} R)
    (hLoc : ∀ i < M, X i t ∈ tallRectangleLocation k i B) :
    TallRectangleEndpointData k (B+R) (fun i : Fin M => X i.val t) := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hBR : B ≤ B+R := le_add_of_nonneg_right hR
  refine ⟨fun i => tallRectangleLocation_mono hB₀ hBR (hLoc i i.isLt),?_⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · simp only [sub_self,mul_zero,zero_add]
    exact mul_nonneg ((show Even (30:ℕ) by decide).pow_nonneg _)
      (by unfold onScaleInverseRank; positivity)
  have hjN := j.isLt.trans_le hMN
  have hGap := hG i.val j.val hlt hjN t (by simp)
  have hH : onScaleRankHeight i.val ≤ onScaleRankHeight j.val := by
    unfold onScaleRankHeight
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hlt.le 1) (by norm_num)
  have hInv : 0 ≤ onScaleInverseRank i.val := by unfold onScaleInverseRank; positivity
  have hR' : R ≤ B+R := le_add_of_nonneg_left hB₀.le
  unfold gapAllowance at hGap
  exact hGap.trans (add_le_add (mul_le_mul_of_nonneg_right hR' (sub_nonneg.mpr hH))
    (mul_le_mul_of_nonneg_right hLog hInv))

/-- Equation (16.11) at either inner endpoint, from the location
part of (16.22) and the restriction of GAP to those endpoints. -/
theorem eventually_tallExactEndpointData
    {q : ℕ} {B R : ℝ} (hq : 1 ≤ q) (hB : 1 ≤ B) (hR : 0 ≤ R) :
    ∀ᶠ k : ℕ in atTop,
      let N := (tallExactAspectRoot q)^3*k
      let M := q^((2:ℕ)^1001)*k
      ∀ {X : Ensemble} {t : ℝ}, X ∈ onScaleGapEvent N {t} R →
        (∀ i < M, X i t ∈ tallRectangleLocation k i B) →
        TallRectangleEndpointData k (B+R) (fun i : Fin M => X i.val t) := by
  have hP : 1 ≤ (tallExactAspectRoot q)^3 :=
    one_le_pow₀ (tallExactAspectRoot_pos hq)
  have hQ : 1 ≤ q^((2:ℕ)^1001) := one_le_pow₀ hq
  filter_upwards [eventually_log25_le_log30 hP hQ] with k hk
  exact tallRectangleEndpointData_of_GAP_and_location
    (tallExactAspect_count_le hq k).2 hB hR hk

end

end AggarwalHuang
