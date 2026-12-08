import AggarwalHuang.TallRectangleFullLocation
import AggarwalHuang.RankScaledChordSnapshot

/-!
# Pointwise first Hölder estimates on a tall rectangle

A distant endpoint of the enlarged rank fixes the lower chord
regardless of whether the increment is forward or backward in time.
The remaining downward deviation comes from the Gibbs snapshot
bound, with the same enlarged rank used in the Gaussian estimate.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open SixVertexJams.Brownian SixVertexJams.LineEnsemble
open scoped ENNReal

noncomputable section

private theorem tallRankDistantEndpoint_lower {k N i : ℕ} (hk : 0 < k)
    (hi : i < N) (hkN : k ≤ N) {B L : ℝ} {X : Ensemble}
    (hE : X ∈ boundaryTallRectangleEvent N k 4 B L) (hO : StrictlyOrdered X) :
    let n := max (i+1) k
    ∀ z ∈ onScaleEndpoints n 8, -L^(tallRectangleChi/2)*onScaleTime n^2 ≤ X i z := by
  let n := max (i+1) k
  have hn : 0 < n := hk.trans_le (le_max_right _ _)
  have hj : n-1+1 = n := Nat.sub_add_cancel hn
  have hnin : n ≤ N := max_le (Nat.succ_le_of_lt hi) hkN
  have hi' : i ≤ n-1 := by have h := le_max_left (i+1) k; change i+1 ≤ n at h; omega
  dsimp only
  intro z hz
  have hKn : k ≤ (n-1)+1 := by rw [hj]; exact le_max_right _ _
  have h := hE.2.2 (n-1) hKn (by omega)
  rw [hj] at h
  have hx := h z (by norm_num at hz ⊢; exact hz)
  have hRank : onScaleRankHeight (n-1) = onScaleTime n^2 := by
    rw [onScaleTime_sq,onScaleRankHeight]
    have he : ((n-1:ℕ):ℝ)+1 = (n:ℝ) := by exact_mod_cast hj
    rw [he]
  rw [hRank] at hx
  have hOrder : StrictAnti (fun j : ℕ => X j z) := strictAnti_nat_of_succ_lt fun j => hO j z
  exact hx.trans (hOrder.antitone hi')

/-- Lemma 14.7 on a completed rectangle, with strict slack in the
Gaussian and drift coefficients for the later mesh argument. -/
theorem tallRectangle_downwardIncrement_of_completed {μ : Measure Ensemble} [IsProbabilityMeasure μ]
    (hG : HasBrownianGibbs 1 μ) {k N i : ℕ} (hk : 0 < k) (hkN : k ≤ N) (hi : i < N)
    {B L s t q : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hLarge : 192*B^3 ≤ L^(tallRectangleChi/2:ℝ))
    (hs : s ∈ onScaleInterval k 4) (ht : t ∈ onScaleInterval k 4) (hq : 0 < q) :
    let n := max (i+1) k
    μ ((boundaryTallRectangleEvent N k 4 B L ∩ completeTallRectangleEvent N k 4 (192*B^3) L) ∩
      {X | X i t-X i s ≤ -(L^tallRectangleChi/2)*onScaleTime n*|t-s| -
        (63/16)*Real.sqrt ((n:ℝ)*|t-s|)-q}) ≤ ENNReal.ofReal (4*Real.exp (-(n:ℝ))) := by
  let n := max (i+1) k
  let T := onScaleTime k
  let U := onScaleTime n
  let z := if s ≤ t then 8*U else -8*U
  let a := if s ≤ t then s else z
  let b := if s ≤ t then z else s
  let right := decide (t<s)
  let M := L^(tallRectangleChi/2:ℝ)
  let D := (L^tallRectangleChi/2)*U*|t-s|
  have hM : 1 ≤ M := Real.one_le_rpow hL (by unfold tallRectangleChi; positivity)
  have hMSq : M^2 = L^tallRectangleChi := by
    unfold M
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hL)]
    congr 1
    norm_num
  have hU : 0 < U := onScaleTime_pos (hk.trans_le (le_max_right _ _))
  have hTU : T ≤ U := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast (le_max_right (i+1) k)) (by norm_num)
  have hs' : -4*T ≤ s ∧ s ≤ 4*T := hs
  have ht' : -4*T ≤ t ∧ t ≤ 4*T := ht
  have hz : z ∈ onScaleEndpoints n 8 := by
    unfold z onScaleEndpoints
    split <;> simp [U]
  have hLen : 4*U ≤ b-a := by
    by_cases h : s ≤ t
    · simp only [b,a,z,if_pos h]
      linarith only [hs'.2,hTU]
    · simp only [b,a,z,if_neg h]
      linarith only [hs'.1,hTU]
  have hab : a < b := by linarith only [hLen,hU]
  have hT : t ∈ Icc a b := by
    by_cases h : s ≤ t
    · simp only [a,b,z,if_pos h]
      exact ⟨h,by linarith only [ht'.2,hTU,hU]⟩
    · simp only [a,b,z,if_neg h]
      exact ⟨by linarith only [ht'.1,hTU,hU],le_of_not_ge h⟩
  have hδ : (if right then b-t else t-a) = |t-s| := by
    by_cases h : s ≤ t
    · simp only [right,decide_eq_false (not_lt.mpr h),Bool.false_eq_true,if_false,a,if_pos h,
        abs_of_nonneg (sub_nonneg.mpr h)]
    · have h' := lt_of_not_ge h
      simp only [right,decide_eq_true h',if_true,b,if_neg h,abs_of_neg (sub_neg.mpr h')]
      ring
  have hChord (X : Ensemble) : chordCentered i a b X i t =
      X i t-X i s-(|t-s|/(b-a))*(X i z-X i s) := by
    rw [chordCentered_apply i hab]
    by_cases h : s ≤ t
    · simp only [a,b,if_pos h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · have hh : s-z ≠ 0 := by have h' := hab; simp only [a,b,if_neg h] at h'; linarith
      simp only [a,b,if_neg h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      field_simp [hh]
      ring
  have hDrift : (|t-s|/(b-a))*(2*M*U^2) ≤ D := by
    have hR := div_le_div_of_nonneg_left (abs_nonneg (t-s)) (by positivity : 0 < 4*U) hLen
    have hC : 0 ≤ 2*M*U^2 := by positivity
    have hM' : M ≤ M^2 := le_self_pow₀ hM (by norm_num)
    have hP := mul_le_mul_of_nonneg_left hM' (mul_nonneg hU.le (abs_nonneg (t-s)))
    unfold D
    rw [← hMSq]
    refine (mul_le_mul_of_nonneg_right hR hC).trans ?_
    rw [show |t-s|/(4*U)*(2*M*U^2) = (M/2)*U*|t-s| by
      field_simp [hU.ne']
      <;> ring]
    linarith only [hP]
  have hTail := gibbs_chordCentered_snapshot_rank_tail hG (le_max_left (i+1) k) hab hT right hq
  rw [hδ] at hTail
  refine (measure_mono_ae ?_).trans hTail
  filter_upwards [hG.2.1] with X hO hX
  have hLo := tallRankDistantEndpoint_lower hk hi hkN hX.1.1 hO z hz
  have hUp := (hX.1.2.2 i hi s hs).2
  have hC : 192*B^3*T^2 ≤ M*U^2 :=
    mul_le_mul hLarge (pow_le_pow_left₀ (onScaleTime_pos hk).le hTU 2) (sq_nonneg _)
      ((zero_le_one.trans hM))
  have hLo' : -(2*M*U^2) ≤ X i z-X i s := by
    have hb : 0 < (192*B^3:ℝ) := by positivity
    have hInv : 0 ≤ (192*B^3)⁻¹*onScaleRankHeight i :=
      mul_nonneg (inv_nonneg.mpr hb.le) (Real.rpow_nonneg (by positivity) _)
    linarith only [hLo,hUp,hC,hInv]
  change chordCentered i a b X i t ≤ -(63/16)*Real.sqrt ((n:ℝ)*|t-s|)-q
  rw [hChord]
  have hDrop := hX.2
  change X i t-X i s ≤ -(L^tallRectangleChi/2)*U*|t-s|-(63/16)*Real.sqrt ((n:ℝ)*|t-s|)-q at hDrop
  have hDrop' : X i t-X i s ≤ -D-(63/16)*Real.sqrt ((n:ℝ)*|t-s|)-q := by
    dsimp only [D]
    linarith only [hDrop]
  have h := mul_le_mul_of_nonneg_left hLo'
    (div_nonneg (abs_nonneg (t-s)) (sub_nonneg.mpr hab.le))
  linarith only [hDrop',h,hDrift]

end
end AggarwalHuang
