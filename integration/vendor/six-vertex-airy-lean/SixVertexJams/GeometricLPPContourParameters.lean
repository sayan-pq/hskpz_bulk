import SixVertexJams.GeometricLPPBoundaryFDD
import SixVertexJams.GeometricPNGContourRescale

/-!
# Geometric exit coordinates in the bulk contour scaling
-/

namespace SixVertexJams.GeometricLPP

open Set Filter
open scoped Topology

noncomputable section

def exitBulkWidth {n : ℕ} : AxisEntrance n n → ℕ :=
  Sum.elim (fun a => n - a.val + 1) (fun _ => n+1)

def exitBulkRows {n : ℕ} : AxisEntrance n n → ℕ :=
  Sum.elim (fun _ => n+1) (fun a => n - a.val + 1)

def geometricEdgeEpsilon (q : ℝ) (n : ℕ) : ℝ := (geometricEdgeVertical q (n+1))⁻¹

theorem exitBulkEndpointMid {n : ℕ} (a : AxisEntrance n n) :
    pngEndpointMid (exitBulkWidth a) (exitBulkRows a) = (n+1 : ℝ) - ((exitIndex a : ℝ) - 1)/2 := by
  cases a with
  | inl a =>
    have ha : a.val ≤ n := Nat.le_of_lt_succ a.isLt
    simp only [pngEndpointMid, exitBulkWidth, exitBulkRows, exitIndex, Sum.elim_inl,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub ha]
    ring
  | inr a =>
    have ha : a.val ≤ n := Nat.le_of_lt_succ a.isLt
    simp only [pngEndpointMid, exitBulkWidth, exitBulkRows, exitIndex, Sum.elim_inr,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub ha]
    ring

theorem abs_exitBulkEndpointTime_difference {q : ℝ} (hq : 0 < q) (h₁ : q < 1)
    {n : ℕ} (a : AxisEntrance n n) :
    |2 * pngEndpointTime (exitBulkWidth a) (exitBulkRows a) /
      geometricEdgeHorizontal q (n+1) - exitTime q n a| =
        1 / geometricEdgeHorizontal q (n+1) := by
  let H := geometricEdgeHorizontal q (n+1)
  have hH : 0 < H := geometricEdgeHorizontal_pos hq h₁ (Nat.succ_pos n)
  cases a with
  | inl a =>
    have ha : a.val ≤ n := Nat.le_of_lt_succ a.isLt
    simp only [pngEndpointTime, exitBulkWidth, exitBulkRows, exitTime, Sum.elim_inl,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub ha]
    change abs (2 * (((n:ℝ) - a.val + 1 - ((n:ℝ)+1))/2) / H - (-((a.val:ℝ)+1))/H) = _
    rw [← sub_div, show 2 * (((n:ℝ)-a.val+1-((n:ℝ)+1))/2) - (-((a.val:ℝ)+1)) = 1 by ring]
    exact abs_of_nonneg (by positivity)
  | inr a =>
    have ha : a.val ≤ n := Nat.le_of_lt_succ a.isLt
    simp only [pngEndpointTime, exitBulkWidth, exitBulkRows, exitTime, Sum.elim_inr,
      Nat.cast_add, Nat.cast_one, Nat.cast_sub ha]
    change abs (2 * ((((n:ℝ)+1) - ((n:ℝ)-a.val+1))/2) / H - ((a.val:ℝ)+1)/H) = _
    rw [← sub_div, show 2 * ((((n:ℝ)+1)-((n:ℝ)-a.val+1))/2) - ((a.val:ℝ)+1) = -1 by ring,
      abs_div, abs_neg, abs_one, abs_of_pos hH]

theorem geometricEdgeEpsilon_sq {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (n : ℕ) :
    (geometricEdgeEpsilon q n)^2 =
      2 / (geometricEdgeHorizontal q (n+1) * pngQuadraticConstant q) := by
  have hN : (0 : ℝ) < n+1 := by positivity
  have hPow : ((n+1 : ℝ) ^ (1/3 : ℝ))^2 = (n+1 : ℝ) ^ (2/3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hC := geometricHorizontalScale_mul_variance hq h₁
  change geometricHorizontalScale q * pngQuadraticConstant q = geometricCubicScale q ^ 2 at hC
  unfold geometricEdgeEpsilon geometricEdgeVertical geometricEdgeHorizontal
  simp only [Nat.cast_add, Nat.cast_one, inv_pow, mul_pow, hPow]
  have h : 2 * geometricHorizontalScale q * (n+1 : ℝ) ^ (2/3 : ℝ) * pngQuadraticConstant q =
      2 * (geometricCubicScale q ^ 2 * (n+1 : ℝ) ^ (2/3 : ℝ)) := by
    rw [← hC]
    ring
  rw [h, div_eq_mul_inv, mul_inv]
  ring

theorem geometricEdgeEpsilon_cubed {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (n : ℕ) :
    (geometricEdgeEpsilon q n)^3 = (pngCubicConstant q * (n+1 : ℝ))⁻¹ := by
  have hN : (0 : ℝ) < n+1 := by positivity
  have hPow : ((n+1 : ℝ) ^ (1/3 : ℝ))^3 = n+1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have hC : geometricCubicScale q ^ 3 = pngCubicConstant q := geometricCubicScale_cube hq h₁
  unfold geometricEdgeEpsilon geometricEdgeVertical
  simp only [Nat.cast_add, Nat.cast_one, inv_pow, mul_pow, hPow, hC]

theorem tendsto_geometricExitEndpointMid_indexed {q : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (sizes : ℕ → ℕ) (hSize : Tendsto sizes atTop atTop)
    (a : ∀ n, AxisEntrance (sizes n) (sizes n)) {t : ℝ}
    (hT : Tendsto (fun n => exitTime q (sizes n) (a n)) atTop (𝓝 t)) :
    Tendsto (fun n => pngEndpointMid (exitBulkWidth (a n)) (exitBulkRows (a n)) *
      (geometricEdgeEpsilon q (sizes n))^3) atTop (𝓝 (pngCubicConstant q)⁻¹) := by
  have hJ : Tendsto (fun n => (exitIndex (a n) : ℝ) / (sizes n+1:ℝ)) atTop (𝓝 0) := by
    have h := ((continuous_abs.tendsto t).comp hT).mul ((tendsto_geometricEdgeHorizontal_div_size q).comp hSize)
    simp only [Function.comp_apply, mul_zero] at h
    refine h.congr fun n => ?_
    rw [abs_exitTime hq h₁, div_mul_div_cancel₀ (geometricEdgeHorizontal_pos hq h₁ (Nat.succ_pos (sizes n))).ne']
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp hSize
  have hRatio : Tendsto (fun n : ℕ => ((sizes n+1:ℝ) - ((exitIndex (a n) : ℝ)-1)/2)/(sizes n+1:ℝ)) atTop (𝓝 1) := by
    have h₀ := (tendsto_const_nhds (x := (1:ℝ))).sub ((hJ.sub h).div_const 2)
    simp only [sub_self, zero_div, sub_zero] at h₀
    refine h₀.congr ?_
    intro n
    simp only [Function.comp_apply]
    field_simp
  have H := hRatio.mul_const (pngCubicConstant q)⁻¹
  rw [one_mul] at H
  apply H.congr
  intro n
  rw [exitBulkEndpointMid, geometricEdgeEpsilon_cubed hq h₁, mul_inv]
  simp only [div_eq_mul_inv]
  ring

theorem tendsto_geometricExitEndpointTime_indexed {q : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (sizes : ℕ → ℕ) (hSize : Tendsto sizes atTop atTop)
    (a : ∀ n, AxisEntrance (sizes n) (sizes n)) {t : ℝ}
    (hT : Tendsto (fun n => exitTime q (sizes n) (a n)) atTop (𝓝 t)) :
    Tendsto (fun n => pngEndpointTime (exitBulkWidth (a n)) (exitBulkRows (a n)) *
      (geometricEdgeEpsilon q (sizes n))^2) atTop (𝓝 (t / pngQuadraticConstant q)) := by
  have hD : Tendsto (fun n => 2 * pngEndpointTime (exitBulkWidth (a n)) (exitBulkRows (a n)) /
      geometricEdgeHorizontal q (sizes n+1) - exitTime q (sizes n) (a n)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs, abs_exitBulkEndpointTime_difference hq h₁]
    simpa only [one_div] using tendsto_inv_atTop_zero.comp ((tendsto_geometricEdgeHorizontal_succ hq h₁).comp hSize)
  have hU : Tendsto (fun n => 2 * pngEndpointTime (exitBulkWidth (a n)) (exitBulkRows (a n)) /
      geometricEdgeHorizontal q (sizes n+1)) atTop (𝓝 t) := by
    simpa only [zero_add, sub_add_cancel] using hD.add hT
  refine (hU.div_const _).congr fun n => ?_
  rw [geometricEdgeEpsilon_sq hq h₁]
  ring

theorem geometricEdgeEpsilon_pos {q : ℝ} (hq : 0 < q) (h₁ : q < 1) (n : ℕ) :
    0 < geometricEdgeEpsilon q n := inv_pos.mpr (geometricEdgeVertical_pos hq h₁ (Nat.succ_pos n))

theorem tendsto_geometricEdgeEpsilon {q : ℝ} (hq : 0 < q) (h₁ : q < 1) :
    Tendsto (geometricEdgeEpsilon q) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (by norm_num : 0 < (1/3 : ℝ))).comp hN
  exact tendsto_inv_atTop_zero.comp (by
    simpa only [Function.comp_apply, geometricEdgeVertical, Nat.cast_add, Nat.cast_one] using
      hp.const_mul_atTop (geometricCubicScale_pos hq h₁))

theorem tendsto_size_mul_geometricEdgeEpsilon {q : ℝ} (hq : 0 < q) (h₁ : q < 1) :
    Tendsto (fun n : ℕ => (n+1 : ℝ) * geometricEdgeEpsilon q n) atTop atTop := by
  have hN : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hp := ((tendsto_rpow_atTop (by norm_num : 0 < (2/3 : ℝ))).comp hN).const_mul_atTop
    (inv_pos.mpr (geometricCubicScale_pos hq h₁))
  refine hp.congr fun n => ?_
  have h : 0 < (n+1 : ℝ) := by positivity
  simp only [Function.comp_apply, geometricEdgeEpsilon, geometricEdgeVertical, Nat.cast_add, Nat.cast_one]
  rw [show (2/3 : ℝ) = 1 - 1/3 by norm_num, Real.rpow_sub h, Real.rpow_one, mul_inv]
  ring

theorem exitBulkEndpoint_pos {n : ℕ} (a : AxisEntrance n n) :
    0 < exitBulkWidth a ∧ 0 < exitBulkRows a := by cases a <;> simp [exitBulkWidth, exitBulkRows]

theorem exitBulkEndpoint_spaceLike {n : ℕ} (a b : AxisEntrance n n)
    (h : pngEndpointTime (exitBulkWidth a) (exitBulkRows a) <
      pngEndpointTime (exitBulkWidth b) (exitBulkRows b)) :
    exitBulkWidth a ≤ exitBulkWidth b ∧ exitBulkRows b ≤ exitBulkRows a := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hw : ((n-a.val+1 : ℕ) : ℝ) ≤ ((n-b.val+1 : ℕ) : ℝ) := by
        simpa only [pngEndpointTime, exitBulkWidth, exitBulkRows, Sum.elim_inl] using
          (show ((n-a.val+1 : ℕ) : ℝ) ≤ ((n-b.val+1 : ℕ) : ℝ) from by
            simp only [pngEndpointTime, exitBulkWidth, exitBulkRows, Sum.elim_inl] at h
            linarith only [h])
      exact ⟨by exact_mod_cast hw, le_rfl⟩
    | inr b =>
      exact ⟨Nat.succ_le_succ (Nat.sub_le ..), Nat.succ_le_succ (Nat.sub_le ..)⟩
  | inr a =>
    cases b with
    | inl b =>
      have ha : ((n-a.val+1 : ℕ) : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.sub_le n a.val)
      have hb : ((n-b.val+1 : ℕ) : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.sub_le n b.val)
      simp only [pngEndpointTime, exitBulkWidth, exitBulkRows, Sum.elim_inl, Sum.elim_inr] at h
      exfalso
      linarith only [h,ha,hb]
    | inr b =>
      have hw : ((n-b.val+1 : ℕ) : ℝ) ≤ ((n-a.val+1 : ℕ) : ℝ) := by
        simp only [pngEndpointTime, exitBulkWidth, exitBulkRows, Sum.elim_inr] at h
        linarith only [h]
      exact ⟨le_rfl, by exact_mod_cast hw⟩

theorem eventually_exitBulkEndpoint_order_indexed {q : ℝ} (hq : 0 < q) (h₁ : q < 1)
    (T : Finset ℝ) (sizes : ℕ → ℕ) (a : ∀ n, T → AxisEntrance (sizes n) (sizes n))
    (hu : ∀ t : T, Tendsto (fun n => pngEndpointTime (exitBulkWidth (a n t))
      (exitBulkRows (a n t)) * (geometricEdgeEpsilon q (sizes n))^2)
      atTop (𝓝 (t.val / pngQuadraticConstant q))) (t s : T) :
    ∀ᶠ n in atTop, pngEndpointTime (exitBulkWidth (a n t)) (exitBulkRows (a n t)) <
      pngEndpointTime (exitBulkWidth (a n s)) (exitBulkRows (a n s)) ↔ t.val < s.val := by
  have hp := pngQuadraticConstant_pos hq h₁
  have hStrict (t s : T) (h : t.val < s.val) :
      ∀ᶠ n in atTop, pngEndpointTime (exitBulkWidth (a n t)) (exitBulkRows (a n t)) <
        pngEndpointTime (exitBulkWidth (a n s)) (exitBulkRows (a n s)) := by
    have hh := (hu t).eventually_lt (hu s)
      (div_lt_div_of_pos_right h hp)
    filter_upwards [hh] with n hn
    exact lt_of_mul_lt_mul_right hn (sq_nonneg _)
  rcases lt_trichotomy t.val s.val with h|h|h
  · exact (hStrict t s h).mono fun _ hn => iff_of_true hn h
  · have he : t = s := Subtype.ext h
    subst s
    exact Eventually.of_forall fun _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact (hStrict s t h).mono fun _ hn => iff_of_false hn.not_gt h.not_gt

end

end SixVertexJams.GeometricLPP
