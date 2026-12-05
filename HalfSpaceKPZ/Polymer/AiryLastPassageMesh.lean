module

public import HalfSpaceKPZ.Polymer.AiryLastPassageBoxCounts
public import HalfSpaceKPZ.Polymer.AiryLastPassageShape

/-! # Mesh and comparison budget for DOV Theorem 6.3 -/

noncomputable section
public section

open Filter Real Set
open scoped NNReal ENNReal Topology

namespace HalfSpaceKPZ.Polymer

abbrev dov63Size (k : ℕ) : ℝ := ((k+1:ℕ):ℝ)

@[expose] def dov63Mesh (k : ℕ) : ℝ≥0 :=
  ⟨dov63Size k^(-(6/7):ℝ),rpow_nonneg (Nat.cast_nonneg _) _⟩

@[expose] def dov63Slabs (x : ℝ) (k : ℕ) : ℕ := ⌈x/(dov63Mesh k:ℝ)⌉₊

@[expose] def dov63ActiveLimit (k : ℕ) : ℕ := ⌈2*(log (dov63Size k))^2⌉₊

@[expose] def dov63Separation (k : ℕ) : ℝ := dov63Size k^(-(1/3:ℝ)-(4/21:ℝ)/4)

@[expose] def dov63AirySlabBound (D k : ℕ) : ℝ :=
  2*sqrt (dov63Mesh k:ℝ)*(log (dov63Size k))^(D+1)

@[expose] def dov63DriverSlabBound (k : ℕ) : ℝ := sqrt (dov63Mesh k:ℝ)*log (dov63Size k)

theorem dov63Size_one_le (k : ℕ) : 1 ≤ dov63Size k := by
  exact_mod_cast (Nat.succ_pos k)

theorem dov63Mesh_pos (k : ℕ) : 0 < dov63Mesh k :=
  NNReal.coe_pos.mp (rpow_pos_of_pos (zero_lt_one.trans_le (dov63Size_one_le k)) _)

theorem dov63Mesh_le_one (k : ℕ) : (dov63Mesh k:ℝ) ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (dov63Size_one_le k) (by norm_num)

theorem dov63Mesh_cancel (k : ℕ) : (dov63Mesh k:ℝ)*dov63Size k^(6/7:ℝ) = 1 := by
  change dov63Size k^(-(6/7):ℝ)*dov63Size k^(6/7:ℝ) = 1
  rw [← rpow_add (zero_lt_one.trans_le (dov63Size_one_le k)),neg_add_cancel,rpow_zero]

theorem dov63Mesh_sqrt (k : ℕ) : sqrt (dov63Mesh k:ℝ) = dov63Size k^(-(3/7):ℝ) := by
  rw [sqrt_eq_rpow]
  change (dov63Size k^(-(6/7):ℝ))^(1/2:ℝ) = _
  rw [← rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem dov63Slabs_window (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ ((dov63Slabs x k+1:ℕ):ℝ)*(dov63Mesh k:ℝ) ∧
      ((dov63Slabs x k+1:ℕ):ℝ)*(dov63Mesh k:ℝ) ≤ x+2 := by
  have hT := NNReal.coe_pos.mpr (dov63Mesh_pos k)
  have hLower := (div_le_iff₀ hT).mp (Nat.le_ceil (x/(dov63Mesh k:ℝ)))
  have hUpper := Nat.ceil_lt_add_one (div_nonneg hx hT.le)
  change ((dov63Slabs x k:ℕ):ℝ) < _ at hUpper
  have hMul := (lt_div_iff₀ hT).mp (show ((dov63Slabs x k:ℕ):ℝ)-1 < x/(dov63Mesh k:ℝ) by linarith)
  rw [Nat.cast_succ]
  have hLower' : x ≤ (dov63Slabs x k:ℝ)*(dov63Mesh k:ℝ) := hLower
  constructor <;> nlinarith only [hLower',hMul,hT,dov63Mesh_le_one k]

theorem dov63Slabs_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((dov63Slabs x k+1:ℕ):ℝ) ≤ (x+2)*dov63Size k^(6/7:ℝ) := by
  have h := mul_le_mul_of_nonneg_right (dov63Slabs_window k hx).2
    (rpow_nonneg (show 0 ≤ dov63Size k from Nat.cast_nonneg _) (6/7:ℝ))
  rwa [mul_assoc,dov63Mesh_cancel,mul_one] at h

theorem dov63RankBlocks_le (k : ℕ) : (dov63RankBlocks k:ℝ) ≤ 2*dov63Size k^(6/7:ℝ) := by
  have hK := dov63Size_one_le k
  have hKp := zero_lt_one.trans_le hK
  have hWidth : dov63Size k^(1/7:ℝ) ≤ (dov63RankWidth k:ℝ) := by
    simpa only [dov63RankWidth,Nat.cast_succ] using (Nat.lt_floor_add_one (dov63Size k^(1/7:ℝ))).le
  have hWidthPos := (rpow_pos_of_pos hKp (1/7:ℝ)).trans_le hWidth
  have hMul : ((k/dov63RankWidth k:ℕ):ℝ)*(dov63RankWidth k:ℝ) ≤ dov63Size k := by
    exact_mod_cast (Nat.div_mul_le_self k (dov63RankWidth k)).trans (Nat.le_succ k)
  have hDiv := ((le_div_iff₀ hWidthPos).mpr hMul).trans
    (div_le_div_of_nonneg_left hKp.le (rpow_pos_of_pos hKp _) hWidth)
  have hEq : dov63Size k / dov63Size k^(1/7:ℝ) = dov63Size k^(6/7:ℝ) := by
    nth_rw 1 [← rpow_one (dov63Size k)]
    rw [← rpow_sub hKp]
    norm_num
  rw [hEq] at hDiv
  have hOne : 1 ≤ dov63Size k^(6/7:ℝ) := one_le_rpow hK (by norm_num)
  unfold dov63RankBlocks
  rw [Nat.cast_succ]
  calc
    _ ≤ dov63Size k^(6/7:ℝ)+dov63Size k^(6/7:ℝ) := add_le_add hDiv hOne
    _ = _ := by ring

theorem dov63ActiveLimit_le (k : ℕ) (hlog : 1 ≤ log (dov63Size k)) :
    (dov63ActiveLimit k:ℝ) ≤ 3*(log (dov63Size k))^2 := by
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*(log (dov63Size k))^2)).le.trans
    (by nlinarith only [hlog,mul_nonneg (sub_nonneg.mpr hlog) (add_nonneg (zero_le_one.trans hlog) zero_le_one)])

theorem dov63Comparison_budget {x : ℝ} (hx : 0 ≤ x) (D k : ℕ) (hlog : 1 ≤ log (dov63Size k)) :
    let w := dov63AirySlabBound D k+sqrt 2*dov63DriverSlabBound k
    w/(dov63Mesh k:ℝ)*x+
      ((dov63RankBlocks k+(dov63Slabs x k+1)-1:ℕ):ℝ)*dov63ActiveLimit k*(3*w) ≤
        (4*x+36*(x+4))*dov63Rate (D+3) k := by
  have hK := dov63Size_one_le k
  have hKp := zero_lt_one.trans_le hK
  let T := dov63Mesh k
  let w := dov63AirySlabBound D k+sqrt 2*dov63DriverSlabBound k
  have hw₀ : 0 ≤ w := by unfold w dov63AirySlabBound dov63DriverSlabBound; positivity
  have hT := NNReal.coe_pos.mpr (dov63Mesh_pos k)
  have hlog' : log (dov63Size k) ≤ log ((k:ℝ)+2) := log_le_log hKp (by dsimp [dov63Size]; push_cast; linarith)
  have hL : 1 ≤ log ((k:ℝ)+2) := hlog.trans hlog'
  have hw : w ≤ 4*sqrt (T:ℝ)*(log ((k:ℝ)+2))^(D+1) := by
    have h2 : sqrt 2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have hPow : log (dov63Size k) ≤ (log ((k:ℝ)+2))^(D+1) :=
      hlog'.trans (by rw [pow_succ]; exact le_mul_of_one_le_left (zero_le_one.trans hL) (one_le_pow₀ hL))
    dsimp [w,dov63AirySlabBound,dov63DriverSlabBound,T]
    calc
      _ ≤ 2*sqrt (dov63Mesh k:ℝ)*(log ((k:ℝ)+2))^(D+1)+
          2*(sqrt (dov63Mesh k:ℝ)*(log ((k:ℝ)+2))^(D+1)) := by
        gcongr
      _ = _ := by ring
  have hBlocks : ((dov63RankBlocks k+(dov63Slabs x k+1)-1:ℕ):ℝ) ≤
      (x+4)*dov63Size k^(6/7:ℝ) := by
    calc
      _ ≤ ((dov63RankBlocks k+(dov63Slabs x k+1):ℕ):ℝ) := by exact_mod_cast Nat.sub_le _ _
      _ ≤ _ := by
        rw [Nat.cast_add]
        calc
          _ ≤ 2*dov63Size k^(6/7:ℝ)+(x+2)*dov63Size k^(6/7:ℝ) :=
            add_le_add (dov63RankBlocks_le k) (dov63Slabs_le k hx)
          _ = _ := by ring
  have hN : (dov63ActiveLimit k:ℝ) ≤ 3*(log ((k:ℝ)+2))^2 :=
    (dov63ActiveLimit_le k hlog).trans (by gcongr)
  have hInc : 3*w ≤ 12*dov63Size k^(-(3/7):ℝ)*(log ((k:ℝ)+2))^(D+1) := by
    change w ≤ 4*sqrt (dov63Mesh k:ℝ)*_ at hw
    rw [dov63Mesh_sqrt] at hw
    linarith only [hw]
  have hGrid := dov63_sparseGrid_budget k (dov63RankBlocks k) (dov63Slabs x k+1)
    (dov63ActiveLimit k) 2 (D+1) (mul_nonneg (by norm_num) hw₀) hBlocks hN hInc
  have hScale : sqrt (T:ℝ)/(T:ℝ) = dov63Size k^(3/7:ℝ) := by
    rw [show T = dov63Mesh k from rfl,dov63Mesh_sqrt]
    change dov63Size k^(-(3/7):ℝ)/dov63Size k^(-(6/7):ℝ) = _
    rw [← rpow_sub hKp]
    norm_num
  have hSlope : w/(T:ℝ)*x ≤ 4*x*dov63Rate (D+3) k := by
    calc
      _ ≤ (4*sqrt (T:ℝ)*(log ((k:ℝ)+2))^(D+1))/(T:ℝ)*x :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw hT.le) hx
      _ = 4*x*dov63Rate (D+1) k := by rw [dov63Rate,← hScale]; ring
      _ ≤ _ := by
        unfold dov63Rate
        gcongr
        omega
  rw [show 2+(D+1) = D+3 by omega] at hGrid
  dsimp only
  linarith only [hSlope,hGrid]

end HalfSpaceKPZ.Polymer
