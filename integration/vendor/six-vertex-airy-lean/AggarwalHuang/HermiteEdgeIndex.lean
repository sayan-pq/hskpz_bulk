import AggarwalHuang.HermiteEdgeScaling
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Moving Hermite degree at the edge

Step functions for the spectral sum use the mesh `n^(-1/3)`. The
spatial coordinate at degree `m` is obtained by expressing the
same physical location in the turning-point coordinates of `m`.
-/

namespace AggarwalHuang

open Set Filter
open scoped Topology

noncomputable section

def hermiteEdgeAdjustedCoordinate (n m : ℕ) (x : ℝ) : ℝ :=
  (m:ℝ)^(1/6:ℝ)*(hermiteEdgeSpace n x-2*Real.sqrt (m:ℝ))

def hermiteEdgeTransplanted (n m : ℕ) (x : ℝ) : ℝ :=
  (n:ℝ)^(1/12:ℝ)*hermiteLebesgue m (hermiteEdgeSpace n x)

private theorem hermiteEdgeStep_atTop_zero :
    Tendsto hermiteEdgeStep atTop (𝓝 (0:ℝ)) :=
  tendsto_hermiteEdgeStep.mono_right nhdsWithin_le_nhds

private theorem hermiteEdgeStep_mul_floor {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => hermiteEdgeStep n*(⌊z / hermiteEdgeStep n⌋₊:ℝ)) atTop (𝓝 z) := by
  have hL : Tendsto (fun n => z-hermiteEdgeStep n) atTop (𝓝 z) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := z)).sub hermiteEdgeStep_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := hermiteEdgeStep_pos hn
    have hF := (Nat.lt_floor_add_one (z/hermiteEdgeStep n))
    have h := (div_lt_iff₀ hh).mp hF
    nlinarith only [h]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hh := hermiteEdgeStep_pos hn
    exact (mul_comm (hermiteEdgeStep n) _).symm ▸
      (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hz hh.le))

theorem tendsto_hermiteEdge_meshFloor_mul {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun n : ℕ => hermiteEdgeStep n*(⌊z / hermiteEdgeStep n⌋₊:ℝ)) atTop (𝓝 z) :=
  hermiteEdgeStep_mul_floor hz

private theorem tendsto_ratio_degree_of_offset {m : ℕ → ℕ} {z : ℝ}
    (hm : Tendsto (fun n : ℕ => ((n:ℝ)-(m n:ℝ))*hermiteEdgeStep n) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ => (m n:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  have hZero : Tendsto (fun n : ℕ => (n:ℝ)^(-(2/3:ℝ))) atTop (𝓝 (0:ℝ)) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (2/3:ℝ))).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hm.mul hZero)
  simp only [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hP : hermiteEdgeStep n*(n:ℝ)^(-(2/3:ℝ)) = (n:ℝ)⁻¹ := by
    unfold hermiteEdgeStep
    rw [← Real.rpow_add hN]
    norm_num [Real.rpow_neg_one]
  rw [mul_assoc,hP]
  field_simp [hN.ne']
  ring

private theorem tendsto_degree_atTop_of_ratio {m : ℕ → ℕ}
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/(n:ℝ)) atTop (𝓝 1)) :
    Tendsto m atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [hm.eventually_const_le (show (1/2:ℝ)<1 by norm_num),
    eventually_ge_atTop (2*N+1)] with n hr hn
  have hn' : 0 < n := by omega
  have hN : 0 < (n:ℝ) := Nat.cast_pos.mpr hn'
  have hM := (le_div_iff₀ hN).mp hr
  have hN' : (2*(N:ℝ)+1) ≤ (n:ℝ) := by exact_mod_cast hn
  exact_mod_cast (show (N:ℝ) ≤ (m n:ℝ) by linarith only [hM,hN'])

theorem hermiteEdgeAdjustedCoordinate_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (x : ℝ) :
    hermiteEdgeAdjustedCoordinate n m x =
      ((m:ℝ)/(n:ℝ))^(1/6:ℝ)*
        (x + (((n:ℝ)-(m:ℝ))*hermiteEdgeStep n) *
          (2/(1+Real.sqrt ((m:ℝ)/(n:ℝ))))) := by
  let a := (n:ℝ)
  let b := (m:ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hn
  have hb : 0 < b := Nat.cast_pos.mpr hm
  have hA : a^(-(1/6:ℝ))*b^(1/6:ℝ) = (b/a)^(1/6:ℝ) := by
    rw [Real.div_rpow hb.le ha.le,Real.rpow_neg ha.le,div_eq_mul_inv]
    ring
  have hB : a^(-(1/3:ℝ))*(Real.sqrt a) = a^(1/6:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add ha]
    norm_num
  have hR : Real.sqrt (b/a) = Real.sqrt b/Real.sqrt a := Real.sqrt_div hb.le _
  have hRoot : 2*Real.sqrt a-2*Real.sqrt b =
      a^(-(1/6:ℝ))*((a-b)*a^(-(1/3:ℝ))*(2/(1+Real.sqrt (b/a)))) := by
    rw [hR,show 1+Real.sqrt b/Real.sqrt a = (Real.sqrt a+Real.sqrt b)/Real.sqrt a by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr ha)]]
    rw [div_div_eq_mul_div]
    have hs : 0 < Real.sqrt a+Real.sqrt b := add_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
    have he : a^(-(1/6:ℝ))*((a-b)*a^(-(1/3:ℝ))*(2*Real.sqrt a/(Real.sqrt a+Real.sqrt b))) =
        ((a-b)*2*(a^(-(1/6:ℝ))*(a^(-(1/3:ℝ))*Real.sqrt a)))/(Real.sqrt a+Real.sqrt b) := by ring
    rw [he,hB,← Real.rpow_add ha]
    norm_num only [show -(1/6:ℝ)+1/6 = 0 by norm_num,Real.rpow_zero,mul_one]
    apply (eq_div_iff hs.ne').mpr
    nlinarith only [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  change b^(1/6:ℝ)*(2*Real.sqrt a+a^(-(1/6:ℝ))*x-2*Real.sqrt b) = _
  rw [show 2*Real.sqrt a+a^(-(1/6:ℝ))*x-2*Real.sqrt b =
    (2*Real.sqrt a-2*Real.sqrt b)+a^(-(1/6:ℝ))*x by ring,
    hRoot,← mul_add,← mul_assoc,mul_comm (b^(1/6:ℝ)),hA]
  unfold hermiteEdgeStep
  rw [add_comm]

/-- Moving the polynomial degree by a bounded Airy offset translates
the limiting argument by that offset. -/
theorem tendsto_hermiteEdgeTransplanted {m : ℕ → ℕ} {z : ℝ}
    (hm : Tendsto (fun n : ℕ => ((n:ℝ)-(m n:ℝ))*hermiteEdgeStep n) atTop (𝓝 z)) (x : ℝ) :
    Tendsto (fun n : ℕ => hermiteEdgeTransplanted n (m n) x) atTop
      (𝓝 (SixVertexJams.Airy.ai (x+z))) := by
  have hRatio := tendsto_ratio_degree_of_offset hm
  have hM := tendsto_degree_atTop_of_ratio hRatio
  have hRatio' : Tendsto (fun n : ℕ => (n:ℝ)/(m n:ℝ)) atTop (𝓝 1) := by
    simpa only [inv_div,inv_one] using hRatio.inv₀ one_ne_zero
  have hInvRoot := (Real.continuous_sqrt.tendsto (1:ℝ)).comp hRatio
  have hQ := ((tendsto_const_nhds (x := (2:ℝ))).div
    (hInvRoot.const_add (1:ℝ)) (by simp : 1+Real.sqrt 1 ≠ 0))
  have hP := hRatio.rpow_const (p := (1/6:ℝ)) (Or.inl (show (1:ℝ) ≠ 0 by norm_num))
  have hL := hP.mul ((hm.mul hQ).const_add x)
  have hZ : Tendsto (fun n => hermiteEdgeAdjustedCoordinate n (m n) x) atTop (𝓝 (x+z)) := by
    simp only [Function.comp_def,Real.sqrt_one,one_add_one_eq_two,div_self (by norm_num : (2:ℝ) ≠ 0),
      mul_one,Real.one_rpow,one_mul] at hL
    refine hL.congr' ?_
    filter_upwards [eventually_gt_atTop 0,hM.eventually (eventually_gt_atTop 0)] with n hn hm'
    exact (hermiteEdgeAdjustedCoordinate_eq hn hm' x).symm
  have hRpow := hRatio'.rpow_const (p := (1/12:ℝ)) (Or.inl (show (1:ℝ) ≠ 0 by norm_num))
  have hN : Tendsto (fun n => hermiteEdgeNorm (m n) (hermiteEdgeAdjustedCoordinate n (m n) x))
      atTop (𝓝 (SixVertexJams.Airy.ai (x+z))) := by
    exact tendsto_hermiteEdgeNorm_moving_of_index hM hZ
  have hT := hRpow.mul hN
  simp only [Real.one_rpow,one_mul] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop 0,hM.eventually (eventually_gt_atTop 0)] with n hn hm'
  have hm0 : 0 < (m n:ℝ) := Nat.cast_pos.mpr hm'
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hX : hermiteEdgeSpace (m n) (hermiteEdgeAdjustedCoordinate n (m n) x) =
      hermiteEdgeSpace n x := by
    unfold hermiteEdgeSpace hermiteEdgeAdjustedCoordinate
    rw [← mul_assoc,← Real.rpow_add hm0]
    norm_num [hermiteEdgeSpace]
  unfold hermiteEdgeTransplanted hermiteEdgeNorm
  rw [hX,Real.div_rpow hn0.le hm0.le,← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm0 _).ne']

end

end AggarwalHuang
