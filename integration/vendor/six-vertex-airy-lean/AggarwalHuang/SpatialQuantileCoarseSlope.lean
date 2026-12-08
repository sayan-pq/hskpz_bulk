import AggarwalHuang.SpatialFixedTimeReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Coarse quantile regularity from particle gaps

The two rank shifts move the selected particles outside the
target quantile interval. The gap between those particles then
controls the difference of the quantile values as in (15.29).
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

private theorem rpow_two_thirds_sub_le {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hxy : x ≤ y) :
    y^(2/3:ℝ)-x^(2/3:ℝ) ≤ ((2/3:ℝ)*a^(-(1/3:ℝ)))*(y-x) := by
  have hDeriv (z : ℝ) (hz : z ∈ Ici a) :
      HasDerivAt (fun w : ℝ => w^(2/3:ℝ)) ((2/3:ℝ)*z^(-(1/3:ℝ))) z := by
    have hp : 0 < z := ha.trans_le hz
    convert Real.hasDerivAt_rpow_const (p := (2/3:ℝ)) (Or.inl hp.ne') using 2
    norm_num
  have hBound (z : ℝ) (hz : z ∈ Ici a) :
      ‖deriv (fun w : ℝ => w^(2/3:ℝ)) z‖ ≤ (2/3:ℝ)*a^(-(1/3:ℝ)) := by
    rw [(hDeriv z hz).deriv,Real.norm_of_nonneg
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (ha.le.trans hz) _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hz (by norm_num)) (by norm_num)
  have h := (convex_Ici a).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hDeriv z hz).differentiableAt) hBound hx (hx.trans hxy)
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (sub_nonneg.mpr hxy)] at h
  exact (le_abs_self _).trans h

theorem abs_quantile_sub_le_of_rank_brackets
    {n : ℕ} (hn : 0 < n) {a y z R w e E : ℝ}
    (ha : 0 < a) (haY : a ≤ y) (hyz : y ≤ z)
    (hR : 0 ≤ R) (hw : 0 ≤ w)
    (hMargin : w+1/(n:ℝ) ≤ a/2) (hCap : z+w+1/(n:ℝ) ≤ n)
    {x : ℕ → ℝ} {γ : ℝ → ℝ} (hγ : Antitone γ)
    (hRank : ∀ j : ℕ, 0 < j → j ≤ n^2 →
      γ ((j:ℝ)/(n:ℝ)+w)-e ≤ x j ∧ x j ≤ γ ((j:ℝ)/(n:ℝ)-w)+e)
    (hGap : ∀ i j : ℕ, 0 < i → i ≤ j → j ≤ n^2 → a/2 ≤ (i:ℝ)/(n:ℝ) →
      x i-x j ≤ R*(((j:ℝ)/(n:ℝ))^(2/3:ℝ)-((i:ℝ)/(n:ℝ))^(2/3:ℝ))+E) :
    |γ y-γ z| ≤ R*((2/3:ℝ)*(a/2)^(-(1/3:ℝ)))*(z-y+2*w+2/(n:ℝ))+E+2*e := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ (y-w)*(n:ℝ) := mul_nonneg (by linarith only [ha,haY,hw,hMargin,show 0 < 1/(n:ℝ) by positivity]) hn'.le
  let i := ⌊(y-w)*(n:ℝ)⌋₊
  let j := ⌈(z+w)*(n:ℝ)⌉₊
  let u := (i:ℝ)/(n:ℝ)
  let v := (j:ℝ)/(n:ℝ)
  have hI₀ := Nat.floor_le h0
  have hI₁ := Nat.lt_floor_add_one ((y-w)*(n:ℝ))
  have hJ₀ := Nat.le_ceil ((z+w)*(n:ℝ))
  have hJ₁ := Nat.ceil_lt_add_one (show 0 ≤ (z+w)*(n:ℝ) from
    mul_nonneg (by linarith only [ha,haY,hyz,hw]) hn'.le)
  have hu : u ≤ y-w := (div_le_iff₀ hn').mpr hI₀
  have hu' : y-w-1/(n:ℝ) ≤ u := by
    apply (le_div_iff₀ hn').mpr
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith only [hI₁]
  have hv : z+w ≤ v := (le_div_iff₀ hn').mpr hJ₀
  have hv' : v ≤ z+w+1/(n:ℝ) := by
    apply (div_le_iff₀ hn').mpr
    rw [add_mul,div_mul_cancel₀ _ hn'.ne']
    exact hJ₁.le
  have hu₀ : a/2 ≤ u := by linarith only [hu',haY,hMargin]
  have huv : u ≤ v := by linarith only [hu,hv,hyz,hw]
  have hi : 0 < i :=
    Nat.cast_pos.mp ((div_pos_iff_of_pos_right hn').1 ((half_pos ha).trans_le hu₀))
  have hij : i ≤ j := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hn').mp huv)
  have hj : j ≤ n^2 := by
    have h := (div_le_iff₀ hn').mp (hv'.trans hCap)
    rw [← pow_two] at h
    exact_mod_cast h
  have hUpper : γ y ≤ x i+e := by
    have h := hγ (show u+w ≤ y by linarith only [hu])
    linarith only [h,(hRank i hi (hij.trans hj)).1]
  have hLower : x j-e ≤ γ z := by
    have h := hγ (show z ≤ v-w by linarith only [hv])
    linarith only [h,(hRank j (hi.trans_le hij) hj).2]
  have hD : v-u ≤ z-y+2*w+2/(n:ℝ) := by
    linarith only [hv',hu',show (2:ℝ)/(n:ℝ) = 1/(n:ℝ)+1/(n:ℝ) by ring]
  have hS := rpow_two_thirds_sub_le (half_pos ha) hu₀ huv
  have hL := mul_le_mul_of_nonneg_left
    (hS.trans (mul_le_mul_of_nonneg_left hD (by positivity))) hR
  rw [abs_of_nonneg (sub_nonneg.mpr (hγ hyz))]
  rw [← mul_assoc] at hL
  linarith only [hGap i j hi hij hj hu₀,hUpper,hLower,hL]

end

end AggarwalHuang
