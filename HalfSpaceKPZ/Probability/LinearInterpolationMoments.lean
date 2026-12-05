module

public import HalfSpaceKPZ.Probability.LinearInterpolation
public import HalfSpaceKPZ.Probability.LpIncrementTails

/-! # Interpolation preserves Hölder moment increments on a grid -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace HalfSpaceKPZ

private theorem hasLpIncrement_of_sub_eq_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {U V X Y : Ω → ℝ} {B c : ℝ} (hc : 0 ≤ c)
    (h : HasLpIncrement μ p X Y B) (he : ∀ ω, U ω-V ω = c*(X ω-Y ω)) :
    HasLpIncrement μ p U V (c*B) := by
  obtain ⟨F,hF,hB⟩ := h
  refine ⟨c • F, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c F,hF] with ω h₀ h₁
    rw [h₀,Pi.smul_apply,smul_eq_mul,h₁,he]
  · rw [norm_smul,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hB hc

/-- On any mesh width, the affine interpolant inherits the grid's Hölder
increment estimate with at most a factor three in its moment norm. -/
theorem hasLpIncrement_linearInterpolate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : ℤ → Ω → ℝ) {B θ h u v : ℝ}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hh : 0 ≤ h) (huv : u ≤ v)
    (hX : ∀ i j : ℤ, ⌊u⌋ ≤ i → i ≤ ⌊v⌋+1 → ⌊u⌋ ≤ j → j ≤ ⌊v⌋+1 →
      HasLpIncrement μ p (X i) (X j) (B*(h*|(i:ℝ)-(j:ℝ)|)^θ)) :
    HasLpIncrement μ p (fun ω ↦ linearInterpolate (fun i ↦ X i ω) v)
      (fun ω ↦ linearInterpolate (fun i ↦ X i ω) u) (3*B*(h*(v-u))^θ) := by
  let k := ⌊u⌋
  let l := ⌊v⌋
  let Y (z : ℝ) (ω : Ω) := linearInterpolate (fun i ↦ X i ω) z
  have hkl : k ≤ l := Int.floor_mono huv
  have hU : u ∈ Icc (k:ℝ) ((k:ℝ)+1) := ⟨Int.floor_le u,(Int.lt_floor_add_one u).le⟩
  have hV : v ∈ Icc (l:ℝ) ((l:ℝ)+1) := ⟨Int.floor_le v,(Int.lt_floor_add_one v).le⟩
  have hCell {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hc'' : c ≤ v-u) :
      c*(B*h^θ) ≤ B*(h*(v-u))^θ := by
    have h₀ : c ≤ c^θ := Real.self_le_rpow_of_le_one hc hc' hθ'
    have h₁ : c^θ ≤ (v-u)^θ := Real.rpow_le_rpow hc hc'' hθ
    rw [Real.mul_rpow hh (sub_nonneg.mpr huv)]
    exact (mul_comm c _).le.trans (mul_le_mul_of_nonneg_left (h₀.trans h₁)
      (mul_nonneg hB (Real.rpow_nonneg hh _))) |>.trans_eq (by ring)
  have hStep (i : ℤ) (hi : k ≤ i) (hi' : i+1 ≤ l+1) :
      HasLpIncrement μ p (X (i+1)) (X i) (B*h^θ) := by
    have h' := hX (i+1) i (by omega) hi' hi (by omega)
    rw [Int.cast_add,Int.cast_one,add_sub_cancel_left,abs_one,mul_one] at h'
    exact h'
  rcases eq_or_lt_of_le hkl with hkl' | hkl'
  · have hV' : v ∈ Icc (k:ℝ) ((k:ℝ)+1) := hkl'.symm ▸ hV
    have h : HasLpIncrement μ p (Y v) (Y u) ((v-u)*(B*h^θ)) := by
      refine hasLpIncrement_of_sub_eq_const_mul (sub_nonneg.mpr huv) (hStep k le_rfl (by omega)) ?_
      intro ω
      simp only [Y]
      rw [linearInterpolate_of_mem _ k hV',linearInterpolate_of_mem _ k hU]
      ring
    refine h.mono ((hCell (sub_nonneg.mpr huv) (by linarith [hU.1,hV'.2]) le_rfl).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (mul_nonneg hh (sub_nonneg.mpr huv)) _)
  · let a := (k:ℝ)+1-u
    let b := v-(l:ℝ)
    have hCast : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast (show k+1 ≤ l by omega)
    have ha : 0 ≤ a := sub_nonneg.mpr hU.2
    have hb : 0 ≤ b := sub_nonneg.mpr hV.1
    have hA : HasLpIncrement μ p (X (k+1)) (Y u) (B*(h*(v-u))^θ) := by
      refine (hasLpIncrement_of_sub_eq_const_mul ha (hStep k le_rfl (by omega)) ?_).mono
        (hCell ha (by dsimp [a]; linarith [hU.1]) (by dsimp [a]; linarith [hV.1]))
      intro ω
      simp only [Y]
      rw [linearInterpolate_of_mem _ k hU]
      unfold a
      ring
    have hC : HasLpIncrement μ p (Y v) (X l) (B*(h*(v-u))^θ) := by
      refine (hasLpIncrement_of_sub_eq_const_mul hb (hStep l hkl le_rfl) ?_).mono
        (hCell hb (by dsimp [b]; linarith [hV.2]) (by dsimp [b]; linarith [hU.2]))
      intro ω
      simp only [Y]
      rw [linearInterpolate_of_mem _ l hV]
      unfold b
      ring
    have hMid : HasLpIncrement μ p (X l) (X (k+1)) (B*(h*(v-u))^θ) := by
      apply (hX l (k+1) hkl (by omega) (by omega) (by omega)).mono
      rw [Int.cast_add,Int.cast_one,abs_of_nonneg (sub_nonneg.mpr hCast)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hh (sub_nonneg.mpr hCast))
        (mul_le_mul_of_nonneg_left (by linarith [hU.2,hV.1]) hh) hθ) hB
    refine ((hC.trans hMid).trans hA).mono ?_
    rw [show B*(h*(v-u))^θ+B*(h*(v-u))^θ+B*(h*(v-u))^θ = 3*B*(h*(v-u))^θ by ring]

end HalfSpaceKPZ
