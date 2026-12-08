import AggarwalHuang.CompactUpperTangentBall
import AggarwalHuang.DysonReflectedLeftDividedDifferenceDeformation

/-! # A compact weak-upper path whose real points are strictly left admits a source-free ball -/
namespace AggarwalHuang
open Complex Set Metric
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000

private theorem lower_tilt_preserves_positive {a b ε η : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) (hη : ε ≤ η) (h : 0 < a+η*b) : 0 < a+ε*b := by
  by_cases hb : 0 < b
  · exact add_pos_of_nonneg_of_pos ha (mul_pos hε hb)
  · have hm := mul_le_mul_of_nonpos_right hη (le_of_not_gt hb)
    linarith only [h,hm]

theorem IsCompact.exists_positive_weak_upper_tilt {K : Set ℂ} (hK : IsCompact K) (L : ℝ)
    (hWeak : ∀ z ∈ K,0 ≤ z.im) (hReal : ∀ z ∈ K,z.im=0 → z.re<L) :
    ∃ ε : ℝ,0 < ε ∧ ∀ z ∈ K,0 < z.im+ε*(L-z.re) := by
  classical
  have hPoint (z : K) : ∃ ε : ℝ,0 < ε ∧ 0 < z.val.im+ε*(L-z.val.re) := by
    by_cases hy : 0 < z.val.im
    · let B := |L-z.val.re|+1
      have hB : 0 < B := by dsimp only [B];positivity
      let ε := z.val.im/(2*B)
      have hε : 0 < ε := div_pos hy (by positivity)
      have hEq : ε*(2*B)=z.val.im := by dsimp only [ε];field_simp
      refine ⟨ε,hε,?_⟩
      have hLo := neg_le_abs (L-z.val.re)
      dsimp only [B] at hEq
      nlinarith only [hEq,hε,hLo,abs_nonneg (L-z.val.re)]
    · have hz0 : z.val.im=0 := le_antisymm (le_of_not_gt hy) (hWeak z.val z.property)
      exact ⟨1,by norm_num,by have h := hReal z.val z.property hz0;rw [hz0,one_mul,zero_add];linarith only [h]⟩
  choose ε hε hPoint using hPoint
  let U := fun i : K => {z : ℂ | 0 < z.im+ε i*(L-z.re)}
  have hOpen (i : K) : IsOpen (U i) := isOpen_lt continuous_const
    (Complex.continuous_im.add (continuous_const.mul (continuous_const.sub Complex.continuous_re)))
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hOpen (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hPoint ⟨z,hz⟩⟩)
  let D := 1+∑ i ∈ s,(ε i)⁻¹
  have hD : 0 < D := by
    have hSum : 0 ≤ ∑ i ∈ s,(ε i)⁻¹ := Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (hε i).le)
    dsimp only [D]
    linarith only [hSum]
  refine ⟨D⁻¹,inv_pos.mpr hD,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨his,hzi⟩ := mem_iUnion.mp hi
  have hSum : (ε i)⁻¹ ≤ ∑ j ∈ s,(ε j)⁻¹ :=
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hε j).le) his
  have hProd := mul_le_mul_of_nonneg_left hSum (hε i).le
  rw [mul_inv_cancel₀ (hε i).ne'] at hProd
  have hSmall : D⁻¹ ≤ ε i := by
    rw [←one_div]
    apply (div_le_iff₀ hD).mpr
    dsimp only [D]
    nlinarith only [hProd,hε i]
  exact lower_tilt_preserves_positive (hWeak z hz) (inv_pos.mpr hD) hSmall hzi

theorem IsCompact.exists_weak_upper_ball_avoiding_real_right {K : Set ℂ} (hK : IsCompact K) (L : ℝ)
    (hWeak : ∀ z ∈ K,0 ≤ z.im) (hReal : ∀ z ∈ K,z.im=0 → z.re<L) :
    ∃ c : ℂ,∃ r : ℝ,0 < r ∧ K ⊆ ball c r ∧ ∀ a : ℝ,L ≤ a → (a:ℂ) ∉ ball c r := by
  obtain ⟨ε,hε,hTilt⟩ := AggarwalHuang.IsCompact.exists_positive_weak_upper_tilt hK L hWeak hReal
  let α : ℂ := 1-(ε:ℂ)*I
  have hα : α ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    norm_num [α] at h
  let T : ℂ → ℂ := fun z => α*(z-(L:ℂ))
  have hT : Continuous T := by fun_prop
  have hIm (z : ℂ) : (T z).im=z.im+ε*(L-z.re) := by
    dsimp only [T,α]
    simp only [Complex.mul_im,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  obtain ⟨R,hR,hCover⟩ := AggarwalHuang.IsCompact.exists_upper_tangent_ball (hK.image hT) (by
    rintro z ⟨w,hw,rfl⟩
    rw [hIm]
    exact hTilt w hw)
  let c : ℂ := (L:ℂ)+((R:ℂ)*I)/α
  let r : ℝ := R/‖α‖
  have hNorm : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hEq (z : ℂ) : T z-(R:ℂ)*I=α*(z-c) := by
    dsimp only [T,c]
    field_simp [hα]
    ring
  have hIff (z : ℂ) : z ∈ ball c r ↔ T z ∈ ball ((R:ℂ)*I) R := by
    simp only [mem_ball,dist_eq_norm,r,hEq,norm_mul]
    exact (lt_div_iff₀ hNorm).trans (by rw [mul_comm])
  refine ⟨c,r,div_pos hR hNorm,fun z hz => (hIff z).mpr (hCover (mem_image_of_mem T hz)),?_⟩
  intro a ha hIn
  have hUpper := (upper_tangent_ball_subset_upper_left R ((hIff (a:ℂ)).mp hIn)).1
  rw [hIm,Complex.ofReal_im,Complex.ofReal_re,zero_add] at hUpper
  have hNonpos := mul_nonpos_of_nonneg_of_nonpos hε.le (sub_nonpos.mpr ha)
  exact (not_lt_of_ge hNonpos) hUpper

end
end AggarwalHuang
