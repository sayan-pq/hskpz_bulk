import AggarwalHuang.InverseHeightThinRectangle

/-!
# The stretched-exponential form of the thin-rectangle comparison
-/

namespace AggarwalHuang

noncomputable section

theorem exists_thinRectangle_stretchedExponential_constant {B k : ℝ}
    (hB : 0 < B) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L x : ℝ}, 0 < L → x ≤ 2*B →
      (1 ≤ L → x ≤ 8*B*Real.exp (-k*L)) →
      x ≤ c⁻¹*Real.exp (-c*L^(1/8:ℝ)) := by
  let c := min k (min (1/2) (8*B)⁻¹)
  have hc : 0 < c := lt_min hk (lt_min (by norm_num) (inv_pos.mpr (by positivity)))
  have hck : c ≤ k := min_le_left _ _
  have hcHalf : c ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hcB : c ≤ (8*B)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hPref : 8*B ≤ c⁻¹ := by simpa only [inv_inv] using inv_anti₀ hc hcB
  refine ⟨c,hc,fun {L x} hL hx hLarge => ?_⟩
  by_cases hOne : 1 ≤ L
  · have hPow : L^(1/8:ℝ) ≤ L := Real.rpow_le_self_of_one_le hOne (by norm_num)
    have hRate : c*L^(1/8:ℝ) ≤ k*L :=
      mul_le_mul hck hPow (Real.rpow_nonneg hL.le _) hk.le
    exact (hLarge hOne).trans (mul_le_mul hPref
      (Real.exp_le_exp.mpr (by linarith only [hRate])) (Real.exp_pos _).le (inv_pos.mpr hc).le)
  · have hPow : L^(1/8:ℝ) ≤ 1 := Real.rpow_le_one hL.le (le_of_not_ge hOne) (by norm_num)
    have hRate := (mul_le_mul_of_nonneg_left hPow hc.le).trans (by simpa only [mul_one] using hcHalf)
    have hExp : 1/2 ≤ Real.exp (-c*L^(1/8:ℝ)) := by
      have h := Real.add_one_le_exp (-c*L^(1/8:ℝ))
      nlinarith only [h,hRate]
    have hProduct := mul_le_mul_of_nonneg_left hExp (inv_pos.mpr hc).le
    nlinarith only [hx,hPref,hProduct,hB]

theorem exists_inverseHeightEquation_thinRectangle_comparison {ε B r : ℝ}
    (hε : 0 < ε) (hB : 0 < B) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L : ℝ}, 0 < L → ∀ {F G : ℝ × ℝ → ℝ},
      ContinuousOn F (closedThinRectangle L) → ContinuousOn G (closedThinRectangle L) →
      ContDiffOn ℝ 2 F (thinRectangle L) → ContDiffOn ℝ 2 G (thinRectangle L) →
      (∀ p ∈ thinRectangle L, SatisfiesInverseHeightEquation F p) →
      (∀ p ∈ thinRectangle L, SatisfiesInverseHeightEquation G p) →
      (∀ p ∈ thinRectangle L, ε ≤ |inverseHeightPartialY F p|) →
      (∀ p ∈ thinRectangle L, ε ≤ |inverseHeightPartialY G p|) →
      (∀ p ∈ thinRectangle L, |inverseHeightSecondY G p| ≤ B) →
      (∀ p ∈ closedThinRectangle L, |F p| ≤ B) →
      (∀ p ∈ closedThinRectangle L, |G p| ≤ B) →
      (∀ p ∈ closedThinRectangle L, p.1 = 0 ∨ p.1 = L⁻¹ → F p = G p) →
      ∀ p ∈ closedThinRectangle L, r-1 ≤ p.2 → p.2 ≤ 1-r →
        |F p-G p| ≤ c⁻¹*Real.exp (-c*L^(1/8:ℝ)) := by
  let K := 2*(Real.pi^2*ε⁻¹^4+4*Real.pi^2*B*ε⁻¹^5+1)
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨c,hc,hMajorant⟩ := exists_thinRectangle_stretchedExponential_constant hB (div_pos hr hK)
  refine ⟨c,hc,fun {L} hL {F G} hF hG hF₂ hG₂ hFEq hGEq hFy hGy hGyy hFB hGB hSides
    p hp hy hy' => ?_⟩
  apply hMajorant hL
  · exact (abs_sub (F p) (G p)).trans
      (add_le_add (hFB p hp) (hGB p hp) |>.trans_eq (by ring))
  · intro hOne
    have h := inverseHeightEquation_thinRectangle_exp_bound hε hB.le hOne hF hG hF₂ hG₂
      hFEq hGEq hFy hGy hGyy hFB hGB hSides p hp hy hy'
    convert h using 1
    congr 2
    dsimp only [K]
    ring

end

end AggarwalHuang
