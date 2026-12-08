import AggarwalHuang.SmallSupportDysonSaddleRadius

/-!
# Ordered near-edge saddles for small deterministic starts
-/

namespace AggarwalHuang

open Set

noncomputable section

/-- Equal saddle mass puts the squared-height drop between the two
source-band bounds for the difference of squared real distances. -/
theorem dysonHeight_sq_drop_bounds_of_equal_mass {m : ℕ} {x : Fin (m+1) → ℝ} {ρ : ℝ}
    (hx : ∀ i, |x i|≤ρ) {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂) :
    (u₂-u₁)*(u₁+u₂-2*ρ)≤v₁^2-v₂^2 ∧
      v₁^2-v₂^2≤(u₂-u₁)*(u₁+u₂+2*ρ) := by
  have hOrder {a b c d : ℝ} (hb : 0<b) (hd : 0<d)
      (hD : ∀ i, dysonDistanceSq (a-x i) b<dysonDistanceSq (c-x i) d) :
      dysonHeightMass x c d<dysonHeightMass x a b := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact (inv_lt_inv₀ (by unfold dysonDistanceSq; positivity)
      (by unfold dysonDistanceSq; positivity)).mpr (hD i)
  constructor
  · by_contra hNot
    have hDrop : v₁^2-v₂^2<(u₂-u₁)*(u₁+u₂-2*ρ) := lt_of_not_ge hNot
    have hD (i : Fin (m+1)) : dysonDistanceSq (u₁-x i) v₁<dysonDistanceSq (u₂-x i) v₂ := by
      have hCoef := mul_le_mul_of_nonneg_left
        (show u₁+u₂-2*ρ≤u₁+u₂-2*x i by linarith only [(abs_le.mp (hx i)).2])
        (sub_nonneg.mpr hu)
      unfold dysonDistanceSq
      nlinarith only [hDrop,hCoef]
    exact (hOrder hv₁ hv₂ hD).ne hMass.symm
  · by_contra hNot
    have hDrop : (u₂-u₁)*(u₁+u₂+2*ρ)<v₁^2-v₂^2 := lt_of_not_ge hNot
    have hD (i : Fin (m+1)) : dysonDistanceSq (u₂-x i) v₂<dysonDistanceSq (u₁-x i) v₁ := by
      have hCoef := mul_le_mul_of_nonneg_left
        (show u₁+u₂-2*x i≤u₁+u₂+2*ρ by linarith only [(abs_le.mp (hx i)).1])
        (sub_nonneg.mpr hu)
      unfold dysonDistanceSq
      nlinarith only [hDrop,hCoef]
    exact (hOrder hv₂ hv₁ hD).ne hMass

/-- The source diameter controls the variation of the individual
denominators between two ordered saddles on the same mass curve. -/
theorem dysonDistanceSq_sub_abs_le_of_equal_mass {m : ℕ} {x : Fin (m+1) → ℝ} {ρ : ℝ}
    (hx : ∀ i, |x i|≤ρ) {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂)
    (hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂) (i : Fin (m+1)) :
    |dysonDistanceSq (u₁-x i) v₁-dysonDistanceSq (u₂-x i) v₂|≤4*ρ*(u₂-u₁) := by
  have hB := dysonHeight_sq_drop_bounds_of_equal_mass hx hu hv₁ hv₂ hMass
  have hXi := abs_le.mp (hx i)
  have hProdLo := mul_le_mul_of_nonneg_left hXi.1 (sub_nonneg.mpr hu)
  have hProdHi := mul_le_mul_of_nonneg_left hXi.2 (sub_nonneg.mpr hu)
  apply abs_le.mpr
  unfold dysonDistanceSq
  constructor <;> nlinarith only [hB.1,hB.2,hProdLo,hProdHi]

/-- Along the small-support positive edge, the saddle height decreases
faster than four times the change in its real coordinate. -/
theorem smallSupport_dysonHeight_drop_of_equal_mass {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂) (hu : u₁≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂) :
    4*(u₂-u₁)≤v₁-v₂ := by
  by_contra hNot
  have hNot' : v₁-v₂<4*(u₂-u₁) := lt_of_not_ge hNot
  have hSumP : 0<v₁+v₂ := add_pos hv₁ hv₂
  have hSum : v₁+v₂≤(1/8:ℝ) := by linarith only [hv₁',hv₂']
  have hDrop : (v₁-v₂)*(v₁+v₂)<(u₂-u₁)/2 := by
    have h1 := mul_lt_mul_of_pos_right hNot' hSumP
    have h2 := mul_le_mul_of_nonneg_left hSum (show 0≤4*(u₂-u₁) by linarith only [hu])
    linarith only [h1,h2]
  have hD (i : Fin (m+1)) : dysonDistanceSq (u₁-x i) v₁<dysonDistanceSq (u₂-x i) v₂ := by
    have hCoeff : 1≤u₂+u₁-2*x i := by
      linarith only [hu₁,hu₂,(abs_le.mp (hx i)).2]
    have hProd := mul_le_mul_of_nonneg_left hCoeff (sub_nonneg.mpr hu)
    unfold dysonDistanceSq
    nlinarith only [hProd,hDrop,hu]
  have hInv (i : Fin (m+1)) :
      (dysonDistanceSq (u₂-x i) v₂)⁻¹<(dysonDistanceSq (u₁-x i) v₁)⁻¹ := by
    apply (inv_lt_inv₀ ?_ ?_).mpr (hD i)
    · unfold dysonDistanceSq
      positivity
    · unfold dysonDistanceSq
      positivity
  have hLT : dysonHeightMass x u₂ v₂<dysonHeightMass x u₁ v₁ :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hInv i)
  exact hLT.ne hMass.symm

/-- The intersection of the upper contour at the lower saddle with the
descent graph at the higher saddle lies to the right of both saddles. -/
theorem smallSupport_dysonPair_crossing_re_ge_of_equal_mass {m : ℕ} {x : Fin (m+1) → ℝ}
    (hx : ∀ i, |x i|≤(1/100:ℝ)) {u₁ u₂ v₁ v₂ : ℝ}
    (hu₁ : (3/4:ℝ)≤u₁) (hu₂ : (3/4:ℝ)≤u₂) (hu : u₁≤u₂)
    (hv₁ : 0<v₁) (hv₂ : 0<v₂) (hv₁' : v₁≤1/16) (hv₂' : v₂≤1/16)
    (hMass : dysonHeightMass x u₁ v₁=dysonHeightMass x u₂ v₂) :
    u₂≤(u₁+u₂)/2+(v₁-v₂)/4 := by
  have h := smallSupport_dysonHeight_drop_of_equal_mass hx hu₁ hu₂ hu hv₁ hv₂ hv₁' hv₂' hMass
  linarith only [h,hu]

end
end AggarwalHuang
