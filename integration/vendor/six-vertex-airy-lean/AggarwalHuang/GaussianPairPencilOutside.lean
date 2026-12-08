import AggarwalHuang.GaussianPairPencilMoments

/-!
# Excluding real eigenparameters outside the unit interval
-/

namespace AggarwalHuang

open Set Matrix MeasureTheory Polynomial
open SixVertexJams.Dyson

noncomputable section

private theorem no_heatPair_null_of_nonnegative_weight
    {m : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y c : Fin (m+1) → ℝ} (hx : StrictMono x) (hy : StrictMono y) (hc : c ≠ 0)
    (w : ℝ → ℝ) (U : Set ℝ) (hU : (volume : Measure ℝ) U=⊤)
    (hW : ∀ z, 0 ≤ w z) (hWU : ∀ z ∈ U, 0 < w z)
    (hI : ∀ i, Integrable (fun z => heatDensity t (z-x i)*(w z*heatLinearCombination u y c z)) volume)
    (hZero : ∀ i, (∫ z,heatDensity t (z-x i)*(w z*heatLinearCombination u y c z))=0) : False := by
  classical
  let f := heatLinearCombination u y c
  obtain ⟨T,hT,hRoots⟩ := exists_finset_heatLinearCombination_zeros hu hy hc
  obtain ⟨S,hST,d,hd,hSign⟩ := exists_sign_factor_of_finite_zeros
    (continuous_heatLinearCombination u y c) T hRoots
  let g := fun z => d*(w z*f z)
  have hI' (i : Fin (m+1)) : Integrable (fun z => heatDensity t (z-x i)*g z) volume := by
    convert (hI i).const_mul d using 1
    funext z
    dsimp only [g]
    ring
  have hZero' (i : Fin (m+1)) : (∫ z,heatDensity t (z-x i)*g z)=0 := by
    have h := congrArg (fun a : ℝ => d*a) (hZero i)
    rw [← integral_const_mul] at h
    simpa only [g,mul_left_comm d,mul_zero] using h
  have hSign' (z : ℝ) : 0 ≤ (∏ r ∈ S,(z-r))*g z := by
    have h := mul_nonneg (hW z) (hSign z).1
    dsimp only [g]
    nlinarith only [h]
  have hPos : 0 < (volume : Measure ℝ) {z | 0 < (∏ r ∈ S,(z-r))*g z} := by
    have hFull : (volume : Measure ℝ) (U \ (T : Set ℝ))=⊤ := by
      rw [measure_diff_null ((Finset.finite_toSet T).measure_zero volume),hU]
    have hFullPos : 0 < (volume : Measure ℝ) (U \ (T : Set ℝ)) := by rw [hFull]; exact ENNReal.zero_lt_top
    refine hFullPos.trans_le (measure_mono ?_)
    intro z hz
    change 0 < (∏ r ∈ S,(z-r))*g z
    have h := mul_pos (hWU z hz.1) ((hSign z).2 hz.2)
    dsimp only [g]
    nlinarith only [h]
  exact not_all_heat_moments_zero_of_positive_signFactor ht hx S
    (by have hLe := Finset.card_le_card hST; omega) g hI' hZero' hSign' hPos

/-- Every real singular parameter of the Gaussian pairing half-line
pencil lies strictly between zero and one. -/
theorem heatPairPencil_singular_parameter_in_unit
    {m : ℕ} {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    {x y : Fin (m+1) → ℝ} (hx : StrictMono x) (hy : StrictMono y) (s lam : ℝ)
    (hDet : (heatPairPencilMatrix t u x y s lam).det=0) : lam ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨c,hc,hZeroVec⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet
  have hI (i : Fin (m+1)) := integrable_heatPair_pencil_combination ht hu (x i) y c s lam
  have hZero (i : Fin (m+1)) : (∫ z,heatDensity t (z-x i)*
      (heatHalflinePencilWeight s lam z*heatLinearCombination u y c z))=0 := by
    have hEq : (fun z => heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*heatLinearCombination u y c z)) =
        fun z => ∑ j, (heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*heatDensity u (z-y j)))*c j := by
      funext z
      rw [heatLinearCombination,Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hEq,integral_finsetSum _ (fun j _ => (integrable_heatPair_pencil ht hu _ _ _ _).mul_const _)]
    simp only [integral_mul_const]
    exact congrFun hZeroVec i
  constructor
  · by_contra! hLam
    apply no_heatPair_null_of_nonnegative_weight ht hu hx hy hc
      (heatHalflinePencilWeight s lam) (Ioi s) Real.volume_Ioi ?_ ?_ hI hZero
    · intro z
      unfold heatHalflinePencilWeight
      split <;> linarith only [hLam]
    · intro z hz
      unfold heatHalflinePencilWeight
      rw [if_pos (mem_Ioi.mp hz)]
      linarith only [hLam]
  · by_contra! hLam
    have hI' (i : Fin (m+1)) : Integrable (fun z => heatDensity t (z-x i)*
        ((-heatHalflinePencilWeight s lam z)*heatLinearCombination u y c z)) volume := by
      convert (hI i).neg using 1
      funext z
      simp only [Pi.neg_apply]
      ring
    have hZero' (i : Fin (m+1)) : (∫ z,heatDensity t (z-x i)*
        ((-heatHalflinePencilWeight s lam z)*heatLinearCombination u y c z))=0 := by
      have hEq : (fun z => heatDensity t (z-x i)*((-heatHalflinePencilWeight s lam z)*heatLinearCombination u y c z)) =
          fun z => -(heatDensity t (z-x i)*(heatHalflinePencilWeight s lam z*heatLinearCombination u y c z)) := by
        funext z
        ring
      rw [hEq,integral_neg,hZero,neg_zero]
    apply no_heatPair_null_of_nonnegative_weight ht hu hx hy hc
      (fun z => -heatHalflinePencilWeight s lam z) (Iio s) Real.volume_Iio ?_ ?_ hI' hZero'
    · intro z
      change 0 ≤ -heatHalflinePencilWeight s lam z
      unfold heatHalflinePencilWeight
      split <;> linarith only [hLam]
    · intro z hz
      change 0 < -heatHalflinePencilWeight s lam z
      unfold heatHalflinePencilWeight
      rw [if_neg (not_lt.mpr (mem_Iio.mp hz).le)]
      linarith only [hLam]

end
end AggarwalHuang
