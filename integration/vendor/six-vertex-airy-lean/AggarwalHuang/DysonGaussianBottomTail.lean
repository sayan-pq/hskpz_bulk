import AggarwalHuang.DysonBandDecomposition
import AggarwalHuang.DysonDyadicWeightBands
import AggarwalHuang.DysonGaussianBottomMatrix
import AggarwalHuang.DysonBottomReciprocalSum
import AggarwalHuang.DysonTranslation

/-!
# A bottom Dyson tail from reciprocal initial heights
-/

namespace AggarwalHuang

open MeasureTheory Set SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

/-- A negative bottom outlier forces a large rectangular Gaussian
block in the finite dyadic decomposition. The failure bound keeps the
dimension dependence explicitly. -/
theorem dysonMotionMeasure_bottom_le_of_reciprocal_sum {n : ℕ}
    (x : closedChamber (n+1)) {τ η t S : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ x.val i)
    (hS : ∑ i, (η+x.val i)⁻¹ ≤ S)
    (hSmall : Real.sqrt τ*(20*(4*Real.sqrt (S/η)+2*t/η)) < 1) :
    dysonMotionMeasure τ x {v | v 0 ≤ -η} ≤
      ENNReal.ofReal (4*((n+1:ℕ):ℝ)^2*Real.exp (-t^2)) := by
  classical
  obtain ⟨b,hA,h₁,h₂⟩ := exists_dyadicBottomWeight_partition x.val hη hx
  let J := Finset.univ.image b
  let β (i : Fin (n+1)) : J := ⟨b i,Finset.mem_image_of_mem b (Finset.mem_univ i)⟩
  let A (i : Fin (n+1)) := (Real.sqrt (η+x.val i))⁻¹
  let w (j : J) := dyadicBottomWeight η j.val
  let d (j : J) := dysonBandDimension β j
  have hd (j : J) : d j = (Finset.univ.filter (fun i => b i=j.val)).card := by
    apply congrArg Finset.card
    ext i
    simpa only [dysonBandDimension,dysonBandFiber,Finset.mem_filter,Finset.mem_univ,true_and] using
      (Subtype.ext_iff : β i = j ↔ (β i).val = j.val)
  have hW : (∑ j, (w j)^2) ≤ 2/η := by
    rw [Finset.univ_eq_attach]
    rw [Finset.sum_attach J (fun j => (dyadicBottomWeight η j)^2)]
    exact h₁
  have hR : (∑ j, (w j*Real.sqrt (d j:ℝ))^2) ≤ 2*S := by
    simp_rw [hd]
    change (∑ j : J, (dyadicBottomWeight η j.val *
      Real.sqrt ((Finset.univ.filter (fun i => b i=j.val)).card:ℝ))^2) ≤ _
    rw [Finset.univ_eq_attach]
    rw [Finset.sum_attach J (fun j => (dyadicBottomWeight η j *
      Real.sqrt ((Finset.univ.filter (fun i => b i=j)).card:ℝ))^2)]
    exact h₂.trans (mul_le_mul_of_nonneg_left hS (by norm_num))
  let X := EuclideanSpace ℝ (HermitianCoordinate (n+1))
  let μ := standardGaussianEuclidean (HermitianCoordinate (n+1))
  let E (j k : J) : Set X := {z |
    20*(Real.sqrt (d j:ℝ)+Real.sqrt (d k:ℝ)+t) <
      ‖euclideanMatrixOperator (hermitianRectangularBlock
        (dysonBandIndices β j) (dysonBandIndices β k) z)‖}
  let F : Set (Fin (n+1) → ℝ) := {v | v 0 ≤ -η}
  let φ := dysonGaussianSample x.val τ
  have hF : MeasurableSet F := measurableSet_le (measurable_pi_apply _) measurable_const
  have hCover : φ ⁻¹' F ⊆ ⋃ j : J, ⋃ k : J, E j k := by
    intro z hz
    by_contra h
    have hB (j k : J) :
        ‖euclideanMatrixOperator (hermitianRectangularBlock
          (dysonBandIndices β j) (dysonBandIndices β k) z)‖ ≤
        20*(Real.sqrt (d j:ℝ)+Real.sqrt (d k:ℝ)+t) := by
      apply le_of_not_gt
      intro hLarge
      exact h (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨k,show z ∈ E j k from hLarge⟩⟩)
    have hForm (v : EuclideanSpace ℂ (Fin (n+1))) (hv : ‖v‖ ≤ 1) :=
      dysonWeighted_inner_le_of_band_bounds β A w (⇑z) v (by norm_num : 0 ≤ (20:ℝ)) ht hη
        (fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) (fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
        hA hv hW hR hB
    have hL := dysonGaussianSample_gt_neg_of_weightedBound hη hx hSmall z hForm 0
    exact hL.not_ge hz
  have hEach (j k : J) : μ (E j k) ≤ ENNReal.ofReal (4*Real.exp (-t^2)) :=
    hermitianRectangularBlock_opNorm_tail (dysonBandIndices β j) (dysonBandIndices β k) ht
  have hCard : (Fintype.card J:ℝ) ≤ ((n+1:ℕ):ℝ) := by
    have hSize : Fintype.card J ≤ n+1 := by
      rw [Fintype.card_coe]
      exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ,Fintype.card_fin])
    exact_mod_cast hSize
  change dysonMotionMeasure τ x F ≤ _
  rw [← map_dysonGaussianSample x hτ,Measure.map_apply (measurable_dysonGaussianSample _ _) hF]
  refine (measure_mono hCover).trans ((measure_iUnion_le _).trans ?_)
  have hInner (j : J) : μ (⋃ k : J, E j k) ≤
      ∑ _ : J, ENNReal.ofReal (4*Real.exp (-t^2)) := by
    exact (measure_iUnion_le _).trans (by rw [tsum_fintype]; exact Finset.sum_le_sum (fun k _ => hEach j k))
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun j _ => hInner j)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card J:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (Fintype.card J:ℝ)) hCard 2
  calc
    _ = 4*(Fintype.card J:ℝ)^2*Real.exp (-t^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (Real.exp_nonneg _)

end
end AggarwalHuang
