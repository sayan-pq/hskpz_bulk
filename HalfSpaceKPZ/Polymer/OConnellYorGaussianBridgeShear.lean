module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonOccupationMeasurable

/-! # Spatial shear covariance of the consecutive Gaussian bridge -/

noncomputable section

public section

open Finset MeasureTheory Real Set

namespace HalfSpaceKPZ.Polymer

private theorem heatKernel_drift_real {t : ℝ} (ht : 0 < t) (v x : ℝ) :
    heatKernel t.toNNReal (x+v*t) = exp (-v*x-v^2*t/2)*heatKernel t.toNNReal x := by
  have h := heatKernel_add_drift (Real.toNNReal_pos.mpr ht).ne' x v
  simpa only [Real.coe_toNNReal _ ht.le] using h

private theorem sum_exp_exp_removal {m : ℕ} (v t : ℝ) (z : Fin m → ℝ) :
    (∏ i,exp (-v*z i-v^2*t/2)) = exp (-v*(∑ i,z i)-(m:ℝ)*v^2*t/2) := by
  rw [← exp_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  ring

/-- A common spatial shift along velocity `v` tilts the coalesced
entrance density by the scalar Gaussian drift factor. -/
theorem oyGaussianEntranceDensity_shear {m : ℕ} {t : ℝ} (ht : 0 < t) (v : ℝ) (z : Fin m → ℝ) :
    oyGaussianEntranceDensity t (fun i ↦ z i+v*t) =
      exp (-v*(∑ i,z i)-(m:ℝ)*v^2*t/2)*oyGaussianEntranceDensity t z := by
  unfold oyGaussianEntranceDensity
  have hV : (Matrix.vandermonde (fun i ↦ z i+v*t)).det = (Matrix.vandermonde z).det := by
    simp only [Matrix.det_vandermonde,add_sub_add_right_eq_sub]
  rw [hV]
  simp_rw [heatKernel_drift_real ht v,Finset.prod_mul_distrib,sum_exp_exp_removal]
  ring

/-- All spatial factors under the shear factor out of a heat determinant
as one product over its rows and another over its columns. -/
theorem oyGaussianTransition_shear {m : ℕ} {s t : ℝ} (hst : s < t) (v : ℝ) (z w : Fin m → ℝ) :
    oyGaussianTransition (t-s) (fun i ↦ z i+v*s) (fun i ↦ w i+v*t) =
      exp (-v*((∑ i,w i)-∑ i,z i)-(m:ℝ)*v^2*(t-s)/2)*oyGaussianTransition (t-s) z w := by
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ heatKernel (t-s).toNNReal (w j-z i)
  let R (i : Fin m) := exp (v*z i)
  let C (j : Fin m) := exp (-v*w j-v^2*(t-s)/2)
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ C j*A i j
  have hA : (Matrix.of fun i j ↦ heatKernel (t-s).toNNReal (w j+v*t-(z i+v*s))) =
      Matrix.of fun i j ↦ R i*B i j := by
    ext i j
    change heatKernel (t-s).toNNReal (w j+v*t-(z i+v*s)) = (R i)*(C j*A i j)
    rw [show w j+v*t-(z i+v*s) = (w j-z i)+v*(t-s) by ring,heatKernel_drift_real (sub_pos.mpr hst) v]
    unfold R C
    rw [← mul_assoc,← exp_add]
    congr 2
    ring
  have hB : B.det = (∏ j,C j)*A.det := Matrix.det_mul_row C A
  have hR : (∏ i,R i) = exp (v*∑ i,z i) := by
    simp only [R,← exp_sum,← Finset.mul_sum]
  unfold oyGaussianTransition
  rw [hA,Matrix.det_mul_column R B,hB,hR,show (∏ j,C j) = _ from sum_exp_exp_removal v (t-s) w,
    ← mul_assoc,← exp_add]
  congr 2
  ring

theorem oyGaussianConsecutiveNormalizer_shear (m : ℕ) {t : ℝ} (ht : 0 < t) (v x : ℝ) :
    oyGaussianConsecutiveNormalizer m t (x+v*t) =
      exp (-(m:ℝ)*v*x-(m:ℝ)*v^2*t/2)*oyGaussianConsecutiveNormalizer m t x := by
  unfold oyGaussianConsecutiveNormalizer
  rw [heatKernel_drift_real ht v,mul_pow,← exp_natCast_mul]
  rw [show (m:ℝ)*(-v*x-v^2*t/2) = -(m:ℝ)*v*x-(m:ℝ)*v^2*t/2 by ring]
  ring

private theorem sum_adjacent_sub {r : ℕ} (f : Fin (r+1) → ℝ) :
    (∑ j : Fin r,(f j.succ-f j.castSucc)) = f (Fin.last r)-f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ f,Fin.sum_univ_castSucc f]

/-- The normalized pinned Gaussian cylinder transports by a common shear.
The endpoint gauge cancels against the double-pin normalizer. -/
theorem oyGaussianCylinderDensity_shear {m r : ℕ} (u : Fin (r+1) → ℝ) (hu : StrictMono u)
    (h₀ : 0 < u 0) {t : ℝ} (hT : u (Fin.last r) < t) (v x : ℝ)
    (z : Fin (r+1) → Fin m → ℝ) :
    oyGaussianCylinderDensity u t (x+v*t) (fun j i ↦ z j i+v*u j) =
      oyGaussianCylinderDensity u t x z := by
  let Z (j : Fin (r+1)) := ∑ i,z j i
  let T (j : Fin r) := oyGaussianTransition (u j.succ-u j.castSucc) (z j.castSucc) (z j.succ)
  let E := -v*Z 0-(m:ℝ)*v^2*u 0/2
  let B := -v*(Z (Fin.last r)-Z 0)-(m:ℝ)*v^2*(u (Fin.last r)-u 0)/2
  let O := -v*((m:ℝ)*x-Z (Fin.last r))-(m:ℝ)*v^2*(t-u (Fin.last r))/2
  let D := -(m:ℝ)*v*x-(m:ℝ)*v^2*t/2
  have ht : 0 < t := h₀.trans_le ((hu.monotone (Fin.zero_le _)).trans hT.le)
  have hStrict : (∀ j, StrictMono (fun i ↦ z j i+v*u j)) ↔ ∀ j, StrictMono (z j) :=
    ⟨fun h j _ _ hij ↦ lt_of_add_lt_add_right (h j hij),
      fun h j _ _ hij ↦ add_lt_add_left (h j hij) _⟩
  unfold oyGaussianCylinderDensity
  by_cases hz : ∀ j, StrictMono (z j)
  · rw [ite_eq_left (hStrict.mpr hz),ite_eq_left hz,oyGaussianEntranceDensity_shear h₀ v,
      oyGaussianConsecutiveNormalizer_shear m ht v x]
    have hTprod : (∏ j : Fin r, oyGaussianTransition (u j.succ-u j.castSucc)
        (fun i ↦ z j.castSucc i+v*u j.castSucc) (fun i ↦ z j.succ i+v*u j.succ)) = exp B*∏ j,T j := by
      simp_rw [fun j : Fin r ↦ oyGaussianTransition_shear (hu j.castSucc_lt_succ) v (z j.castSucc) (z j.succ)]
      rw [Finset.prod_mul_distrib,← exp_sum]
      congr 2
      change (∑ j : Fin r, (-v*(Z j.succ-Z j.castSucc)-(m:ℝ)*v^2*(u j.succ-u j.castSucc)/2)) = B
      simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_div]
      have hZ := sum_adjacent_sub Z
      have hU := sum_adjacent_sub u
      unfold B
      simp only [Finset.sum_sub_distrib] at hZ hU
      rw [hZ,hU]
    have hExit : (fun i : Fin m ↦ x+v*t-(z (Fin.last r) i.rev+v*u (Fin.last r))) =
        (fun i ↦ (x-z (Fin.last r) i.rev)+v*(t-u (Fin.last r))) := by funext; ring
    have hSum : (∑ i : Fin m,(x-z (Fin.last r) i.rev)) = (m:ℝ)*x-Z (Fin.last r) := by
      rw [Finset.sum_sub_distrib,Fin.sum_const, nsmul_eq_mul]
      have h := Fintype.sum_equiv (Fin.revPerm (n := m)) (fun i ↦ z (Fin.last r) i.rev) (z (Fin.last r))
        (fun _ ↦ rfl)
      rw [h]
    rw [hTprod,hExit,oyGaussianEntranceDensity_shear (sub_pos.mpr hT) v,hSum]
    change (exp E*oyGaussianEntranceDensity (u 0) (z 0))*(exp B*∏ j,T j)*
      (exp O*oyGaussianEntranceDensity (t-u (Fin.last r)) (fun i ↦ x-z (Fin.last r) i.rev)) /
        (exp D*oyGaussianConsecutiveNormalizer m t x) = _
    have hFactor : exp E*exp B*exp O = exp D := by
      rw [← exp_add,← exp_add]
      congr 1
      unfold E B O D
      ring
    have hMul (p q w : ℝ) : (exp E*p)*(exp B*q)*(exp O*w) = exp D*(p*q*w) := by
      rw [← hFactor]
      ring
    rw [hMul,mul_div_mul_left _ _ (exp_pos D).ne']
  · rw [ite_eq_right (fun h ↦ hz (hStrict.mp h)),ite_eq_right hz]

/-- The same shear transports a pinned bridge occupation query. The physical
coordinate is the negative of the centered particle coordinate. -/
theorem oyGaussianBridgeStripOccupation_shear (m : ℕ) {r : ℕ}
    (u : Fin (r+1) → ℝ) (hu : StrictMono u) (h₀ : 0 < u 0) {t : ℝ} (hT : u (Fin.last r) < t)
    (v x : ℝ) (z : Fin (r+1) → ℝ) :
    oyGaussianBridgeStripOccupation m u t (x+v*t) (fun j ↦ z j-v*u j) =
      oyGaussianBridgeStripOccupation m u t x z := by
  unfold oyGaussianBridgeStripOccupation
  apply Finset.sum_congr rfl
  intro i _
  let W : Fin (r+1) → Fin m → ℝ := fun j _ ↦ v*u j
  let Q (p : Fin (r+1) → Fin m → ℝ) :=
    oyGaussianCylinderDensity u t (x+v*t) (oyInsertCutCoordinates i (fun j ↦ -(z j-v*u j)) p)
  have hQ : Measurable Q := measurable_oyGaussianCylinderDensity_comp measurable_const
    (continuous_oyInsertCutCoordinates i _).measurable
  have hMap := measurePreserving_add_right (volume : Measure (Fin (r+1) → Fin m → ℝ)) W
  have hEq (p : Fin (r+1) → Fin m → ℝ) :
      oyInsertCutCoordinates i (fun j ↦ -(z j-v*u j)) (p+W) =
        fun j l ↦ oyInsertCutCoordinates i (fun j ↦ -z j) p j l+v*u j := by
    funext j l
    refine Fin.succAboveCases (i := i j) ?_ (fun l ↦ ?_) l
    · simp only [oyInsertCutCoordinates,Fin.insertNth_apply_same]
      ring
    · simp only [oyInsertCutCoordinates,Fin.insertNth_apply_succAbove,Pi.add_apply,W]
  have hInt : (∫ p,Q (p+W)) = ∫ p,Q p := by
    rw [← integral_map hMap.measurable.aemeasurable hQ.aestronglyMeasurable,hMap.map_eq]
  change (∫ p,Q p) = _
  rw [← hInt]
  apply integral_congr_ae
  exact ae_of_all _ fun p ↦ by
    change oyGaussianCylinderDensity u t (x+v*t)
      (oyInsertCutCoordinates i (fun j ↦ -(z j-v*u j)) (p+W)) = _
    rw [hEq,oyGaussianCylinderDensity_shear u hu h₀ hT v x]

end HalfSpaceKPZ.Polymer
