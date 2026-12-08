import AggarwalHuang.DysonGaussianBottomTail

/-!
# Dyson bottom tails under linear initial separation
-/

namespace AggarwalHuang

open MeasureTheory Set SixVertexJams.Dyson
open scoped ENNReal

noncomputable section

/-- A lower-tail threshold in physical time for a linear lower bound
on heights above the bottom initial particle. -/
def dysonLinearBottomError (n : ℕ) (a M τ t : ℝ) : ℝ :=
  1000000*(τ/a*(1+Real.log (1+a^2*(n:ℝ)/τ))+
    Real.sqrt (τ*(M/a+2))+Real.sqrt τ*t)

theorem dysonLinearBottomError_pos (n : ℕ) {a M τ t : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hτ : 0 < τ) (ht : 0 ≤ t) :
    0 < dysonLinearBottomError n a M τ t := by
  have hLog : 0 ≤ Real.log (1+a^2*(n:ℝ)/τ) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  unfold dysonLinearBottomError
  positivity

private theorem dysonLinearBottomError_small (n : ℕ) {a M τ t : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hτ : 0 < τ) (ht : 0 ≤ t) :
    let η := dysonLinearBottomError n a M τ t
    let S := (M/a+2)/η + a⁻¹*Real.log (1+a*(n:ℝ)/η)
    Real.sqrt τ*(20*(4*Real.sqrt (S/η)+2*t/η)) < 1 := by
  intro η S
  let A := τ/a
  let H := Real.log (1+a^2*(n:ℝ)/τ)
  let P := Real.sqrt (τ*(M/a+2))
  let Q := Real.sqrt τ*t
  have hη := dysonLinearBottomError_pos n ha hM hτ ht
  have hA : 0 < A := div_pos hτ ha
  have hH : 0 ≤ H := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hQ : 0 ≤ Q := mul_nonneg (Real.sqrt_nonneg _) ht
  have hMain : η = 1000000*(A*(1+H)+P+Q) := rfl
  have hAx : A ≤ A*(1+H) := by nlinarith only [mul_nonneg hA.le hH]
  have hAH : A*H ≤ A*(1+H) := by nlinarith only [hA]
  have hAxη : A ≤ η := by nlinarith only [hMain,hAx,hA,hP,hQ]
  have hAHη : A*H ≤ η/1000000 := by linarith only [hMain,hAH,hP,hQ]
  have hPη : P ≤ η/1000000 := by
    have ha' : 0 ≤ A*(1+H) := by positivity
    linarith only [hMain,ha',hQ]
  have hQη : Q ≤ η/1000000 := by
    have ha' : 0 ≤ A*(1+H) := by positivity
    linarith only [hMain,ha',hP]
  have hLog : Real.log (1+a*(n:ℝ)/η) ≤ H := by
    apply Real.log_le_log (by positivity)
    have hDiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ a*(n:ℝ)) hA hAxη
    have hEq : a*(n:ℝ)/A = a^2*(n:ℝ)/τ := by
      dsimp only [A]
      field_simp
    rw [hEq] at hDiv
    exact add_le_add_right hDiv 1
  have hPr : (P/η)^2 ≤ (1/1000000:ℝ)^2 := by
    apply pow_le_pow_left₀ (div_nonneg hP hη.le)
    exact (div_le_iff₀ hη).mpr (hPη.trans_eq (by ring))
  have hQr : Q/η ≤ (1/1000000:ℝ) :=
    (div_le_iff₀ hη).mpr (hQη.trans_eq (by ring))
  have hLr : A*Real.log (1+a*(n:ℝ)/η)/η ≤ (1/1000000:ℝ) := by
    apply (div_le_iff₀ hη).mpr
    exact (mul_le_mul_of_nonneg_left hLog hA.le).trans (hAHη.trans_eq (by ring))
  have hP₂ : P^2 = τ*(M/a+2) := Real.sq_sqrt (by positivity)
  have hSS : τ*(S/η) = (P/η)^2+A*Real.log (1+a*(n:ℝ)/η)/η := by
    dsimp only [S,A]
    rw [div_pow,hP₂]
    simp only [div_eq_mul_inv,add_mul,mul_inv_rev,pow_succ,pow_zero,one_mul]
    ring
  have hS₀ : 0 ≤ S/η := by
    have hL₀ : 0 ≤ Real.log (1+a*(n:ℝ)/η) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    dsimp only [S]
    positivity
  have hR : Real.sqrt (τ*(S/η)) ≤ 1/160 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · rw [hSS]
      have h := add_le_add hPr hLr
      norm_num at h ⊢
      linarith only [h]
  rw [Real.sqrt_mul hτ.le] at hR
  have hE : Real.sqrt τ*(20*(4*Real.sqrt (S/η)+2*t/η)) =
      80*(Real.sqrt τ*Real.sqrt (S/η))+40*(Q/η) := by dsimp only [Q]; ring
  rw [hE]
  linarith only [hR,hQr]

/-- Explicit version of the linear-separation bottom estimate used in
Lemma 4.25. A gap estimate relative to the bottom particle suffices. -/
theorem dysonMotionMeasure_bottom_le_of_linear_separation {n : ℕ}
    (x : closedChamber (n+1)) {a M τ t : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hτ : 0 < τ) (ht : 0 ≤ t)
    (hGap : ∀ i : Fin (n+1), a*(i.val:ℝ)-M ≤ x.val i-x.val 0) :
    dysonMotionMeasure τ x {v | v 0 ≤ x.val 0-dysonLinearBottomError (n+1) a M τ t} ≤
      ENNReal.ofReal (4*((n+1:ℕ):ℝ)^2*Real.exp (-t^2)) := by
  let η := dysonLinearBottomError (n+1) a M τ t
  have hη := dysonLinearBottomError_pos (n+1) ha hM hτ ht
  let X := shiftDysonChamber (-x.val 0) x
  have hX (i : Fin (n+1)) : X.val i = x.val i-x.val 0 := sub_eq_add_neg _ _ |>.symm
  have hX₀ (i : Fin (n+1)) : 0 ≤ X.val i := by
    rw [hX]
    exact sub_nonneg.mpr (x.property (Fin.zero_le _))
  have hGap' (i : Fin (n+1)) : a*(i.val:ℝ)-M ≤ X.val i := by rw [hX]; exact hGap i
  let S := (M/a+2)/η+a⁻¹*Real.log (1+a*((n+1:ℕ):ℝ)/η)
  let r (i : ℕ) := if h : i < n+1 then X.val ⟨i,h⟩ else 0
  have hr₀ (i : ℕ) (hi : i < n+1) : 0 ≤ r i := by simpa only [r,dif_pos hi] using hX₀ ⟨i,hi⟩
  have hr (i : ℕ) (hi : i < n+1) : a*(i:ℝ)-M ≤ r i := by
    simpa only [r,dif_pos hi] using hGap' ⟨i,hi⟩
  have hSum : (∑ i, (η+X.val i)⁻¹) ≤ S := by
    refine le_trans ?_ (reciprocal_sum_of_linear_height_bound (n+1) r ha hη hM hr₀ hr)
    apply le_of_eq
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => (η+r i)⁻¹)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [r,dif_pos i.isLt,Fin.eta]
  let F : Set (Fin (n+1) → ℝ) := {v | v 0 ≤ -η}
  have hF : MeasurableSet F := measurableSet_le (measurable_pi_apply _) measurable_const
  have hS : shiftDysonCoordinates (-x.val 0) ⁻¹' F = {v | v 0 ≤ x.val 0-η} := by
    ext v
    change v 0+(-x.val 0) ≤ -η ↔ v 0 ≤ x.val 0-η
    rw [← sub_eq_add_neg,sub_le_iff_le_add,sub_eq_add_neg,add_comm (-η)]
  rw [← hS,← Measure.map_apply (continuous_shiftDysonCoordinates _).measurable hF,
    dysonMotionMeasure_map_shift hτ]
  exact dysonMotionMeasure_bottom_le_of_reciprocal_sum X hτ hη ht hX₀ hSum
    (dysonLinearBottomError_small (n+1) ha hM hτ ht)

end
end AggarwalHuang
