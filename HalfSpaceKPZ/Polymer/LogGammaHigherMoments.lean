module

public import HalfSpaceKPZ.Polymer.LogGammaMoments
public import HalfSpaceKPZ.Polymer.RobinLogGammaWeights

/-! # Higher moments of the centered log-gamma weights -/

public section

open Filter MeasureTheory Real

namespace HalfSpaceKPZ.Polymer

private noncomputable def centeredMoment (m : ℝ) (n k : ℕ) : ℝ :=
  ∫ x, x^k * (m*x-1)^n ∂inverseGammaMeasure (m+1)

private theorem integrable_centeredPower {m : ℝ} (n k : ℕ) (hm : (n:ℝ)+k ≤ m) :
    Integrable (fun x : ℝ ↦ x^k*(m*x-1)^n) (inverseGammaMeasure (m+1)) := by
  induction n generalizing k with
  | zero =>
    simpa only [pow_zero,mul_one] using
      (integrable_inverseGamma_natPow (n := k) (by simp only [Nat.cast_zero,zero_add] at hm; linarith [Nat.cast_nonneg (α := ℝ) k])
        (by simp only [Nat.cast_zero,zero_add] at hm; linarith))
  | succ n ih =>
    have h₁ : (n:ℝ)+(k+1:ℕ) ≤ m := by push_cast at hm ⊢; linarith
    have h₂ : (n:ℝ)+k ≤ m := by push_cast at hm; linarith
    convert ((ih (k+1) h₁).const_mul m).sub (ih k h₂) using 1
    funext x
    simp only [Pi.sub_apply,pow_succ _ n,pow_succ x k]
    ring

private theorem centeredMoment_succ {m : ℝ} (n k : ℕ) (hm : (n:ℝ)+k+1 ≤ m) :
    centeredMoment m (n+1) k = m*centeredMoment m n (k+1)-centeredMoment m n k := by
  have h₁ : (n:ℝ)+(k+1:ℕ) ≤ m := by push_cast; linarith
  have h₂ : (n:ℝ)+k ≤ m := by linarith
  unfold centeredMoment
  simp_rw [show ∀ x : ℝ, x^k*(m*x-1)^(n+1) = m*(x^(k+1)*(m*x-1)^n)-x^k*(m*x-1)^n by
    intro x; rw [pow_succ,pow_succ x]; ring]
  rw [integral_sub ((integrable_centeredPower n (k+1) h₁).const_mul m)
    (integrable_centeredPower n k h₂),integral_const_mul]

private theorem centeredMoment_zero {m : ℝ} (k : ℕ) (hm : (k:ℝ)+1 ≤ m) :
    centeredMoment m 0 k = (m-k)*centeredMoment m 0 (k+1) := by
  unfold centeredMoment
  simp only [pow_zero,mul_one]
  rw [integral_inverseGamma_natPow_succ (show (↑(k+1):ℝ) < m+1 by push_cast; linarith)]
  have h : m+1-(↑(k+1):ℝ) = m-k := by push_cast; ring
  rw [h,mul_div_cancel₀ _ (show m-k ≠ 0 by linarith)]

-- The inverse-gamma integration-by-parts identity follows from the raw
-- moment formula by induction on the centered power.
private theorem centeredMoment_recurrence {m : ℝ} (n k : ℕ) (hm : (n:ℝ)+k+1 ≤ m) :
    centeredMoment m (n+1) k =
      k*centeredMoment m n (k+1)+n*m*centeredMoment m (n-1) (k+2) := by
  induction n generalizing k with
  | zero =>
    rw [centeredMoment_succ 0 k (by simpa using hm),centeredMoment_zero k (by simpa using hm)]
    push_cast
    ring
  | succ n ih =>
    have hn : (n:ℝ)+k+2 ≤ m := by push_cast at hm; linarith
    rw [centeredMoment_succ (n+1) k hm]
    nth_rw 1 [ih (k+1) (by push_cast; linarith)]
    rw [ih k (by linarith)]
    have hAux : (n:ℝ)*(m*centeredMoment m (n-1) (k+1+2)-centeredMoment m (n-1) (k+2)) =
        (n:ℝ)*centeredMoment m n (k+2) := by
      cases n with
      | zero => simp
      | succ l =>
        simp only [Nat.add_sub_cancel]
        rw [show k+1+2 = k+2+1 by omega,← centeredMoment_succ l (k+2) (by push_cast at hn ⊢; linarith)]
    rw [show (n+1-1:ℕ) = n from Nat.add_sub_cancel _ _]
    push_cast
    rw [centeredMoment_succ (m := m) n (k+1) (by push_cast; linarith)]
    linear_combination m*hAux

private noncomputable def standardizedMoment (m : ℝ) (n : ℕ) : ℝ :=
  (sqrt m)^n * centeredMoment m n 0

private theorem standardizedMoment_recurrence {m : ℝ} (n : ℕ) (hm : (n:ℝ)+2 ≤ m) :
    (m-(n+1))*standardizedMoment m (n+2) =
      (n+1)*(2*sqrt m*standardizedMoment m (n+1)+m*standardizedMoment m n) := by
  have h₁ := centeredMoment_succ (m := m) (n+1) 0 (by push_cast; linarith)
  have h₂ := centeredMoment_succ (m := m) n 0 (by simp; linarith)
  have h₃ := centeredMoment_succ (m := m) n 1 (by norm_num; linarith)
  have h₄ := centeredMoment_recurrence (m := m) (n+1) 0 (by push_cast; linarith)
  push_cast at h₄
  simp only [zero_mul,zero_add] at h₄
  have hRaw : (m-(n+1))*centeredMoment m (n+2) 0 =
      (n+1)*(2*centeredMoment m (n+1) 0+centeredMoment m n 0) := by
    linear_combination m*h₄-(n+1)*(h₁+m*h₃+h₂)
  have hm₀ : 0 ≤ m := (by positivity : 0 ≤ (n:ℝ)+2).trans hm
  unfold standardizedMoment
  rw [pow_add _ n 2,sq_sqrt hm₀,pow_succ _ n]
  linear_combination ((sqrt m)^n*m)*hRaw-
    (2*(n+1)*(sqrt m)^n*centeredMoment m (n+1) 0)*sq_sqrt hm₀

private noncomputable def logGammaMomentBound : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n+2 => 2*(n+1)*(2*logGammaMomentBound (n+1)+logGammaMomentBound n)

private theorem logGammaMomentBound_nonneg (n : ℕ) : 0 ≤ logGammaMomentBound n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [logGammaMomentBound]
  | one => norm_num [logGammaMomentBound]
  | more n h₀ h₁ => rw [logGammaMomentBound]; positivity

private theorem abs_standardizedMoment_le (n : ℕ) :
    ∀ m : ℝ, 2*((n:ℝ)+1) ≤ m → |standardizedMoment m n| ≤ logGammaMomentBound n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro m hm
    have := isProbabilityMeasure_inverseGammaMeasure (shape := m+1) (by linarith)
    simp [standardizedMoment,centeredMoment,logGammaMomentBound]
  | one =>
    intro m hm
    have := isProbabilityMeasure_inverseGammaMeasure (shape := m+1) (by linarith)
    have he : centeredMoment m 1 0 = 0 := by
      unfold centeredMoment
      simp only [pow_zero,one_mul,pow_one]
      rw [integral_sub ((integrable_inverseGamma_natPow (n := 1) (by linarith : 0 < m+1)
        (by linarith : ((1:ℕ):ℝ) < m+1)).const_mul m |>.congr (ae_of_all _ fun x ↦ by simp))
        (integrable_const _),integral_const_mul,integral_inverseGamma_id (by linarith)]
      simp [ne_of_gt (show 0 < m by linarith)]
    simp [standardizedMoment,he,logGammaMomentBound]
  | more n ih₀ ih₁ =>
    intro m hm
    push_cast at hm
    have h₀ := ih₀ m (by linarith)
    have h₁ := ih₁ m (by push_cast; linarith)
    have hden : 0 < m-(n+1) := by linarith
    have hm₀ : 0 < m := by linarith
    have hs : sqrt m ≤ m := (sqrt_le_left hm₀.le).mpr (by nlinarith only [mul_nonneg hm₀.le (show 0 ≤ m-1 by linarith)])
    have hEq := congrArg abs (standardizedMoment_recurrence (m := m) n (by linarith))
    rw [abs_mul,abs_of_pos hden,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)] at hEq
    have h := (abs_add_le (2*sqrt m*standardizedMoment m (n+1)) (m*standardizedMoment m n))
    rw [abs_mul (2*sqrt m),abs_mul m,abs_of_nonneg (by positivity : 0 ≤ 2*sqrt m),abs_of_pos hm₀] at h
    have hScaled : (m-(n+1))*|standardizedMoment m (n+2)| ≤
        (n+1)*(2*m*logGammaMomentBound (n+1)+m*logGammaMomentBound n) := by
      rw [hEq]
      apply mul_le_mul_of_nonneg_left (h.trans _) (by positivity)
      exact add_le_add (mul_le_mul (by linarith only [hs]) h₁ (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left h₀ hm₀.le)
    apply (mul_le_mul_iff_of_pos_left (show 0 < m/2 by positivity)).mp
    calc
      _ ≤ (m-(n+1))*|standardizedMoment m (n+2)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ _ := hScaled
      _ = _ := by rw [logGammaMomentBound]; ring

/-- Every fixed even moment of the centered, variance-scale inverse-gamma
weight is bounded uniformly as the shape increases. -/
theorem standardizedBulkWeight_even_moment_uniform (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ, 2*((2*p:ℕ)+1:ℕ) ≤ m →
      Integrable (fun w ↦ |standardizedBulkWeight m w|^(2*p)) (inverseGammaMeasure (m+1)) ∧
      (∫ w, |standardizedBulkWeight m w|^(2*p) ∂inverseGammaMeasure (m+1)) ≤ C := by
  refine ⟨logGammaMomentBound (2*p),logGammaMomentBound_nonneg _,fun m hm ↦ ?_⟩
  have he : ∀ w : ℝ, |standardizedBulkWeight m w|^(2*p) =
      (sqrt m)^(2*p)*(m*w-1)^(2*p) := by
    intro w
    rw [pow_mul,sq_abs,← pow_mul,standardizedBulkWeight,mul_pow]
  have hi := (integrable_centeredPower (m := m) (2*p) 0 (by push_cast at hm ⊢; linarith)).const_mul
    ((sqrt m)^(2*p))
  simp only [pow_zero,one_mul] at hi
  constructor
  · simp_rw [he]
    exact hi
  · simp_rw [he]
    rw [integral_const_mul]
    simpa only [standardizedMoment,centeredMoment,pow_zero,one_mul] using
      (le_abs_self _).trans (abs_standardizedMoment_le (2*p) m (by push_cast at hm ⊢; linarith))

/-- Every fixed even moment at the diffusive normalization is bounded
uniformly over both bulk and boundary sites. -/
theorem robinMeanOneWeight_even_moment_uniform (p : ℕ) (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ v : Site,
      let μ := environmentLaw (latticeTheta N)
      let m := robinSiteShape N α v-1
      Integrable (fun ω ↦ |sqrt m*(robinMeanOneWeight N α v ω-1)|^(2*p)) μ ∧
        (∫ ω, |sqrt m*(robinMeanOneWeight N α v ω-1)|^(2*p) ∂μ) ≤ C := by
  obtain ⟨C,hC,hCmom⟩ := standardizedBulkWeight_even_moment_uniform p
  refine ⟨C,hC,?_⟩
  have hN := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hN.eventually_ge_atTop (2*((2*p+1:ℕ):ℝ)+|α-1/2|)] with N hN
  intro v μ m
  change 2*((2*p+1:ℕ):ℝ)+|α-1/2| ≤ sqrt (N:ℝ) at hN
  have hα : 0 < latticeTheta N+α := by
    unfold latticeTheta
    linarith only [hN,neg_abs_le (α-1/2),show 0 ≤ ((2*p+1:ℕ):ℝ) by positivity]
  have hθ : 0 < latticeTheta N := by unfold latticeTheta; positivity
  have hM : 2*((2*p+1:ℕ):ℝ) ≤ m := by
    unfold m robinSiteShape
    split <;> unfold latticeTheta
    · linarith only [hN,neg_abs_le (α-1/2)]
    · linarith only [hN,abs_nonneg (α-1/2),sqrt_nonneg (N:ℝ)]
  have hEq : m+1 = robinSiteShape N α v := sub_add_cancel _ _
  have hMap : μ.map (robinRawWeight N α v) = inverseGammaMeasure (m+1) := by
    rw [hEq]
    exact map_robinRawWeight hθ hα v
  let F (x : ℝ) := |standardizedBulkWeight m x|^(2*p)
  have mF : Measurable F := by unfold F standardizedBulkWeight; fun_prop
  have hRaw : AEMeasurable (robinRawWeight N α v) μ :=
    (measurable_robinRawWeight N α v).aemeasurable
  obtain ⟨hi,hInt⟩ := hCmom m hM
  change Integrable F (inverseGammaMeasure (m+1)) at hi
  change (∫ x, F x ∂inverseGammaMeasure (m+1)) ≤ C at hInt
  rw [← hMap] at hi hInt
  change Integrable (F ∘ robinRawWeight N α v) μ ∧
    (∫ ω, F (robinRawWeight N α v ω) ∂μ) ≤ C
  exact ⟨(integrable_map_measure mF.aestronglyMeasurable hRaw).mp hi,
    (integral_map hRaw mF.aestronglyMeasurable).symm.trans_le hInt⟩

end HalfSpaceKPZ.Polymer
