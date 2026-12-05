module

public import HalfSpaceKPZ.Polymer.BarraquandWangVirtualLeftProduct

/-! # Square-integrability of the Baxter-smoothed trapezoid left boundary -/

noncomputable section

public section

open Finset MeasureTheory Real

set_option maxHeartbeats 550000

namespace HalfSpaceKPZ.Polymer

private def bwVirtualLeftBoundCoefficient {n : ℕ} (c : Fin (n+1) → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc (fun i : Fin n ↦ c i.succ) 1

private def bwVirtualLeftBoundScale {n : ℕ} (p : ℝ) (i : Fin (n+1)) : ℝ :=
  if i.val = 0 then sqrt (p/2) else 1

private def bwVirtualLeftBoundConstant {n : ℕ} (p : ℝ) (c : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  (if i.val = 0 then -(c i-1)*log (1/2) else (c i-1)*log p) - (p-1)*log p

private theorem bwVirtualLeft_sqrt_exp (r : ℝ) : sqrt (exp r) = exp (r/2) := by
  calc
    sqrt (exp r) = sqrt (exp (r/2)^2) := by
      rw [pow_two,← exp_add,show r/2+r/2 = r by ring]
    _ = _ := by rw [sqrt_sq_eq_abs,abs_of_pos (exp_pos _)]

private theorem bwVirtualLeft_sqrt_eq {n : ℕ} {p : ℝ} (hp : 0 < p)
    (z : GRSKAnchorDiag (n+1)) (i : Fin (n+1)) :
    sqrt (bwVirtualLeftA p z i*bwVirtualLeftB p z i) =
      bwVirtualLeftBoundScale p i * exp (whittakerLeftSoftGap z i) := by
  unfold bwVirtualLeftA bwVirtualLeftB bwVirtualLeftBoundScale whittakerLeftSoftGap
  split_ifs
  · rw [show (1/2:ℝ)*(p*exp (-z i)) = (p/2)*exp (-z i) by ring,
      sqrt_mul (by positivity),bwVirtualLeft_sqrt_exp]
  · have he : exp (z (previousIndex i))/p*(p*exp (-z i)) =
        exp (z (previousIndex i)-z i) := by
      rw [exp_sub,exp_neg,div_eq_mul_inv]
      field_simp
    rw [he,bwVirtualLeft_sqrt_exp,one_mul]

private theorem bwVirtualLeft_log_eq {n : ℕ} {p : ℝ} (hp : 0 < p)
    (c : Fin (n+1) → ℝ) (z : GRSKAnchorDiag (n+1)) (i : Fin (n+1)) :
    -(c i-1)*log (bwVirtualLeftA p z i)-(p-1)*log (bwVirtualLeftB p z i)-p*z i =
      bwVirtualLeftBoundConstant p c i - z i -
        (if i.val = 0 then 0 else (c i-1)*z (previousIndex i)) := by
  unfold bwVirtualLeftA bwVirtualLeftB bwVirtualLeftBoundConstant
  rw [log_mul hp.ne' (exp_ne_zero _),log_exp]
  split_ifs
  · ring
  · rw [log_div (exp_ne_zero _) hp.ne',log_exp]
    ring

private theorem sum_bwVirtualLeftBoundCoefficient {n : ℕ} (c : Fin (n+1) → ℝ)
    (z : GRSKAnchorDiag (n+1)) :
    (∑ i, bwVirtualLeftBoundCoefficient c i*z i) =
      (∑ i, z i) + (∑ i, if i.val = 0 then 0 else (c i-1)*z (previousIndex i)) := by
  have hC : (∑ i : Fin (n+1), bwVirtualLeftBoundCoefficient c i*z i) =
      (∑ i : Fin n, c i.succ*z i.castSucc) + z (Fin.last n) := by
    simpa only [bwVirtualLeftBoundCoefficient,Fin.snoc_castSucc,Fin.snoc_last,one_mul] using
      Fin.sum_univ_castSucc (fun i : Fin (n+1) ↦ bwVirtualLeftBoundCoefficient c i*z i)
  rw [hC,Fin.sum_univ_castSucc z,
    Fin.sum_univ_succ (fun i : Fin (n+1) ↦ if i.val = 0 then 0 else (c i-1)*z (previousIndex i))]
  simp only [Fin.val_zero,ite_true,zero_add,Fin.val_succ,
    Nat.succ_ne_zero,ite_false,show ∀ i : Fin n, previousIndex i.succ = i.castSucc from fun i ↦ Fin.ext rfl]
  simp_rw [sub_mul,sum_sub_distrib]
  ring_nf

private theorem exponent_bwVirtualLeftBound_eq {n : ℕ} {p : ℝ} (hp : 0 < p)
    (c : Fin (n+1) → ℝ) (z : GRSKAnchorDiag (n+1)) :
    -p*(∑ i, z i) + (∑ i, (-(c i-1)*log (bwVirtualLeftA p z i)-(p-1)*log (bwVirtualLeftB p z i)-
      sqrt (bwVirtualLeftA p z i*bwVirtualLeftB p z i))) =
      (∑ i, bwVirtualLeftBoundConstant p c i) -
        (∑ i, bwVirtualLeftBoundCoefficient c i*z i) -
        (∑ i, bwVirtualLeftBoundScale p i * exp (whittakerLeftSoftGap z i)) := by
  rw [mul_sum,← sum_add_distrib]
  have he (i : Fin (n+1)) :
      -p*z i + (-(c i-1)*log (bwVirtualLeftA p z i)-(p-1)*log (bwVirtualLeftB p z i)-
         sqrt (bwVirtualLeftA p z i*bwVirtualLeftB p z i)) =
        bwVirtualLeftBoundConstant p c i - z i -
          (if i.val = 0 then 0 else (c i-1)*z (previousIndex i)) -
          bwVirtualLeftBoundScale p i * exp (whittakerLeftSoftGap z i) := by
    rw [← bwVirtualLeft_log_eq hp c z i,bwVirtualLeft_sqrt_eq hp]
    ring
  simp_rw [he,sum_sub_distrib]
  rw [sum_bwVirtualLeftBoundCoefficient]
  ring

/-- The explicitly factorized virtual left convolution has a square-integrable
envelope for all positive parameters exceeding one. -/
theorem memLp_bwBaxterSmoothLeft_bare {n : ℕ} {p : ℝ} (hp : 1 < p)
    (c : Fin (n+1) → ℝ) (hc : ∀ i, 1 < c i) :
    MemLp (bwBaxterSmoothLeft p (bwBareLeftProfile c)) 2 volume := by
  let X := GRSKAnchorDiag (n+1)
  have hp0 : 0 < p := by linarith
  obtain ⟨C,hC,hB⟩ : ∃ C : Fin (n+1) → ℝ, (∀ i, 0 < C i) ∧
      ∀ (i : Fin (n+1)) (z : X),
        (∫ u, bwVirtualLeftScalar p c z i u) ≤
          C i*exp (-(c i-1)*log (bwVirtualLeftA p z i)-(p-1)*log (bwVirtualLeftB p z i)-
            sqrt (bwVirtualLeftA p z i*bwVirtualLeftB p z i)) := by
    have hs (i : Fin (n+1)) : 0 < c i-1 := by linarith [hc i]
    have ht : 0 < p-1 := by linarith
    choose C hC hC' using fun i : Fin (n+1) ↦ integral_whittakerLeftTwoEdge_le (hs i) ht
    refine ⟨C,hC,fun i z ↦ ?_⟩
    simpa only [bwVirtualLeftScalar,sub_sub_sub_cancel_right] using
      (hC' i (bwVirtualLeftA_pos hp0 z i) (bwVirtualLeftB_pos hp0 z i)).2
  let K := bwVirtualLeftGamma n p*(∏ i, C i)*exp (∑ i, bwVirtualLeftBoundConstant p c i)
  have hK : 0 < K := by
    exact mul_pos (mul_pos (bwVirtualLeftGamma_pos n hp0) (prod_pos fun i _ ↦ hC i)) (exp_pos _)
  have hCoeff (i : Fin (n+1)) : 0 < bwVirtualLeftBoundCoefficient c i := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [bwVirtualLeftBoundCoefficient]
    · simpa only [bwVirtualLeftBoundCoefficient,Fin.snoc_castSucc] using zero_lt_one.trans (hc j.succ)
  have hScale (i : Fin (n+1)) : 0 < bwVirtualLeftBoundScale p i := by
    unfold bwVirtualLeftBoundScale
    split_ifs <;> positivity
  have hMem := (memLp_whittakerLeftSoftEnvelope _ _ hCoeff hScale).const_mul K
  refine hMem.mono' (measurable_bwBaxterSmoothLeft p (by
    unfold bwBareLeftProfile
    exact Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp
      ((by fun_prop : Measurable (fun x : X ↦ -1/(2*exp (x 0)))).sub
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_mul _))))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [(bwBaxterSmoothLeft_bare_product hp c hc z).2,Complex.norm_real,Real.norm_of_nonneg]
  swap
  · exact mul_nonneg (bwVirtualLeftPrefactor_pos hp0 z).le (prod_nonneg fun _ _ ↦
      integral_nonneg fun _ ↦ exp_nonneg _)
  change bwVirtualLeftPrefactor p z * (∏ i, ∫ u, bwVirtualLeftScalar p c z i u) ≤
    K*whittakerLeftSoftEnvelope (bwVirtualLeftBoundCoefficient c) (bwVirtualLeftBoundScale p) z
  calc
    _ ≤ bwVirtualLeftPrefactor p z *
        (∏ i, C i*exp (-(c i-1)*log (bwVirtualLeftA p z i)-(p-1)*log (bwVirtualLeftB p z i)-
          sqrt (bwVirtualLeftA p z i*bwVirtualLeftB p z i))) := by
      apply mul_le_mul_of_nonneg_left _ (bwVirtualLeftPrefactor_pos hp0 z).le
      exact Finset.prod_le_prod₀ (fun i _ ↦ integral_nonneg fun _ ↦ exp_nonneg _)
        (fun i _ ↦ hB i z)
    _ = _ := by
      unfold bwVirtualLeftPrefactor K whittakerLeftSoftEnvelope
      rw [prod_mul_distrib,← Real.exp_sum]
      calc
        _ = (bwVirtualLeftGamma n p*(∏ i, C i)) *
            (exp (-p*∑ i, z i)*exp (∑ i, (-(c i-1)*log (bwVirtualLeftA p z i)-
             (p-1)*log (bwVirtualLeftB p z i)-sqrt (bwVirtualLeftA p z i*bwVirtualLeftB p z i)))) := by ring
        _ = _ := by
          rw [← exp_add,exponent_bwVirtualLeftBound_eq hp0]
          have he : (∑ i, bwVirtualLeftBoundConstant p c i) -
              (∑ i, bwVirtualLeftBoundCoefficient c i*z i) -
              (∑ i, bwVirtualLeftBoundScale p i*exp (whittakerLeftSoftGap z i)) =
            (∑ i, bwVirtualLeftBoundConstant p c i) +
              (-(∑ i, bwVirtualLeftBoundCoefficient c i*z i) -
                (∑ i, bwVirtualLeftBoundScale p i*exp (whittakerLeftSoftGap z i))) := by ring
          rw [he,exp_add]
          ring

theorem memLp_bwBaxterSmoothLeft_trapezoid {n : ℕ} {p θ α ρ : ℝ} (hp : 1 < p)
    (h : 1+|α| < ρ+θ) :
    MemLp (bwBaxterSmoothLeft (n := n) p (bwTrapezoidLeftProfile θ α ρ)) 2 volume := by
  have he : bwTrapezoidLeftProfile (n := n) θ α ρ =
      bwBareLeftProfile (bwTrapezoidLeftCoefficient θ α ρ) :=
    funext (bwTrapezoidLeftProfile_eq_bare θ α ρ)
  rw [he]
  exact memLp_bwBaxterSmoothLeft_bare hp _ (one_lt_bwTrapezoidLeftCoefficient h)

end HalfSpaceKPZ.Polymer
