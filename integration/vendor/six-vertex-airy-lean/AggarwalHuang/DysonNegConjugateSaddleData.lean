import AggarwalHuang.DysonNegConjugatePhase
import AggarwalHuang.DysonGeneralSaddleLinearization
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Mass, Hessian, observation and quarter-band data under upper source reflection -/
namespace AggarwalHuang
open Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem dysonDistanceSq_neg_source {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) (i : Fin n) :
    dysonDistanceSq (-u-(-x i)) v=dysonDistanceSq (u-x i) v := by
  unfold dysonDistanceSq
  ring

theorem dysonHeightMass_neg_source {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    dysonHeightMass (fun i => -x i) (-u) v=dysonHeightMass x u v := by
  unfold dysonHeightMass
  simp only [dysonDistanceSq_neg_source]

theorem dysonHeightFirst_neg_source {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    dysonHeightFirst (fun i => -x i) (-u) v= -dysonHeightFirst x u v := by
  have hTerm (i : Fin n) : (-u-(-x i))/dysonDistanceSq (-u-(-x i)) v=
      -((u-x i)/dysonDistanceSq (u-x i) v) := by
    rw [dysonDistanceSq_neg_source]
    ring
  unfold dysonHeightFirst
  simp_rw [hTerm]
  rw [Finset.sum_neg_distrib]

theorem dysonGraphEdge_neg_source {n : ℕ} (x : Fin n → ℝ) (t u v : ℝ) :
    dysonGraphEdge t (fun i => -x i) (-u) v= -dysonGraphEdge t x u v := by
  unfold dysonGraphEdge
  rw [dysonHeightFirst_neg_source]
  ring

theorem dysonSaddleWeightedResolvent_neg_conj_source {n : ℕ}
    (x : Fin n → ℝ) (u v : ℝ) (w : ℂ) :
    dysonSaddleWeightedResolvent (fun i => -x i) (-u) v (-conj w)=
      -conj (dysonSaddleWeightedResolvent x u v w) := by
  have hTerm (i : Fin n) :
      (((dysonDistanceSq (-u-(-x i)) v:ℝ):ℂ)*(-conj w-((-x i:ℝ):ℂ)))⁻¹=
        -conj ((((dysonDistanceSq (u-x i) v:ℝ):ℂ)*(w-(x i:ℂ)))⁻¹) := by
    rw [dysonDistanceSq_neg_source]
    simp only [map_inv₀,map_mul,map_sub,Complex.conj_ofReal,Complex.ofReal_neg]
    rw [show ((dysonDistanceSq (u-x i) v:ℝ):ℂ)*(-conj w- -(x i:ℂ))=
      -(((dysonDistanceSq (u-x i) v:ℝ):ℂ)*(conj w-(x i:ℂ))) by ring,inv_neg]
  unfold dysonSaddleWeightedResolvent
  simp_rw [hTerm]
  rw [Finset.sum_neg_distrib,map_sum]

theorem dysonSaddleHessian_neg_source {n : ℕ} (x : Fin n → ℝ) (u v : ℝ) :
    dysonSaddleHessian (fun i => -x i) (-u) v=conj (dysonSaddleHessian x u v) := by
  have hPoint : ((-u:ℝ):ℂ)+(v:ℂ)*I= -conj ((u:ℂ)+(v:ℂ)*I) := by
    simp only [Complex.ofReal_neg,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  unfold dysonSaddleHessian
  rw [hPoint,dysonSaddleWeightedResolvent_neg_conj_source]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem phase_quarter_band_reflection {n k : ℕ} {θ : ℝ}
    (hUpper : θ ≤ (n:ℝ)*Real.pi)
    (hBand : |θ-Real.pi*((k:ℝ)+1/2)| ≤ 1/4) :
    k < n ∧ |((n:ℝ)*Real.pi-θ)-Real.pi*(((n-(k+1):ℕ):ℝ)+1/2)| ≤ 1/4 := by
  have hk : k < n := by
    by_contra hNot
    have hKn : (n:ℝ) ≤ (k:ℝ) := Nat.cast_le.mpr (Nat.le_of_not_lt hNot)
    have h := mul_le_mul_of_nonneg_right hKn Real.pi_pos.le
    linarith only [hUpper,(abs_le.mp hBand).1,h,Real.pi_gt_three]
  refine ⟨hk,?_⟩
  have hId : (n:ℝ)*Real.pi-θ-Real.pi*(((n-(k+1):ℕ):ℝ)+1/2)=
      -(θ-Real.pi*((k:ℝ)+1/2)) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hk),Nat.cast_succ]
    ring
  rw [hId,abs_neg]
  exact hBand

end
end AggarwalHuang
