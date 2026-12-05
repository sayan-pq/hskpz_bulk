module

public import HalfSpaceKPZ.Polymer.OConnellYorBinomialPolynomialEnvelope
public import HalfSpaceKPZ.Polymer.OConnellYorPoissonCoalescingBridge
import HalfSpaceKPZ.Polymer.FredholmProductSeries

/-! # Spatial exponential bounds for diffusive Poisson transition determinants -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Equiv
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

/-- Center a microscopic particle configuration at the common drift and
rescale its coordinates by the square root of the rate. -/
@[expose] def oyPoissonCenteredConfiguration {m : ℕ} (N d : ℝ) (c : OYParticleConfiguration m) :
    Fin m → ℝ := fun j ↦ ((c.level j:ℝ)-N*d)/√N

/-- Sum of the absolute diffusive coordinates. -/
@[expose] def oyParticleAbsoluteSum {m : ℕ} (z : Fin m → ℝ) : ℝ := ∑ j, |z j|

/-- The scalar Poisson atom at the diffusive scale, including backward
increments where it is zero, has a uniform exponential bound. -/
theorem exists_diffusivePoissonAtom_le_exp_abs :
    ∃ C : ℝ, 0 < C ∧ ∀ {N d β : ℝ}, 0 < N → 0 < d → 1 ≤ N*d → β ≤ (√d)⁻¹ → ∀ j : ℤ,
      √N*oyPoissonAtom (N*d).toNNReal j ≤
        (C/√d)*Real.exp (-β*|((j:ℝ)-N*d)/√N|) := by
  obtain ⟨C,hC,hAtom⟩ := exists_exp_abs_center_mul_poissonMeasure_real_singleton_le
  refine ⟨C,hC,?_⟩
  intro N d β hN hd hNd hβ j
  by_cases hj : 0 ≤ j
  · let r := (N*d).toNNReal
    let w := |((j:ℝ)-N*d)/√N|
    have hR : (r:ℝ) = N*d := Real.coe_toNNReal _ (mul_nonneg hN.le hd.le)
    have hr : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ (r:ℝ) by rwa [hR])
    have hsN := sqrt_pos.mpr hN
    have hsD := sqrt_pos.mpr hd
    have hCast : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
    have hScale : |(j.toNat:ℝ)-(r:ℝ)|/√(r:ℝ) = w*(√d)⁻¹ := by
      unfold w
      rw [hCast,hR,Real.sqrt_mul hN.le,abs_div,abs_of_pos hsN,div_mul_eq_div_div,div_eq_mul_inv (_/√N)]
    have hExp : exp (β*w) ≤ exp (|(j.toNat:ℝ)-(r:ℝ)|/√(r:ℝ)) := by
      rw [hScale,mul_comm β]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hβ (abs_nonneg _))
    have h := (mul_le_mul_of_nonneg_right hExp (show 0 ≤ (poissonMeasure r).real {j.toNat} from
      ENNReal.toReal_nonneg)).trans (hAtom r hr j.toNat)
    have h' := mul_le_mul_of_nonneg_left h hsN.le
    rw [hR,Real.sqrt_mul hN.le] at h'
    have hRHS : √N*(C/(√N*√d)) = C/√d := by field_simp
    rw [hRHS] at h'
    change √N*oyPoissonAtom r j ≤ C/√d*exp (-β*w)
    rw [oyPoissonAtom,ite_eq_left hj]
    apply le_of_mul_le_mul_left _ (exp_pos (β*w))
    calc
      _ = √N*(exp (β*w)*(poissonMeasure r).real {j.toNat}) := by ring
      _ ≤ C/√d := h'
      _ = _ := by rw [mul_left_comm,← exp_add,show β*w+(-β)*w = 0 by ring,exp_zero,mul_one]
  · rw [oyPoissonAtom,ite_eq_right hj,mul_zero]
    positivity

/-- A transport envelope for matrix entries implies an exponential
bound for the determinant in the change of the absolute-coordinate sum.
Every determinant permutation has at least this total displacement. -/
theorem norm_det_le_exp_abs_sum_diff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (hA : ∀ i j, ‖A i j‖ ≤ B*exp (-β*|y j-x i|)) :
    ‖A.det‖ ≤ (m.factorial:ℝ)*B^m*exp (-β*|oyParticleAbsoluteSum y-oyParticleAbsoluteSum x|) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have hTerm (σ : Perm (Fin m)) :
      ‖((Equiv.Perm.sign σ : ℤ):ℝ)*∏ i, A (σ i) i‖ ≤
        B^m*exp (-β*|oyParticleAbsoluteSum y-oyParticleAbsoluteSum x|) := by
    rw [norm_mul,norm_prod]
    have hS : ‖((Equiv.Perm.sign σ : ℤ):ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hS,one_mul]
    have hSum : |oyParticleAbsoluteSum y-oyParticleAbsoluteSum x| ≤ ∑ i, |y i-x (σ i)| := by
      have hPerm : (∑ i : Fin m, |x (σ i)|) = ∑ i : Fin m, |x i| :=
        Fintype.sum_equiv σ _ _ fun _ ↦ rfl
      unfold oyParticleAbsoluteSum
      rw [← hPerm,← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ abs_abs_sub_abs_le_abs_sub _ _)
    calc
      _ ≤ ∏ i, B*exp (-β*|y i-x (σ i)|) :=
        prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hA (σ i) i)
      _ = B^m*exp (-β*(∑ i, |y i-x (σ i)|)) := by
        rw [prod_mul_distrib,Fin.prod_const,← Real.exp_sum,← mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hSum (neg_nonpos.mpr hβ))) (pow_nonneg hB _)
  exact (sum_le_sum fun σ _ ↦ hTerm σ).trans_eq (by simp [Fintype.card_perm,nsmul_eq_mul,mul_assoc])

/-- A rescaled middle determinant at a fixed strictly positive time gap
has exponential decay in the change of the absolute-coordinate sum. -/
theorem exists_scaled_oyPoissonTransition_le_exp_abs_sum_diff (m : ℕ) {s t β : ℝ}
    (hst : s < t) (hβ : 0 ≤ β) (hSlope : β ≤ (√(t-s))⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ a b : OYParticleConfiguration m,
      ‖(√(N:ℝ))^m*oyPoissonNonintersectingTransition (N:ℝ≥0) (t-s) a b‖ ≤
        C*exp (-β*|oyParticleAbsoluteSum (oyPoissonCenteredConfiguration (N:ℝ) t b)-
          oyParticleAbsoluteSum (oyPoissonCenteredConfiguration (N:ℝ) s a)|) := by
  obtain ⟨C,hC,hAtom⟩ := exists_diffusivePoissonAtom_le_exp_abs
  let d := t-s
  let B := C/√d
  have hd : 0 < d := sub_pos.mpr hst
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(m.factorial:ℝ)*B^m,by positivity,?_⟩
  have hNd : Tendsto (fun N : ℕ ↦ (N:ℝ)*d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  filter_upwards [hNd.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N hNd hN
  intro a b
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  let x := oyPoissonCenteredConfiguration (N:ℝ) s a
  let y := oyPoissonCenteredConfiguration (N:ℝ) t b
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ √(N:ℝ)*
    oyPoissonAtom (((N:ℝ)*d).toNNReal) ((b.level j:ℤ)-(a.level i:ℤ))
  have hM (i j : Fin m) : ‖M i j‖ ≤ B*exp (-β*|y j-x i|) := by
    change ‖√(N:ℝ)*oyPoissonAtom (((N:ℝ)*d).toNNReal) ((b.level j:ℤ)-(a.level i:ℤ))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sqrt_nonneg _) (oyPoissonAtom_nonneg _ _))]
    have hz : ((((b.level j:ℤ)-(a.level i:ℤ)):ℤ):ℝ)-(N:ℝ)*d =
        ((b.level j:ℝ)-(N:ℝ)*t)-((a.level i:ℝ)-(N:ℝ)*s) := by unfold d; push_cast; ring
    rw [show y j-x i = _ from (sub_div _ _ _).symm,← hz]
    exact hAtom hn hd hNd hSlope _
  have he : M = √(N:ℝ) • Matrix.of (fun i j : Fin m ↦ oyPoissonAtom (((N:ℝ)*d).toNNReal)
      ((b.level j:ℤ)-(a.level i:ℤ))) := by ext i j; rfl
  simpa only [he,Matrix.det_smul,Fintype.card_fin,oyPoissonNonintersectingTransition,NNReal.coe_natCast] using
    norm_det_le_exp_abs_sum_diff M x y hβ hB.le hM

end HalfSpaceKPZ.Polymer
