module

public import HalfSpaceKPZ.Polymer.ACQSaddleSineResidues
import HalfSpaceKPZ.Polymer.VerticalCauchyProjection
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Rational Mellin weights from translating to negative Gamma poles -/

public section

open Complex Filter Finset Real Set
open scoped Topology

namespace HalfSpaceKPZ.Polymer

/-- The rational extension of the homogeneous ratio F(z)/F(z−m).
Its linear poles are all strictly to the right of the initial
opposite-contour line. -/
@[expose] noncomputable def backwardMellinRatio (d m : ℕ) (γ r : ℝ) (z : ℂ) : ℂ :=
  (r:ℂ)^m*∏ l ∈ range m, (((z-((l+1:ℕ):ℂ))*((γ:ℂ)+(l:ℂ)-z))⁻¹)^d

theorem backwardMellinRatio_zero (d : ℕ) (γ r : ℝ) (z : ℂ) :
    backwardMellinRatio d 0 γ r z = 1 := by simp [backwardMellinRatio]

theorem backwardMellinRatio_succ (d m : ℕ) (γ r : ℝ) (z : ℂ) :
    backwardMellinRatio d (m+1) γ r z = backwardMellinRatio d m γ r z*
      ((r:ℂ)*(((z-((m+1:ℕ):ℂ))*((γ:ℂ)+(m:ℂ)-z))⁻¹)^d) := by
  simp only [backwardMellinRatio,prod_range_succ,pow_succ]
  ring

/-- The backwards shift identity also holds at zeros of F, in its
multiplicative form. -/
theorem homogeneousMellinFactor_eq_backwardRatio_mul (d m : ℕ) {γ r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : z.re < 1) (hγ : z.re < γ) :
    let F := logGammaMellinFactor (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r
    F z = backwardMellinRatio d m γ r z*F (z-(m:ℂ)) := by
  intro F
  induction m with
  | zero => simp only [backwardMellinRatio_zero,Nat.cast_zero,sub_zero,one_mul]
  | succ m ih =>
    let u := z-((m+1:ℕ):ℂ)
    let P := (z-((m+1:ℕ):ℂ))*((γ:ℂ)+(m:ℂ)-z)
    have hu : u.re+((1:ℕ):ℝ) < γ := by
      simp only [u,Complex.sub_re,Nat.cast_add,Nat.cast_one,Complex.add_re,Complex.natCast_re,Complex.one_re]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hP : P ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.mpr fun e ↦ ?_) (sub_ne_zero.mpr fun e ↦ ?_)
      · have H := congrArg Complex.re e
        simp only [Nat.cast_add,Nat.cast_one,Complex.add_re,Complex.natCast_re,Complex.one_re] at H
        linarith [Nat.cast_nonneg (α := ℝ) m]
      · have H := congrArg Complex.re e
        simp only [Complex.add_re,Complex.ofReal_re,Complex.natCast_re] at H
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have h := logGammaMellinFactor_nat_add_mul (fun _ : Fin d ↦ 0) (fun _ ↦ γ) r hr u 1 (fun _ ↦ hu)
    have hu₁ : u+1 = z-(m:ℂ) := by simp only [u,Nat.cast_add,Nat.cast_one]; ring
    have hP₁ : u*((γ:ℂ)-u-1) = P := by
      simp only [P,u,Nat.cast_add,Nat.cast_one]
      ring
    have he : F (z-(m:ℂ))*P^d = (r:ℂ)*F u := by
      simpa only [F,prod_range_one,prod_const,card_univ,Fintype.card_fin,
        Nat.cast_zero,Nat.cast_one,Complex.ofReal_zero,add_zero,sub_zero,pow_one,hu₁,hP₁] using h
    rw [ih,backwardMellinRatio_succ]
    change backwardMellinRatio d m γ r z*F (z-(m:ℂ)) =
      (backwardMellinRatio d m γ r z*((r:ℂ)*(P⁻¹)^d))*F u
    rw [show F (z-(m:ℂ)) = (r:ℂ)*(P⁻¹)^d*F u by
      rw [inv_pow]
      field_simp [pow_ne_zero _ hP]
      rw [he]]
    ring

private theorem norm_real_left_resolvent_le {a q : ℝ} {z : ℂ} (hq : a < q) (hz : z.re ≤ a) :
    ‖(z-(q:ℂ))⁻¹‖ ≤ (q-a)⁻¹ := by
  rw [norm_inv]
  have h := Complex.abs_re_le_norm (z-(q:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at h
  exact inv_anti₀ (sub_pos.mpr hq)
    ((show q-a ≤ -(z.re-q) by linarith).trans ((neg_le_abs _).trans h))

private theorem prod_range_cast_succ_eq_factorial (n : ℕ) :
    (∏ l ∈ Finset.range n, ((l+1:ℕ):ℝ)) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,mul_comm]

/-- The rational backwards ratio is holomorphic on the whole
left half-plane used for the column projection. -/
theorem analyticAt_backwardMellinRatio (d m : ℕ) (γ r : ℝ) {z : ℂ}
    (hz : z.re < 1) (hγ : z.re < γ) : AnalyticAt ℂ (backwardMellinRatio d m γ r) z := by
  induction m with
  | zero =>
    rw [show backwardMellinRatio d 0 γ r = (fun _ : ℂ ↦ (1:ℂ)) from funext (backwardMellinRatio_zero d γ r)]
    exact analyticAt_const
  | succ m ih =>
    have h₁ : AnalyticAt ℂ (fun z : ℂ ↦ z-((m+1:ℕ):ℂ)) z := analyticAt_id.sub analyticAt_const
    have h₂ : AnalyticAt ℂ (fun z : ℂ ↦ (γ:ℂ)+(m:ℂ)-z) z := analyticAt_const.sub analyticAt_id
    have h₁₀ : z-((m+1:ℕ):ℂ) ≠ 0 := sub_ne_zero.mpr fun e ↦ by
      have h := congrArg Complex.re e
      simp only [Nat.cast_add,Nat.cast_one,Complex.add_re,Complex.natCast_re,Complex.one_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have h₂₀ : (γ:ℂ)+(m:ℂ)-z ≠ 0 := sub_ne_zero.mpr fun e ↦ by
      have h := congrArg Complex.re e
      simp only [Complex.add_re,Complex.ofReal_re,Complex.natCast_re] at h
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show backwardMellinRatio d (m+1) γ r = fun w ↦ backwardMellinRatio d m γ r w*
      ((r:ℂ)*(((w-((m+1:ℕ):ℂ))*((γ:ℂ)+(m:ℂ)-w))⁻¹)^d) from
        funext (backwardMellinRatio_succ d m γ r)]
    exact ih.mul (analyticAt_const.mul (((h₁.mul h₂).inv (mul_ne_zero h₁₀ h₂₀)).pow d))

/-- The far left contour has factorial decay under repeated backwards
translations, uniformly in its imaginary coordinate. -/
theorem norm_backwardMellinRatio_negative_le_factorial (d m : ℕ)
    {γ r : ℝ} (hγ : 3/2 ≤ γ) (hr : 0 < r) {z : ℂ} (hz : z.re ≤ -(1/4:ℝ)) :
    ‖backwardMellinRatio d m γ r z‖ ≤ r^m/((m.factorial:ℝ)^(2*d)) := by
  have hP (l : ℕ) : ‖(((z-((l+1:ℕ):ℂ))*((γ:ℂ)+(l:ℂ)-z))⁻¹)‖ ≤ ((l+1:ℕ):ℝ)⁻¹^2 := by
    have hq₁ : -(1/4:ℝ) < ((l+1:ℕ):ℝ) := by
      exact (by norm_num : -(1/4:ℝ) < 0).trans_le (Nat.cast_nonneg _)
    have hq₂ : -(1/4:ℝ) < γ+(l:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
    have hA := norm_real_left_resolvent_le hq₁ hz
    have hB := norm_real_left_resolvent_le hq₂ hz
    have hA' : ‖(z-((l+1:ℕ):ℂ))⁻¹‖ ≤ ((l+1:ℕ):ℝ)⁻¹ := by
      refine (by simpa only [Complex.ofReal_natCast] using hA :
        ‖(z-((l+1:ℕ):ℂ))⁻¹‖ ≤ (((l+1:ℕ):ℝ)-(-(1/4:ℝ)))⁻¹).trans ?_
      exact inv_anti₀ (by positivity) (by linarith)
    have hB' : ‖((γ:ℂ)+(l:ℂ)-z)⁻¹‖ ≤ ((l+1:ℕ):ℝ)⁻¹ := by
      have hE : (γ:ℂ)+(l:ℂ)-z = -(z-((γ+(l:ℝ):ℝ):ℂ)) := by push_cast; ring
      rw [hE,inv_neg,norm_neg]
      exact hB.trans (inv_anti₀ (by positivity) (by push_cast; linarith))
    rw [mul_inv,norm_mul,pow_two]
    exact mul_le_mul hA' hB' (norm_nonneg _) (by positivity)
  rw [backwardMellinRatio,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,norm_prod]
  simp_rw [norm_pow]
  calc
    _ ≤ r^m*∏ l ∈ range m, (((l+1:ℕ):ℝ)⁻¹^2)^d :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) fun l _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (hP l) _) (pow_nonneg hr.le _)
    _ = _ := by simp only [← pow_mul,inv_pow,prod_inv_distrib,Finset.prod_pow,
        prod_range_cast_succ_eq_factorial,div_eq_mul_inv]

/-- The factorial series used to bound the backwards-ratio sums. -/
theorem summable_mellin_factorial_bound (d : ℕ) (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) :
    Summable (fun m : ℕ ↦ r^m/((m.factorial:ℝ)^(2*d))) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_)
    (Real.summable_pow_div_factorial r)
  have h : (1:ℝ) ≤ (m.factorial:ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (Nat.factorial_pos _))
  simpa only [pow_one] using pow_le_pow_right₀ h (show (1:ℕ) ≤ 2*d by omega)

end HalfSpaceKPZ.Polymer
