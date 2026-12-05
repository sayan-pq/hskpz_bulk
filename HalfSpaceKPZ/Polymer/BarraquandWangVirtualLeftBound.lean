module

public import HalfSpaceKPZ.Polymer.BarraquandWangVirtualLeftLimit

/-! # A fixed polynomial envelope for virtual Baxter approximations -/

noncomputable section

public section

open Finset Filter MeasureTheory Real
open scoped Topology

set_option maxHeartbeats 550000

namespace HalfSpaceKPZ.Polymer

/-- The correction that replaces an exponential cutoff by a polynomial cutoff. -/
@[expose] def bwPolynomialCorrection (r : ℕ) (x : ℝ) : ℝ := exp x/(1+x)^r

theorem bwPolynomialCorrection_nonneg (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ bwPolynomialCorrection r x := by unfold bwPolynomialCorrection; positivity

private theorem one_add_pow_mul_exp_neg_le (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1+t)^r * exp (-t) ≤ (r.factorial:ℝ)*exp 1 := by
  have hpos : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hb := (div_le_iff₀ hpos).mp (Real.pow_div_factorial_le_exp (1+t) (show 0 ≤ 1+t by linarith) r)
  calc
    _ ≤ (exp (1+t)*(r.factorial:ℝ))*exp (-t) := mul_le_mul_of_nonneg_right hb (exp_nonneg _)
    _ = _ := by
      rw [show exp (1+t)*(r.factorial:ℝ)*exp (-t) = (r.factorial:ℝ)*(exp (1+t)*exp (-t)) by ring,
        ← exp_add,show 1+t+ -t = 1 by ring]

/-- The polynomial correction at a smaller energy is bounded by the
correction at the full energy, uniformly in both energies. -/
theorem bwPolynomialCorrection_le_of_le (r : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    bwPolynomialCorrection r x ≤ (r.factorial:ℝ)*exp 1 * bwPolynomialCorrection r y := by
  let t := y-x
  have ht : 0 ≤ t := sub_nonneg.mpr hxy
  have hy : 0 ≤ y := hx.trans hxy
  have hE : 1+y ≤ (1+x)*(1+t) := by
    have ht' : t = y-x := rfl
    nlinarith only [ht',mul_nonneg hx ht]
  have hPow := pow_le_pow_left₀ (show 0 ≤ 1+y by positivity) hE r
  rw [mul_pow] at hPow
  unfold bwPolynomialCorrection
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ exp x * ((1+x)^r * (1+t)^r) := mul_le_mul_of_nonneg_left hPow (exp_nonneg _)
    _ = ((1+x)^r*exp y)*((1+t)^r*exp (-t)) := by
      have he : exp x = exp y*exp (-t) := by rw [← exp_add]; congr 1; dsimp [t]; ring
      rw [he]
      ring
    _ ≤ ((1+x)^r*exp y)*((r.factorial:ℝ)*exp 1) :=
      mul_le_mul_of_nonneg_left (one_add_pow_mul_exp_neg_le r ht) (by positivity)
    _ = _ := by ring

private theorem exp_neg_div_le_polynomial (r : ℕ) {a v : ℝ} (ha : 0 ≤ a) (hv : 0 < v) :
    exp (-a/v) ≤ (((2:ℝ)^r)*(r.factorial:ℝ)*exp 1 / (1+a)^r)*(1+v^r) := by
  have ht : 0 ≤ a/v := div_nonneg ha hv.le
  have hprod : 1+a ≤ (1+v)*(1+a/v) := by
    have he : v*(a/v) = a := by field_simp
    nlinarith only [ha,hv,ht,he]
  have hp : (1+v)^r ≤ (2:ℝ)^r * (1+v^r) := by
    by_cases h : v ≤ 1
    · calc
        _ ≤ (2:ℝ)^r := pow_le_pow_left₀ (by positivity) (by linarith) r
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hv.le r])
    · have hh : (1+v)^r ≤ (2*v)^r := pow_le_pow_left₀ (by positivity) (by linarith) r
      rw [mul_pow] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),neg_div]
  calc
    _ ≤ exp (-(a/v)) * ((1+v)*(1+a/v))^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod r) (exp_nonneg _)
    _ = (1+v)^r*((1+a/v)^r*exp (-(a/v))) := by rw [mul_pow]; ring
    _ ≤ ((2:ℝ)^r*(1+v^r))*((r.factorial:ℝ)*exp 1) :=
      mul_le_mul hp (one_add_pow_mul_exp_neg_le r ht) (by positivity) (by positivity)
    _ = _ := by ring

private theorem integral_mellin_laplace_le_moment {p s a : ℝ} (hp : 0 < p) (hs : 0 < p+s) (ha : 0 ≤ a) :
    Integrable (fun y ↦ exp (s*y)*exp (-a*exp (-y))) (whittakerGammaLogMeasure p) ∧
      (∫ y, exp (s*y)*exp (-a*exp (-y)) ∂whittakerGammaLogMeasure p) ≤
        ∫ y, exp (s*y) ∂whittakerGammaLogMeasure p := by
  have hi := (whittakerGammaLogMeasure_exp_moment hp s hs).1
  have hb (y : ℝ) : exp (s*y)*exp (-a*exp (-y)) ≤ exp (s*y) :=
    mul_le_of_le_one_right (exp_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (exp_nonneg _)))
  have hI := hi.mono' (f := fun y ↦ exp (s*y)*exp (-a*exp (-y))) (by fun_prop)
    (ae_of_all _ fun y ↦ by rw [norm_of_nonneg (by positivity)]; exact hb y)
  exact ⟨hI,integral_mono hI hi hb⟩

private theorem integral_mellin_laplace_le_poly {p s a : ℝ} (r : ℕ)
    (hp : 0 < p) (hs : 0 < p+s) (hs' : 0 < p+(s+r)) (ha : 0 ≤ a) :
    (∫ y, exp (s*y)*exp (-a*exp (-y)) ∂whittakerGammaLogMeasure p) ≤
      (((2:ℝ)^r)*(r.factorial:ℝ)*exp 1 / (1+a)^r) *
        ((∫ y, exp (s*y) ∂whittakerGammaLogMeasure p) +
          ∫ y, exp ((s+r)*y) ∂whittakerGammaLogMeasure p) := by
  let μ := whittakerGammaLogMeasure p
  let C := ((2:ℝ)^r)*(r.factorial:ℝ)*exp 1 / (1+a)^r
  have hi := (whittakerGammaLogMeasure_exp_moment hp s hs).1
  have hj := (whittakerGammaLogMeasure_exp_moment hp (s+r) hs').1
  have hint := (integral_mellin_laplace_le_moment hp hs ha).1
  have hB (y : ℝ) : exp (s*y)*exp (-a*exp (-y)) ≤ C*(exp (s*y)+exp ((s+r)*y)) := by
    have h := exp_neg_div_le_polynomial r ha (exp_pos y)
    rw [div_eq_mul_inv,← exp_neg,← exp_natCast_mul] at h
    calc
      _ ≤ exp (s*y)*(C*(1+exp ((r:ℝ)*y))) := mul_le_mul_of_nonneg_left h (exp_nonneg _)
      _ = _ := by
        rw [show (s+(r:ℝ))*y = s*y+(r:ℝ)*y by ring, exp_add]
        ring
  calc
    _ ≤ ∫ y, C*(exp (s*y)+exp ((s+r)*y)) ∂μ := integral_mono hint ((hi.add hj).const_mul C) hB
    _ = _ := by rw [integral_const_mul,integral_add hi hj]

/-- Uniform domination of the smoothed left profile by the same character
with a fixed polynomial decay at its northwest entry. -/
theorem exists_eventually_norm_bwBaxterSmoothLeft_le_poly {n : ℕ}
    (r : ℕ) (c : Fin (n+1) → ℝ) (hc : ∀ i, 1 < c i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ z : GRSKAnchorDiag (n+1),
      ‖bwBaxterSmoothLeft ((N:ℝ)+1) (bwBareLeftProfile c) z‖ ≤
        C * (exp (-(∑ i, c i*z i))/(1+1/(2*exp (z 0)))^r) := by
  let K := ((2:ℝ)^r)*(r.factorial:ℝ)*exp 1
  have hK : 0 < K := by
    have hp : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
    unfold K
    positivity
  refine ⟨K*4*2^n,by positivity,?_⟩
  have hShape : ∀ᶠ N : ℕ in atTop, ∀ i, 0 < (N:ℝ)+1-c i := eventually_all.2 fun i ↦
    by simpa only [sub_eq_add_neg] using eventually_whittakerGammaLogMeasure_positive_shape (-(c i))
  have hM : ∀ᶠ N : ℕ in atTop, ∀ i : Fin (n+1),
      (∫ y, exp (-(c i)*y) ∂whittakerGammaLogMeasure ((N:ℝ)+1)) ≤ 2 := eventually_all.2 fun i ↦
    (tendsto_whittakerGammaLogMeasure_exp_moment (-(c i))).eventually_le_const (by norm_num)
  filter_upwards [eventually_ge_atTop 1,hShape,hM,
    eventually_whittakerGammaLogMeasure_positive_shape (-(c 0)+(r:ℝ)),
    (tendsto_whittakerGammaLogMeasure_exp_moment (-(c 0)+(r:ℝ))).eventually_le_const
      (show (1:ℝ) < 2 by norm_num)] with N hN hSh hB hs₀ hMom₀
  intro z
  let p : ℝ := (N:ℝ)+1
  let A := 1/(2*exp (z 0))
  let J (i : Fin (n+1)) :=
    ∫ y, exp (-(c i)*y)*exp (-bwVirtualLeftLaplaceCoefficient p z i*exp (-y)) ∂whittakerGammaLogMeasure p
  have hp : 0 < p := by unfold p; positivity
  have hpp : 1 < p := by
    have h' : (1:ℝ) ≤ N := by exact_mod_cast hN
    unfold p
    linarith
  have hj (i : Fin (n+1)) : 0 ≤ J i := integral_nonneg (fun _ ↦ by positivity)
  have hA : 0 ≤ A := by unfold A; positivity
  have hAeq : bwVirtualLeftLaplaceCoefficient p z 0 = A := by
    simp only [bwVirtualLeftLaplaceCoefficient,bwVirtualLeftA,Fin.val_zero,ite_true,A,exp_neg]
    ring
  have hJ₀ : J 0 ≤ K*4/(1+A)^r := by
    change (∫ y, exp (-(c 0)*y)*exp (-bwVirtualLeftLaplaceCoefficient p z 0*exp (-y))
      ∂whittakerGammaLogMeasure p) ≤ _
    rw [hAeq]
    have h := integral_mellin_laplace_le_poly r hp
      (show 0 < p+ -(c 0) by simpa only [sub_eq_add_neg] using hSh 0) hs₀ hA
    have h2 : (∫ y, exp (-(c 0)*y) ∂whittakerGammaLogMeasure p) +
        (∫ y, exp ((-(c 0)+(r:ℝ))*y) ∂whittakerGammaLogMeasure p) ≤ 4 := by
      linarith [hB (0:Fin (n+1)),hMom₀]
    exact h.trans ((mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ K/(1+A)^r)).trans_eq (by ring))
  have hJ₁ (i : Fin (n+1)) : J i ≤ 2 := by
    have hA' : 0 ≤ bwVirtualLeftLaplaceCoefficient p z i :=
      mul_nonneg (bwVirtualLeftA_pos hp z i).le (exp_nonneg _)
    exact (integral_mellin_laplace_le_moment hp
      (show 0 < p+ -(c i) by simpa only [sub_eq_add_neg] using hSh i) hA').2.trans (hB i)
  have hProd : (∏ i, J i) ≤ K*4/(1+A)^r*2^n := by
    rw [Fin.prod_univ_succ J]
    have hh : (∏ i : Fin n, J i.succ) ≤ 2^n := by
      simpa only [prod_const,card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := univ) (f := fun i : Fin n ↦ J i.succ) (g := fun _ ↦ (2:ℝ))
          (fun i _ ↦ hj i.succ) (fun i _ ↦ hJ₁ i.succ))
    exact mul_le_mul hJ₀ hh (prod_nonneg (fun i _ ↦ hj i.succ)) (by positivity)
  change ‖bwBaxterSmoothLeft p (bwBareLeftProfile c) z‖ ≤ _
  rw [bwBaxterSmoothLeft_eq_mellin_laplace_product hpp c hc]
  change ‖((∏ i, exp (-c i*z i)*J i:ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (prod_nonneg fun i _ ↦ mul_nonneg (exp_nonneg _) (hj i)),
    prod_mul_distrib,← exp_sum]
  simp only [neg_mul,sum_neg_distrib]
  calc
    _ ≤ exp (-(∑ i, c i*z i)) * (K*4/(1+A)^r*2^n) :=
      mul_le_mul_of_nonneg_left hProd (exp_nonneg _)
    _ = _ := by unfold A; ring

end HalfSpaceKPZ.Polymer
