module

public import HalfSpaceKPZ.Polymer.OConnellYorPoissonSpatialTransitions
import HalfSpaceKPZ.Polymer.FredholmProductSeries
import Mathlib.Analysis.Complex.Exponential

/-! # Spatial envelopes at consecutive Poisson pins -/

noncomputable section

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology NNReal

namespace HalfSpaceKPZ.Polymer

private theorem det_vandermonde_centeredDivision {m : ℕ} (b : Fin m → ℝ) (s d : ℝ) :
    (Matrix.vandermonde (fun j ↦ (b j-s)/d)).det =
      (Matrix.vandermonde b).det * (∏ j : Fin m, (d^j.val)⁻¹) := by
  let D := Matrix.diagonal (fun j : Fin m ↦ (d^j.val)⁻¹)
  have hM : Matrix.vandermonde (fun j ↦ (b j-s)/d) = Matrix.vandermonde (fun j ↦ b j-s)*D := by
    ext i j
    rw [Matrix.mul_diagonal]
    change ((b i-s)/d)^j.val = (b i-s)^j.val*(d^j.val)⁻¹
    rw [div_pow,div_eq_mul_inv]
  rw [hM,Matrix.det_mul,Matrix.det_vandermonde_sub]
  simp only [D,Matrix.det_diagonal]

/-- After one-sided normalization, the consecutive entrance is a
Vandermonde in centered coordinates times the scaled atom product. -/
theorem scaled_det_oyPoissonAtom_consecutiveStart_eq {m : ℕ} {N d : ℝ}
    (hN : 0 < N) (hd : 0 < d) (b : Fin m → ℕ) :
    let z (j : Fin m) := ((b j:ℝ)-N*d)/√N
    (∏ i : Fin m, √N*(√N)^i.val)*
      (Matrix.of fun i j : Fin m ↦ oyPoissonAtom (N*d).toNNReal ((b j:ℤ)-(i.val:ℤ))).det =
      (∏ i : Fin m, (d^i.val)⁻¹)*(Matrix.vandermonde z).det*
      (∏ j : Fin m, √N*(poissonMeasure (N*d).toNNReal).real {b j}) := by
  intro z
  let r := (N*d).toNNReal
  have hr : 0 < r := Real.toNNReal_pos.mpr (mul_pos hN hd)
  change (∏ i : Fin m, √N*(√N)^i.val)*
      (Matrix.of fun i j : Fin m ↦ oyPoissonAtom r ((b j:ℤ)-(i.val:ℤ))).det = _
  rw [det_oyPoissonAtom_consecutiveStart hr]
  have hV : (Matrix.vandermonde z).det =
      (Matrix.vandermonde fun i ↦ (b i:ℝ)).det * (∏ i : Fin m, (((√N)^i.val))⁻¹) :=
    det_vandermonde_centeredDivision (fun i ↦ (b i:ℝ)) _ _
  have hScale : (∏ i : Fin m, (√N)^i.val) * (∏ i : Fin m, ((r:ℝ)^i.val)⁻¹) =
      (∏ i : Fin m, ((√N)^i.val)⁻¹) * (∏ i : Fin m, (d^i.val)⁻¹) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have hR : (r:ℝ) = √N*(√N*d) := by
      rw [Real.coe_toNNReal _ (mul_pos hN hd).le,← mul_assoc,Real.mul_self_sqrt hN.le]
    rw [hR,mul_pow,mul_pow,mul_inv,mul_inv,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (sqrt_pos.mpr hN).ne'),one_mul]
  simp only [hV,prod_mul_distrib]
  linear_combination
    ((Matrix.vandermonde fun i ↦ (b i:ℝ)).det*(∏ i : Fin m, √N)*
      (∏ i : Fin m, (poissonMeasure r).real {b i}))*hScale

private theorem norm_det_vandermonde_le_absoluteSum {m : ℕ} (z : Fin m → ℝ) :
    ‖(Matrix.vandermonde z).det‖ ≤
      (m.factorial:ℝ)*(1+oyParticleAbsoluteSum z)^(m*m) := by
  let U := 1+oyParticleAbsoluteSum z
  have hU : 1 ≤ U := le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hPos : 0 < U := zero_lt_one.trans_le hU
  have hZ (i : Fin m) : |z i| ≤ U := by
    refine (single_le_sum (f := fun j ↦ |z j|) (fun j _ ↦ abs_nonneg (z j)) (mem_univ i)).trans ?_
    change oyParticleAbsoluteSum z ≤ 1+oyParticleAbsoluteSum z
    linarith
  have hDet := norm_det_le_factorial_mul_prod (Matrix.vandermonde z) (fun _ ↦ U^m) (fun i j ↦ by
    change ‖(z i)^j.val‖ ≤ U^m
    rw [norm_pow,Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hZ i) _).trans (pow_le_pow_right₀ hU j.isLt.le))
  simpa only [Fin.prod_const,← pow_mul,U] using hDet

private theorem exists_pow_one_add_mul_exp_neg_le (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → (1+u)^k*exp (-a*u) ≤ C := by
  let K := (k.factorial:ℝ)/a^k*exp a
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro u hu
  have hP := (div_le_iff₀ (by positivity : (0:ℝ) < (k.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (a*(1+u)) (show 0 ≤ a*(1+u) by positivity) k)
  have haP : 0 < a^k := pow_pos ha _
  have h := mul_le_mul_of_nonneg_right hP (exp_nonneg (-a*u))
  change (a*(1+u))^k*exp (-a*u) ≤ exp (a*(1+u))*(k.factorial:ℝ)*exp (-a*u) at h
  have hE : exp (a*(1+u))*(k.factorial:ℝ)*exp (-a*u) = (k.factorial:ℝ)*exp a := by
    rw [mul_comm (exp _),mul_assoc,← exp_add,show a*(1+u)+(-a)*u = a by ring]
  rw [hE,mul_pow,mul_assoc] at h
  unfold K
  apply le_of_mul_le_mul_left _ haP
  refine h.trans_eq ?_
  field_simp

/-- The scaled entrance determinant from consecutive pins has an
exponential spatial envelope, after absorbing its Vandermonde polynomial. -/
theorem exists_scaled_det_oyPoissonAtom_consecutiveStart_le_exp_abs {m : ℕ} {d β : ℝ}
    (hd : 0 < d) (hβ : 0 < β) (hSlope : β ≤ (√d)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℝ}, 0 < N → 1 ≤ N*d → ∀ b : Fin m → ℕ,
      let z (j : Fin m) := ((b j:ℝ)-N*d)/√N
      ‖(∏ i : Fin m, √N*(√N)^i.val)*
        (Matrix.of fun i j : Fin m ↦ oyPoissonAtom (N*d).toNNReal ((b j:ℤ)-(i.val:ℤ))).det‖ ≤
        C*exp (-(β/2)*oyParticleAbsoluteSum z) := by
  obtain ⟨C,hC,hAtom⟩ := exists_diffusivePoissonAtom_le_exp_abs
  obtain ⟨P,hP,hPoly⟩ := exists_pow_one_add_mul_exp_neg_le (m*m) (half_pos hβ)
  let D := ∏ i : Fin m, (d^i.val)⁻¹
  let B := C/√d
  let K := D*(m.factorial:ℝ)*B^m
  have hD : 0 < D := by unfold D; positivity
  have hB : 0 < B := by unfold B; positivity
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K*P,by positivity,?_⟩
  intro N hN hNd b z
  have hz : 0 ≤ oyParticleAbsoluteSum z := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hAtom' (j : Fin m) : √N*(poissonMeasure (N*d).toNNReal).real {b j} ≤
      B*exp (-β*|z j|) := by
    have h := hAtom hN hd hNd hSlope (b j:ℤ)
    simpa only [oyPoissonAtom_natCast,Int.cast_natCast,B,z] using h
  have hProd : (∏ j : Fin m, √N*(poissonMeasure (N*d).toNNReal).real {b j}) ≤
      B^m*exp (-β*oyParticleAbsoluteSum z) := by
    refine (prod_le_prod₀ (fun _ _ ↦ mul_nonneg (sqrt_nonneg _) ENNReal.toReal_nonneg)
      (fun j _ ↦ hAtom' j)).trans_eq ?_
    rw [prod_mul_distrib,Fin.prod_const,← Real.exp_sum,← mul_sum]
    rfl
  rw [scaled_det_oyPoissonAtom_consecutiveStart_eq hN hd b,norm_mul,norm_mul]
  change ‖D‖*‖(Matrix.vandermonde z).det‖*
    ‖∏ j : Fin m, √N*(poissonMeasure (N*d).toNNReal).real {b j}‖ ≤ _
  have hMass : 0 ≤ ∏ j : Fin m, √N*(poissonMeasure (N*d).toNNReal).real {b j} :=
    prod_nonneg fun _ _ ↦ mul_nonneg (sqrt_nonneg _) ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg hD.le,Real.norm_of_nonneg hMass]
  calc
    _ ≤ D*((m.factorial:ℝ)*(1+oyParticleAbsoluteSum z)^(m*m)) *
        (B^m*exp (-β*oyParticleAbsoluteSum z)) := by
      gcongr
      · exact norm_det_vandermonde_le_absoluteSum z
    _ = K*((1+oyParticleAbsoluteSum z)^(m*m)*exp (-(β/2)*oyParticleAbsoluteSum z))*
        exp (-(β/2)*oyParticleAbsoluteSum z) := by
      unfold K
      rw [show -β*oyParticleAbsoluteSum z = -(β/2)*oyParticleAbsoluteSum z+(-(β/2)*oyParticleAbsoluteSum z) by ring,
        exp_add]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPoly _ hz) hK.le) (exp_nonneg _)

/-- For a fixed positive entrance gap, the normalized transition from a
consecutive block has exponential decay in the cut configuration. -/
theorem exists_scaled_oyPoissonTransition_consecutiveStart_le_exp_abs (m : ℕ) {d β : ℝ}
    (hd : 0 < d) (hβ : 0 < β) (hSlope : β ≤ (√d)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ c : OYParticleConfiguration m,
      ‖(∏ i : Fin m, √(N:ℝ)*(√(N:ℝ))^i.val)*
        oyPoissonNonintersectingTransition (N:ℝ≥0) d (oyConsecutiveParticleConfiguration m 0) c‖ ≤
        C*exp (-(β/2)*oyParticleAbsoluteSum (oyPoissonCenteredConfiguration (N:ℝ) d c)) := by
  obtain ⟨C,hC,h⟩ := exists_scaled_det_oyPoissonAtom_consecutiveStart_le_exp_abs (m := m) hd hβ hSlope
  refine ⟨C,hC,?_⟩
  have hNd : Tendsto (fun N : ℕ ↦ (N:ℝ)*d) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  filter_upwards [hNd.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N hNd hN
  intro c
  unfold oyPoissonCenteredConfiguration
  simpa only [oyPoissonNonintersectingTransition,oyConsecutiveParticleConfiguration,zero_add,NNReal.coe_natCast] using h (Nat.cast_pos.mpr hN) hNd c.level

/-- Reflection gives a uniform bound on the normalized terminal transition
into any consecutive block for a fixed positive time gap. -/
theorem exists_scaled_oyPoissonTransition_consecutiveEnd_le (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ (k : ℕ) (c : OYParticleConfiguration m),
      ‖(∏ i : Fin m, √(N:ℝ)*(√(N:ℝ))^i.val)*
        oyPoissonNonintersectingTransition (N:ℝ≥0) d c (oyConsecutiveParticleConfiguration m k)‖ ≤ C := by
  let β := (√d)⁻¹
  have hβ : 0 < β := inv_pos.mpr (sqrt_pos.mpr hd)
  obtain ⟨C,hC,h⟩ := exists_scaled_det_oyPoissonAtom_consecutiveStart_le_exp_abs (m := m) hd hβ le_rfl
  refine ⟨C,hC,?_⟩
  have hNd : Tendsto (fun N : ℕ ↦ (N:ℝ)*d) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hd
  filter_upwards [hNd.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N hNd hN
  intro k c
  let a := oyConsecutiveParticleConfiguration m k
  by_cases hc : ∀ i, c.level i ≤ k+(m-1)
  · let b (j : Fin m) := k+(m-1)-c.level j.rev
    have hE := det_oyPoissonAtom_consecutiveEnd_reflect (((N:ℝ)*d).toNNReal) k c.level hc
    have hBound := h (Nat.cast_pos.mpr hN) hNd b
    simp only [oyPoissonNonintersectingTransition,oyConsecutiveParticleConfiguration,NNReal.coe_natCast,hE]
    refine hBound.trans ?_
    apply mul_le_of_le_one_right hC.le
    apply exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hβ]) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  · have hR : 0 < (N:ℝ≥0) := by exact_mod_cast hN
    have hPos := oyPoissonNonintersectingTransition_pos_iff hR (show (0:ℝ) < d from hd) c a
    have hNonneg := oyPoissonNonintersectingTransition_nonneg (N:ℝ≥0) hd.le c a
    rw [sub_zero] at hPos hNonneg
    have hZero : oyPoissonNonintersectingTransition (N:ℝ≥0) d c a = 0 := by
      refine le_antisymm (le_of_not_gt fun h₁ ↦ hc fun i ↦ ?_) hNonneg
      have hi := hPos.mp h₁ i
      exact hi.trans (Nat.add_le_add_left (Nat.le_sub_one_of_lt i.isLt) _)
    rw [hZero,mul_zero,norm_zero]
    exact hC.le

end HalfSpaceKPZ.Polymer
