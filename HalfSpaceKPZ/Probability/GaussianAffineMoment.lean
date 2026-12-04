module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Even moments of affine functions of a standard Gaussian -/

noncomputable section

public section

open MeasureTheory ProbabilityTheory

namespace HalfSpaceKPZ

private abbrev γ : Measure ℝ := gaussianReal 0 1

private theorem integrable_pow_standardGaussian (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) γ := by
  by_cases hn : n = 0
  · simp only [hn, pow_zero]
    exact integrable_const _
  · have h : MemLp (id : ℝ → ℝ) (n : ENNReal) γ := IsGaussian.memLp_id _ _ (by simp)
    exact (h.integrable_norm_pow hn).mono' (continuous_id.pow n).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp only [norm_pow, id_eq, le_refl])

private theorem integral_pow_standardGaussian_odd {n : ℕ} (hn : Odd n) :
    (∫ x : ℝ, x ^ n ∂γ) = 0 := by
  have hmap : γ.map (fun x : ℝ ↦ -x) = γ := by rw [gaussianReal_map_neg, neg_zero]
  have hs := integral_map (μ := γ) (φ := fun x : ℝ ↦ -x) (f := fun x : ℝ ↦ x ^ n) measurable_neg.aemeasurable
    ((continuous_id.pow n).aestronglyMeasurable (μ := γ.map (fun x : ℝ ↦ -x)))
  rw [hmap] at hs
  simp only [hn.neg_pow, integral_neg] at hs
  linarith only [hs]

private def gaussianAbsMoment (n : ℕ) : ℝ := ∫ x : ℝ, |x| ^ n ∂γ

private theorem gaussianAbsMoment_nonneg (n : ℕ) : 0 ≤ gaussianAbsMoment n :=
  integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _

/-- For each even exponent, the moment of an affine standard Gaussian is
bounded by a fixed multiple of the squared coefficient of its linear part.
This is the one-coordinate estimate used to control higher chaos moments. -/
theorem exists_integral_affine_standardGaussian_pow_le (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a b : ℝ,
      (∫ x : ℝ, (a + b * x) ^ (2*m) ∂gaussianReal 0 1) ≤ (a^2 + C * b^2) ^ m := by
  classical
  let M (j : ℕ) := ((2*m).choose j : ℝ) * gaussianAbsMoment j
  let C := 1 + ∑ j ∈ Finset.range (2*m+1), M j
  have hM (j) : 0 ≤ M j := mul_nonneg (Nat.cast_nonneg _) (gaussianAbsMoment_nonneg j)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hM j)
  refine ⟨C, hC, fun a b ↦ ?_⟩
  let f (j : ℕ) := b ^ j * a ^ (2*m-j) * ((2*m).choose j : ℝ) * ∫ x : ℝ, x ^ j ∂γ
  have hI :
      (∫ x : ℝ, (a + b*x)^(2*m) ∂γ) = ∑ j ∈ Finset.range (2*m+1), f j := by
    simp_rw [add_comm a, add_pow, mul_pow]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      change (∫ x : ℝ, b^j * x^j * a^(2*m-j) * ((2*m).choose j : ℝ) ∂γ) = f j
      rw [integral_mul_const, integral_mul_const, integral_const_mul]
      dsimp only [f]
      ring
    · intro j _
      exact (((integrable_pow_standardGaussian j).const_mul _).mul_const _).mul_const _
  have hEven : (Finset.range (2*m+1)).filter Even = (Finset.range (m+1)).image (fun j ↦ 2*j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, even_iff_exists_two_mul]
    constructor
    · rintro ⟨h, k, rfl⟩
      exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, h, rfl⟩
      exact ⟨by omega, k, rfl⟩
  have hf (j) (hj : ¬Even j) : f j = 0 := by
    dsimp only [f]
    rw [integral_pow_standardGaussian_odd (Nat.not_even_iff_odd.mp hj), mul_zero]
  rw [hI, ← Finset.sum_filter_add_sum_filter_not (s := Finset.range (2*m+1)) Even,
    Finset.sum_eq_zero (fun j hj ↦ hf j (Finset.mem_filter.mp hj).2), add_zero, hEven,
    Finset.sum_image (fun i _ j _ h ↦ by omega), add_comm (a^2), add_pow]
  apply Finset.sum_le_sum
  intro j hj
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hj₂ : 2*j < 2*m+1 := by omega
  have htwo : 2*m - 2*j = 2 * (m-j) := by omega
  have hcoef : M (2*j) ≤ C ^ j * (m.choose j : ℝ) := by
    by_cases hz : j = 0
    · simp [hz, M, gaussianAbsMoment, integral_const, measureReal_def]
    · have hMC : M (2*j) ≤ C :=
        (Finset.single_le_sum (fun i _ ↦ hM i) (Finset.mem_range.mpr hj₂)).trans
          (le_add_of_nonneg_left zero_le_one)
      have hCj : C ≤ C ^ j := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
        rw [pow_succ']
        exact le_mul_of_one_le_right (zero_le_one.trans hC) (one_le_pow₀ hC)
      have hcj : (1 : ℝ) ≤ m.choose j := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hjm).ne'
      exact hMC.trans (hCj.trans (le_mul_of_one_le_right (by positivity) hcj))
  have hF : f (2*j) = (b^2)^j * (a^2)^(m-j) * M (2*j) := by
    dsimp only [f]
    rw [htwo, pow_mul a, pow_mul b, ← integral_congr_ae
      (ae_of_all γ (fun x : ℝ ↦ (show Even (2*j) from even_two.mul_right j).pow_abs x))]
    dsimp only [M, gaussianAbsMoment]
    ring
  rw [hF, mul_pow]
  calc
    _ ≤ (b^2)^j * (a^2)^(m-j) * (C ^ j * (m.choose j : ℝ)) :=
      mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = _ := by ring

private theorem integrable_affine_pow_standardGaussian (n : ℕ) (a b : ℝ) :
    Integrable (fun x : ℝ ↦ (a + b*x)^n) γ := by
  simp_rw [add_comm a, add_pow, mul_pow]
  exact integrable_finsetSum _ fun j _ ↦
    (((integrable_pow_standardGaussian j).const_mul _).mul_const _).mul_const _

private theorem integral_pow_eq_lpNorm_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (hm : m ≠ 0) {F : Ω → ℝ} (hF : AEStronglyMeasurable F μ)
    (hF₀ : ∀ x, 0 ≤ F x) :
    (∫ x, F x ^ m ∂μ) = lpNorm F (m : ENNReal) μ ^ m := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hm) (by simp) hF]
  simp_rw [ENNReal.toReal_natCast, Real.norm_of_nonneg (hF₀ _), Real.rpow_natCast]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x ↦ pow_nonneg (hF₀ x) _),
    inv_mul_cancel₀ (by exact_mod_cast hm), Real.rpow_one]

/-- Tensorizing the affine Gaussian estimate over one independent coordinate
uses the same constant, by Minkowski applied to the squared coefficients. -/
theorem integrable_and_integral_affine_gaussianProd_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {m : ℕ} (hm : m ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hGauss : ∀ a b : ℝ, (∫ x : ℝ, (a+b*x)^(2*m) ∂gaussianReal 0 1) ≤ (a^2+C*b^2)^m)
    {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFp : MemLp (fun ω ↦ F ω ^ 2) (m : ENNReal) ν)
    (hGp : MemLp (fun ω ↦ G ω ^ 2) (m : ENNReal) ν) :
    Integrable (fun z : Ω × ℝ ↦ (F z.1 + G z.1 * z.2) ^ (2*m)) (ν.prod (gaussianReal 0 1)) ∧
    (∫ z : Ω × ℝ, (F z.1 + G z.1 * z.2) ^ (2*m) ∂(ν.prod (gaussianReal 0 1))) ≤
      (lpNorm (fun ω ↦ F ω ^ 2) (m : ENNReal) ν + C * lpNorm (fun ω ↦ G ω ^ 2) (m : ENNReal) ν) ^ m := by
  let P (z : Ω × ℝ) := (F z.1 + G z.1*z.2)^(2*m)
  let A (ω : Ω) := F ω ^ 2
  let B (ω : Ω) := G ω ^ 2
  let D := A + C • B
  have hD : MemLp D (m : ENNReal) ν := hFp.add (hGp.const_smul C)
  have hD₀ (ω : Ω) : 0 ≤ D ω := add_nonneg (sq_nonneg _) (mul_nonneg hC (sq_nonneg _))
  have hP : Measurable P := ((hF.comp measurable_fst).add ((hG.comp measurable_fst).mul measurable_snd)).pow_const _
  have hDInt : Integrable (fun ω ↦ D ω ^ m) ν := by
    simpa only [Real.norm_of_nonneg (hD₀ _)] using hD.integrable_norm_pow hm
  have hPInt : Integrable P (ν.prod γ) := by
    apply (integrable_prod_iff hP.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun ω ↦ integrable_affine_pow_standardGaussian _ (F ω) (G ω), ?_⟩
    refine hDInt.mono' hP.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hP₀ (x : ℝ) : 0 ≤ P (ω,x) := by
      dsimp only [P]
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (hP₀ _)]
    exact hGauss (F ω) (G ω)
  refine ⟨hPInt, ?_⟩
  change (∫ z, P z ∂(ν.prod γ)) ≤ _
  rw [integral_prod P hPInt]
  refine (integral_mono hPInt.integral_prod_left hDInt (fun ω ↦ hGauss (F ω) (G ω))).trans ?_
  rw [integral_pow_eq_lpNorm_pow hm hD.aestronglyMeasurable hD₀]
  apply pow_le_pow_left₀ lpNorm_nonneg
  have h := lpNorm_add_le (g := C • B) hFp (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC] at h
  exact h

/-- The coefficients of a polynomial of degree at most one in each variable.
The two branches store the part independent of the first variable and its
linear coefficient. -/
@[expose] def GaussianMultiaffine : ℕ → Type
  | 0 => ℝ
  | n+1 => GaussianMultiaffine n × GaussianMultiaffine n

/-- Evaluate a multiaffine polynomial on the finite Gaussian coordinates. -/
@[expose] def GaussianMultiaffine.eval : (n : ℕ) → GaussianMultiaffine n → (Fin n → ℝ) → ℝ
  | 0, c, _ => c
  | n+1, c, z => c.1.eval n (z ∘ Fin.succ) + c.2.eval n (z ∘ Fin.succ) * z 0

/-- Sum the squared coefficients, with one factor of `C` per variable in
the corresponding monomial. -/
@[expose] def GaussianMultiaffine.weightedSq (C : ℝ) : (n : ℕ) → GaussianMultiaffine n → ℝ
  | 0, c => (show ℝ from c) ^ 2
  | n+1, c => weightedSq C n c.1 + C * weightedSq C n c.2

theorem GaussianMultiaffine.weightedSq_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) (c : GaussianMultiaffine n) :
    GaussianMultiaffine.weightedSq C n c ≥ 0 := by
  induction n with
  | zero => exact sq_nonneg (show ℝ from c)
  | succ n ih => exact add_nonneg (ih c.1) (mul_nonneg hC (ih c.2))

theorem GaussianMultiaffine.measurable_eval (n : ℕ) (c : GaussianMultiaffine n) :
    Measurable (GaussianMultiaffine.eval n c) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ht : Measurable (fun z : Fin (n+1) → ℝ ↦ z ∘ Fin.succ) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i.succ)
    exact ((ih c.1).comp ht).add (((ih c.2).comp ht).mul (measurable_pi_apply 0))

/-- Product measure of standard Gaussian coordinates on a finite tuple. -/
@[expose] def gaussianVectorLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (gaussianVectorLaw n) := by
  unfold gaussianVectorLaw
  infer_instance

private theorem memLp_sq_of_integrable_evenPow {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {m : ℕ} (hm : m ≠ 0) {F : Ω → ℝ} (hF : Measurable F)
    (hi : Integrable (fun x ↦ F x ^ (2*m)) ν) : MemLp (fun x ↦ F x ^ 2) (m : ENNReal) ν := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by exact_mod_cast hm) (by simp)
    (hF.pow_const 2).aestronglyMeasurable]
  simp_rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast, ← ofReal_norm,
    Real.norm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_pow (sq_nonneg _), ← pow_mul]
  have hpos (x : Ω) : 0 ≤ F x ^ (2*m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
  simpa only [hasFiniteIntegral_iff_eNorm, ← ofReal_norm, Real.norm_of_nonneg (hpos _)] using hi.hasFiniteIntegral

private theorem lpNorm_sq_le_of_integral_evenPow_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {m : ℕ} (hm : m ≠ 0) {F : Ω → ℝ} (hF : Measurable F)
    {A : ℝ} (hA : 0 ≤ A) (h : (∫ x, F x ^ (2*m) ∂ν) ≤ A ^ m) :
    lpNorm (fun x ↦ F x ^ 2) (m : ENNReal) ν ≤ A := by
  have he := integral_pow_eq_lpNorm_pow (μ := ν) hm (hF.pow_const 2).aestronglyMeasurable
    (fun x ↦ sq_nonneg (F x))
  simp_rw [← pow_mul] at he
  rw [he] at h
  exact (pow_le_pow_iff_left₀ lpNorm_nonneg hA hm).mp h

/-- The finite product Gaussian moment bound retains a cost per polynomial
degree, independent of the number of coordinates. -/
theorem GaussianMultiaffine.integrable_and_integral_evenPow_le {m : ℕ} (hm : m ≠ 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ a b : ℝ, (∫ x : ℝ, (a+b*x)^(2*m) ∂gaussianReal 0 1) ≤ (a^2+C*b^2)^m)
    (n : ℕ) (c : GaussianMultiaffine n) :
    Integrable (fun z ↦ (eval n c z)^(2*m)) (gaussianVectorLaw n) ∧
    (∫ z, (eval n c z)^(2*m) ∂gaussianVectorLaw n) ≤ (weightedSq C n c)^m := by
  induction n with
  | zero =>
    simp only [eval, weightedSq]
    refine ⟨integrable_const _, ?_⟩
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    exact (pow_mul (show ℝ from c) 2 m).le
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
    let E := e.trans (MeasurableEquiv.prodComm (α := ℝ) (β := Fin n → ℝ))
    have hE : MeasurePreserving E (gaussianVectorLaw (n+1)) ((gaussianVectorLaw n).prod γ) :=
      Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ γ) 0)
    let F := eval n c.1
    let G := eval n c.2
    have hE' : (fun z ↦ (eval (n+1) c z) ^ (2*m)) ∘ E.symm =
        fun z ↦ (F z.1 + G z.1 * z.2) ^ (2*m) := by
      funext z
      have h : E.symm z = Fin.cons z.2 z.1 := by
        simp only [E, e, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
        rfl
      simp only [Function.comp_apply, h, eval, Fin.cons_zero, F, G]
      rfl
    have hF : Measurable F := measurable_eval n c.1
    have hGa : Measurable G := measurable_eval n c.2
    have hIF := ih c.1
    have hIG := ih c.2
    have h := integrable_and_integral_affine_gaussianProd_pow_le hm hC hG hF hGa
      (memLp_sq_of_integrable_evenPow hm hF hIF.1) (memLp_sq_of_integrable_evenPow hm hGa hIG.1)
    refine ⟨((hE.symm E).integrable_comp_emb E.symm.measurableEmbedding).mp (hE' ▸ h.1), ?_⟩
    rw [← (hE.symm E).integral_comp']
    change integral ((gaussianVectorLaw n).prod γ) ((fun z ↦ (eval (n+1) c z)^(2*m)) ∘ E.symm) ≤ _
    rw [hE']
    refine h.2.trans (pow_le_pow_left₀ ?_ ?_ m)
    · exact add_nonneg lpNorm_nonneg (mul_nonneg hC lpNorm_nonneg)
    · exact add_le_add (lpNorm_sq_le_of_integral_evenPow_le hm hF
        (weightedSq_nonneg hC n c.1) hIF.2) (mul_le_mul_of_nonneg_left
          (lpNorm_sq_le_of_integral_evenPow_le hm hGa (weightedSq_nonneg hC n c.2) hIG.2) hC)

private theorem integral_sq_standardGaussian : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ ↦ x) γ from aemeasurable_id)] at h
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h

private theorem integral_affine_sq_standardGaussian (a b : ℝ) :
    (∫ x : ℝ, (a + b*x)^2 ∂γ) = a^2 + b^2 := by
  have h₀ : Integrable (fun x : ℝ ↦ (2*a*b)*x) γ := by
    simpa only [pow_one] using (integrable_pow_standardGaussian 1).const_mul (2*a*b)
  have h₁ : Integrable (fun x : ℝ ↦ a ^ 2 + (2*a*b) * x) γ :=
    (integrable_const _).add h₀
  have h₂ := (integrable_pow_standardGaussian 2).const_mul (b^2)
  have h : (fun x : ℝ ↦ (a+b*x)^2) = fun x ↦ (a^2+(2*a*b)*x)+(b^2)*x^2 := by
    funext x
    ring
  rw [h, integral_add h₁ h₂, integral_add (integrable_const _) h₀]
  have hm : (∫ x : ℝ, x ∂γ) = 0 := integral_id_gaussianReal
  rw [integral_const_mul (2*a*b) (fun x : ℝ ↦ x), hm]
  simp only [integral_const_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul, integral_sq_standardGaussian, mul_zero, add_zero, mul_one]

/-- The square moment is exactly the sum of the squared coefficients. -/
theorem GaussianMultiaffine.integral_sq_eq_weightedSq_one (n : ℕ) (c : GaussianMultiaffine n) :
    (∫ z, eval n c z ^ 2 ∂gaussianVectorLaw n) = weightedSq 1 n c := by
  induction n with
  | zero => simp [eval, weightedSq, integral_const, measureReal_def]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ ℝ) 0
    let E := e.trans (MeasurableEquiv.prodComm (α := ℝ) (β := Fin n → ℝ))
    have hE : MeasurePreserving E (gaussianVectorLaw (n+1)) ((gaussianVectorLaw n).prod γ) :=
      Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ γ) 0)
    let F := eval n c.1
    let G := eval n c.2
    have hE' : (fun z ↦ (eval (n+1) c z) ^ 2) ∘ E.symm =
        fun z ↦ (F z.1 + G z.1 * z.2) ^ 2 := by
      funext z
      have h : E.symm z = Fin.cons z.2 z.1 := by
        simp only [E, e, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]
        rfl
      simp only [Function.comp_apply, h, eval, Fin.cons_zero, F, G]
      rfl
    have hIG (k : ℕ) (d : GaussianMultiaffine k) :
        Integrable (fun z ↦ eval k d z ^ 2) (gaussianVectorLaw k) :=
      (integrable_and_integral_evenPow_le one_ne_zero zero_le_one (by
        intro a b
        simpa only [mul_one, one_mul, pow_one] using (integral_affine_sq_standardGaussian a b).le) k d).1
    have hI : Integrable (fun z : (Fin n → ℝ) × ℝ ↦ (F z.1 + G z.1 * z.2) ^ 2)
        ((gaussianVectorLaw n).prod γ) := by
      rw [← hE']
      exact ((hE.symm E).integrable_comp_emb E.symm.measurableEmbedding).mpr (hIG (n+1) c)
    rw [← (hE.symm E).integral_comp']
    change integral ((gaussianVectorLaw n).prod γ) ((fun z ↦ (eval (n+1) c z)^2) ∘ E.symm) = _
    rw [hE', integral_prod _ hI]
    simp_rw [integral_affine_sq_standardGaussian]
    exact (integral_add (hIG n c.1) (hIG n c.2)).trans (by rw [ih c.1, ih c.2, weightedSq, one_mul])

private theorem GaussianMultiaffine.weightedSq_eq_zero_of_one_eq_zero
    (C : ℝ) (n : ℕ) (c : GaussianMultiaffine n)
    (h : weightedSq 1 n c = 0) : weightedSq C n c = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [weightedSq, one_mul] at h
    have hz := (add_eq_zero_iff_of_nonneg
      (weightedSq_nonneg zero_le_one n c.1) (weightedSq_nonneg zero_le_one n c.2)).mp h
    rw [weightedSq, ih c.1 hz.1, ih c.2 hz.2, mul_zero, add_zero]

/-- Every nonzero monomial coefficient is supported at the specified total degree. -/
@[expose] def GaussianMultiaffine.Homogeneous : (n d : ℕ) → GaussianMultiaffine n → Prop
  | 0, d, c => d = 0 ∨ (show ℝ from c) = 0
  | n+1, 0, c => Homogeneous n 0 c.1 ∧ weightedSq 1 n c.2 = 0
  | n+1, d+1, c => Homogeneous n (d+1) c.1 ∧ Homogeneous n d c.2

theorem GaussianMultiaffine.weightedSq_eq_of_homogeneous (C : ℝ) (n d : ℕ)
    (c : GaussianMultiaffine n) (hc : Homogeneous n d c) :
    weightedSq C n c = C ^ d * weightedSq 1 n c := by
  induction n generalizing d with
  | zero =>
    rcases hc with h | h
    · simp only [h, pow_zero, one_mul, weightedSq]
    · simp only [h, weightedSq, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  | succ n ih =>
    cases d with
    | zero =>
      obtain ⟨h₁, h₂⟩ := hc
      rw [weightedSq, weightedSq, ih 0 c.1 h₁, weightedSq_eq_zero_of_one_eq_zero C n c.2 h₂, h₂]
      simp
    | succ d =>
      obtain ⟨h₁, h₂⟩ := hc
      rw [weightedSq, weightedSq, ih (d+1) c.1 h₁, ih d c.2 h₂, pow_succ' C d, one_mul, mul_add,
        ← mul_assoc]

/-- For homogeneous multiaffine Gaussian polynomials, the higher-moment
constant grows only with the total degree. -/
theorem GaussianMultiaffine.exists_integral_evenPow_le_sq (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n d (c : GaussianMultiaffine n), Homogeneous n d c →
      (∫ z, eval n c z ^ (2*m) ∂gaussianVectorLaw n) ≤
        (C ^ d * ∫ z, eval n c z ^ 2 ∂gaussianVectorLaw n) ^ m := by
  obtain ⟨C,hC,hG⟩ := exists_integral_affine_standardGaussian_pow_le m
  refine ⟨C,hC,fun n d c hc ↦ ?_⟩
  rw [integral_sq_eq_weightedSq_one, ← weightedSq_eq_of_homogeneous C n d c hc]
  exact (integrable_and_integral_evenPow_le hm (zero_le_one.trans hC) hG n c).2

private def GaussianMultiaffine.zero : (n : ℕ) → GaussianMultiaffine n
  | 0 => (0 : ℝ)
  | n+1 => (zero n, zero n)

private theorem GaussianMultiaffine.eval_zero (n : ℕ) (z : Fin n → ℝ) :
    eval n (zero n) z = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zero, eval, ih, zero_mul, add_zero]

private theorem GaussianMultiaffine.weightedSq_zero (n : ℕ) (C : ℝ) :
    weightedSq C n (zero n) = 0 := by
  induction n with
  | zero => simp only [zero, weightedSq, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  | succ n ih => simp only [zero, weightedSq, ih, mul_zero, add_zero]

private def finsetTail {n : ℕ} (s : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j.succ ∈ s

private theorem finsetTail_map {n : ℕ} (s : Finset (Fin (n+1))) :
    (finsetTail s).map (Fin.succEmb n) = s.erase 0 := by
  classical
  ext i
  induction i using Fin.cases with
  | zero => simp [Fin.coe_succEmb]
  | succ i => simp [finsetTail, Fin.coe_succEmb]

/-- A sum of square-free monomials of one degree gives homogeneous
multiaffine coefficients. -/
theorem GaussianMultiaffine.exists_eval_eq_sum_prod {J : Type*} (T : Finset J) (n d : ℕ)
    (s : J → Finset (Fin n)) (a : J → ℝ)
    (hs : ∀ j ∈ T, a j ≠ 0 → (s j).card = d) :
    ∃ c : GaussianMultiaffine n, Homogeneous n d c ∧
      ∀ z, eval n c z = ∑ j ∈ T, a j * ∏ i ∈ s j, z i := by
  classical
  induction n generalizing d a with
  | zero =>
    have hEmpty (j : J) : s j = ∅ := Finset.eq_empty_of_isEmpty (s j)
    refine ⟨(∑ j ∈ T, a j : ℝ), ?_, fun z ↦ ?_⟩
    · by_cases hd : d = 0
      · exact Or.inl hd
      · right
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        by_contra h
        exact hd ((hs j hj h).symm.trans (by simp [hEmpty]))
    · simp only [eval, hEmpty, Finset.prod_empty, mul_one]
  | succ n ih =>
    let a₀ (j : J) := if 0 ∈ s j then 0 else a j
    let a₁ (j : J) := if 0 ∈ s j then a j else 0
    let tail (j : J) := finsetTail (s j)
    have hcard (j : J) : (tail j).card = ((s j).erase 0).card := by
      rw [← finsetTail_map, Finset.card_map]
    have h₀ (j) (hj : j ∈ T) (ha : a₀ j ≠ 0) : (tail j).card = d := by
      have hn : 0 ∉ s j := fun h ↦ ha (ite_eq_left h)
      rw [hcard, Finset.erase_eq_of_notMem hn]
      exact hs j hj (by simpa only [a₀, ite_eq_right hn] using ha)
    have h₁ (j) (hj : j ∈ T) (ha : a₁ j ≠ 0) : (tail j).card + 1 = d := by
      have hp : 0 ∈ s j := by_contra fun hn ↦ ha (ite_eq_right hn)
      have hc := hs j hj (by simpa only [a₁, ite_eq_left hp] using ha)
      rw [hcard, Finset.card_erase_add_one hp, hc]
    obtain ⟨c₀, hc₀, hcoeff₀⟩ := ih d tail a₀ h₀
    have hc₁ : ∃ c₁ : GaussianMultiaffine n,
        Homogeneous (n+1) d (c₀,c₁) ∧
        ∀ z, eval n c₁ z = ∑ j ∈ T, a₁ j * ∏ i ∈ tail j, z i := by
      cases d with
      | zero =>
        refine ⟨zero n, ⟨hc₀, weightedSq_zero n 1⟩, ?_⟩
        intro z
        rw [eval_zero, Finset.sum_eq_zero]
        intro j hj
        have ha : a₁ j = 0 := by
          by_contra h
          have hh := h₁ j hj h
          omega
        rw [ha, zero_mul]
      | succ d =>
        obtain ⟨c₁, hc₁, hcoeff₁⟩ := ih d tail a₁ fun j hj ha ↦ by
          have hh := h₁ j hj ha
          omega
        exact ⟨c₁, ⟨hc₀,hc₁⟩, hcoeff₁⟩
    obtain ⟨c₁, hc₁, hcoeff₁⟩ := hc₁
    refine ⟨(c₀,c₁), hc₁, fun z ↦ ?_⟩
    simp only [eval, hcoeff₀, hcoeff₁, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have htail : (∏ i ∈ tail j, (z ∘ Fin.succ) i) = ∏ i ∈ (s j).erase 0, z i := by
      rw [← finsetTail_map, Finset.prod_map]
      rfl
    rw [htail]
    by_cases hj : 0 ∈ s j
    · have hp : (∏ i ∈ s j, z i) = z 0 * ∏ i ∈ (s j).erase 0, z i := by
        conv_lhs => rw [← Finset.insert_erase hj]
        rw [Finset.prod_insert (Finset.notMem_erase 0 _)]
      rw [hp]
      simp only [a₀, a₁, ite_eq_left hj, zero_mul, zero_add]
      ring
    · simp only [a₀, a₁, ite_eq_right hj, zero_mul, add_zero, Finset.erase_eq_of_notMem hj]

end HalfSpaceKPZ
