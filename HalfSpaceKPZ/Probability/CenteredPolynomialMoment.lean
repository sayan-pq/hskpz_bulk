module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # A moment estimate for the one-variable factor of a discrete chaos -/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators ENNReal

namespace HalfSpaceKPZ

private theorem abs_pow_le_one_add {x : ℝ} {k m : ℕ} (hk : k ≤ m) :
    |x|^k ≤ 1+|x|^m := by
  by_cases h : |x| ≤ 1
  · have hp : |x|^k ≤ 1 := pow_le_one₀ (abs_nonneg x) h
    linarith only [hp,pow_nonneg (abs_nonneg x) m]
  · exact (pow_le_pow_right₀ (le_of_not_ge h) hk).trans (le_add_of_nonneg_left zero_le_one)

private theorem pow_cross_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i j : ℕ) :
    a^i*b^j ≤ a^(i+j)+b^(i+j) := by
  rcases le_total a b with h|h
  · calc
      _ ≤ b^i*b^j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h i) (pow_nonneg hb j)
      _ = b^(i+j) := (pow_add ..).symm
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg ha _)
  · calc
      _ ≤ a^i*a^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h j) (pow_nonneg ha i)
      _ = a^(i+j) := (pow_add ..).symm
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hb _)

private theorem pow_add_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) (hp : 2 ≤ p) :
    x^p+x^(p-1)*y+y^p ≤ (x+y)^p := by
  rw [add_pow]
  let T (i : ℕ) := x^i*y^(p-i)*(p.choose i:ℝ)
  have hT (i : ℕ) : 0 ≤ T i := by dsimp [T]; positivity
  have hS : ({0,p-1,p} : Finset ℕ) ⊆ range (p+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> exact mem_range.mpr (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hS (fun i _ _ ↦ hT i))
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton]
  have hchoose : (1:ℝ) ≤ p.choose (p-1) := by
    exact_mod_cast (Nat.choose_pos (show p-1 ≤ p by omega))
  have he : (p:ℕ)-(p-1) = 1 := by omega
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.sub_self,Nat.choose_zero_right,
    Nat.choose_self,Nat.cast_one,mul_one,he,pow_one]
  linarith only [le_mul_of_one_le_right (mul_nonneg (pow_nonneg hx (p-1)) hy) hchoose]

/-- A centered noise variable with a bounded even moment satisfies the
scalar inequality used when tensorizing moment bounds for multilinear
polynomials in independent noise variables. -/
theorem integral_even_pow_add_centered_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : ℕ) (hp : 2 ≤ p) (X : Ω → ℝ) (mX : Measurable X)
    (hMean : ∫ ω, X ω ∂μ = 0) {C : ℝ} (hC : 0 ≤ C)
    (hI : Integrable (fun ω ↦ |X ω|^(2*p)) μ)
    (hM : (∫ ω, |X ω|^(2*p) ∂μ) ≤ C) (a b : ℝ) :
    (∫ ω, (a+b*X ω)^(2*p) ∂μ) ≤ (a^2+((1+C)*2^(2*p))*b^2)^p := by
  let m := 2*p
  let K : ℝ := (1+C)*2^m
  have hK : 1 ≤ K := le_trans (by linarith) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have hLp (i : ℕ) (hi : i ≤ m) : Integrable (fun ω ↦ X ω^i) μ := by
    apply ((integrable_const (1:ℝ)).add hI).mono' (mX.pow_const i).aestronglyMeasurable
    exact ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs,abs_pow]; exact abs_pow_le_one_add hi
  let T (i : ℕ) : ℝ := b^i*a^(m-i)*(m.choose i)*(∫ ω, X ω^i ∂μ)
  have hPoly : (∫ ω, (a+b*X ω)^m ∂μ) = ∑ i ∈ range (m+1), T i := by
    have he (ω : Ω) : (a+b*X ω)^m =
        ∑ i ∈ range (m+1), (b^i*a^(m-i)*(m.choose i))*X ω^i := by
      rw [add_comm,add_pow]
      exact sum_congr rfl fun i _ ↦ by rw [mul_pow]; ring
    simp_rw [he]
    rw [integral_finsetSum _ (fun i hi ↦ (hLp i (Nat.lt_succ_iff.mp (mem_range.mp hi))).const_mul _)]
    apply sum_congr rfl
    intro i _
    rw [integral_const_mul]
  have h0 : T 0 = a^m := by simp [T]
  have h1 : T 1 = 0 := by simp [T,hMean]
  have hTail (i : ℕ) (hi : i ∈ range (m+1)) (hi₀ : 2 ≤ i) :
      T i ≤ (m.choose i:ℝ)*((1+C)*|b|^2*(|a|^(m-2)+|b|^(m-2))) := by
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hX : |∫ ω, X ω^i ∂μ| ≤ 1+C := by
      rw [← Real.norm_eq_abs]
      apply (norm_integral_le_of_norm_le ((integrable_const (1:ℝ)).add hI) ?_).trans
      · change (∫ ω, 1+|X ω|^(2*p) ∂μ) ≤ 1+C
        rw [integral_add (integrable_const _) hI]
        simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
        linarith only [hM]
      · exact ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs,abs_pow]; exact abs_pow_le_one_add him
    have hExp : i = 2+(i-2) := by omega
    have hExpt : m-i+(i-2) = m-2 := by omega
    calc
      _ ≤ |T i| := le_abs_self _
      _ = (m.choose i:ℝ)*((|∫ ω, X ω^i ∂μ|)*|b|^2*(|a|^(m-i)*|b|^(i-2))) := by
        unfold T
        rw [abs_mul,abs_mul,abs_mul,abs_pow b,abs_pow a,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m.choose i))]
        nth_rw 1 [hExp,pow_add]
        ring
      _ ≤ _ := by
        have hP := pow_cross_le (abs_nonneg a) (abs_nonneg b) (m-i) (i-2)
        rw [hExpt] at hP
        gcongr
  let Q := (1+C)*|b|^2*(|a|^(m-2)+|b|^(m-2))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hR : ((range (m+1)).erase 0).erase 1 ⊆ range (m+1) :=
    fun _ hi ↦ mem_of_mem_erase (mem_of_mem_erase hi)
  have hsplit : (∑ i ∈ range (m+1), T i) = a^m+∑ i ∈ ((range (m+1)).erase 0).erase 1, T i := by
    rw [← sum_erase_add _ _ (show 0 ∈ range (m+1) by simp),h0,
      ← sum_erase_add _ _ (show 1 ∈ (range (m+1)).erase 0 by
        simp; dsimp [m]; omega),h1,add_zero,add_comm]
  have hS : (∑ i ∈ range (m+1), T i) ≤ a^m+2^m*Q := by
    rw [hsplit]
    apply add_le_add le_rfl
    calc
      _ ≤ ∑ i ∈ ((range (m+1)).erase 0).erase 1, (m.choose i:ℝ)*Q := by
        apply sum_le_sum
        intro i hi
        exact hTail i (hR hi) (by
          have h0 := (mem_erase.mp (mem_of_mem_erase hi)).1
          have h1 := (mem_erase.mp hi).1
          omega)
      _ ≤ ∑ i ∈ range (m+1), (m.choose i:ℝ)*Q :=
        sum_le_sum_of_subset_of_nonneg hR (fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hQ)
      _ = _ := by rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  change (∫ ω, (a+b*X ω)^m ∂μ) ≤ (a^2+K*b^2)^p
  rw [hPoly]
  refine hS.trans ?_
  have ha : (a^2)^(p-1) = |a|^(m-2) := by rw [← sq_abs a,← pow_mul]; congr 1; dsimp [m]; omega
  have hb : (b^2)^p = |b|^m := by rw [← sq_abs b,← pow_mul]
  have hKp : K ≤ K^p := by
    rw [show p = 1+(p-1) by omega,pow_add,pow_one]
    exact le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ hK)
  calc
    _ = (a^2)^p+(a^2)^(p-1)*(K*b^2)+K*(b^2)^p := by
      unfold Q K
      rw [ha,hb,← pow_mul,show m = 2*p from rfl,
        show |b|^(2*p) = |b|^2*|b|^(2*p-2) by
          rw [← pow_add]; congr 1; omega,sq_abs]
      ring
    _ ≤ (a^2)^p+(a^2)^(p-1)*(K*b^2)+(K*b^2)^p := by
      rw [mul_pow]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hKp (pow_nonneg (sq_nonneg b) p))
    _ ≤ _ := pow_add_lower (sq_nonneg _) (mul_nonneg (zero_le_one.trans hK) (sq_nonneg _)) p hp

private theorem lpNorm_nat_pow_eq_integral_pow
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} (hp : p ≠ 0) {f : Ω → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) :
    lpNorm f (p:ℝ≥0∞) μ ^ p = ∫ x, f x ^ p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hp) (by simp)
    hf.aestronglyMeasurable, ENNReal.toReal_natCast]
  simp_rw [Real.rpow_natCast, Real.norm_of_nonneg (hf₀ _)]
  exact rpow_inv_natCast_pow (integral_nonneg fun x ↦ pow_nonneg (hf₀ x) p) hp

/-- Conditioning on the coefficients in a linear polynomial of one independent
centered variable controls its even moment by a quadratic expression in the
coefficients. The square of the `L^(2p)` norm satisfies the same estimate. -/
theorem lpNorm_sq_add_mul_centered_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : ℕ) (hp : 2 ≤ p) (A B X : Ω → ℝ)
    (hA : Measurable A) (hB : Measurable B) (hX : Measurable X)
    (hAX : IndepFun (fun x ↦ (A x,B x)) X μ) (hMean : ∫ x, X x ∂μ = 0)
    {C : ℝ} (hC : 0 ≤ C) (hM : (∫ x, |X x|^(2*p) ∂μ) ≤ C)
    (hIX : Integrable (fun x ↦ |X x|^(2*p)) μ)
    (hIA : MemLp (fun x ↦ A x ^ 2) (p:ℝ≥0∞) μ)
    (hIB : MemLp (fun x ↦ B x ^ 2) (p:ℝ≥0∞) μ)
    (hIS : Integrable (fun x ↦ (A x+B x*X x)^(2*p)) μ) :
    lpNorm (fun x ↦ (A x+B x*X x)^2) (p:ℝ≥0∞) μ ≤
      lpNorm (fun x ↦ A x^2) (p:ℝ≥0∞) μ +
        ((1+C)*2^(2*p))*lpNorm (fun x ↦ B x^2) (p:ℝ≥0∞) μ := by
  let K : ℝ := (1+C)*2^(2*p)
  have hK : 0 ≤ K := by unfold K; positivity
  let Y := fun x ↦ (A x,B x)
  let ν := μ.map Y
  let ξ := μ.map X
  let P := fun z : (ℝ × ℝ) × ℝ ↦ (z.1.1+z.1.2*z.2)^(2*p)
  let Q := fun z : ℝ × ℝ ↦ z.1^2+K*z.2^2
  have mY : Measurable Y := hA.prodMk hB
  have mP : Measurable P := by dsimp only [P]; fun_prop
  have mQ : Measurable Q := by dsimp only [Q]; fun_prop
  have mpair : Measurable (fun x ↦ (Y x,X x)) := mY.prodMk hX
  have hmap : μ.map (fun x ↦ (Y x,X x)) = ν.prod ξ :=
    hAX.map_prod_eq_prod_map_map mY.aemeasurable hX.aemeasurable
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure ξ := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hIP : Integrable P (ν.prod ξ) := by
    rw [← hmap,integrable_map_measure mP.aestronglyMeasurable mpair.aemeasurable]
    exact hIS
  have hIQ : MemLp (Q ∘ Y) (p:ℝ≥0∞) μ := hIA.add (hIB.const_mul K)
  have hIξ : Integrable (fun w : ℝ ↦ |w|^(2*p)) ξ := by
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).2 hIX
  have hMeanξ : ∫ w : ℝ, w ∂ξ = 0 := by
    change (∫ w : ℝ, id w ∂ξ) = 0
    rw [integral_map hX.aemeasurable measurable_id.aestronglyMeasurable]
    exact hMean
  have hMξ : (∫ w : ℝ, |w|^(2*p) ∂ξ) ≤ C := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    exact hM
  have hJ : (∫ x, (A x+B x*X x)^(2*p) ∂μ) ≤ ∫ x, (Q (Y x))^p ∂μ := by
    calc
      _ = ∫ z, P z ∂ν.prod ξ := by
        rw [← hmap,integral_map mpair.aemeasurable mP.aestronglyMeasurable]
      _ = ∫ z, ∫ w, P (z,w) ∂ξ ∂ν := integral_prod P hIP
      _ ≤ ∫ z, (Q z)^p ∂ν := by
        refine integral_mono hIP.integral_prod_left ?_ fun z ↦ ?_
        · apply (integrable_map_measure (by fun_prop) mY.aemeasurable).2
          have hQ₀ (z : ℝ × ℝ) : 0 ≤ Q z := by dsimp [Q]; positivity
          simpa only [Function.comp_def,Real.norm_of_nonneg (hQ₀ _)] using hIQ.integrable_norm_pow'
        · exact integral_even_pow_add_centered_le p hp id measurable_id hMeanξ hC hIξ hMξ z.1 z.2
      _ = _ := integral_map mY.aemeasurable (by fun_prop)
  have hp₀ : p ≠ 0 := by omega
  have hInequality : lpNorm (fun x ↦ (A x+B x*X x)^2) (p:ℝ≥0∞) μ ≤
      lpNorm (Q ∘ Y) (p:ℝ≥0∞) μ := by
    apply le_of_pow_le_pow_left₀ hp₀ lpNorm_nonneg
    rw [lpNorm_nat_pow_eq_integral_pow hp₀ (by fun_prop) (fun _ ↦ sq_nonneg _),
      lpNorm_nat_pow_eq_integral_pow hp₀ (mQ.comp mY) (fun _ ↦ by dsimp [Q]; positivity)]
    simpa only [← pow_mul,Function.comp_apply] using hJ
  refine hInequality.trans ((lpNorm_add_le hIA (by exact_mod_cast (show 1 ≤ p by omega))).trans_eq ?_)
  congr 1
  change lpNorm (K • (fun x ↦ B x^2)) (p:ℝ≥0∞) μ = _
  rw [lpNorm_const_smul]
  change ‖K‖ * lpNorm (fun x ↦ B x^2) (p:ℝ≥0∞) μ = _
  rw [Real.norm_of_nonneg hK]

end HalfSpaceKPZ
