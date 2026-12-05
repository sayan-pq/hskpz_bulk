module

public import HalfSpaceKPZ.Polymer.GammaLogScaling
public import Mathlib.Probability.Independence.Integration

/-! # Fourth moments of weighted independent increments -/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

private theorem integrable_pow_of_memLp_four {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 4 μ) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun ω => X ω ^ k) μ := by
  have h : MemLp X (k:ℝ≥0∞) μ := hX.mono_exponent (by exact_mod_cast hk)
  exact (integrable_norm_iff (hX.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable).mp (by
    simpa only [norm_pow] using h.integrable_norm_pow')

private theorem integral_add_pointwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ ω, f ω+g ω ∂μ) = (∫ ω, f ω ∂μ)+(∫ ω, g ω ∂μ) := integral_add hf hg

private theorem integral_add_pow_two_of_indep_centered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hI : IndepFun X Y μ) (mx : Measurable X) (my : Measurable Y)
    (hx : MemLp X 4 μ) (hy : MemLp Y 4 μ) (hX : ∫ ω, X ω ∂μ = 0) (hY : ∫ ω, Y ω ∂μ = 0) :
    (∫ ω, (X ω+Y ω)^2 ∂μ) = (∫ ω, (X ω)^2 ∂μ)+(∫ ω, (Y ω)^2 ∂μ) := by
  have hx₂ := integrable_pow_of_memLp_four hx (by norm_num : (2:ℕ) ≤ 4)
  have hy₂ := integrable_pow_of_memLp_four hy (by norm_num : (2:ℕ) ≤ 4)
  have hxp : Integrable X μ := hx.integrable (by norm_num)
  have hyp : Integrable Y μ := hy.integrable (by norm_num)
  have hxy : Integrable (fun ω => 2*(X ω*Y ω)) μ := (hI.integrable_mul hxp hyp).const_mul (2:ℝ)
  have hxy' : (∫ ω, X ω*Y ω ∂μ) = 0 := by
    change (∫ ω, (X*Y) ω ∂μ) = _
    rw [hI.integral_mul_eq_mul_integral mx.aestronglyMeasurable my.aestronglyMeasurable,hX,hY,mul_zero]
  calc
    _ = ∫ ω, (X ω)^2 + 2*(X ω*Y ω)+(Y ω)^2 ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    _ = _ := by
      have hA : Integrable (fun ω => X ω^2+2*(X ω*Y ω)) μ := hx₂.add hxy
      rw [integral_add_pointwise hA hy₂,integral_add_pointwise hx₂ hxy,integral_const_mul,hxy',mul_zero,add_zero]

private theorem integral_add_pow_four_of_indep_centered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hI : IndepFun X Y μ) (mx : Measurable X) (my : Measurable Y)
    (hx : MemLp X 4 μ) (hy : MemLp Y 4 μ) (hX : ∫ ω, X ω ∂μ = 0) (hY : ∫ ω, Y ω ∂μ = 0) :
    (∫ ω, (X ω+Y ω)^4 ∂μ) = (∫ ω, (X ω)^4 ∂μ)+(∫ ω, (Y ω)^4 ∂μ)+
      6*(∫ ω, (X ω)^2 ∂μ)*(∫ ω, (Y ω)^2 ∂μ) := by
  have hProd (p q : ℕ) (hp : p ≤ 4) (hq : q ≤ 4) : Integrable (fun ω => X ω^p*Y ω^q) μ :=
    (hI.comp (measurable_id.pow_const p) (measurable_id.pow_const q)).integrable_mul
      (integrable_pow_of_memLp_four hx hp) (integrable_pow_of_memLp_four hy hq)
  have hExp (p q : ℕ) : (∫ ω, X ω^p*Y ω^q ∂μ) =
      (∫ ω, X ω^p ∂μ)*(∫ ω, Y ω^q ∂μ) :=
    (hI.comp (measurable_id.pow_const p) (measurable_id.pow_const q)).integral_mul_eq_mul_integral
      (mx.pow_const p).aestronglyMeasurable (my.pow_const q).aestronglyMeasurable
  have hp₁ := (hProd 3 1 (by norm_num) (by norm_num)).const_mul (4:ℝ)
  have hp₂ := (hProd 2 2 (by norm_num) (by norm_num)).const_mul (6:ℝ)
  have hp₃ := (hProd 1 3 (by norm_num) (by norm_num)).const_mul (4:ℝ)
  have h₄x := integrable_pow_of_memLp_four hx (le_refl 4)
  have h₄y := integrable_pow_of_memLp_four hy (le_refl 4)
  calc
    _ = ∫ ω, X ω^4 + 4*(X ω^3*Y ω^1) + 6*(X ω^2*Y ω^2) + 4*(X ω^1*Y ω^3) + Y ω^4 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    _ = _ := by
      have hA : Integrable (fun ω => X ω^4+4*(X ω^3*Y ω^1)) μ := h₄x.add hp₁
      have hB : Integrable (fun ω => X ω^4+4*(X ω^3*Y ω^1)+6*(X ω^2*Y ω^2)) μ := hA.add hp₂
      have hC : Integrable (fun ω => X ω^4+4*(X ω^3*Y ω^1)+6*(X ω^2*Y ω^2)+4*(X ω^1*Y ω^3)) μ := hB.add hp₃
      rw [integral_add_pointwise hC h₄y,integral_add_pointwise hB hp₃,
        integral_add_pointwise hA hp₂,integral_add_pointwise h₄x hp₁]
      simp_rw [integral_const_mul,hExp,pow_one,hX,hY,zero_mul,mul_zero,add_zero]
      ring

/-- A fourth-moment bound that retains the individual second and fourth
moments of independent centered summands. This permits coefficients from
piecewise-linear interpolation at two moving times. -/
theorem integral_sum_pow_four_le_indep_centered {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (mX : ∀ i, Measurable (X i)) (hI : iIndepFun X μ)
    (hL : ∀ i, MemLp (X i) 4 μ) (hX : ∀ i, ∫ ω, X i ω ∂μ = 0) (s : Finset ι) :
    let V (i : ι) := ∫ ω, (X i ω)^2 ∂μ
    let W (i : ι) := ∫ ω, (X i ω)^4 ∂μ
    (∫ ω, (∑ i ∈ s, X i ω)^4 ∂μ) ≤ (∑ i ∈ s, W i)+3*(∑ i ∈ s, V i)^2 := by
  classical
  intro V W
  let S (s : Finset ι) (ω : Ω) := ∑ i ∈ s, X i ω
  have hSV (s : Finset ι) : S s = ∑ i ∈ s, X i := by ext ω; simp [S]
  have hIn (s : Finset ι) (i : ι) (hi : i ∉ s) : S (insert i s) = fun ω => X i ω+S s ω := by
    ext ω; simp [S,Finset.sum_insert hi]
  have mS (s : Finset ι) : Measurable (S s) := Finset.measurable_sum _ (fun i _ => mX i)
  have hS (s : Finset ι) : MemLp (S s) 4 μ := by
    induction s using Finset.induction_on with
    | empty => simp [S]
    | @insert i s hi ih =>
      have h : S (insert i s) = X i + S s := by ext ω; simp [S,Finset.sum_insert hi]
      rw [h]
      exact (hL i).add ih
  have hMean (s : Finset ι) : (∫ ω, S s ω ∂μ) = 0 := by
    change (∫ ω, ∑ i ∈ s, X i ω ∂μ) = 0
    rw [integral_finsetSum _ (fun i _ => (hL i).integrable (by norm_num))]
    simp [hX]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hBound (s : Finset ι) : (∫ ω, (S s ω)^2 ∂μ) = ∑ i ∈ s, V i := by
      induction s using Finset.induction_on with
      | empty => simp [S]
      | @insert j t hjt ih₂ =>
        have hInd : IndepFun (X j) (S t) μ := hSV t ▸ (hI.indepFun_finsetSum_of_notMem mX hjt).symm
        rw [hIn t j hjt,integral_add_pow_two_of_indep_centered
          hInd (mX j) (mS t) (hL j) (hS t) (hX j) (hMean t),ih₂,Finset.sum_insert hjt]
    have hInd : IndepFun (X i) (S s) μ := hSV s ▸ (hI.indepFun_finsetSum_of_notMem mX hi).symm
    change (∫ ω, (S (insert i s) ω)^4 ∂μ) ≤ _
    rw [hIn s i hi,integral_add_pow_four_of_indep_centered
      hInd (mX i) (mS s) (hL i) (hS s) (hX i) (hMean s),hBound s,Finset.sum_insert hi,Finset.sum_insert hi]
    change W i + (∫ ω, (S s ω)^4 ∂μ) + 6*V i*(∑ j ∈ s, V j) ≤ _
    change (∫ ω, (S s ω)^4 ∂μ) ≤ _ at ih
    nlinarith [sq_nonneg (V i)]

/-- Fourth-moment estimate on a weighted part of a walk. The factor
`∑ w` is the length of the interval in mesh units, including fractional
steps. -/
theorem integral_weighted_sum_pow_four_le_indep_centered {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (mX : ∀ i, Measurable (X i)) (hI : iIndepFun X μ)
    (hL : ∀ i, MemLp (X i) 4 μ) (hX : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (h₂ : ∀ i, (∫ ω, (X i ω)^2 ∂μ) ≤ A*δ)
    (h₄ : ∀ i, (∫ ω, (X i ω)^4 ∂μ) ≤ B*δ^2) (s : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) :
    (∫ ω, (∑ i ∈ s, w i*X i ω)^4 ∂μ) ≤ (B+3*A^2)*(δ*∑ i ∈ s, w i)^2 := by
  let Y (i : ι) (ω : Ω) := w i*X i ω
  have mY (i : ι) : Measurable (Y i) := (mX i).const_mul _
  have hY : iIndepFun Y μ := hI.comp (fun i x => w i*x) (fun _ => by fun_prop)
  have hYL (i : ι) : MemLp (Y i) 4 μ := (hL i).const_mul _
  have hYm (i : ι) : (∫ ω, Y i ω ∂μ) = 0 := by
    unfold Y
    rw [integral_const_mul,hX,mul_zero]
  have h := integral_sum_pow_four_le_indep_centered Y mY hY hYL hYm s
  dsimp only [Y] at h
  simp_rw [mul_pow,integral_const_mul] at h
  apply h.trans
  have hV : (∑ i ∈ s, w i^2*(∫ ω, (X i ω)^2 ∂μ)) ≤ A*δ*(∑ i ∈ s,w i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ w i^2*(A*δ) := mul_le_mul_of_nonneg_left (h₂ i) (sq_nonneg _)
      _ ≤ w i*(A*δ) := mul_le_mul_of_nonneg_right (by nlinarith [(hw i hi).1,(hw i hi).2]) (mul_nonneg hA hδ)
      _ = _ := mul_comm _ _
  have hW : (∑ i ∈ s, w i^4*(∫ ω, (X i ω)^4 ∂μ)) ≤ B*δ^2*(∑ i ∈ s,w i)^2 := by
    calc
      _ ≤ ∑ i ∈ s, w i^4*(B*δ^2) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h₄ i) (by positivity))
      _ = (B*δ^2)*(∑ i ∈ s, w i^4) := by rw [← Finset.sum_mul,mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hh (i : ι) (hi : i ∈ s) : w i^4 ≤ w i^2 := by
          have h₀ : w i^2 ≤ w i := by nlinarith [(hw i hi).1,(hw i hi).2]
          rw [show w i^4 = (w i^2)^2 by ring]
          exact pow_le_pow_left₀ (sq_nonneg _) h₀ 2
        exact (Finset.sum_le_sum hh).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun i hi => (hw i hi).1)
  have hV₂ := pow_le_pow_left₀
    (show 0 ≤ ∑ i ∈ s, w i^2*(∫ ω, (X i ω)^2 ∂μ) from
      Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _)))) hV 2
  calc
    _ ≤ B*δ^2*(∑ i ∈ s,w i)^2+3*(A*δ*(∑ i ∈ s,w i))^2 := add_le_add hW
      (mul_le_mul_of_nonneg_left hV₂ (by norm_num))
    _ = _ := by ring

end HalfSpaceKPZ.Polymer
