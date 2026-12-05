module

public import HalfSpaceKPZ.Polymer.OConnellYorGiventalFiniteInsertion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Time-uniform stability of finite-start Givental insertion -/

noncomputable section
public section

open MeasureTheory Real Set
open scoped Interval

namespace HalfSpaceKPZ.Polymer

private theorem log_one_add_integral_exp_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (h : ∀ s ∈ Icc 0 t, f s ≤ g s+d) :
    log (1+∫ s in 0..t, exp (f s)) ≤ log (1+∫ s in 0..t, exp (g s))+d := by
  have hF : 0 ≤ ∫ s in 0..t, exp (f s) := intervalIntegral.integral_nonneg ht (fun _ _ ↦ exp_nonneg _)
  have hG : 0 ≤ ∫ s in 0..t, exp (g s) := intervalIntegral.integral_nonneg ht (fun _ _ ↦ exp_nonneg _)
  have hPos : 0 < 1+∫ s in 0..t, exp (f s) := add_pos_of_pos_of_nonneg zero_lt_one hF
  have hPos' : 0 < 1+∫ s in 0..t, exp (g s) := add_pos_of_pos_of_nonneg zero_lt_one hG
  have hInt : (∫ s in 0..t, exp (f s)) ≤ (∫ s in 0..t, exp (g s+d)) := by
    apply intervalIntegral.integral_mono_on ht ((continuous_exp.comp hf).intervalIntegrable _ _)
      ((continuous_exp.comp (hg.add continuous_const)).intervalIntegrable _ _)
    exact fun s hs ↦ exp_le_exp.mpr (h s hs)
  simp_rw [exp_add,intervalIntegral.integral_mul_const] at hInt
  have hW : (1+∫ s in 0..t, exp (f s)) ≤ (1+∫ s in 0..t, exp (g s))*exp d := by
    nlinarith only [hInt,one_le_exp hd]
  have hLog := log_le_log hPos hW
  rwa [log_mul hPos'.ne' (exp_pos _).ne',log_exp] at hLog

private theorem finiteInsertionCorrection_stability (c e y z : C(ℝ,ℝ)) {t d : ℝ}
    (ht : 0 ≤ t) (hd : 0 ≤ d) (h : ∀ s ∈ Icc 0 t, |(y s-c s)-(z s-e s)| ≤ d) :
    |finiteInsertionCorrection c y t-finiteInsertionCorrection e z t| ≤ d := by
  rw [finiteInsertionCorrection_apply,finiteInsertionCorrection_apply,max_eq_right ht]
  have h₁ := log_one_add_integral_exp_le (y.continuous.sub c.continuous) (z.continuous.sub e.continuous)
    ht hd (fun s hs ↦ by change y s-c s ≤ z s-e s+d; linarith [(abs_le.mp (h s hs)).2])
  have h₂ := log_one_add_integral_exp_le (z.continuous.sub e.continuous) (y.continuous.sub c.continuous)
    ht hd (fun s hs ↦ by change z s-e s ≤ y s-c s+d; linarith [(abs_le.mp (h s hs)).1])
  simp only [Pi.sub_apply] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Uniform control of input offsets gives uniform control of the
whole finite insertion through the observation time. The bound has
no dependence on the size of the cutoff or spatial starting rows. -/
theorem oyGiventalFiniteInsertion_stability (n : ℕ) (x x' : Fin (n+1) → ℝ)
    (y z : Fin n → C(ℝ,ℝ)) (w v : C(ℝ,ℝ)) {a δ β γ : ℝ}
    (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hX : ∀ i, |x i-x' i| ≤ δ)
    (hY : ∀ i s, s ∈ Icc 0 a → |y i s-z i s| ≤ β)
    (hW : ∀ s ∈ Icc 0 a, |(w s-w 0)-(v s-v 0)| ≤ γ)
    {t : ℝ} (ht : t ∈ Icc 0 a) (i : Fin (n+1)) :
    |oyGiventalFiniteInsertion n x y w i t-oyGiventalFiniteInsertion n x' z v i t| ≤ 4^(n+1)*(δ+β+γ) := by
  induction n generalizing w v γ with
  | zero =>
    rw [oyGiventalFiniteInsertion_apply_zero,oyGiventalFiniteInsertion_apply_zero,
      finiteInsertionDriver_apply,finiteInsertionDriver_apply]
    apply abs_le.mpr
    have h₁ := abs_le.mp (hX i)
    have h₂ := abs_le.mp (hW t ht)
    norm_num
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  | succ n ih =>
    let d := finiteInsertionDriver (x 0) w
    let e := finiteInsertionDriver (x' 0) v
    let c := finiteInsertionCorrection d (y 0)
    let f := finiteInsertionCorrection e (z 0)
    have hD (s : ℝ) (hs : s ∈ Icc 0 a) : |d s-e s| ≤ δ+γ := by
      change |finiteInsertionDriver (x 0) w s-finiteInsertionDriver (x' 0) v s| ≤ _
      rw [finiteInsertionDriver_apply,finiteInsertionDriver_apply]
      have h₁ := abs_le.mp (hX 0)
      have h₂ := abs_le.mp (hW s hs)
      exact abs_le.mpr ⟨by linarith [h₁.1,h₂.1],by linarith [h₁.2,h₂.2]⟩
    have hC (s : ℝ) (hs : s ∈ Icc 0 a) : |c s-f s| ≤ β+δ+γ := by
      apply finiteInsertionCorrection_stability _ _ _ _ hs.1 (by linarith)
      intro r hr
      have hr' : r ∈ Icc (0:ℝ) a := ⟨hr.1,hr.2.trans hs.2⟩
      have h₁ := abs_le.mp (hY 0 r hr')
      have h₂ := abs_le.mp (hD r hr')
      exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
    have hBase : 2 ≤ (4:ℝ)^(n+1+1) := by
      rw [pow_succ]
      have hPow : 1 ≤ (4:ℝ)^(n+1) := one_le_pow₀ (by norm_num)
      linarith
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [oyGiventalFiniteInsertion_apply_head,oyGiventalFiniteInsertion_apply_head]
      change |(d t+c t)-(e t+f t)| ≤ 4^(n+1+1)*(δ+β+γ)
      have h₁ := abs_le.mp (hD t ht)
      have h₂ := abs_le.mp (hC t ht)
      apply (show |(d t+c t)-(e t+f t)| ≤ 2*(δ+β+γ) from
        abs_le.mpr ⟨by linarith [h₁.1,h₂.1],by linarith [h₁.2,h₂.2]⟩).trans
      exact mul_le_mul_of_nonneg_right hBase (by linarith)
    · let γ' := 3*β+δ+γ
      have hγ' : 0 ≤ γ' := by dsimp [γ']; positivity
      have hw' (s : ℝ) (hs : s ∈ Icc 0 a) :
          |((y 0-c) s-(y 0-c) 0)-((z 0-f) s-(z 0-f) 0)| ≤ γ' := by
        have h0 : (0:ℝ) ∈ Icc 0 a := ⟨le_rfl,hs.1.trans hs.2⟩
        have h₁ := abs_le.mp (hY 0 s hs)
        have h₂ := abs_le.mp (hY 0 0 h0)
        have h₃ := abs_le.mp (hC s hs)
        change |y 0 s-c s-(y 0 0-c 0)-(z 0 s-f s-(z 0 0-f 0))| ≤ γ'
        rw [show c 0 = 0 from finiteInsertionCorrection_zero d (y 0),
          show f 0 = 0 from finiteInsertionCorrection_zero e (z 0)]
        dsimp [γ']
        exact abs_le.mpr ⟨by linarith [h₁.1,h₂.2,h₃.2],by linarith [h₁.2,h₂.1,h₃.1]⟩
      rw [oyGiventalFiniteInsertion_apply_tail,oyGiventalFiniteInsertion_apply_tail]
      change |oyGiventalFiniteInsertion n (Fin.tail x) (Fin.tail y) (y 0-c) j t-
        oyGiventalFiniteInsertion n (Fin.tail x') (Fin.tail z) (z 0-f) j t| ≤ 4^(n+1+1)*(δ+β+γ)
      apply (show _ ≤ 4^(n+1)*(δ+β+γ') from ih _ _ _ _ _ _ hγ' (fun i ↦ hX i.succ)
        (fun i s hs ↦ hY i.succ s hs) hw' j).trans
      have hLE : δ+β+γ' ≤ 4*(δ+β+γ) := by dsimp [γ']; linarith
      calc
        _ ≤ (4:ℝ)^(n+1)*(4*(δ+β+γ)) := mul_le_mul_of_nonneg_left hLE (pow_nonneg (by norm_num) _)
        _ = _ := by rw [pow_succ (4:ℝ) (n+1),mul_assoc]

end HalfSpaceKPZ.Polymer
