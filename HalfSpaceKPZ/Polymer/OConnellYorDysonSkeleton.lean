module

public import HalfSpaceKPZ.Polymer.OConnellYorVandermondeHarmonic

/-! # Occupation bounds for the discrete jump chain of Poisson Dyson particles -/

noncomputable section

public section

open Finset Function

namespace HalfSpaceKPZ.Polymer

/-- The normalized one-jump operator, excluding jumps that collide. -/
@[expose] def oyDysonStep {m : ℕ} (f : OYParticleConfiguration m → ℝ)
    (a : OYParticleConfiguration m) : ℝ := by
  classical
  exact ∑ i : Fin m, if h : StrictMono (oySuccessorLevels a i) then
    oyParticleVandermonde ⟨oySuccessorLevels a i,h⟩/((m:ℝ)*oyParticleVandermonde a)*
      f ⟨oySuccessorLevels a i,h⟩ else 0

theorem oyDysonStep_monotone {m : ℕ} :
    Monotone (oyDysonStep : (OYParticleConfiguration m → ℝ) → OYParticleConfiguration m → ℝ) := by
  classical
  intro f g h a
  unfold oyDysonStep
  apply sum_le_sum
  intro i _
  split
  · exact mul_le_mul_of_nonneg_left (h _) (div_nonneg (oyParticleVandermonde_pos _).le
      (mul_nonneg (Nat.cast_nonneg _) (oyParticleVandermonde_pos _).le))
  · rfl

theorem oyDysonStep_const {m : ℕ} (hm : 0 < m) (z : ℝ) :
    oyDysonStep (fun _ : OYParticleConfiguration m ↦ z) = fun _ ↦ z := by
  classical
  funext a
  unfold oyDysonStep
  have h (i : Fin m) : (if h : StrictMono (oySuccessorLevels a i) then
    oyParticleVandermonde ⟨oySuccessorLevels a i,h⟩/((m:ℝ)*oyParticleVandermonde a)*z else 0) =
      (Matrix.vandermonde fun j ↦ (oySuccessorLevels a i j:ℝ)).det/((m:ℝ)*oyParticleVandermonde a)*z := by
    split
    · rfl
    · rw [det_vandermonde_oySuccessorLevels_eq_zero _ _ ‹_›, zero_div,zero_mul]
  simp only [h, ← sum_mul, ← sum_div, sum_det_vandermonde_oySuccessorLevels,
    div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (oyParticleVandermonde_pos _).ne'),one_mul]

theorem oyDysonStep_sub {m : ℕ} (f g : OYParticleConfiguration m → ℝ) :
    oyDysonStep (f-g) = oyDysonStep f-oyDysonStep g := by
  classical
  funext a
  change oyDysonStep (f-g) a = oyDysonStep f a-oyDysonStep g a
  unfold oyDysonStep
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp [*,mul_sub]

theorem oyDysonStep_const_mul {m : ℕ} (z : ℝ) (f : OYParticleConfiguration m → ℝ) :
    oyDysonStep (fun a ↦ z*f a) = fun a ↦ z*oyDysonStep f a := by
  classical
  funext a
  unfold oyDysonStep
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  split
  · simp [*,mul_left_comm]
  · simp [*]

theorem oyDysonStep_iterate_const {m : ℕ} (hm : 0 < m) (z : ℝ) (n : ℕ) :
    oyDysonStep^[n] (fun _ : OYParticleConfiguration m ↦ z) = fun _ ↦ z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, oyDysonStep_const hm]

theorem oyDysonStep_iterate_const_mul {m : ℕ} (z : ℝ) (f : OYParticleConfiguration m → ℝ) (n : ℕ) :
    oyDysonStep^[n] (fun a ↦ z*f a) = fun a ↦ z*oyDysonStep^[n] f a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply',ih,oyDysonStep_const_mul]

theorem oyDysonStep_iterate_sub {m : ℕ} (f g : OYParticleConfiguration m → ℝ) (n : ℕ) :
    oyDysonStep^[n] (f-g) = oyDysonStep^[n] f-oyDysonStep^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply',ih,oyDysonStep_sub]

theorem oyDysonStep_iterate_nonneg {m : ℕ} (hm : 0 < m)
    {f : OYParticleConfiguration m → ℝ} (hf : 0 ≤ f) (n : ℕ) : 0 ≤ oyDysonStep^[n] f := by
  have h : (fun _ : OYParticleConfiguration m ↦ (0:ℝ)) ≤ f := hf
  change (fun _ : OYParticleConfiguration m ↦ (0:ℝ)) ≤ oyDysonStep^[n] f
  simpa only [oyDysonStep_iterate_const hm] using oyDysonStep_monotone.iterate n h

private theorem oyDysonStep_ge_single {m : ℕ} {f : OYParticleConfiguration m → ℝ}
    (hf : 0 ≤ f) (a : OYParticleConfiguration m) (i : Fin m) (hi : StrictMono (oySuccessorLevels a i)) :
    oyParticleVandermonde ⟨oySuccessorLevels a i,hi⟩/((m:ℝ)*oyParticleVandermonde a)*
      f ⟨oySuccessorLevels a i,hi⟩ ≤ oyDysonStep f a := by
  classical
  unfold oyDysonStep
  refine (le_of_eq ?_).trans (single_le_sum (f := fun j : Fin m ↦ if h : StrictMono (oySuccessorLevels a j) then _ else 0)
    (fun j _ ↦ ?_) (mem_univ i))
  · rw [dite_eq_left hi]
  · split
    · exact mul_nonneg (div_nonneg (oyParticleVandermonde_pos _).le
        (mul_nonneg (Nat.cast_nonneg _) (oyParticleVandermonde_pos _).le)) (hf _)
    · rfl

/-- Move the highest `k` particles up by one while preserving strict ordering. -/
@[expose] def oyTopShift {m : ℕ} (a : OYParticleConfiguration m) (k : ℕ) : OYParticleConfiguration m where
  level i := a.level i + if m-k ≤ i.val then 1 else 0
  strictMono := by
    intro i j hij
    have h := a.strictMono hij
    change a.level i + (if m-k ≤ i.val then 1 else 0) < a.level j + (if m-k ≤ j.val then 1 else 0)
    by_cases hi : m-k ≤ i.val
    · rw [ite_eq_left hi, ite_eq_left (hi.trans hij.le)]
      omega
    · rw [ite_eq_right hi]
      omega

@[simp] theorem oyTopShift_zero {m : ℕ} (a : OYParticleConfiguration m) : oyTopShift a 0 = a := by
  ext i
  simp [oyTopShift,not_le_of_gt i.isLt]

theorem oyTopShift_all_level {m : ℕ} (a : OYParticleConfiguration m) (i : Fin m) :
    (oyTopShift a m).level i = a.level i+1 := by simp [oyTopShift]

theorem oyParticleVandermonde_oyTopShift_all {m : ℕ} (a : OYParticleConfiguration m) :
    oyParticleVandermonde (oyTopShift a m) = oyParticleVandermonde a := by
  simp only [oyParticleVandermonde,oyTopShift_all_level,Nat.cast_add,Nat.cast_one,
    Matrix.det_vandermonde_add]

private theorem oySuccessorLevels_oyTopShift {m k : ℕ} (a : OYParticleConfiguration m)
    (hk : k < m) :
    oySuccessorLevels (oyTopShift a k) ⟨m-(k+1),by omega⟩ = (oyTopShift a (k+1)).level := by
  classical
  let i : Fin m := ⟨m-(k+1),by omega⟩
  change oySuccessorLevels (oyTopShift a k) i = _
  funext j
  by_cases h : j = i
  · subst j
    simp only [oySuccessorLevels,Function.update_self,oyTopShift]
    have hi : ¬ m-k ≤ i.val := by dsimp [i]; omega
    have hi' : m-(k+1) ≤ i.val := le_rfl
    rw [ite_eq_right hi,ite_eq_left hi',add_zero]
  · have hVal : j.val ≠ m-(k+1) := fun hv ↦ h (Fin.ext hv)
    simp only [oySuccessorLevels,Function.update_of_ne h,oyTopShift]
    have he : (m-k ≤ j.val) = (m-(k+1) ≤ j.val) := propext (by omega)
    simp only [he]

private theorem oyDysonStep_iterate_ge_topShift {m : ℕ} (hm : 0 < m)
    {f : OYParticleConfiguration m → ℝ} (hf : 0 ≤ f) (a : OYParticleConfiguration m) (n : ℕ) :
    ∀ k : ℕ, k+n ≤ m →
      oyDysonStep^[n] f (oyTopShift a k) ≥
        oyParticleVandermonde (oyTopShift a (k+n))/oyParticleVandermonde (oyTopShift a k)/(m:ℝ)^n *
          f (oyTopShift a (k+n)) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  induction n with
  | zero => intro k _; simp [(oyParticleVandermonde_pos _).ne']
  | succ n ih =>
    intro k hkn
    have hk : k < m := by omega
    let i : Fin m := ⟨m-(k+1),by omega⟩
    have he : oySuccessorLevels (oyTopShift a k) i = (oyTopShift a (k+1)).level :=
      oySuccessorLevels_oyTopShift a hk
    have hi : StrictMono (oySuccessorLevels (oyTopShift a k) i) := he ▸ (oyTopShift a (k+1)).strictMono
    have hShift : (⟨oySuccessorLevels (oyTopShift a k) i,hi⟩ : OYParticleConfiguration m) = oyTopShift a (k+1) :=
      OYParticleConfiguration.ext he
    have hStep := oyDysonStep_ge_single (oyDysonStep_iterate_nonneg hm hf n) (oyTopShift a k) i hi
    rw [hShift] at hStep
    have hTail := ih (k+1) (by omega)
    rw [show k+1+n = k+n.succ by omega] at hTail
    rw [iterate_succ_apply']
    refine hStep.trans' ((mul_le_mul_of_nonneg_left hTail (div_nonneg (oyParticleVandermonde_pos _).le
      (mul_nonneg hm'.le (oyParticleVandermonde_pos _).le))).trans' (le_of_eq ?_))
    rw [pow_succ]
    field_simp [(oyParticleVandermonde_pos (oyTopShift a k)).ne',
      (oyParticleVandermonde_pos (oyTopShift a (k+1))).ne',hm'.ne']

/-- The monotone jump chain increments every coordinate by one with
probability at least `m⁻ᵐ` over `m` successive jumps. -/
theorem oyDysonStep_iterate_ge_shift {m : ℕ} (hm : 0 < m)
    {f : OYParticleConfiguration m → ℝ} (hf : 0 ≤ f) (a : OYParticleConfiguration m) :
    (m:ℝ)⁻¹^m * f (oyTopShift a m) ≤ oyDysonStep^[m] f a := by
  simpa [oyParticleVandermonde_oyTopShift_all,(oyParticleVandermonde_pos a).ne',← inv_pow, one_div]
    using oyDysonStep_iterate_ge_topShift hm hf a m 0 (Nat.zero_add m).le

/-- Indicator of a given particle occupying a specified level. -/
@[expose] def oyDysonAtLevel {m : ℕ} (i : Fin m) (y : ℕ) (a : OYParticleConfiguration m) : ℝ :=
  if a.level i = y then 1 else 0

private def oyDysonAboveLevel {m : ℕ} (i : Fin m) (y : ℕ) (a : OYParticleConfiguration m) : ℝ :=
  if y < a.level i then 1 else 0

private theorem oyDysonAboveLevel_nonneg {m : ℕ} (i : Fin m) (y : ℕ) : 0 ≤ oyDysonAboveLevel i y := by
  intro a; unfold oyDysonAboveLevel; split <;> norm_num

private theorem oyDysonAboveLevel_le_one {m : ℕ} (i : Fin m) (y : ℕ) :
    oyDysonAboveLevel i y ≤ (fun _ ↦ 1) := by
  intro a; unfold oyDysonAboveLevel; split <;> norm_num

private theorem oyDysonAboveLevel_le_step {m : ℕ} (hm : 0 < m) (i : Fin m) (y : ℕ) :
    oyDysonAboveLevel i y ≤ oyDysonStep (oyDysonAboveLevel i y) := by
  classical
  intro a
  have hNonneg : 0 ≤ oyDysonStep (oyDysonAboveLevel i y) a := by
    have h₀ := oyDysonStep_iterate_nonneg hm (oyDysonAboveLevel_nonneg i y) 1 a
    change 0 ≤ oyDysonStep^[1] (oyDysonAboveLevel i y) a at h₀
    simpa only [iterate_one] using h₀
  by_cases h : y < a.level i
  · have hstep : oyDysonStep (oyDysonAboveLevel i y) a = oyDysonStep (fun _ ↦ 1) a := by
      unfold oyDysonStep
      apply sum_congr rfl
      intro j _
      split
      · rw [oyDysonAboveLevel, ite_eq_left]
        change y < oySuccessorLevels a j i
        by_cases hij : i = j
        · subst j; simp [oySuccessorLevels,Nat.lt_succ_of_lt h]
        · simpa [oySuccessorLevels,Function.update_of_ne hij] using h
      · rfl
    simp [oyDysonAboveLevel,h,hstep,oyDysonStep_const hm]
  · simpa [oyDysonAboveLevel,h] using hNonneg

private theorem oyDysonAtLevel_le_advance {m : ℕ} (hm : 0 < m) (i : Fin m) (y : ℕ) :
    (fun a ↦ (m:ℝ)⁻¹^m * oyDysonAtLevel i y a) ≤
      oyDysonStep^[m] (oyDysonAboveLevel i y)-oyDysonAboveLevel i y := by
  intro a
  by_cases h : a.level i = y
  · have hPot := oyDysonStep_iterate_ge_shift hm (oyDysonAboveLevel_nonneg i y) a
    simpa [oyDysonAtLevel,oyDysonAboveLevel,h,oyTopShift_all_level] using hPot
  · have hMono : ∀ n, oyDysonAboveLevel i y ≤ oyDysonStep^[n] (oyDysonAboveLevel i y) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply']
        exact (oyDysonAboveLevel_le_step hm i y).trans (oyDysonStep_monotone ih)
    simpa [oyDysonAtLevel,h] using sub_nonneg.mpr (hMono m a)

/-- Uniform bounded total discrete occupation: a fixed coordinate spends at
most `m*m^m` jump epochs in expectation at any specified level. -/
theorem sum_range_oyDysonStep_atLevel_le {m : ℕ} (hm : 0 < m) (a : OYParticleConfiguration m)
    (i : Fin m) (y N : ℕ) :
    (∑ n ∈ range N, oyDysonStep^[n] (oyDysonAtLevel i y) a) ≤ (m:ℝ)*(m:ℝ)^m := by
  let q := (m:ℝ)⁻¹^m
  let z (n : ℕ) := oyDysonStep^[n] (oyDysonAboveLevel i y) a
  have hq : 0 < q := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) _
  have hz₀ (n : ℕ) : 0 ≤ z n := oyDysonStep_iterate_nonneg hm (oyDysonAboveLevel_nonneg i y) n a
  have hz₁ (n : ℕ) : z n ≤ 1 := by
    have h := oyDysonStep_monotone.iterate n (oyDysonAboveLevel_le_one i y) a
    simpa only [oyDysonStep_iterate_const hm] using h
  have hStep (n : ℕ) : q * oyDysonStep^[n] (oyDysonAtLevel i y) a ≤ z (n+m)-z n := by
    have h := oyDysonStep_monotone.iterate n (oyDysonAtLevel_le_advance hm i y) a
    simpa only [q,z,oyDysonStep_iterate_const_mul,oyDysonStep_iterate_sub,← iterate_add_apply,Pi.sub_apply] using h
  have hTel : (∑ n ∈ range N, (z (n+m)-z n)) = (∑ j ∈ range m, z (N+j))-(∑ j ∈ range m, z j) := by
    rw [sum_sub_distrib]
    have he := (sum_range_add z m N).symm.trans (by rw [Nat.add_comm m N, sum_range_add])
    simp_rw [Nat.add_comm m] at he
    linarith
  have hBound : q * ∑ n ∈ range N, oyDysonStep^[n] (oyDysonAtLevel i y) a ≤ (m:ℝ) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ n ∈ range N, (z (n+m)-z n) := sum_le_sum fun n _ ↦ hStep n
      _ ≤ ∑ j ∈ range m, z (N+j) := by rw [hTel]; exact sub_le_self _ (sum_nonneg fun j _ ↦ hz₀ j)
      _ ≤ ∑ _ ∈ range m, (1:ℝ) := sum_le_sum fun j _ ↦ hz₁ _
      _ = _ := by simp
  apply (mul_le_mul_iff_right₀ hq).mp
  refine hBound.trans (le_of_eq ?_)
  simp only [q, inv_pow, mul_left_comm ((m:ℝ)^m)⁻¹, inv_mul_cancel₀
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℝ) ≠ 0)), mul_one]

end HalfSpaceKPZ.Polymer
