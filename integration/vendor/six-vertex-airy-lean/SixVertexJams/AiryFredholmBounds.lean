import SixVertexJams.AiryDecay
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Absolutely summable Fredholm coefficients

Factoring the spatial decay from both matrix indices leaves uniformly
bounded entries. Hadamard's determinant bound then gives a summable
majorant for the factorially normalized correlation integrals.
-/

namespace SixVertexJams.Airy

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

private theorem abs_det_le_of_entry_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, |M i j| ≤ C) :
    |M.det| ≤ (Real.sqrt n * C) ^ n := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v (j : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => M i j)
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨by simp⟩
  let o := b.toBasis.orientation
  have he : b.toBasis.toMatrix v = M := by
    ext i j
    exact congrFun rfl i
  have hd := o.abs_volumeForm_apply_le v
  rw [o.volumeForm_robust' b, Module.Basis.det_apply, he] at hd
  have hnorm (j : Fin n) : ‖v j‖ ≤ Real.sqrt n * C := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hC)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc
      (∑ i : Fin n, ‖v j i‖ ^ 2) ≤ ∑ _ : Fin n, C ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (h i j) _
      _ = n * C ^ 2 := by simp [nsmul_eq_mul]
  calc
    |M.det| ≤ ∏ i, ‖v i‖ := hd
    _ ≤ ∏ _ : Fin n, Real.sqrt n * C :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hnorm i)
    _ = _ := by simp

/-- The Hadamard majorant divided by a factorial is summable for every
finite value of the additional exponential factor. -/
theorem summable_fredholmMajorant {C : ℝ} (hC : 0 ≤ C) :
    Summable (fun n : ℕ => (Real.sqrt n * C) ^ n / (n.factorial : ℝ)) := by
  let a := Real.sqrt (Real.exp 1) * C
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) hC
  let f (n : ℕ) := a ^ n / Real.sqrt (n.factorial : ℝ)
  have hf : Summable f := by
    apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * a) ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnp : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hs : 2 * a ≤ Real.sqrt ((n : ℝ) + 1) := by
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      linarith
    have hsn : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    rw [show ‖f (n + 1)‖ = f (n + 1) by exact Real.norm_of_nonneg (by unfold f; positivity),
        show ‖f n‖ = f n by exact Real.norm_of_nonneg (by unfold f; positivity)]
    dsimp only [f]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity),
      pow_succ, div_mul_eq_div_div]
    have hh : a / Real.sqrt ((n : ℝ) + 1) ≤ 1 / 2 := by
      apply (div_le_iff₀ hsn).2
      linarith
    calc
      _ = (a ^ n / Real.sqrt (n.factorial : ℝ)) * (a / Real.sqrt ((n : ℝ) + 1)) := by ring
      _ ≤ (a ^ n / Real.sqrt (n.factorial : ℝ)) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hf
  intro n
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hd := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  apply le_of_sq_le_sq _ (by unfold f; positivity)
  have hsn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  dsimp only [f, a]
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm n 2, pow_mul, pow_mul]
  simp only [mul_pow, Real.sq_sqrt hsn, Real.sq_sqrt (Real.exp_nonneg _), Real.sq_sqrt hn.le,
    ← Real.exp_nat_mul, mul_one]
  have hl := mul_le_mul_of_nonneg_left hd (show 0 ≤ (C ^ 2) ^ n by positivity)
  convert div_le_div_of_nonneg_right hl hn.le using 1 <;> ring

private theorem finiteTime_uniform_kernel_bound (T : Finset ℝ) (x₀ : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ s t : T, ∀ x y : ℝ, x₀ ≤ x → x₀ ≤ y →
      |extendedKernel s.val x t.val y| ≤ K * Real.exp (-c * x) * Real.exp (-c * y) := by
  classical
  let J := T × T
  have hb (i : J) := exists_extendedKernel_exp_bound i.1.val i.2.val
  choose d B hd hB hE using hb
  let c := (1 + ∑ i : J, (d i)⁻¹)⁻¹
  have hS : 0 ≤ ∑ i : J, (d i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hd i).le
  have hDen : 0 < 1 + ∑ i : J, (d i)⁻¹ := by linarith
  have hc : 0 < c := inv_pos.mpr hDen
  have hcd (i : J) : c ≤ d i := by
    apply (inv_le_comm₀ hDen (hd i)).2
    have hj : (d i)⁻¹ ≤ ∑ j : J, (d j)⁻¹ :=
      Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hd j).le) (Finset.mem_univ i)
    linarith
  let b (i : J) := B i * Real.exp (-(d i - c) * (2 * x₀))
  have hb₀ (i : J) : 0 ≤ b i := mul_nonneg (hB i) (Real.exp_nonneg _)
  let K := ∑ i : J, b i
  refine ⟨c, K, hc, Finset.sum_nonneg (fun i _ => hb₀ i), ?_⟩
  intro s t x y hx hy
  let i : J := (s,t)
  have hK : b i ≤ K := Finset.single_le_sum (fun j _ => hb₀ j) (Finset.mem_univ i)
  calc
    |extendedKernel s.val x t.val y| ≤ B i * Real.exp (-(d i) * (x + y)) := hE i x y
    _ = B i * Real.exp (-(d i - c) * (x + y)) *
          (Real.exp (-c * x) * Real.exp (-c * y)) := by
      rw [← Real.exp_add (-c * x), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ K * (Real.exp (-c * x) * Real.exp (-c * y)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ hK
      apply mul_le_mul_of_nonneg_left _ (hB i)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (by linarith) (by linarith [hcd i])
    _ = _ := by ring

theorem measurable_correlationDensity (T : Finset ℝ) (n : ℕ) :
    Measurable (correlationDensity T n) := by
  unfold correlationDensity
  simp only [Matrix.det_apply',Matrix.of_apply]
  apply Finset.measurable_fun_sum
  intro σ _
  apply measurable_const.mul
  change Measurable (fun a : Fin n → T × ℝ => ∏ i : Fin n,
    extendedKernel (a (σ i)).1.val (a (σ i)).2 (a i).1.val (a i).2)
  apply Finset.measurable_fun_prod
  intro j _
  have h (i : Fin n) : Measurable (fun z : Fin n → T × ℝ => ((z i).1.val, (z i).2)) :=
    (measurable_subtype_coe.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
      (measurable_snd.comp (measurable_pi_apply i))
  exact measurable_extendedKernel.comp ((h (σ j)).prodMk (h j))

/-- Factoring a positive envelope out of both matrix indices leaves a
uniformly bounded matrix to which the Hadamard estimate applies. -/
theorem abs_det_le_of_product_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, |A i j| ≤ K * v i * v j) :
    |A.det| ≤ (Real.sqrt n * K) ^ n * ∏ i, (v i) ^ 2 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => A i j / (v i * v j)
  have hM (i j : Fin n) : |M i j| ≤ K := by
    unfold M
    rw [Matrix.of_apply, abs_div, abs_of_pos (mul_pos (hv i) (hv j)), div_le_iff₀ (mul_pos (hv i) (hv j))]
    simpa only [mul_assoc] using h i j
  have he : A = Matrix.diagonal v * M * Matrix.diagonal v := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, M,Matrix.of_apply]
    field_simp [(hv i).ne', (hv j).ne']
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, abs_mul, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => (hv i).le)]
  rw [mul_comm (∏ i, v i) |M.det|, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [← pow_two]
  exact mul_le_mul_of_nonneg_right (abs_det_le_of_entry_bound M hK hM) (by positivity)

private theorem abs_correlationDensity_le (T : Finset ℝ) (n : ℕ) (z : Fin n → T × ℝ)
    {c K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, |extendedKernel (z i).1.val (z i).2 (z j).1.val (z j).2| ≤
      K * Real.exp (-c * (z i).2) * Real.exp (-c * (z j).2)) :
    |correlationDensity T n z| ≤ (Real.sqrt n * K) ^ n *
      ∏ i, Real.exp (-(2 * c) * (z i).2) := by
  have hB := abs_det_le_of_product_bound
    (Matrix.of fun i j : Fin n => extendedKernel (z i).1.val (z i).2 (z j).1.val (z j).2)
    (fun i => Real.exp (-c * (z i).2)) (fun _ => Real.exp_pos _) hK h
  have hEach (i : Fin n) : Real.exp (-c * (z i).2) ^ 2 = Real.exp (-(2 * c) * (z i).2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simpa only [hEach, correlationDensity] using hB

/-- Tonelli's theorem for products of a nonnegative function in each of
finitely many coordinates. -/
theorem lintegral_pi_fin_prod {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {f : X → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    (∫⁻ x : Fin n → X, ∏ i, f (x i) ∂Measure.pi (fun _ : Fin n => μ)) =
      (∫⁻ x, f x ∂μ) ^ n := by
  induction n with
  | zero =>
      rw [Measure.pi_of_empty]
      simp
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) (0 : Fin (n + 1))
      have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (0 : Fin (n + 1))
      rw [← (he.symm e).lintegral_comp_emb e.symm.measurableEmbedding]
      have hpoint (z : X × (Fin n → X)) :
          (∏ i, f (e.symm z i)) = f z.1 * ∏ i, f (z.2 i) := by
        rw [Fin.prod_univ_succ]
        have h₁ : e.symm z (0 : Fin (n + 1)) = z.1 :=
          congrArg Prod.fst (e.apply_symm_apply z)
        have h₂ (i : Fin n) : e.symm z i.succ = z.2 i := by
          exact congrFun (congrArg Prod.snd (e.apply_symm_apply z)) i
        simp only [h₁, h₂]
      change (∫⁻ z : X × (Fin n → X), (∏ i, f (e.symm z i))
          ∂μ.prod (Measure.pi (fun _ : Fin n => μ))) = _
      simp_rw [hpoint]
      let g (x : Fin n → X) := ∏ i, f (x i)
      have hg : Measurable g := Finset.measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply i)
      change (∫⁻ z : X × (Fin n → X), f z.1 * g z.2
        ∂μ.prod (Measure.pi (fun _ : Fin n => μ))) = _
      rw [lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
      change (∫⁻ x, f x ∂μ) * (∫⁻ x : Fin n → X, ∏ i, f (x i)
        ∂Measure.pi (fun _ : Fin n => μ)) = _
      rw [ih, pow_succ']

/-- The unnormalized integral of the absolute correlation density over a
finite-time region bounded below in height has a uniform Hadamard estimate. -/
theorem exists_correlationDensity_lintegral_bound (T : Finset ℝ) (A : Set (T × ℝ))
    (hA : MeasurableSet A) (x₀ : ℝ) (hx₀ : ∀ z ∈ A, x₀ ≤ z.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫⁻ z : Fin n → T × ℝ, (Set.univ.pi (fun _ : Fin n => A)).indicator
        (fun z => ENNReal.ofReal |correlationDensity T n z|) z
          ∂Measure.pi (fun _ : Fin n => finiteTimeIntensity T)) ≤
        ENNReal.ofReal ((Real.sqrt n * C) ^ n) := by
  classical
  letI : SigmaFinite (finiteTimeIntensity T) := by unfold finiteTimeIntensity; infer_instance
  obtain ⟨c, K, hc, hK, hB⟩ := finiteTime_uniform_kernel_bound T x₀
  let g (x : ℝ) := ENNReal.ofReal (Real.exp (-(2 * c) * x))
  let w (z : T × ℝ) := A.indicator (fun z => g z.2) z
  have hg : Measurable g := ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).measurable)
  have hw : Measurable w := (hg.comp measurable_snd).indicator hA
  let B := ∫⁻ z, w z ∂finiteTimeIntensity T
  have hBfinite : B < ∞ := by
    let J := Ioi (x₀ - 1)
    have hmeas : MeasurableSet J := measurableSet_Ioi
    have hDom (z : T × ℝ) : w z ≤ J.indicator g z.2 := by
      by_cases hz : z ∈ A
      · have hJ : z.2 ∈ J := (sub_lt_self _ zero_lt_one).trans_le (hx₀ z hz)
        simp [w, hz, hJ]
      · simp [w, hz]
    have hInt : IntegrableOn (fun x : ℝ => Real.exp (-(2 * c) * x)) J :=
      integrableOn_exp_mul_Ioi (by linarith) _
    have hf := hInt.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hf
    have hif : (∫⁻ x in J, g x) < ∞ := by
      simpa only [g, Real.enorm_eq_ofReal (Real.exp_nonneg _)] using hf
    refine (lintegral_mono hDom).trans_lt ?_
    let F : T × ℝ → ℝ≥0∞ := fun z => J.indicator g z.2
    have hF : Measurable F := (hg.indicator hmeas).comp measurable_snd
    change (∫⁻ z : T × ℝ, F z ∂Measure.count.prod volume) < ∞
    rw [lintegral_prod F hF.aemeasurable]
    dsimp only [F]
    simp only [lintegral_indicator hmeas]
    rw [lintegral_const, Measure.count_apply_finite _ Set.finite_univ]
    exact ENNReal.mul_lt_top hif (by simp)
  let C := K * B.toReal
  refine ⟨C, mul_nonneg hK ENNReal.toReal_nonneg, fun n => ?_⟩
  let d := ENNReal.ofReal ((Real.sqrt n * K) ^ n)
  have hPt (z : Fin n → T × ℝ) :
      (Set.univ.pi fun _ : Fin n => A).indicator (fun z => ENNReal.ofReal
        |correlationDensity T n z|) z ≤ d * ∏ i, w (z i) := by
    by_cases hz : z ∈ Set.univ.pi (fun _ : Fin n => A)
    · have he (i : Fin n) : z i ∈ A := hz i (Set.mem_univ i)
      rw [Set.indicator_of_mem hz]
      have hbound := abs_correlationDensity_le T n z hK
        (fun i j => hB (z i).1 (z j).1 (z i).2 (z j).2 (hx₀ _ (he i)) (hx₀ _ (he j)))
      have hProd : ENNReal.ofReal (∏ i, Real.exp (-(2 * c) * (z i).2)) =
          ∏ i, w (z i) := by
        rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
        exact Finset.prod_congr rfl fun i _ =>
          (Set.indicator_of_mem (he i) (fun z : T × ℝ => g z.2)).symm
      exact (ENNReal.ofReal_le_ofReal hbound).trans (by
        rw [ENNReal.ofReal_mul (by positivity), hProd])
    · rw [Set.indicator_of_notMem hz]
      exact bot_le
  refine (lintegral_mono hPt).trans_eq ?_
  let G (x : Fin n → T × ℝ) := ∏ i, w (x i)
  have hG : Measurable G := Finset.measurable_fun_prod _ fun i _ => hw.comp (measurable_pi_apply i)
  change (∫⁻ x : Fin n → T × ℝ, d * G x ∂Measure.pi (fun _ : Fin n => finiteTimeIntensity T)) = _
  rw [lintegral_const_mul d hG]
  change d * (∫⁻ x : Fin n → T × ℝ, ∏ i, w (x i)
    ∂Measure.pi (fun _ : Fin n => finiteTimeIntensity T)) = _
  rw [lintegral_pi_fin_prod (finiteTimeIntensity T) hw n]
  change d * B ^ n = _
  rw [← ENNReal.ofReal_toReal hBfinite.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  unfold d C
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  congr 2
  ring

end

end SixVertexJams.Airy
