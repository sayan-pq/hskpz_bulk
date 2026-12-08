import AggarwalHuang.StieltjesJetBasis
import AggarwalHuang.StieltjesConvolutionMass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Complex Contraction Inverse, Cauchy Derivative Bounds, and Semicircle Continuity Equation

This module supplies the complex-analytic and subordination tools for Pillar 2 Module 2b:

1. **Cauchy iterated derivative bound (`complex_cauchy_iteratedDeriv_bound`)**:
   By induction on `k` using `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`, any holomorphic
   function `f` bounded by `M` on `Metric.ball c R` satisfies `‖iteratedDeriv k f c‖ ≤ cauchyConst k * M / R ^ k`.
2. **Quantitative complex ball inverse (`complex_ball_inverse`)**:
   Any holomorphic `f` on `Metric.ball c r` with `‖deriv f z - 1‖ ≤ 3 / 8` admits a unique holomorphic
   inverse `g` on `Metric.ball (f c) (r / 3)` mapping into `Metric.ball c (3 * r / 4)`.
3. **Taylor jet equality from remainder bound (`iteratedDeriv_eq_of_sub_le_pow`)**:
   If `|f x - g x| ≤ C * |x - x₀| ^ K` near `x₀` for `ContDiffAt ℝ K` functions, then
   `iteratedDeriv j f x₀ = iteratedDeriv j g x₀` for all `j < K`.
4. **Subordination uniqueness (`stieltjesSubordination_eq_of_characteristic_eq`)**:
   Any `w` with `0 < w.im` solving `stieltjesCharacteristic μ τ w = (x : ℂ)` equals
   `stieltjesSubordination μ hμ hτ (x : ℂ)`.
5. **Semicircle free convolution continuity equation (`semicircleFreeConvolution_tail_sub_eq_integral`)**:
   For any compactly supported finite `μ ≠ 0` and `0 < τ₁ ≤ τ₂`,
   `ν_{τ₂}.real (Ioi x) - ν_{τ₁}.real (Ioi x) = ∫ τ in τ₁..τ₂, -u(τ, x) * ρ(τ, x)`.
-/

namespace AggarwalHuang

open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

/-! ### Part 1: Cauchy Iterated Derivative Bound & Complex Ball Inverse -/

/-- Universal geometric factor for the inductive Cauchy derivative estimate. -/
def cauchyConst : ℕ → ℝ
  | 0 => 1
  | k + 1 => 4 * (2 : ℝ) ^ k * cauchyConst k

lemma cauchyConst_pos (k : ℕ) : 0 < cauchyConst k := by
  induction k with
  | zero => simp [cauchyConst]
  | succ k ih => simp only [cauchyConst]; positivity

/-- Cauchy iterated derivative estimate on a complex open disk. -/
theorem complex_cauchy_iteratedDeriv_bound (k : ℕ) {c : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.ball c R))
    (hb : ∀ z ∈ Metric.ball c R, ‖f z‖ ≤ M) :
    ‖iteratedDeriv k f c‖ ≤ cauchyConst k * M / R ^ k := by
  induction k generalizing c R M f with
  | zero =>
    simp only [iteratedDeriv_zero, cauchyConst, one_mul, pow_zero, div_one]
    exact hb c (Metric.mem_ball_self hR)
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hR2 : 0 < R / 2 := half_pos hR
    have hR4 : 0 < R / 4 := by positivity
    have hSub : Metric.ball c (R / 2) ⊆ Metric.ball c R := Metric.ball_subset_ball (by linarith)
    have hdDeriv : DifferentiableOn ℂ (deriv f) (Metric.ball c (R / 2)) :=
      (hd.deriv Metric.isOpen_ball).mono hSub
    have hDerivBd : ∀ z ∈ Metric.ball c (R / 2), ‖deriv f z‖ ≤ 4 * M / R := by
      intro z hz
      have hClosedSub : Metric.closedBall z (R / 4) ⊆ Metric.ball c R := by
        intro w hw
        rw [Metric.mem_ball] at hz ⊢
        rw [Metric.mem_closedBall] at hw
        calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
          _ < R / 4 + R / 2 := add_lt_add_of_le_of_lt hw hz
          _ < R := by linarith
      have hDiffCl : DiffContOnCl ℂ f (Metric.ball z (R / 4)) := by
        refine ⟨hd.mono (Metric.ball_subset_closedBall.trans hClosedSub), ?_⟩
        exact (hd.continuousOn).mono (Metric.closure_ball_subset_closedBall.trans hClosedSub)
      have hSph : ∀ w ∈ Metric.sphere z (R / 4), ‖f w‖ ≤ M := fun w hw =>
        hb w (hClosedSub (Metric.sphere_subset_closedBall hw))
      have hStep := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR4 hDiffCl hSph
      refine hStep.trans_eq ?_
      field_simp [hR.ne']
    have hIH := ih hR2 (by positivity : 0 ≤ 4 * M / R) hdDeriv hDerivBd
    refine hIH.trans_eq ?_
    simp only [cauchyConst, div_pow, pow_succ]
    field_simp [hR.ne']

/-- Quantitative holomorphic inverse function theorem on an open disk via Banach contraction. -/
theorem complex_ball_inverse {c d : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (Metric.ball c r)) (hfc : f c = d)
    (hLip : ∀ z ∈ Metric.ball c r, ‖deriv f z - 1‖ ≤ 3 / 8) :
    (∀ z₁ ∈ Metric.ball c r, ∀ z₂ ∈ Metric.ball c r, (5 / 8 : ℝ) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖) ∧
    ∃ g : ℂ → ℂ,
      g d = c ∧
      DifferentiableOn ℂ g (Metric.ball d (r / 3)) ∧
      ∀ w ∈ Metric.ball d (r / 3),
        g w ∈ Metric.ball c (3 * r / 4) ∧
        f (g w) = w ∧
        deriv g w = (deriv f (g w))⁻¹ := by
  have hDiffAt : ∀ z ∈ Metric.ball c r, DifferentiableAt ℂ f z := fun z hz =>
    hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  -- `h(z) = z - f(z)` is `(3/8)`-Lipschitz on `Metric.ball c r`.
  let h : ℂ → ℂ := fun z => z - f z
  have hhDiff : ∀ z ∈ Metric.ball c r, DifferentiableAt ℂ h z := fun z hz =>
    (differentiableAt_id).sub (hDiffAt z hz)
  have hhDeriv : ∀ z ∈ Metric.ball c r, ‖deriv h z‖ ≤ 3 / 8 := by
    intro z hz
    have hD : HasDerivAt h (1 - deriv f z) z := (hasDerivAt_id z).sub (hDiffAt z hz).hasDerivAt
    rw [hD.deriv, ← norm_neg, neg_sub]
    exact hLip z hz
  have hhLip : ∀ z₁ ∈ Metric.ball c r, ∀ z₂ ∈ Metric.ball c r,
      ‖h z₁ - h z₂‖ ≤ (3 / 8 : ℝ) * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ =>
    (convex_ball c r).norm_image_sub_le_of_norm_deriv_le hhDiff hhDeriv hz₂ hz₁
  have hExpand : ∀ z₁ ∈ Metric.ball c r, ∀ z₂ ∈ Metric.ball c r,
      (5 / 8 : ℝ) * ‖z₁ - z₂‖ ≤ ‖f z₁ - f z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have h1 := hhLip z₁ hz₁ z₂ hz₂
    have hEq : (z₁ - z₂) = (h z₁ - h z₂) + (f z₁ - f z₂) := by dsimp only [h]; ring
    have hTri : ‖z₁ - z₂‖ ≤ ‖h z₁ - h z₂‖ + ‖f z₁ - f z₂‖ := by rw [hEq]; exact norm_add_le _ _
    linarith
  -- For each `w ∈ Metric.ball d (r / 3)`, solve `f(z) = w` via contraction of `T_w(z) = z - f(z) + w`.
  let S : Set ℂ := Metric.closedBall c (3 * r / 4)
  have hSubBall : S ⊆ Metric.ball c r := by
    intro z hz; rw [Metric.mem_closedBall] at hz; rw [Metric.mem_ball]; linarith
  have hExists (w : ℂ) (hw : w ∈ Metric.ball d (r / 3)) :
      ∃ z ∈ Metric.ball c (3 * r / 4), f z = w := by
    let T : ℂ → ℂ := fun z => h z + w
    have hMaps : MapsTo T S S := by
      intro z hz
      have hzBall := hSubBall hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      have hTc : T c - c = w - d := by dsimp only [T, h]; rw [hfc]; ring
      have hSub : T z - c = (h z - h c) + (w - d) := by dsimp only [T, h]; rw [hfc]; ring
      rw [hSub]
      have h1 := hhLip z hzBall c (Metric.mem_ball_self hr)
      have hwNorm : ‖w - d‖ < r / 3 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖(h z - h c) + (w - d)‖ ≤ ‖h z - h c‖ + ‖w - d‖ := norm_add_le _ _
        _ ≤ (3 / 8 : ℝ) * ‖z - c‖ + r / 3 := add_le_add h1 hwNorm.le
        _ ≤ (3 / 8 : ℝ) * (3 * r / 4) + r / 3 := by gcongr
        _ ≤ 3 * r / 4 := by linarith
    have hContr : ContractingWith ⟨3 / 8, by norm_num⟩ (hMaps.restrict T S S) := by
      refine ⟨by exact_mod_cast (by norm_num : (3 / 8 : ℝ) < 1), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      change dist (T x.val) (T y.val) ≤ (3 / 8 : ℝ) * dist x.val y.val
      rw [dist_eq_norm, dist_eq_norm]
      have hEq : T x.val - T y.val = h x.val - h y.val := by dsimp only [T]; ring
      rw [hEq]
      exact hhLip x.val (hSubBall x.property) y.val (hSubBall y.property)
    obtain ⟨z, hzS, hzFix, -, -⟩ := hContr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete)
      hMaps (Metric.mem_closedBall_self (by positivity)) (edist_ne_top _ _)
    have hFz : f z = w := by
      change h z + w = z at hzFix
      dsimp only [h] at hzFix
      linear_combination -hzFix
    have hzBall : z ∈ Metric.ball c (3 * r / 4) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hSub : z - c = (h z - h c) + (w - d) := by dsimp only [h]; rw [hFz, hfc]; ring
      rw [hSub]
      have h1 := hhLip z (hSubBall hzS) c (Metric.mem_ball_self hr)
      have hzNorm : ‖z - c‖ ≤ 3 * r / 4 := by simpa only [S, Metric.mem_closedBall, dist_eq_norm] using hzS
      have hwNorm : ‖w - d‖ < r / 3 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖(h z - h c) + (w - d)‖ ≤ ‖h z - h c‖ + ‖w - d‖ := norm_add_le _ _
        _ < (3 / 8 : ℝ) * ‖z - c‖ + r / 3 := add_lt_add_of_le_of_lt h1 hwNorm
        _ ≤ (3 / 8 : ℝ) * (3 * r / 4) + r / 3 := by gcongr
        _ < 3 * r / 4 := by linarith
    exact ⟨z, hzBall, hFz⟩
  classical
  let g : ℂ → ℂ := fun w => if hw : w ∈ Metric.ball d (r / 3) then (hExists w hw).choose else c
  have hgSpec (w : ℂ) (hw : w ∈ Metric.ball d (r / 3)) : g w ∈ Metric.ball c (3 * r / 4) ∧ f (g w) = w := by
    simp only [g, dif_pos hw]
    exact (hExists w hw).choose_spec
  have hgd : g d = c := by
    have hdMem : d ∈ Metric.ball d (r / 3) := Metric.mem_ball_self (by positivity)
    obtain ⟨hIn, hEq⟩ := hgSpec d hdMem
    have h0 := hExpand (g d) (Metric.ball_subset_ball (by linarith) hIn) c (Metric.mem_ball_self hr)
    rw [hEq, hfc, sub_self, norm_zero] at h0
    have hNorm0 : ‖g d - c‖ ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hNorm0)
  have hgLip : ∀ w₁ ∈ Metric.ball d (r / 3), ∀ w₂ ∈ Metric.ball d (r / 3),
      ‖g w₁ - g w₂‖ ≤ (8 / 5 : ℝ) * ‖w₁ - w₂‖ := by
    intro w₁ hw₁ w₂ hw₂
    obtain ⟨hIn1, hEq1⟩ := hgSpec w₁ hw₁
    obtain ⟨hIn2, hEq2⟩ := hgSpec w₂ hw₂
    have hE := hExpand (g w₁) (Metric.ball_subset_ball (by linarith) hIn1)
      (g w₂) (Metric.ball_subset_ball (by linarith) hIn2)
    rw [hEq1, hEq2] at hE
    linarith
  have hgCont (w : ℂ) (hw : w ∈ Metric.ball d (r / 3)) : ContinuousAt g w := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨ρ, hρPos, hρSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw)
    refine ⟨min ρ ((5 / 8 : ℝ) * ε), lt_min hρPos (by positivity), fun w' hw' => ?_⟩
    have hw'Mem : w' ∈ Metric.ball d (r / 3) := hρSub (lt_of_lt_of_le hw' (min_le_left _ _))
    have hL := hgLip w' hw'Mem w hw
    rw [dist_eq_norm] at hw' ⊢
    have hw'Lt : ‖w' - w‖ < (5 / 8 : ℝ) * ε := lt_of_lt_of_le hw' (min_le_right _ _)
    calc ‖g w' - g w‖ ≤ (8 / 5 : ℝ) * ‖w' - w‖ := hL
      _ < (8 / 5 : ℝ) * ((5 / 8 : ℝ) * ε) := by gcongr
      _ = ε := by ring
  have hgHasDeriv (w : ℂ) (hw : w ∈ Metric.ball d (r / 3)) :
      HasDerivAt g (deriv f (g w))⁻¹ w := by
    obtain ⟨hIn, hEq⟩ := hgSpec w hw
    have hgMem : g w ∈ Metric.ball c r := Metric.ball_subset_ball (by linarith) hIn
    have hFDeriv : HasDerivAt f (deriv f (g w)) (g w) := (hDiffAt (g w) hgMem).hasDerivAt
    have hNZ : deriv f (g w) ≠ 0 := by
      intro h0
      have := hLip (g w) hgMem
      rw [h0, zero_sub, norm_neg, norm_one] at this
      linarith
    have hEv : ∀ᶠ ζ in 𝓝 w, f (g ζ) = ζ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun ζ hζ => (hgSpec ζ hζ).2
    exact hFDeriv.of_local_left_inverse (hgCont w hw) hNZ hEv
  refine ⟨hExpand, g, hgd, fun w hw => (hgHasDeriv w hw).differentiableAt.differentiableWithinAt, fun w hw => ?_⟩
  exact ⟨(hgSpec w hw).1, (hgSpec w hw).2, (hgHasDeriv w hw).deriv⟩

/-- If two `ContDiffAt ℝ K` functions differ by `O(|x - x₀| ^ K)` near `x₀`, all their derivatives
of order `j < K` coincide at `x₀`. -/
theorem iteratedDeriv_eq_of_sub_le_pow {K : ℕ} {f g : ℝ → ℝ} {x₀ C r : ℝ}
    (hr : 0 < r) (hf : ContDiffAt ℝ K f x₀) (hg : ContDiffAt ℝ K g x₀)
    (hBd : ∀ x ∈ Metric.ball x₀ r, |f x - g x| ≤ C * |x - x₀| ^ K) :
    ∀ j < K, iteratedDeriv j f x₀ = iteratedDeriv j g x₀ := by
  let h : ℝ → ℝ := fun x => f x - g x
  have hh : ContDiffAt ℝ K h x₀ := hf.sub hg
  obtain ⟨u, huMem, huCont⟩ := hh.contDiffOn (m := K) le_rfl (by simp)
  obtain ⟨ρ, hρPos, hρSub⟩ := Metric.mem_nhds_iff.mp huMem
  let δ := min r ρ
  have hδPos : 0 < δ := lt_min hr hρPos
  have hBallSub : Metric.ball x₀ δ ⊆ u := (Metric.ball_subset_ball (min_le_right _ _)).trans hρSub
  have hContBall : ContDiffOn ℝ K h (Metric.ball x₀ δ) := huCont.mono hBallSub
  -- First prove `iteratedDeriv j h x₀ = 0` for all `j < K` by strong induction on `j`.
  have hZero : ∀ j < K, iteratedDeriv j h x₀ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjK
      have hContJ : ContDiffOn ℝ j h (Metric.ball x₀ δ) :=
        hContBall.of_le (by exact_mod_cast hjK.le)
      have hTay := taylor_tendsto (convex_ball x₀ δ) (Metric.mem_ball_self hδPos) hContJ
      have hNhdsEq : 𝓝[Metric.ball x₀ δ] x₀ = 𝓝 x₀ :=
        nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδPos))
      rw [hNhdsEq] at hTay
      -- Simplify `taylorWithinEval h j (ball x₀ δ) x₀ x = (iteratedDeriv j h x₀ / j!) * (x - x₀)^j`!
      have hTayEq (x : ℝ) : taylorWithinEval h j (Metric.ball x₀ δ) x₀ x =
          (iteratedDeriv j h x₀ / (j.factorial : ℝ)) * (x - x₀) ^ j := by
        have hOpen (m : ℕ) (hm : m ≤ j) :
            iteratedDerivWithin m h (Metric.ball x₀ δ) x₀ = iteratedDeriv m h x₀ :=
          iteratedDerivWithin_eq_iteratedDeriv (Metric.isOpen_ball.uniqueDiffOn)
            (hh.of_le (by exact_mod_cast hm.trans hjK.le)) (Metric.mem_ball_self hδPos)
        have hPrevZero : ∀ m < j, taylorWithinEval h m (Metric.ball x₀ δ) x₀ x = 0 := by
          intro m hm
          induction m with
          | zero =>
            rw [taylor_within_zero_eval]
            simpa only [iteratedDeriv_zero] using ih 0 hm (hm.trans hjK)
          | succ m' ihm' =>
            rw [taylorWithinEval_succ, ihm' (Nat.lt_of_succ_lt hm), zero_add,
              hOpen (m' + 1) hm.le, ih (m' + 1) hm (hm.trans hjK), smul_zero]
        cases j with
        | zero =>
          simp only [taylor_within_zero_eval, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one,
            div_one, pow_zero, mul_one]
        | succ m =>
          rw [taylorWithinEval_succ, hPrevZero m (Nat.lt_succ_self m), zero_add,
            hOpen (m + 1) le_rfl, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one, div_eq_mul_inv]
          ring
      -- Along `x_n = x₀ + (δ / 2) / (n + 1)`, `((x_n - x₀)^j)⁻¹ * h(x_n) → 0` while `((x_n - x₀)^j)⁻¹ * taylor → c_j`!
      let seq (n : ℕ) : ℝ := x₀ + (δ / 2) / ((n : ℝ) + 1)
      have hSeqTend : Tendsto seq atTop (𝓝 x₀) := by
        have h0 : Tendsto (fun n : ℕ => (δ / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [add_zero] using tendsto_const_nhds.add h0
      have hDiffPos (n : ℕ) : 0 < seq n - x₀ := by
        simp only [seq, add_sub_cancel_left]; positivity
      have hSeqBall (n : ℕ) : seq n ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, Real.dist_eq]
        simp only [seq, add_sub_cancel_left, abs_of_pos (by positivity : 0 < (δ / 2) / ((n : ℝ) + 1))]
        have h1 : (δ / 2) / ((n : ℝ) + 1) ≤ δ / 2 := div_le_self (by positivity) (by linarith)
        linarith [min_le_left r ρ]
      have hZeroH : Tendsto (fun n : ℕ => ((seq n - x₀) ^ j)⁻¹ * h (seq n)) atTop (𝓝 0) := by
        have hDom (n : ℕ) : |((seq n - x₀) ^ j)⁻¹ * h (seq n)| ≤
            |C| * ((δ / 2) / ((n : ℝ) + 1)) ^ (K - j) := by
          have hdPos := hDiffPos n
          rw [abs_mul, abs_inv, abs_pow, abs_of_pos hdPos]
          have hB := hBd (seq n) (hSeqBall n)
          rw [abs_of_pos hdPos] at hB
          have hC : C ≤ |C| := le_abs_self C
          have hB' : |h (seq n)| ≤ |C| * (seq n - x₀) ^ K :=
            hB.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg hdPos.le K))
          calc ((seq n - x₀) ^ j)⁻¹ * |h (seq n)|
              ≤ ((seq n - x₀) ^ j)⁻¹ * (|C| * (seq n - x₀) ^ K) :=
                mul_le_mul_of_nonneg_left hB' (by positivity)
            _ = |C| * (seq n - x₀) ^ (K - j) := by
                have hPow : (seq n - x₀) ^ K = (seq n - x₀) ^ j * (seq n - x₀) ^ (K - j) := by
                  rw [← pow_add]; congr 1; omega
                rw [hPow]; field_simp [(pow_pos hdPos j).ne']
            _ = |C| * ((δ / 2) / ((n : ℝ) + 1)) ^ (K - j) := by simp only [seq, add_sub_cancel_left]
        have hRhs : Tendsto (fun n : ℕ => |C| * ((δ / 2) / ((n : ℝ) + 1)) ^ (K - j)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ => (δ / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hPow0 : Tendsto (fun n : ℕ => ((δ / 2) / ((n : ℝ) + 1)) ^ (K - j)) atTop (𝓝 0) := by
            simpa only [zero_pow (by omega : K - j ≠ 0)] using h0.pow (K - j)
          simpa only [mul_zero] using hPow0.const_mul |C|
        exact squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using hDom n) hRhs
      have hTaySeq : Tendsto (fun n : ℕ => ((seq n - x₀) ^ j)⁻¹ * h (seq n) -
          iteratedDeriv j h x₀ / (j.factorial : ℝ)) atTop (𝓝 0) := by
        refine (hTay.comp hSeqTend).congr fun n => ?_
        simp only [Function.comp_apply, smul_eq_mul, hTayEq]
        have hNe : (seq n - x₀) ^ j ≠ 0 := (pow_pos (hDiffPos n) j).ne'
        field_simp [hNe]
      have hConst : Tendsto (fun _ : ℕ => iteratedDeriv j h x₀ / (j.factorial : ℝ)) atTop (𝓝 0) := by
        simpa only [sub_sub_cancel, sub_zero] using hZeroH.sub hTaySeq
      have hDiv0 : iteratedDeriv j h x₀ / (j.factorial : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hConst
      have hFacNe : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      exact (div_eq_zero_iff.mp hDiv0).resolve_right hFacNe
  -- Convert `iteratedDeriv j (f - g) x₀ = 0` to `iteratedDeriv j f x₀ = iteratedDeriv j g x₀`!
  intro j hjK
  have hSubDer : ∀ (k : ℕ) (f₁ g₁ : ℝ → ℝ) (y₀ : ℝ),
      ContDiffAt ℝ k f₁ y₀ → ContDiffAt ℝ k g₁ y₀ →
      iteratedDeriv k (fun x => f₁ x - g₁ x) y₀ = iteratedDeriv k f₁ y₀ - iteratedDeriv k g₁ y₀ := by
    intro k
    induction k with
    | zero => intro f₁ g₁ y₀ _ _; simp
    | succ m ihm =>
      intro f₁ g₁ y₀ hf₁ hg₁
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
      have hNearF := hf₁.eventually (by norm_num)
      have hNearG := hg₁.eventually (by norm_num)
      have hDerivEq : deriv (fun x => f₁ x - g₁ x) =ᶠ[𝓝 y₀] (fun x => deriv f₁ x - deriv g₁ x) := by
        filter_upwards [hNearF, hNearG] with y hfy hgy
        exact ((hfy.differentiableAt (by norm_num)).hasDerivAt.sub
          (hgy.differentiableAt (by norm_num)).hasDerivAt).deriv
      rw [hDerivEq.iteratedDeriv_eq m]
      have hfD : ContDiffAt ℝ m (deriv f₁) y₀ := by
        obtain ⟨u₁, hu₁, hC₁⟩ := hf₁.contDiffOn (m := (m + 1 : ℕ)) (by exact_mod_cast le_rfl) (by simp)
        obtain ⟨v₁, hv₁u, hvo₁, hv₁⟩ := mem_nhds_iff.mp hu₁
        exact ((hC₁.mono hv₁u).deriv_of_isOpen hvo₁ le_rfl).contDiffAt (hvo₁.mem_nhds hv₁)
      have hgD : ContDiffAt ℝ m (deriv g₁) y₀ := by
        obtain ⟨u₂, hu₂, hC₂⟩ := hg₁.contDiffOn (m := (m + 1 : ℕ)) (by exact_mod_cast le_rfl) (by simp)
        obtain ⟨v₂, hv₂u, hvo₂, hv₂⟩ := mem_nhds_iff.mp hu₂
        exact ((hC₂.mono hv₂u).deriv_of_isOpen hvo₂ le_rfl).contDiffAt (hvo₂.mem_nhds hv₂)
      exact ihm (deriv f₁) (deriv g₁) y₀ hfD hgD
  have hEq0 := hSubDer j f g x₀ (hf.of_le (by exact_mod_cast hjK.le)) (hg.of_le (by exact_mod_cast hjK.le))
  linarith [hZero j hjK, hEq0]

/-! ### Part 2: Subordination Uniqueness & Semicircle Continuity Equation -/

/-- Any point `w` in the open upper half-plane solving `stieltjesCharacteristic μ τ w = (x : ℂ)`
coincides with `stieltjesSubordination μ hμ hτ (x : ℂ)`. -/
theorem stieltjesSubordination_eq_of_characteristic_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {τ : ℝ} (hτ : 0 < τ)
    {w : ℂ} (hw : 0 < w.im) {x : ℝ} (hEq : stieltjesCharacteristic μ τ w = (x : ℂ)) :
    w = stieltjesSubordination μ hμ hτ (x : ℂ) := by
  have hIm0 : (w - (τ : ℂ) * stieltjesTransform μ w).im = 0 := by
    change (stieltjesCharacteristic μ τ w).im = 0
    rw [hEq, Complex.ofReal_im]
  have hHeight : stieltjesHeightIntegral μ w.re w.im = τ⁻¹ := by
    have h1 := stieltjes_integral_inv_denominator_eq_of_real_characteristic μ hw hτ hIm0
    unfold stieltjesHeightIntegral
    have hSp : stieltjesSpectralPoint w.re w.im = w := by
      apply Complex.ext <;> simp [stieltjesSpectralPoint]
    rwa [hSp]
  have hRoot : stieltjesVerticalRoot μ τ⁻¹ w.re = w.im := by
    have hPos := stieltjesVerticalRoot_pos_of_witness hw hHeight
    have hRootEq := stieltjesHeightIntegral_verticalRoot_eq hPos
    exact (strictAntiOn_stieltjesHeightIntegral μ hμ w.re).injOn hPos hw (hRootEq.trans hHeight.symm)
  have hBdryPt : w = stieltjesBoundaryPoint μ τ w.re := by
    unfold stieltjesBoundaryPoint
    rw [hRoot]
    apply Complex.ext <;> simp [stieltjesSpectralPoint]
  have hCoord : stieltjesBoundaryCoordinate μ τ w.re = x := by
    unfold stieltjesBoundaryCoordinate
    rw [← hBdryPt, hEq, Complex.ofReal_re]
  have hReEq : w.re = stieltjesSubordinationReal μ hμ hτ (x : ℂ) := by
    unfold stieltjesSubordinationReal
    rw [dif_neg (by simp : ¬(0 < ((x : ℂ)).im)), Complex.ofReal_re]
    have hIso := (stieltjesBoundaryOrderIso μ hμ hτ).apply_symm_apply x
    exact (strictMono_stieltjesBoundaryCoordinate μ hμ hτ).injective (hCoord.trans hIso.symm)
  unfold stieltjesSubordination
  rw [if_neg (by simp : ¬(0 < ((x : ℂ)).im)), ← hReEq]
  exact hBdryPt

/-- For fixed `z` with `0 < z.im`, the subordination map `τ ↦ stieltjesSubordination μ hμ hτ z`
is differentiable on `(0, ∞)` with derivative `m_τ(z) * (1 - τ * m₀'(w_τ(z)))⁻¹`. -/
theorem hasDerivAt_stieltjesSubordination_time
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {z : ℂ} (hz : 0 < z.im)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    let w₀ := stieltjesSubordination μ hμ hτ₀ z
    HasDerivAt (fun τ : ℝ => if h : 0 < τ then stieltjesSubordination μ hμ h z else 0)
      (stieltjesTransform μ w₀ * (1 - (τ₀ : ℂ) * stieltjesInverseSquareIntegral μ w₀)⁻¹) τ₀ := by
  intro w₀
  have hw₀Pos : 0 < w₀.im := stieltjesSubordination_im_pos μ hμ hτ₀ hz
  have hChar0 : stieltjesCharacteristic μ τ₀ w₀ = z :=
    stieltjesCharacteristic_subordination_eq μ hμ hτ₀ hz.le
  -- Nonvanishing of `D = 1 - τ₀ * m₀'(w₀)` (via `admissible_stieltjesInteriorPoint`).
  have hNZ : 1 - (τ₀ : ℂ) * stieltjesInverseSquareIntegral μ w₀ ≠ 0 := by
    have hW : w₀ = stieltjesInteriorPoint μ τ₀ (stieltjesSubordinationReal μ hμ hτ₀ z) z.im := by
      dsimp only [w₀]; unfold stieltjesSubordination; rw [if_pos hz]
    obtain ⟨_, _, _, hI⟩ := admissible_stieltjesInteriorPoint μ hμ hτ₀
      (stieltjesSubordinationReal μ hμ hτ₀ z) hz
    rw [← hW] at hI
    have hInv : ‖stieltjesInverseSquareIntegral μ w₀‖ ≤ ∫ x : ℝ, ‖((x : ℂ) - w₀)⁻¹‖ ^ 2 ∂μ := by
      unfold stieltjesInverseSquareIntegral
      have h := norm_integral_le_integral_norm (μ := μ) (fun x : ℝ => (((x : ℂ) - w₀)⁻¹) ^ 2)
      simp_rw [norm_pow] at h; exact h
    have hNorm : ‖(τ₀ : ℂ) * stieltjesInverseSquareIntegral μ w₀‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ₀.le]
      exact ((mul_le_mul_of_nonneg_left hInv hτ₀.le).trans_lt
        (mul_lt_mul_of_pos_left hI hτ₀)).trans_eq (mul_inv_cancel₀ hτ₀.ne')
    intro h0; rw [(sub_eq_zero.mp h0).symm, norm_one] at hNorm; exact lt_irrefl _ hNorm
  -- Define `Φ(τ, w) = (τ, w - τ * stieltjesTransform μ w)` on `ℝ × ℂ`.
  let Φ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, p.2 - (p.1 : ℂ) * stieltjesTransform μ p.2)
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hUOpen : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hmDiffC : DifferentiableOn ℂ (stieltjesTransform μ) U := fun w hw =>
    (hasDerivAt_stieltjesPowerIntegral μ 0 hw).differentiableAt.differentiableWithinAt
  have hmContR : ContDiffAt ℝ 1 (stieltjesTransform μ) w₀ :=
    ((hmDiffC.analyticAt (hUOpen.mem_nhds hw₀Pos)).contDiffAt).restrict_scalars ℝ
  have hΦCont : ContDiffAt ℝ 1 Φ (τ₀, w₀) := by
    refine contDiffAt_fst.prodMk (contDiffAt_snd.sub ?_)
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => (p.1 : ℂ)) (τ₀, w₀) :=
      (Complex.ofRealCLM.contDiff.contDiffAt).comp (τ₀, w₀) contDiffAt_fst
    have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => stieltjesTransform μ p.2) (τ₀, w₀) :=
      hmContR.comp (τ₀, w₀) contDiffAt_snd
    exact h1.mul h2
  -- Build the invertible Fréchet derivative `L : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ)` of `Φ` at `(τ₀, w₀)`.
  let D : ℂ := 1 - (τ₀ : ℂ) * stieltjesInverseSquareIntegral μ w₀
  have hDNZ : D ≠ 0 := hNZ
  let m₀ : ℂ := stieltjesTransform μ w₀
  let L_lin : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ) :=
    { toFun := fun v => (v.1, D * v.2 - (v.1 : ℂ) * m₀)
      invFun := fun v => (v.1, D⁻¹ * (v.2 + (v.1 : ℂ) * m₀))
      map_add' := fun a b => by
        apply Prod.ext
        · rfl
        · simp only [Prod.fst_add, Prod.snd_add, Complex.ofReal_add]; ring
      map_smul' := fun r a => by
        apply Prod.ext
        · rfl
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul,
            Complex.ofReal_mul, RingHom.id_apply]; ring
      left_inv := fun v => by
        ext
        · rfl
        · dsimp only; field_simp [hDNZ]; ring
      right_inv := fun v => by
        ext
        · rfl
        · dsimp only; field_simp [hDNZ]; ring }
  let L : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := L_lin.toContinuousLinearEquiv
  have hΦFDeriv : HasFDerivAt Φ (L : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (τ₀, w₀) := by
    have hmHasD : HasDerivAt (stieltjesTransform μ) (stieltjesInverseSquareIntegral μ w₀) w₀ := by
      simpa only [stieltjesTransform, stieltjesInverseSquareIntegral, stieltjesPowerIntegral,
        stieltjesPowerIntegrand, Nat.zero_add, Nat.cast_one, one_mul] using
        hasDerivAt_stieltjesPowerIntegral μ 0 hw₀Pos
    have hmFDeriv : HasFDerivAt (stieltjesTransform μ)
        ((stieltjesInverseSquareIntegral μ w₀) • ContinuousLinearMap.id ℝ ℂ) w₀ := by
      have h1 := hmHasD.hasFDerivAt.restrictScalars ℝ
      convert h1 using 1
      ext v; simp [smul_eq_mul, mul_comm]
    have h1 : HasFDerivAt (fun p : ℝ × ℂ => (p.1 : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) (τ₀, w₀) :=
      Complex.ofRealCLM.hasFDerivAt.comp (τ₀, w₀) (hasFDerivAt_fst)
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => stieltjesTransform μ p.2)
        (((stieltjesInverseSquareIntegral μ w₀) • ContinuousLinearMap.id ℝ ℂ).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (τ₀, w₀) :=
      hmFDeriv.comp (τ₀, w₀) hasFDerivAt_snd
    have hProd := h1.mul h2
    have hSnd := hasFDerivAt_snd.sub hProd
    have hAll := hasFDerivAt_fst.prodMk hSnd
    convert hAll using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dτ, dw⟩
    apply Prod.ext
    · simp [L, L_lin]
    · simp [L, L_lin, D, m₀, smul_eq_mul]; ring
  let G := hΦCont.toOpenPartialHomeomorph Φ hΦFDeriv one_ne_zero
  have hSrc : (τ₀, w₀) ∈ G.source := hΦCont.mem_toOpenPartialHomeomorph_source hΦFDeriv one_ne_zero
  have hAt : Φ (τ₀, w₀) = (τ₀, z) := Prod.ext rfl hChar0
  have hTgt : (τ₀, z) ∈ G.target := hAt ▸ hΦCont.image_mem_toOpenPartialHomeomorph_target hΦFDeriv one_ne_zero
  have hSymmAt : G.symm (τ₀, z) = (τ₀, w₀) := by rw [← hAt]; exact G.left_inv hSrc
  have hSymmFDeriv : HasFDerivAt G.symm (L.symm : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (τ₀, z) :=
    G.hasFDerivAt_symm hTgt (by rw [hSymmAt]; exact hΦFDeriv)
  have hPathFDeriv : HasDerivAt (fun τ : ℝ => (G.symm (τ, z)).2) (m₀ * D⁻¹) τ₀ := by
    have hEmb : HasDerivAt (fun τ : ℝ => (τ, z)) ((1 : ℝ), (0 : ℂ)) τ₀ :=
      (hasDerivAt_id τ₀).prodMk (hasDerivAt_const τ₀ z)
    have hComp := (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt τ₀
      (hSymmFDeriv.comp_hasDerivAt τ₀ hEmb)
    convert hComp using 1
    · rfl
    · simp [L, L_lin, mul_comm]
  -- Locally near `τ₀`, `(G.symm (τ, z)).2 = stieltjesSubordination μ hμ hτ z` by `injOn_stieltjesCharacteristic`!
  have hContPath : ContinuousAt (fun τ : ℝ => G.symm (τ, z)) τ₀ :=
    hSymmFDeriv.continuousAt.comp (f := fun τ : ℝ => (τ, z))
      (continuous_id.prodMk continuous_const).continuousAt
  have hEvTgt : ∀ᶠ τ in 𝓝 τ₀, (τ, z) ∈ G.target :=
    ((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds (G.open_target.mem_nhds hTgt)
  have hEvPos : ∀ᶠ τ in 𝓝 τ₀, 0 < τ := lt_mem_nhds hτ₀
  have hEvIm : ∀ᶠ τ in 𝓝 τ₀, 0 < (G.symm (τ, z)).2.im := by
    have hC : ContinuousAt (fun τ : ℝ => (G.symm (τ, z)).2.im) τ₀ :=
      (Complex.continuous_im.comp continuous_snd).continuousAt.comp hContPath
    exact hC.eventually (by dsimp only; rw [hSymmAt]; exact lt_mem_nhds hw₀Pos)
  have hEvEq : (fun τ : ℝ => if h : 0 < τ then stieltjesSubordination μ hμ h z else 0) =ᶠ[𝓝 τ₀]
      (fun τ : ℝ => (G.symm (τ, z)).2) := by
    filter_upwards [hEvTgt, hEvPos, hEvIm] with τ hτTgt hτPos hτIm
    rw [dif_pos hτPos]
    have hMap : Φ (G.symm (τ, z)) = (τ, z) := G.right_inv hτTgt
    have h1 : (G.symm (τ, z)).1 = τ := congrArg Prod.fst hMap
    have h2 : stieltjesCharacteristic μ τ (G.symm (τ, z)).2 = z := by
      have := congrArg Prod.snd hMap
      dsimp only [Φ] at this
      rwa [h1] at this
    have hSubIm : 0 < (stieltjesSubordination μ hμ hτPos z).im := stieltjesSubordination_im_pos μ hμ hτPos hz
    have hSubEq : stieltjesCharacteristic μ τ (stieltjesSubordination μ hμ hτPos z) = z :=
      stieltjesCharacteristic_subordination_eq μ hμ hτPos hz.le
    exact injOn_stieltjesCharacteristic μ hτPos
      ⟨hSubIm, hSubEq.symm ▸ hz⟩ ⟨hτIm, h2.symm ▸ hz⟩ (hSubEq.trans h2.symm)
  exact hPathFDeriv.congr_of_eventuallyEq hEvEq

set_option maxHeartbeats 900000 in
/-- **Continuity equation for semicircle free convolution:**
For any compactly supported finite measure `μ ≠ 0`, `0 < τ₁ ≤ τ₂`, and `x : ℝ`,
the change in upper-tail mass `ν_{τ₂}(Ioi x) - ν_{τ₁}(Ioi x)` equals the time integral of the
hydrodynamic flux `-u(τ, x) * ρ(τ, x)`. -/
theorem semicircleFreeConvolution_tail_sub_eq_integral
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ ≠ 0) {R₀ τ₁ τ₂ : ℝ}
    (hR₀ : ∀ᵐ ξ : ℝ ∂μ, |ξ| ≤ R₀) (hτ₁ : 0 < τ₁) (h₁₂ : τ₁ ≤ τ₂) (x : ℝ) :
    (semicircleFreeConvolutionMeasure μ hμ (hτ₁.trans_le h₁₂)).real (Ioi x) -
      (semicircleFreeConvolutionMeasure μ hμ hτ₁).real (Ioi x) =
      ∫ τ in τ₁..τ₂,
        if hτ : 0 < τ then
          -(semicircleSubordinationTransform μ hμ hτ (x : ℂ)).re *
            semicircleConvolutionDensity μ hμ hτ x
        else 0 := by
  -- Choose `R > x` strictly outside the support of `ν_τ` for ALL `τ ∈ [τ₁, τ₂]`.
  let M_μ := μ.real univ
  have hMμNN : 0 ≤ M_μ := measureReal_nonneg
  let R : ℝ := max (|x| + 1) (|R₀| + 2 + 2 * τ₂ * M_μ + 1)
  have hxR : x < R := by
    have h1 : |x| + 1 ≤ R := le_max_left _ _
    linarith [le_abs_self x]
  have hVanish (τ : ℝ) (hτ : 0 < τ) (hτLe : τ ≤ τ₂) (ξ : ℝ) (hξ : R ≤ ξ) :
      semicircleConvolutionDensity μ hμ hτ ξ = 0 := by
    -- Re-verify support bound directly using `stieltjesVerticalRoot`? Easier: use `exists_semicircleConvolutionDensity_vanishes`?
    -- Actually prove directly: `|R₀| + L_s + C_s ≤ R ≤ |ξ|` where `L_s = 1 + τ * M_μ`, `C_s = τ * (τ⁻¹ + M_μ)/2 = 1/2 + τ * M_μ / 2`!
    let L_s := 1 + τ * M_μ
    let C_s := τ * ((τ⁻¹ + M_μ) / 2)
    have hLsPos : 0 < L_s := by dsimp only [L_s]; positivity
    have hTm : τ * M_μ < L_s ^ 2 := by dsimp only [L_s]; nlinarith [mul_nonneg hτ.le hMμNN]
    have hCsEq : C_s = 1 / 2 + τ * M_μ / 2 := by dsimp only [C_s]; field_simp [hτ.ne']
    have hRGe : |R₀| + L_s + C_s ≤ ξ := by
      have h1 : |R₀| + 2 + 2 * τ₂ * M_μ + 1 ≤ R := le_max_right _ _
      have h2 : τ * M_μ ≤ τ₂ * M_μ := mul_le_mul_of_nonneg_right hτLe hMμNN
      dsimp only [L_s]; linarith
    have hAbsXi : |R₀| + L_s + C_s ≤ |ξ| := hRGe.trans (le_abs_self ξ)
    have hR₀' : ∀ᵐ s : ℝ ∂μ, |s| ≤ |R₀| := hR₀.mono fun s hs => hs.trans (le_abs_self R₀)
    -- Apply the exact proof of `exists_semicircleConvolutionDensity_vanishes`!
    let w := stieltjesSubordination μ hμ hτ (ξ : ℂ)
    let E := stieltjesSubordinationReal μ hμ hτ (ξ : ℂ)
    have hW : w.re = E := by
      dsimp only [w]; rw [stieltjesSubordination_eq_closedPoint]; simp [stieltjesClosedPoint, E]
    have hD : |ξ - E| ≤ C_s := by
      rw [abs_sub_comm, ← hW]
      exact (by simpa only [Complex.sub_re, Complex.ofReal_re] using
        Complex.abs_re_le_norm (w - (ξ : ℂ)) : |w.re - ξ| ≤ ‖w - (ξ : ℂ)‖).trans
        (norm_stieltjesSubordination_sub_le μ hμ hτ (by simp : 0 ≤ (ξ : ℂ).im))
    have hE : |R₀| + L_s ≤ |E| := by linarith only [hAbsXi, hD, abs_sub_abs_le_abs_sub ξ E]
    rw [semicircleConvolutionDensity_eq_verticalRoot]
    have hZeroV : stieltjesVerticalRoot μ τ⁻¹ E = 0 := by
      by_contra hn
      let v := stieltjesVerticalRoot μ τ⁻¹ E
      have hv : 0 < v := lt_of_le_of_ne (stieltjesVerticalRoot_nonneg μ _ _) (Ne.symm hn)
      have hEq := stieltjesHeightIntegral_verticalRoot_eq hv
      have hJ : stieltjesHeightIntegral μ E v ≤ M_μ * (L_s ^ 2)⁻¹ := by
        calc _ ≤ ∫ _ : ℝ, (L_s ^ 2)⁻¹ ∂μ := by
              apply integral_mono_ae (integrable_stieltjesHeightKernel μ E hv) (integrable_const _)
              filter_upwards [hR₀'] with s hs
              have hDist : L_s ≤ |s - E| := by
                have h := abs_sub_abs_le_abs_sub E s; rw [abs_sub_comm E s] at h; linarith only [h, hE, hs]
              have hSq : L_s ^ 2 ≤ (s - E) ^ 2 := by
                rw [← sq_abs (s - E)]; exact pow_le_pow_left₀ hLsPos.le hDist 2
              unfold stieltjesQuadraticDenominator
              rw [stieltjesSpectralPoint_re, stieltjesSpectralPoint_im]
              exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith only [hSq, sq_nonneg v])
          _ = M_μ * (L_s ^ 2)⁻¹ := by rw [integral_const, smul_eq_mul]
      rw [hEq] at hJ
      have hC : M_μ * (L_s ^ 2)⁻¹ < τ⁻¹ := by
        rw [← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ (by positivity) hτ, one_mul, mul_comm]; exact hTm
      exact not_lt_of_ge hJ hC
    rw [hZeroV, zero_div]
  -- Define the smoothed height `F_ε(τ) = (1/π) Im ∫ ξ in x..R, m_τ(ξ + i ε)` for `ε > 0`.
  let m_fn (τ : ℝ) (z : ℂ) : ℂ :=
    if hτ : 0 < τ then semicircleSubordinationTransform μ hμ hτ z else 0
  let F_eps (ε τ : ℝ) : ℝ :=
    (1 / Real.pi) * (∫ ξ in x..R, m_fn τ ((ξ : ℂ) + (ε : ℂ) * Complex.I)).im
  -- Step 1: For every `ε > 0`, `F_eps ε τ₂ - F_eps ε τ₁ = ∫ τ in τ₁..τ₂, (1/π) Im (½ m_τ(R+iε)² - ½ m_τ(x+iε)²)`.
  have hStepEps (ε : ℝ) (hε : 0 < ε) :
      F_eps ε τ₂ - F_eps ε τ₁ =
        ∫ τ in τ₁..τ₂,
          (1 / Real.pi) *
            ((1 / 2 : ℂ) * m_fn τ ((R : ℂ) + (ε : ℂ) * Complex.I) ^ 2 -
             (1 / 2 : ℂ) * m_fn τ ((x : ℂ) + (ε : ℂ) * Complex.I) ^ 2).im := by
    have hDerivG (τ : ℝ) (hτMem : τ ∈ Icc (τ₁ / 2) (τ₂ + 1)) :
        HasDerivAt (fun t : ℝ => ∫ ξ in x..R, m_fn t ((ξ : ℂ) + (ε : ℂ) * Complex.I))
          ((1 / 2 : ℂ) * m_fn τ ((R : ℂ) + (ε : ℂ) * Complex.I) ^ 2 -
           (1 / 2 : ℂ) * m_fn τ ((x : ℂ) + (ε : ℂ) * Complex.I) ^ 2) τ := by
      have hτPos : 0 < τ := lt_of_lt_of_le (half_pos hτ₁) hτMem.1
      -- Uniform bound on `∂_t m_fn t (ξ + i ε)` for `t ∈ ball τ (τ₁ / 4)` and `ξ ∈ [x, R]`.
      let r_t := τ₁ / 4
      have hrtPos : 0 < r_t := by positivity
      have hBallPos (t : ℝ) (ht : t ∈ Metric.ball τ r_t) : τ₁ / 4 < t ∧ t < τ₂ + 1 + τ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        dsimp only [r_t] at ht
        exact ⟨by linarith [hτMem.1], by linarith [hτMem.2, hτ₁]⟩
      let M_m : ℝ := ((τ₁ / 4)⁻¹ + M_μ) / 2
      let W_max : ℝ := ε + (τ₂ + 1 + τ₁) * M_m
      let C_d : ℝ := (M_μ / ε ^ 2) * M_m * (W_max / ε)
      let F' (t ξ : ℝ) : ℂ :=
        if ht : 0 < t then
          let z : ℂ := (ξ : ℂ) + (ε : ℂ) * Complex.I
          let w := stieltjesSubordination μ hμ ht z
          stieltjesInverseSquareIntegral μ w * stieltjesTransform μ w *
            (1 - (t : ℂ) * stieltjesInverseSquareIntegral μ w)⁻¹
        else 0
      have hDerivPt (t : ℝ) (ht : 0 < t) (ξ : ℝ) :
          HasDerivAt (fun s : ℝ => m_fn s ((ξ : ℂ) + (ε : ℂ) * Complex.I)) (F' t ξ) t ∧
          (t ∈ Metric.ball τ r_t → ‖F' t ξ‖ ≤ C_d) := by
        let z : ℂ := (ξ : ℂ) + (ε : ℂ) * Complex.I
        let w := stieltjesSubordination μ hμ ht z
        have hF'Eq : F' t ξ = stieltjesInverseSquareIntegral μ w * stieltjesTransform μ w *
            (1 - (t : ℂ) * stieltjesInverseSquareIntegral μ w)⁻¹ := by
          simp only [F', dif_pos ht, z, w]
        rw [hF'Eq]
        have hzIm : 0 < z.im := by simp [z, hε]
        have hwIm : 0 < w.im := stieltjesSubordination_im_pos μ hμ ht hzIm
        have hwGe : ε ≤ w.im := by simpa [z] using stieltjesSubordination_im_ge μ hμ ht hzIm
        have hWt := hasDerivAt_stieltjesSubordination_time μ hμ hzIm ht
        have hmD : HasDerivAt (stieltjesTransform μ) (stieltjesInverseSquareIntegral μ w) w := by
          simpa only [stieltjesTransform, stieltjesInverseSquareIntegral, stieltjesPowerIntegral,
            stieltjesPowerIntegrand, Nat.zero_add, Nat.cast_one, one_mul] using
            hasDerivAt_stieltjesPowerIntegral μ 0 hwIm
        have hWeq : (if h : 0 < t then stieltjesSubordination μ hμ h z else 0) = w := dif_pos ht
        rw [← hWeq] at hmD
        have hComp := hmD.comp t hWt
        have hEqEv : (fun s : ℝ => m_fn s z) =ᶠ[𝓝 t]
            (fun s : ℝ => stieltjesTransform μ (if h : 0 < s then stieltjesSubordination μ hμ h z else 0)) := by
          filter_upwards [lt_mem_nhds ht] with s hs
          simp only [m_fn, semicircleSubordinationTransform, Function.comp_apply, dif_pos hs]
        have hHasD : HasDerivAt (fun s : ℝ => m_fn s z)
            (stieltjesInverseSquareIntegral μ w * stieltjesTransform μ w *
              (1 - (t : ℂ) * stieltjesInverseSquareIntegral μ w)⁻¹) t := by
          refine (hComp.congr_of_eventuallyEq hEqEv).congr_deriv ?_
          rw [hWeq]; ring
        refine ⟨hHasD, fun htBall => ?_⟩
        obtain ⟨htLo, htHi⟩ := hBallPos t htBall
        have hmBd : ‖stieltjesTransform μ w‖ ≤ M_m := by
          have h1 := norm_semicircleSubordinationTransform_le μ hμ ht z
          have hInvLe : t⁻¹ ≤ (τ₁ / 4)⁻¹ := (inv_le_inv₀ ht (by positivity)).mpr htLo.le
          exact h1.trans (by dsimp only [M_m, M_μ]; linarith)
        have hDerBd : ‖stieltjesInverseSquareIntegral μ w‖ ≤ M_μ / ε ^ 2 := by
          unfold stieltjesInverseSquareIntegral
          refine (norm_integral_le_integral_norm _).trans ?_
          calc ∫ s : ℝ, ‖(((s : ℂ) - w)⁻¹) ^ 2‖ ∂μ
              ≤ ∫ _ : ℝ, (ε ^ 2)⁻¹ ∂μ := by
                refine integral_mono (by simpa [stieltjesPowerIntegrand] using
                  (integrable_stieltjesPowerIntegrand μ 2 hwIm).norm) (integrable_const _) fun s => ?_
                rw [norm_pow, norm_inv, inv_pow]
                have hImS : ε ≤ ‖(s : ℂ) - w‖ := hwGe.trans (by
                  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hwIm] using
                    Complex.abs_im_le_norm ((s : ℂ) - w))
                exact (inv_le_inv₀ (pow_pos (hε.trans_le hImS) 2) (pow_pos hε 2)).mpr
                  (pow_le_pow_left₀ hε.le hImS 2)
            _ = M_μ / ε ^ 2 := by rw [integral_const, smul_eq_mul, div_eq_mul_inv]
        -- Stability lower bound `ε / W_max ≤ ‖1 - t * m₀'(w)‖`!
        have hwLe : w.im ≤ W_max := by
          have hSub := norm_stieltjesSubordination_sub_le μ hμ ht hzIm.le
          have hImSub : w.im - ε ≤ ‖w - z‖ := by
            have := (Complex.abs_im_le_norm (w - z)); rw [Complex.sub_im] at this
            have hzI : z.im = ε := by simp [z]
            rw [hzI] at this; exact (le_abs_self _).trans this
          have hInvLe : t⁻¹ ≤ (τ₁ / 4)⁻¹ := (inv_le_inv₀ ht (by positivity)).mpr htLo.le
          have h2 : t * ((t⁻¹ + M_μ) / 2) ≤ (τ₂ + 1 + τ₁) * M_m :=
            mul_le_mul htHi.le (by dsimp only [M_m, M_μ]; linarith) (by positivity) (by linarith [hτ₁, h₁₂])
          dsimp only [W_max]; linarith
        have hDenLo : ε / W_max ≤ ‖1 - (t : ℂ) * stieltjesInverseSquareIntegral μ w‖ := by
          have hCharIm := congrArg Complex.im (stieltjesSubordination_sub_eq μ hμ ht hzIm.le)
          simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero] at hCharIm
          have hzI : z.im = ε := by simp [z]
          rw [hzI] at hCharIm
          have hmIm : (semicircleSubordinationTransform μ hμ ht z).im =
              w.im * ∫ s : ℝ, (stieltjesQuadraticDenominator w s)⁻¹ ∂μ :=
            stieltjesTransform_im μ hwIm
          rw [hmIm] at hCharIm
          have hIntEq : t * (∫ s : ℝ, (stieltjesQuadraticDenominator w s)⁻¹ ∂μ) = 1 - ε / w.im := by
            apply mul_right_cancel₀ hwIm.ne'
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hwIm.ne']
            linarith [hCharIm]
          have hTmLe : ‖(t : ℂ) * stieltjesInverseSquareIntegral μ w‖ ≤ 1 - ε / w.im := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, ← hIntEq]
            refine mul_le_mul_of_nonneg_left ?_ ht.le
            unfold stieltjesInverseSquareIntegral
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            congr 1; funext s
            rw [norm_pow, norm_inv, inv_pow, Complex.sq_norm, normSq_sub_real_eq_stieltjesQuadraticDenominator]
          have hRev : 1 - ‖(t : ℂ) * stieltjesInverseSquareIntegral μ w‖ ≤
              ‖1 - (t : ℂ) * stieltjesInverseSquareIntegral μ w‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * stieltjesInverseSquareIntegral μ w)
            rwa [norm_one] at this
          have hWPos : 0 < W_max := lt_of_lt_of_le hε (hwGe.trans hwLe)
          have hFrac : ε / W_max ≤ ε / w.im := div_le_div_of_nonneg_left hε.le hwIm hwLe
          linarith
        have hInvDenBd : ‖(1 - (t : ℂ) * stieltjesInverseSquareIntegral μ w)⁻¹‖ ≤ W_max / ε := by
          rw [norm_inv, show W_max / ε = (ε / W_max)⁻¹ by rw [inv_div]]
          have hWPos : 0 < W_max := lt_of_lt_of_le hε (hwGe.trans hwLe)
          exact (inv_le_inv₀ (lt_of_lt_of_le (div_pos hε hWPos) hDenLo) (div_pos hε hWPos)).mpr hDenLo
        dsimp only [C_d]
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hDerBd hmBd (norm_nonneg _) (by positivity))
          hInvDenBd (norm_nonneg _) (by positivity)
      -- Apply dominated differentiation on `volume.restrict (Ioc x R)`!
      let ν_int : Measure ℝ := volume.restrict (Ioc x R)
      haveI : IsFiniteMeasure ν_int := ⟨by simp [ν_int, Real.volume_Ioc]⟩
      have hIntF : Integrable (fun ξ : ℝ => m_fn τ ((ξ : ℂ) + (ε : ℂ) * Complex.I)) ν_int := by
        have hC : Continuous (fun ξ : ℝ => m_fn τ ((ξ : ℂ) + (ε : ℂ) * Complex.I)) := by
          simp only [m_fn, dif_pos hτPos]
          exact (continuous_semicircleSubordinationTransform μ hμ hτPos).comp
            (Complex.continuous_ofReal.add continuous_const)
        exact hC.integrableOn_Ioc
      have hMeasF : ∀ᶠ t in 𝓝 τ, AEStronglyMeasurable (fun ξ : ℝ => m_fn t ((ξ : ℂ) + (ε : ℂ) * Complex.I)) ν_int := by
        filter_upwards [lt_mem_nhds hτPos] with t ht
        have hC : Continuous (fun ξ : ℝ => m_fn t ((ξ : ℂ) + (ε : ℂ) * Complex.I)) := by
          simp only [m_fn, dif_pos ht]
          exact (continuous_semicircleSubordinationTransform μ hμ ht).comp
            (Complex.continuous_ofReal.add continuous_const)
        exact hC.aestronglyMeasurable
      -- Also identify `F' τ ξ` as the `ξ`-derivative of `½ m_τ(ξ + i ε)²`!
      have hSpatialD (ξ : ℝ) :
          HasDerivAt (fun s : ℝ => (1 / 2 : ℂ) * m_fn τ ((s : ℂ) + (ε : ℂ) * Complex.I) ^ 2) (F' τ ξ) ξ := by
        let z : ℂ := (ξ : ℂ) + (ε : ℂ) * Complex.I
        have hzIm : 0 < z.im := by simp [z, hε]
        have hwIm : 0 < (stieltjesSubordination μ hμ hτPos z).im := stieltjesSubordination_im_pos μ hμ hτPos hzIm
        have hSubD := hasDerivAt_stieltjesSubordination μ hμ hτPos hzIm
        have hmD : HasDerivAt (stieltjesTransform μ)
            (stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτPos z))
            (stieltjesSubordination μ hμ hτPos z) := by
          simpa only [stieltjesTransform, stieltjesInverseSquareIntegral, stieltjesPowerIntegral,
            stieltjesPowerIntegrand, Nat.zero_add, Nat.cast_one, one_mul] using
            hasDerivAt_stieltjesPowerIntegral μ 0 hwIm
        have hShift : HasDerivAt (fun s : ℝ => (s : ℂ) + (ε : ℂ) * Complex.I) (1 : ℂ) ξ := by
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using (Complex.ofRealCLM.hasDerivAt (x := ξ)).add_const ((ε : ℂ) * Complex.I)
        have hmξ : HasDerivAt (fun s : ℝ => m_fn τ ((s : ℂ) + (ε : ℂ) * Complex.I))
            (stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτPos z) *
              (1 - (τ : ℂ) * stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτPos z))⁻¹) ξ := by
          have h1 := (hmD.comp z hSubD).comp ξ hShift
          have hEq : (fun s : ℝ => m_fn τ ((s : ℂ) + (ε : ℂ) * Complex.I)) =
              (fun s : ℝ => stieltjesTransform μ (stieltjesSubordination μ hμ hτPos ((s : ℂ) + (ε : ℂ) * Complex.I))) := by
            funext s; simp only [m_fn, dif_pos hτPos, semicircleSubordinationTransform, Function.comp_apply]
          rw [hEq]
          convert h1 using 1
          · rfl
          · ring
        have hSq := (hmξ.pow 2).const_mul (1 / 2 : ℂ)
        convert hSq using 1
        simp only [F', dif_pos hτPos, m_fn, semicircleSubordinationTransform, Function.comp_apply, z]
        ring
      have hF'Cont : Continuous (F' τ) := by
        have hwC : Continuous (fun ξ : ℝ => stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I)) :=
          (continuous_stieltjesSubordination μ hμ hτPos).comp (Complex.continuous_ofReal.add continuous_const)
        have hInvSqC : Continuous (fun ξ : ℝ =>
            stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I))) := by
          have hDiff : DifferentiableOn ℂ (stieltjesPowerIntegral μ 2) {w : ℂ | 0 < w.im} := fun w hw =>
            (hasDerivAt_stieltjesPowerIntegral μ 1 hw).differentiableAt.differentiableWithinAt
          exact continuousOn_univ.mp (hDiff.continuousOn.comp hwC.continuousOn fun ξ _ =>
            stieltjesSubordination_im_pos μ hμ hτPos (by simp [hε]))
        have hmC : Continuous (fun ξ : ℝ =>
            stieltjesTransform μ (stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I))) :=
          (continuous_semicircleSubordinationTransform μ hμ hτPos).comp
            (Complex.continuous_ofReal.add continuous_const)
        have hDenNe (ξ : ℝ) : 1 - (τ : ℂ) * stieltjesInverseSquareIntegral μ
            (stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I)) ≠ 0 := by
          have hzIm : 0 < ((ξ : ℂ) + (ε : ℂ) * Complex.I).im := by simp [hε]
          have hW : stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I) =
              stieltjesInteriorPoint μ τ (stieltjesSubordinationReal μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I))
                ((ξ : ℂ) + (ε : ℂ) * Complex.I).im := by
            unfold stieltjesSubordination; rw [if_pos hzIm]
          obtain ⟨_, _, _, hI⟩ := admissible_stieltjesInteriorPoint μ hμ hτPos
            (stieltjesSubordinationReal μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I)) hzIm
          rw [← hW] at hI
          have hInv : ‖stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I))‖ ≤
              ∫ s : ℝ, ‖((s : ℂ) - stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I))⁻¹‖ ^ 2 ∂μ := by
            unfold stieltjesInverseSquareIntegral
            have h := norm_integral_le_integral_norm (μ := μ)
              (fun s : ℝ => (((s : ℂ) - stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I))⁻¹) ^ 2)
            simp_rw [norm_pow] at h; exact h
          have hNorm : ‖(τ : ℂ) * stieltjesInverseSquareIntegral μ
              (stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I))‖ < 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτPos.le]
            exact ((mul_le_mul_of_nonneg_left hInv hτPos.le).trans_lt
              (mul_lt_mul_of_pos_left hI hτPos)).trans_eq (mul_inv_cancel₀ hτPos.ne')
          intro h0; rw [(sub_eq_zero.mp h0).symm, norm_one] at hNorm; exact lt_irrefl _ hNorm
        have hEqF' : F' τ = fun ξ : ℝ =>
            stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I)) *
            stieltjesTransform μ (stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I)) *
            (1 - (τ : ℂ) * stieltjesInverseSquareIntegral μ
              (stieltjesSubordination μ hμ hτPos ((ξ : ℂ) + (ε : ℂ) * Complex.I)))⁻¹ := by
          funext ξ; simp only [F', dif_pos hτPos]
        rw [hEqF']
        exact (hInvSqC.mul hmC).mul ((continuous_const.sub (continuous_const.mul hInvSqC)).inv₀ hDenNe)
      have hDom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν_int)
        (F := fun t ξ => m_fn t ((ξ : ℂ) + (ε : ℂ) * Complex.I)) (F' := F') (Metric.ball_mem_nhds τ hrtPos)
        hMeasF hIntF hF'Cont.aestronglyMeasurable
        (ae_of_all _ fun ξ t ht => (hDerivPt t (lt_trans (by positivity) (hBallPos t ht).1) ξ).2 ht)
        (integrable_const C_d)
        (ae_of_all _ fun ξ t ht => (hDerivPt t (lt_trans (by positivity) (hBallPos t ht).1) ξ).1)).2
      have hEvalInt : ∫ ξ, F' τ ξ ∂ν_int =
          (1 / 2 : ℂ) * m_fn τ ((R : ℂ) + (ε : ℂ) * Complex.I) ^ 2 -
          (1 / 2 : ℂ) * m_fn τ ((x : ℂ) + (ε : ℂ) * Complex.I) ^ 2 := by
        dsimp only [ν_int]
        rw [← intervalIntegral.integral_of_le hxR.le]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hSpatialD ξ) (hF'Cont.intervalIntegrable _ _)
      rw [hEvalInt] at hDom
      have hEqInt : (fun t : ℝ => ∫ ξ in x..R, m_fn t ((ξ : ℂ) + (ε : ℂ) * Complex.I)) =
          (fun t : ℝ => ∫ ξ, m_fn t ((ξ : ℂ) + (ε : ℂ) * Complex.I) ∂ν_int) := by
        funext t; exact intervalIntegral.integral_of_le hxR.le
      rwa [hEqInt]
    have hDerivF (τ : ℝ) (hτMem : τ ∈ uIcc τ₁ τ₂) :
        HasDerivAt (F_eps ε)
          ((1 / Real.pi) *
            ((1 / 2 : ℂ) * m_fn τ ((R : ℂ) + (ε : ℂ) * Complex.I) ^ 2 -
             (1 / 2 : ℂ) * m_fn τ ((x : ℂ) + (ε : ℂ) * Complex.I) ^ 2).im) τ := by
      rw [Set.uIcc_of_le h₁₂] at hτMem
      have hG := hDerivG τ ⟨by linarith [hτMem.1], by linarith [hτMem.2]⟩
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hG).const_mul (1 / Real.pi)
    have hContIntegrand : ContinuousOn (fun τ : ℝ =>
        (1 / Real.pi) *
          ((1 / 2 : ℂ) * m_fn τ ((R : ℂ) + (ε : ℂ) * Complex.I) ^ 2 -
           (1 / 2 : ℂ) * m_fn τ ((x : ℂ) + (ε : ℂ) * Complex.I) ^ 2).im) (Icc τ₁ τ₂) := by
      -- Continuous since `m_fn · z` is differentiable on `Ioi 0`!
      have hmCont (z : ℂ) (hz : 0 < z.im) : ContinuousOn (fun τ : ℝ => m_fn τ z) (Icc τ₁ τ₂) := by
        intro τ hτ
        have hτPos : 0 < τ := hτ₁.trans_le hτ.1
        have hW := hasDerivAt_stieltjesSubordination_time μ hμ hz hτPos
        have hwPos := stieltjesSubordination_im_pos μ hμ hτPos hz
        have hmD : HasDerivAt (stieltjesTransform μ)
            (stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτPos z))
            (stieltjesSubordination μ hμ hτPos z) := by
          simpa only [stieltjesTransform, stieltjesInverseSquareIntegral, stieltjesPowerIntegral,
            stieltjesPowerIntegrand, Nat.zero_add, Nat.cast_one, one_mul] using
            hasDerivAt_stieltjesPowerIntegral μ 0 hwPos
        have hWeq : (if h : 0 < τ then stieltjesSubordination μ hμ h z else 0) =
            stieltjesSubordination μ hμ hτPos z := dif_pos hτPos
        rw [← hWeq] at hmD
        have hC := (hmD.comp τ hW).continuousAt
        have hEqEv : (fun s : ℝ => m_fn s z) =ᶠ[𝓝 τ]
            (fun s : ℝ => stieltjesTransform μ (if h : 0 < s then stieltjesSubordination μ hμ h z else 0)) := by
          filter_upwards [lt_mem_nhds hτPos] with s hs
          simp only [m_fn, dif_pos hs, semicircleSubordinationTransform, Function.comp_apply]
        exact (hC.congr hEqEv.symm).continuousWithinAt
      have hRCont := hmCont ((R : ℂ) + (ε : ℂ) * Complex.I) (by simp [hε])
      have hxCont := hmCont ((x : ℂ) + (ε : ℂ) * Complex.I) (by simp [hε])
      exact continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        ((continuousOn_const.mul (hRCont.pow 2)).sub (continuousOn_const.mul (hxCont.pow 2))))
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivF
      (hContIntegrand.intervalIntegrable_of_Icc h₁₂)).symm
  -- Step 2: For any `τ ∈ [τ₁, τ₂]`, `F_eps ε τ → (semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi x)` as `ε → 0⁺`!
  have hLimF (τ : ℝ) (hτ : 0 < τ) (hτLe : τ ≤ τ₂) :
      Tendsto (fun n : ℕ => F_eps (1 / ((n : ℝ) + 1)) τ) atTop
        (𝓝 ((semicircleFreeConvolutionMeasure μ hμ hτ).real (Ioi x))) := by
    let ν := semicircleFreeConvolutionMeasure μ hμ hτ
    haveI : IsFiniteMeasure ν := isFiniteMeasure_semicircleFreeConvolutionMeasure μ hμ hτ hR₀
    let εn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hεPos (n : ℕ) : 0 < εn n := by dsimp only [εn]; positivity
    have hFubini (n : ℕ) :
        F_eps (εn n) τ =
          ∫ s : ℝ, (1 / Real.pi) * (Real.arctan ((s - x) / εn n) - Real.arctan ((s - R) / εn n)) ∂ν := by
      let ε := εn n
      have hε : 0 < ε := hεPos n
      have hStieltjes (ξ : ℝ) : m_fn τ ((ξ : ℂ) + (ε : ℂ) * Complex.I) =
          stieltjesTransform ν ((ξ : ℂ) + (ε : ℂ) * Complex.I) := by
        simp only [m_fn, dif_pos hτ]
        exact (stieltjesTransform_semicircleFreeConvolutionMeasure_eq μ hμ hτ hR₀ (by simp [hε])).symm
      -- Rewrite `F_eps ε τ` via `Im` inside integral + Fubini on `Ioc x R × ν`!
      have hImSwap : F_eps ε τ = (1 / Real.pi) *
          ∫ ξ in Ioc x R, ∫ s : ℝ, ε / ((s - ξ) ^ 2 + ε ^ 2) ∂ν := by
        dsimp only [F_eps]
        rw [intervalIntegral.integral_of_le hxR.le]
        have hIntM : Integrable (fun ξ : ℝ => m_fn τ ((ξ : ℂ) + (ε : ℂ) * Complex.I))
            (volume.restrict (Ioc x R)) := by
          have hC : Continuous (fun ξ : ℝ => m_fn τ ((ξ : ℂ) + (ε : ℂ) * Complex.I)) := by
            simp only [m_fn, dif_pos hτ]
            exact (continuous_semicircleSubordinationTransform μ hμ hτ).comp
              (Complex.continuous_ofReal.add continuous_const)
          exact hC.integrableOn_Ioc
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hIntM]
        congr 1; refine setIntegral_congr_fun measurableSet_Ioc fun ξ _ => ?_
        rw [Complex.imCLM_apply, hStieltjes ξ]
        have hI1 := integrable_stieltjesPowerIntegrand ν 1 (w := (ξ : ℂ) + (ε : ℂ) * Complex.I) (by simp [hε])
        change (∫ s : ℝ, stieltjesPowerIntegrand 1 ((ξ : ℂ) + (ε : ℂ) * Complex.I) s ∂ν).im = _
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hI1]
        congr 1; funext s
        rw [Complex.imCLM_apply]
        simp only [stieltjesPowerIntegrand, pow_one, Complex.inv_im, Complex.sub_im,
          Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_add, add_zero, zero_sub, neg_neg, Complex.normSq_apply, Complex.sub_re,
          Complex.add_re, Complex.ofReal_re, mul_neg, sq]
        ring
      rw [hImSwap]
      have hProdInt : Integrable (Function.uncurry fun (ξ s : ℝ) => ε / ((s - ξ) ^ 2 + ε ^ 2))
          ((volume.restrict (Ioc x R)).prod ν) := by
        haveI : IsFiniteMeasure (volume.restrict (Ioc x R)) := ⟨by simp [Real.volume_Ioc]⟩
        refine (integrable_const (ε⁻¹)).mono' ?_ (ae_of_all _ fun ⟨ξ, s⟩ => ?_)
        · exact (continuous_const.div (((continuous_snd.sub continuous_fst).pow 2).add continuous_const)
            fun p => by
              change (p.2 - p.1) ^ 2 + ε ^ 2 ≠ 0
              positivity).aestronglyMeasurable
        · rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (by positivity)]
          calc ε / ((s - ξ) ^ 2 + ε ^ 2) ≤ ε / (ε ^ 2) :=
                div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith [sq_nonneg (s - ξ)])
            _ = ε⁻¹ := by field_simp [hε.ne']
      rw [MeasureTheory.integral_integral_swap hProdInt, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      congr 1
      rw [← intervalIntegral.integral_of_le hxR.le]
      have hD (ξ : ℝ) : HasDerivAt (fun t : ℝ => -Real.arctan ((s - t) / ε)) (ε / ((s - ξ) ^ 2 + ε ^ 2)) ξ := by
        have h1 : HasDerivAt (fun t : ℝ => (s - t) / ε) (-1 / ε) ξ :=
          ((hasDerivAt_id' ξ).const_sub s).div_const ε
        have h2 := h1.arctan.neg
        convert h2 using 1
        have hDen : (s - ξ) ^ 2 + ε ^ 2 ≠ 0 := by positivity
        field_simp [hε.ne', hDen]; ring
      have hC : Continuous (fun ξ : ℝ => ε / ((s - ξ) ^ 2 + ε ^ 2)) :=
        continuous_const.div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
          fun ξ => by
            change (s - ξ) ^ 2 + ε ^ 2 ≠ 0
            positivity
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ => hD ξ) (hC.intervalIntegrable _ _)]
      ring
    -- Apply dominated convergence as `n → ∞`!
    change Tendsto (fun n : ℕ => F_eps (εn n) τ) atTop (𝓝 (ν.real (Ioi x)))
    simp_rw [hFubini]
    have hTarget : ν.real (Ioi x) = ∫ s : ℝ, (Ioo x R).indicator (fun _ => (1 : ℝ)) s ∂ν := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one]
      have hEqMeas : ν (Ioi x) = ν (Ioo x R) := by
        have hSplit : Ioi x = Ioo x R ∪ Ici R := by
          ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
          constructor
          · intro hs; by_cases hlt : s < R; exact Or.inl ⟨hs, hlt⟩; exact Or.inr (le_of_not_gt hlt)
          · rintro (⟨hs, _⟩ | hs); exact hs; exact hxR.trans_le hs
        have hZeroR : ν (Ici R) = 0 := by
          dsimp only [ν, semicircleFreeConvolutionMeasure]
          rw [withDensity_apply _ measurableSet_Ici]
          refine (setLIntegral_eq_zero_iff measurableSet_Ici
            (continuous_semicircleConvolutionDensity μ hμ hτ).measurable.ennreal_ofReal).mpr ?_
          exact ae_of_all _ fun s hs => by rw [hVanish τ hτ hτLe s hs, ENNReal.ofReal_zero]
        have hDisj : Disjoint (Ioo x R) (Ici R) :=
          Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs2 hs1.2
        rw [hSplit, measure_union hDisj measurableSet_Ici, hZeroR, add_zero]
      simp only [measureReal_def, hEqMeas]
    rw [hTarget]
    have hNullPts : ∀ᵐ s : ℝ ∂ν, s ≠ x ∧ s ≠ R := by
      have hSingle (a : ℝ) : ν {a} = 0 := by
        dsimp only [ν, semicircleFreeConvolutionMeasure]
        rw [withDensity_apply _ (measurableSet_singleton a), Measure.restrict_singleton,
          Real.volume_singleton, zero_smul, lintegral_zero_measure]
      have h1 : ∀ᵐ s : ℝ ∂ν, s ≠ x := by
        rw [ae_iff, show {s : ℝ | ¬s ≠ x} = {x} by ext s; simp]; exact hSingle x
      have h2 : ∀ᵐ s : ℝ ∂ν, s ≠ R := by
        rw [ae_iff, show {s : ℝ | ¬s ≠ R} = {R} by ext s; simp]; exact hSingle R
      exact h1.and h2
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (continuous_const.mul
        ((Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const _)).sub
         (Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const _)))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n => ae_of_all _ fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
        have h1 : |Real.arctan ((s - x) / εn n)| ≤ Real.pi / 2 :=
          abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
        have h2 : |Real.arctan ((s - R) / εn n)| ≤ Real.pi / 2 :=
          abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
        have hTri : |Real.arctan ((s - x) / εn n) - Real.arctan ((s - R) / εn n)| ≤ Real.pi := by
          have := abs_sub (Real.arctan ((s - x) / εn n)) (Real.arctan ((s - R) / εn n))
          linarith
        calc (1 / Real.pi) * |Real.arctan ((s - x) / εn n) - Real.arctan ((s - R) / εn n)|
            ≤ (1 / Real.pi) * Real.pi := mul_le_mul_of_nonneg_left hTri (by positivity)
          _ = 1 := one_div_mul_cancel Real.pi_ne_zero)
      ?_
    filter_upwards [hNullPts] with s ⟨hsx, hsR⟩
    have hAtTop (a : ℝ) (ha : 0 < a) :
        Tendsto (fun n : ℕ => Real.arctan (a / εn n)) atTop (𝓝 (Real.pi / 2)) := by
      have h1 : Tendsto (fun n : ℕ => a * ((n : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop ha (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
      exact h2.congr fun n => by
        dsimp only [εn, Function.comp_apply]; congr 1
        field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']
    have hAtBot (a : ℝ) (ha : a < 0) :
        Tendsto (fun n : ℕ => Real.arctan (a / εn n)) atTop (𝓝 (-(Real.pi / 2))) := by
      have h1 : Tendsto (fun n : ℕ => a * ((n : ℝ) + 1)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg ha (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1
      exact h2.congr fun n => by
        dsimp only [εn, Function.comp_apply]; congr 1
        field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne']
    by_cases hIn : s ∈ Ioo x R
    · rw [indicator_of_mem hIn]
      have hSub := ((hAtTop (s - x) (sub_pos.mpr hIn.1)).sub (hAtBot (s - R) (sub_neg.mpr hIn.2))).const_mul (1 / Real.pi)
      simpa only [sub_neg_eq_add, add_halves, one_div_mul_cancel Real.pi_ne_zero] using hSub
    · rw [indicator_of_notMem hIn]
      have hCases : s < x ∨ R < s := by
        rcases lt_or_gt_of_ne hsx with h1 | h1
        · exact Or.inl h1
        · rcases lt_or_gt_of_ne hsR with h2 | h2
          · exact absurd ⟨h1, h2⟩ hIn
          · exact Or.inr h2
      rcases hCases with hLt | hGt
      · have hSub := ((hAtBot (s - x) (sub_neg.mpr hLt)).sub
          (hAtBot (s - R) (sub_neg.mpr (hLt.trans hxR)))).const_mul (1 / Real.pi)
        simpa only [sub_self, mul_zero] using hSub
      · have hSub := ((hAtTop (s - x) (sub_pos.mpr (hxR.trans hGt))).sub
          (hAtTop (s - R) (sub_pos.mpr hGt))).const_mul (1 / Real.pi)
        simpa only [sub_self, mul_zero] using hSub
  -- Step 3: Take `n → ∞` (`ε = 1 / (n + 1) → 0⁺`) in `hStepEps` via dominated convergence on `[τ₁, τ₂]`!
  have hLhsLim : Tendsto (fun n : ℕ => F_eps (1 / ((n : ℝ) + 1)) τ₂ - F_eps (1 / ((n : ℝ) + 1)) τ₁) atTop
      (𝓝 ((semicircleFreeConvolutionMeasure μ hμ (hτ₁.trans_le h₁₂)).real (Ioi x) -
        (semicircleFreeConvolutionMeasure μ hμ hτ₁).real (Ioi x))) :=
    (hLimF τ₂ (hτ₁.trans_le h₁₂) le_rfl).sub (hLimF τ₁ hτ₁ h₁₂)
  have hRhsLim : Tendsto (fun n : ℕ =>
        ∫ τ in τ₁..τ₂,
          (1 / Real.pi) *
            ((1 / 2 : ℂ) * m_fn τ ((R : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ 2 -
             (1 / 2 : ℂ) * m_fn τ ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ 2).im) atTop
      (𝓝 (∫ τ in τ₁..τ₂,
        if hτ : 0 < τ then
          -(semicircleSubordinationTransform μ hμ hτ (x : ℂ)).re *
            semicircleConvolutionDensity μ hμ hτ x
        else 0)) := by
    simp_rw [intervalIntegral.integral_of_le h₁₂]
    let M_bnd : ℝ := (τ₁⁻¹ + M_μ) / 2
    have hMNN : 0 ≤ M_bnd := by dsimp only [M_bnd]; positivity
    haveI : IsFiniteMeasure (volume.restrict (Ioc τ₁ τ₂)) := ⟨by simp [Real.volume_Ioc]⟩
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 / Real.pi) * M_bnd ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · -- Continuity on `Ioc τ₁ τ₂` (hence AEStronglyMeasurable)
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hmCont (z : ℂ) (hz : 0 < z.im) : ContinuousOn (fun τ : ℝ => m_fn τ z) (Ioc τ₁ τ₂) := by
        intro τ hτ
        have hτPos : 0 < τ := hτ₁.trans hτ.1
        have hW := hasDerivAt_stieltjesSubordination_time μ hμ hz hτPos
        have hwPos := stieltjesSubordination_im_pos μ hμ hτPos hz
        have hmD : HasDerivAt (stieltjesTransform μ)
            (stieltjesInverseSquareIntegral μ (stieltjesSubordination μ hμ hτPos z))
            (stieltjesSubordination μ hμ hτPos z) := by
          simpa only [stieltjesTransform, stieltjesInverseSquareIntegral, stieltjesPowerIntegral,
            stieltjesPowerIntegrand, Nat.zero_add, Nat.cast_one, one_mul] using
            hasDerivAt_stieltjesPowerIntegral μ 0 hwPos
        have hWeq : (if h : 0 < τ then stieltjesSubordination μ hμ h z else 0) =
            stieltjesSubordination μ hμ hτPos z := dif_pos hτPos
        rw [← hWeq] at hmD
        have hEqEv : (fun s : ℝ => m_fn s z) =ᶠ[𝓝 τ]
            (fun s : ℝ => stieltjesTransform μ (if h : 0 < s then stieltjesSubordination μ hμ h z else 0)) := by
          filter_upwards [lt_mem_nhds hτPos] with s hs
          simp only [m_fn, dif_pos hs, semicircleSubordinationTransform, Function.comp_apply]
        exact (((hmD.comp τ hW).continuousAt).congr hEqEv.symm).continuousWithinAt
      have hImPosZ (a : ℝ) : 0 < ((a : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im := by
        rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        linarith
      have hCont : ContinuousOn (fun τ : ℝ =>
          (1 / Real.pi) *
            ((1 / 2 : ℂ) * m_fn τ ((R : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ 2 -
             (1 / 2 : ℂ) * m_fn τ ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ 2).im) (Ioc τ₁ τ₂) :=
        continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
          ((continuousOn_const.mul ((hmCont _ (hImPosZ R)).pow 2)).sub
           (continuousOn_const.mul ((hmCont _ (hImPosZ x)).pow 2))))
      exact hCont.aestronglyMeasurable measurableSet_Ioc
    · -- Uniform bound `(1 / π) * M_bnd ^ 2` on `Ioc τ₁ τ₂`
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun τ hτ => ?_)
      have hτPos : 0 < τ := hτ₁.trans hτ.1
      have hmLe (z : ℂ) : ‖m_fn τ z‖ ≤ M_bnd := by
        simp only [m_fn, dif_pos hτPos]
        exact (norm_semicircleSubordinationTransform_le μ hμ hτPos z).trans (by
          have hInv : τ⁻¹ ≤ τ₁⁻¹ := (inv_le_inv₀ hτPos hτ₁).mpr hτ.1.le
          dsimp only [M_bnd, M_μ]; linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hImLe := Complex.abs_im_le_norm
        ((1 / 2 : ℂ) * m_fn τ ((R : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ 2 -
         (1 / 2 : ℂ) * m_fn τ ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ 2)
      refine hImLe.trans ((norm_sub_le _ _).trans ?_)
      have hTerm (z : ℂ) : ‖(1 / 2 : ℂ) * m_fn τ z ^ 2‖ ≤ (1 / 2 : ℝ) * M_bnd ^ 2 := by
        rw [norm_mul, norm_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmLe z) 2) (by norm_num)
      linarith [hTerm ((R : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I),
        hTerm ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)]
    · -- Pointwise limit on `Ioc τ₁ τ₂`
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun τ hτ => ?_)
      have hτPos : 0 < τ := hτ₁.trans hτ.1
      rw [dif_pos hτPos]
      have hSeqZ (a : ℝ) : Tendsto (fun n : ℕ => (a : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
          atTop (𝓝 (a : ℂ)) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero] using
          tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp h0 |>.mul tendsto_const_nhds)
      have hLimA (a : ℝ) : Tendsto (fun n : ℕ => m_fn τ ((a : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 (semicircleSubordinationTransform μ hμ hτPos (a : ℂ))) := by
        simp only [m_fn, dif_pos hτPos]
        exact ((continuous_semicircleSubordinationTransform μ hμ hτPos).tendsto (a : ℂ)).comp (hSeqZ a)
      have hAll := (Complex.continuous_im.tendsto _).comp
        (((hLimA R).pow 2 |>.const_mul (1 / 2 : ℂ)).sub ((hLimA x).pow 2 |>.const_mul (1 / 2 : ℂ))) |>.const_mul (1 / Real.pi)
      have hImR0 : (semicircleSubordinationTransform μ hμ hτPos (R : ℂ)).im = 0 := by
        have h0 := hVanish τ hτPos hτ.2 R le_rfl
        unfold semicircleConvolutionDensity at h0
        exact (div_eq_zero_iff.mp h0).resolve_right Real.pi_ne_zero
      have hSqIm (z : ℂ) : ((1 / 2 : ℂ) * z ^ 2).im = z.re * z.im := by
        rw [sq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        ring
      have hLimEq : (1 / Real.pi) *
          ((1 / 2 : ℂ) * semicircleSubordinationTransform μ hμ hτPos (R : ℂ) ^ 2 -
           (1 / 2 : ℂ) * semicircleSubordinationTransform μ hμ hτPos (x : ℂ) ^ 2).im =
          -(semicircleSubordinationTransform μ hμ hτPos (x : ℂ)).re *
            semicircleConvolutionDensity μ hμ hτPos x := by
        rw [Complex.sub_im, hSqIm, hSqIm, hImR0, mul_zero, zero_sub, semicircleConvolutionDensity]
        field_simp [Real.pi_ne_zero]
      rwa [hLimEq] at hAll
  have hEqAll : (fun n : ℕ => F_eps (1 / ((n : ℝ) + 1)) τ₂ - F_eps (1 / ((n : ℝ) + 1)) τ₁) =
      fun n : ℕ => ∫ τ in τ₁..τ₂,
        (1 / Real.pi) *
          ((1 / 2 : ℂ) * m_fn τ ((R : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ 2 -
           (1 / 2 : ℂ) * m_fn τ ((x : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ 2).im :=
    funext fun n => hStepEps _ (by positivity)
  rw [hEqAll] at hLhsLim
  exact tendsto_nhds_unique hLhsLim hRhsLim

end

end AggarwalHuang
