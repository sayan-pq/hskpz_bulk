import AggarwalHuang.StieltjesJetMatching
import AggarwalHuang.InverseHeightMaximumPrinciple
import AggarwalHuang.StieltjesConvolutionMass

/-!
# Local Holomorphic Subordination, Inverse-Height PDE, and Cauchy Jet Matching

This module bridges `StieltjesJetMatching` + `StieltjesJetBasis` + `StieltjesComplexInversion`
to produce local smooth solutions `S(τ, y)` of the elliptic inverse-height PDE
`S_tt + π² S_y⁻⁴ S_yy = 0` coming from exact semicircle free convolution
`(semicircleFreeConvolutionMeasure μ₀ hμ₀ hτ).real (Ioi (S (τ, y))) = y`:

1. **Holomorphic Complexification (`holomorphic_local_subordination_and_inverseHeight`)**:
   Rescaling `m̃₀(wt) := stieltjesTransform μ₀ (x_star + L⁻¹ wt)` makes all radii and bounds
   independent of `L`. Inverting `wt - (c₀ + s) m̃₀(wt) = z` via `complex_ball_inverse`,
   taking Schwarz reflection `m_minus(s, z) := conj(m_plus(conj s, conj z))`, and setting
   `u_hol := ½(m_plus + m_minus)`, `ρ_hol := (2πi)⁻¹(m_plus - m_minus)` gives complex Burgers
   `∂_s ρ_hol = ∂_z (u_hol * ρ_hol)` and holomorphic `H_hol, S_hol`. Applying
   `complex_ray_deriv_of_implicit` + `complex_cauchy_iteratedDeriv_bound` yields uniform `L`-scaled
   `k`-th derivative bounds along EVERY 1D space-time ray without Faà di Bruno, while
   `ContDiffAt.to_localInverse` gives `ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S` and `SatisfiesInverseHeightEquation S`.

2. **Cauchy Jet Matching (`exists_subordinated_inverseHeight_matching_cauchyJet`)**:
   Combines `exists_target_stieltjesJet_from_cauchy` + `exists_positive_density_matching_stieltjesJet`
   (with rescaled `L' := M_scale * L`) + `holomorphic_local_subordination_and_inverseHeight` +
   `iteratedDeriv_eq_of_sub_le_pow` to construct a compactly supported positive density `ρ₀` on
   `[a_box, b_box]` whose subordinated inverse-height function `S` matches ANY bounded `K`-jet
   Cauchy data `(w0_jet, w1_jet)` at `(τs, y_star)` and has uniform `K`-th ray derivative bounds.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate Classical

noncomputable section

/-! ### Part 1: Analytic and Differential Helpers -/

/-- Schwarz reflection preserves complex differentiability: if `HasDerivAt f f' (conj z₀)`,
then `z ↦ conj (f (conj z))` has derivative `conj f'` at `z₀`. -/
private lemma hasDerivAt_conj_conj {f : ℂ → ℂ} {f' z₀ : ℂ}
    (hf : HasDerivAt f f' (conj z₀)) :
    HasDerivAt (fun z : ℂ => conj (f (conj z))) (conj f') z₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hMap : Tendsto (fun z : ℂ => conj z) (𝓝[≠] z₀) (𝓝[≠] (conj z₀)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_conj.tendsto z₀).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun hEq => hz (by simpa only [Set.mem_singleton_iff, Complex.conj_conj] using congrArg conj hEq)
  have hComp := (Complex.continuous_conj.tendsto f').comp (hf.comp hMap)
  refine hComp.congr fun z => ?_
  simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj]

/-- If `f : ℂ → ℂ` is holomorphic on `Metric.ball c r`, `‖iteratedDeriv K f‖ ≤ M` on the ball,
and `iteratedDeriv j f c = 0` for all `j < K`, then `‖f z‖ ≤ M * ‖z - c‖ ^ K` on the ball. -/
private lemma complex_norm_le_pow_of_iteratedDeriv_zero (K : ℕ) :
    ∀ {f : ℂ → ℂ} {c : ℂ} {r M : ℝ},
      0 < r → 0 ≤ M → DifferentiableOn ℂ f (Metric.ball c r) →
      (∀ z ∈ Metric.ball c r, ‖iteratedDeriv K f z‖ ≤ M) →
      (∀ j < K, iteratedDeriv j f c = 0) →
      ∀ z ∈ Metric.ball c r, ‖f z‖ ≤ M * ‖z - c‖ ^ K := by
  induction K with
  | zero =>
    intro f c r M _ _ _ hBd _ z hz
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using hBd z hz
  | succ K ih =>
    intro f c r M hr hM hf hBd hZero z hz
    have hDf : DifferentiableOn ℂ (deriv f) (Metric.ball c r) := hf.deriv Metric.isOpen_ball
    have hDBd : ∀ w ∈ Metric.ball c r, ‖iteratedDeriv K (deriv f) w‖ ≤ M := fun w hw => by
      rw [← iteratedDeriv_succ']; exact hBd w hw
    have hDZero : ∀ j < K, iteratedDeriv j (deriv f) c = 0 := fun j hj => by
      rw [← iteratedDeriv_succ']; exact hZero (j + 1) (by omega)
    have hStep := ih hr hM hDf hDBd hDZero
    have hSegSub : segment ℝ c z ⊆ Metric.ball c r :=
      (convex_ball c r).segment_subset (Metric.mem_ball_self hr) hz
    have hSegBd : ∀ w ∈ segment ℝ c z, ‖deriv f w‖ ≤ M * ‖z - c‖ ^ K := by
      intro w hw
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
      have hDist : ‖(a • c + b • z) - c‖ ≤ ‖z - c‖ := by
        have hEq : (a • c + b • z) - c = b • (z - c) := by
          have haEq : a = 1 - b := by linarith
          rw [haEq, sub_smul, one_smul, smul_sub]; abel
        rw [hEq, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      exact (hStep _ (hSegSub ⟨a, b, ha, hb, hab, rfl⟩)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDist K) hM)
    have hMVT := (convex_segment c z).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hSegSub hw)))
      hSegBd (left_mem_segment ℝ c z) (right_mem_segment ℝ c z)
    have hfc0 : f c = 0 := by simpa only [iteratedDeriv_zero] using hZero 0 (Nat.succ_pos K)
    rw [hfc0, sub_zero] at hMVT
    exact hMVT.trans_eq (by rw [pow_succ]; ring)

/-- If `f` has Fréchet derivative `f'` on an open set `s` and `f'` is `C^∞` on `s`,
then `f` is `C^∞` on `s`. -/
private lemma contDiffOn_infty_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {s : Set E}
    (hs : IsOpen s) (hf' : ∀ x ∈ s, HasFDerivAt f (f' x) x) (hCD : ContDiffOn ℝ (⊤ : ℕ∞) f' s) :
    ContDiffOn ℝ (⊤ : ℕ∞) f s := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  | succ n _ =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hs.uniqueDiffOn]
    refine ⟨fun x hx => (hf' x hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hEq : Set.EqOn (fderivWithin ℝ f s) f' s := fun x hx => by
      rw [(hf' x hx).hasFDerivWithinAt.fderivWithin (hs.uniqueDiffOn x hx)]
    exact (hCD.of_le (WithTop.coe_le_coe.mpr le_top)).congr hEq

/-- Every positive-order `iteratedDeriv` of a real constant function vanishes. -/
private lemma iteratedDeriv_const_zero_of_pos (n : ℕ) (hn : 1 ≤ n) (c x : ℝ) :
    iteratedDeriv n (fun _ : ℝ => c) x = 0 := by
  have hZero : ∀ (k : ℕ) (y : ℝ), iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) y = 0 := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [iteratedDeriv_succ', deriv_const']; exact ih y
  cases n with
  | zero => omega
  | succ k => rw [iteratedDeriv_succ', deriv_const']; exact hZero k x

/-- Linearity of `iteratedDeriv` on two holomorphic functions on a complex open ball. -/
private lemma iteratedDeriv_sub_of_holomorphic (n : ℕ) :
    ∀ {f g : ℂ → ℂ} {c : ℂ} {r : ℝ}, 0 < r →
      DifferentiableOn ℂ f (Metric.ball c r) → DifferentiableOn ℂ g (Metric.ball c r) →
      ∀ z ∈ Metric.ball c r,
        iteratedDeriv n (fun w => f w - g w) z = iteratedDeriv n f z - iteratedDeriv n g z := by
  induction n with
  | zero => intro f g c r _ _ _ z _; simp
  | succ n ih =>
    intro f g c r hr hf hg z hz
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
    have hEv : deriv (fun w => f w - g w) =ᶠ[𝓝 z] (fun w => deriv f w - deriv g w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact deriv_fun_sub (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw))
        (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hw))
    rw [hEv.iteratedDeriv_eq n]
    exact ih hr (hf.deriv Metric.isOpen_ball) (hg.deriv Metric.isOpen_ball) z hz

/-- Standard `j`-th derivative of a shifted Taylor polynomial at `y_star`. -/
private lemma iteratedDeriv_taylor_poly (K : ℕ) (c : Fin K → ℝ) (y_star : ℝ) (j : Fin K) :
    iteratedDeriv j.val
      (fun y : ℝ => ∑ i : Fin K, (c i / (i.val.factorial : ℝ)) * (y - y_star) ^ i.val) y_star =
      c j := by
  have hConstR (n : ℕ) (a : ℝ) : ∀ (g : ℝ → ℝ) (x : ℝ),
      iteratedDeriv n (fun t => a * g t) x = a * iteratedDeriv n g x := by
    induction n with
    | zero => intro g x; simp
    | succ k ihk =>
      intro g x
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hEq : deriv (fun t => a * g t) = fun t => a * deriv g t := by
        ext t; exact deriv_const_mul_field a
      rw [hEq, ihk]
  have hAddR (n : ℕ) : ∀ (f g : ℝ → ℝ) (x : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      iteratedDeriv n (fun t => f t + g t) x = iteratedDeriv n f x + iteratedDeriv n g x := by
    induction n with
    | zero => intro f g x _ _; simp
    | succ k ihk =>
      intro f g x hf hg
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
      have hEq : deriv (fun t => f t + g t) = fun t => deriv f t + deriv g t := by
        ext t
        exact deriv_fun_add ((hf.differentiable (by simp)).differentiableAt)
          ((hg.differentiable (by simp)).differentiableAt)
      rw [hEq]
      exact ihk (deriv f) (deriv g) x
        (contDiffOn_univ.mp ((hf.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))))
        (contDiffOn_univ.mp ((hg.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))))
  have hFact : ∀ a b : ℕ, (a + 1) * Nat.descFactorial a b = Nat.descFactorial (a + 1) (b + 1) := by
    intro a b
    induction b with
    | zero => simp
    | succ b ihb =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, mul_left_comm, ihb]
      have hSub : a + 1 - (b + 1) = a - b := by omega
      rw [hSub]
  -- Induction formula for `iteratedDeriv n (fun y => (y - y_star) ^ m) y`!
  have hPow (n : ℕ) : ∀ (m : ℕ) (y : ℝ),
      iteratedDeriv n (fun t : ℝ => (t - y_star) ^ m) y =
        if n ≤ m then ((Nat.descFactorial m n : ℕ) : ℝ) * (y - y_star) ^ (m - n) else 0 := by
    induction n with
    | zero => intro m y; simp
    | succ n ih =>
      intro m y
      rw [iteratedDeriv_succ']
      cases m with
      | zero =>
        have hD0 : deriv (fun t : ℝ => (t - y_star) ^ 0) = fun _ => (0 : ℝ) := by ext t; simp
        rw [hD0]
        cases n with
        | zero => simp
        | succ k => simp [iteratedDeriv_const_zero_of_pos (k + 1) (by omega)]
      | succ m =>
        have hD : deriv (fun t : ℝ => (t - y_star) ^ (m + 1)) =
            fun t : ℝ => ((m + 1 : ℕ) : ℝ) * (t - y_star) ^ m := by
          ext t
          have h1 : HasDerivAt (fun t : ℝ => (t - y_star) ^ (m + 1))
              (((m + 1 : ℕ) : ℝ) * (t - y_star) ^ m * 1) t :=
            ((hasDerivAt_id' t).sub_const y_star).pow (m + 1)
          simpa only [mul_one] using h1.deriv
        rw [hD, hConstR n ((m + 1 : ℕ) : ℝ), ih m y]
        simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
        split_ifs with hnm
        · rw [← mul_assoc, ← Nat.cast_mul, hFact m n]
        · rw [mul_zero]
  have hDiffTerm (i : Fin K) :
      ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (c i / (i.val.factorial : ℝ)) * (y - y_star) ^ i.val) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow i.val)
  have hSum (n : ℕ) : ∀ (S : Finset (Fin K)) (g : Fin K → ℝ → ℝ) (x : ℝ),
      (∀ i ∈ S, ContDiff ℝ (⊤ : ℕ∞) (g i)) →
      iteratedDeriv n (fun y => ∑ i ∈ S, g i y) x = ∑ i ∈ S, iteratedDeriv n (g i) x := by
    intro S g x hg
    induction S using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      cases n with
      | zero => simp
      | succ k => exact iteratedDeriv_const_zero_of_pos (k + 1) (by omega) 0 x
    | cons a s has ihs =>
      simp only [Finset.sum_cons]
      have ha : ContDiff ℝ (⊤ : ℕ∞) (g a) := hg a (Finset.mem_cons_self a s)
      have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ i ∈ s, g i y) :=
        ContDiff.sum fun i hi => hg i (Finset.mem_cons_of_mem hi)
      rw [hAddR n (g a) (fun y => ∑ i ∈ s, g i y) x ha hs,
        ihs (fun i hi => hg i (Finset.mem_cons_of_mem hi))]
  rw [hSum j.val Finset.univ _ y_star (fun i _ => hDiffTerm i)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hSelf : iteratedDeriv j.val
      (fun y : ℝ => (c j / (j.val.factorial : ℝ)) * (y - y_star) ^ j.val) y_star = c j := by
    rw [hConstR, hPow, if_pos le_rfl, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
    have hFPos : (0 : ℝ) < (j.val.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    field_simp [hFPos.ne']
  have hRest : ∑ i ∈ Finset.univ.erase j,
      iteratedDeriv j.val
        (fun y : ℝ => (c i / (i.val.factorial : ℝ)) * (y - y_star) ^ i.val) y_star = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hNe : i.val ≠ j.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    rw [hConstR, hPow]
    split_ifs with hle
    · rw [sub_self, zero_pow (by omega), mul_zero, mul_zero]
    · rw [mul_zero]
  rw [hSelf, hRest, add_zero]

private lemma hasDerivAt_slice_snd {f : ℝ × ℝ → ℝ} {τ y : ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (τ, y)) :
    HasDerivAt (fun y' : ℝ => f (τ, y')) (deriv (fun y' : ℝ => f (τ, y')) y) y :=
  ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y τ).prodMk (hasDerivAt_id' y))).differentiableAt.hasDerivAt

private lemma hasDerivAt_slice_fst {f : ℝ × ℝ → ℝ} {τ y : ℝ}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f (τ, y)) :
    HasDerivAt (fun t' : ℝ => f (t', y)) (deriv (fun t' : ℝ => f (t', y)) τ) τ :=
  ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
    ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ y))).differentiableAt.hasDerivAt

/-- Abstract real-coordinate implicit differentiation & Burgers-to-inverse-height PDE bridge.
Factored out so `S, H_real, u_real, ρ_real` stay opaque during `isDefEq`/`ring`. -/
private lemma inverseHeight_pde_of_subordination_real
    {I_t I_y : Set ℝ} (hIt : IsOpen I_t) (hIy : IsOpen I_y)
    {Ω_H : Set (ℝ × ℝ)} (hΩH : IsOpen Ω_H)
    {S H_real u_real ρ_real : ℝ × ℝ → ℝ} {m_real : ℝ × ℝ → ℂ}
    (hSCD : ContDiffOn ℝ (⊤ : ℕ∞) S (I_t ×ˢ I_y))
    (huCD : ContDiffOn ℝ (⊤ : ℕ∞) u_real Ω_H)
    (hρCD : ContDiffOn ℝ (⊤ : ℕ∞) ρ_real Ω_H)
    (hSMaps : ∀ p ∈ I_t ×ˢ I_y, (p.1, S p) ∈ Ω_H)
    (hρPos : ∀ q ∈ Ω_H, 0 < ρ_real q)
    (hHFDeriv : ∀ q ∈ Ω_H, HasFDerivAt H_real
      ((-u_real q * ρ_real q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-ρ_real q) • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hHS : ∀ p ∈ I_t ×ˢ I_y, H_real (p.1, S p) = p.2)
    (hmReIm : ∀ q : ℝ × ℝ, m_real q = (u_real q : ℂ) + ((Real.pi * ρ_real q : ℝ) : ℂ) * Complex.I)
    (hmBurgers : ∀ p ∈ I_t ×ˢ I_y, deriv (fun t : ℝ => m_real (t, S p)) p.1 =
      m_real (p.1, S p) * deriv (fun x : ℝ => m_real (p.1, x)) (S p))
    (p : ℝ × ℝ) (hp : p ∈ I_t ×ˢ I_y) :
    deriv (fun y : ℝ => S (p.1, y)) p.2 = -(ρ_real (p.1, S p))⁻¹ ∧
    deriv (fun t : ℝ => S (t, p.2)) p.1 = -u_real (p.1, S p) ∧
    SatisfiesInverseHeightEquation S p := by
  have hΩS : IsOpen (I_t ×ˢ I_y) := hIt.prod hIy
  have hFirst (q_p : ℝ × ℝ) (hqp : q_p ∈ I_t ×ˢ I_y) :
      deriv (fun y : ℝ => S (q_p.1, y)) q_p.2 = -(ρ_real (q_p.1, S q_p))⁻¹ ∧
      deriv (fun t : ℝ => S (t, q_p.2)) q_p.1 = -u_real (q_p.1, S q_p) := by
    rcases q_p with ⟨τ, y⟩
    have hq : (τ, S (τ, y)) ∈ Ω_H := hSMaps (τ, y) hqp
    have hρP : 0 < ρ_real (τ, S (τ, y)) := hρPos _ hq
    have hAt : ContDiffAt ℝ (⊤ : ℕ∞) S (τ, y) := hSCD.contDiffAt (hΩS.mem_nhds hqp)
    have hSyD := hasDerivAt_slice_snd hAt
    have hStD := hasDerivAt_slice_fst hAt
    have hIdY : (fun y' : ℝ => H_real (τ, S (τ, y'))) =ᶠ[𝓝 y] (fun y' : ℝ => y') := by
      filter_upwards [hIy.mem_nhds hqp.2] with y' hy'
      exact hHS (τ, y') ⟨hqp.1, hy'⟩
    have hIdT : (fun t' : ℝ => H_real (t', S (t', y))) =ᶠ[𝓝 τ] (fun _ : ℝ => y) := by
      filter_upwards [hIt.mem_nhds hqp.1] with t' ht'
      exact hHS (t', y) ⟨ht', hqp.2⟩
    have hChainY := (hHFDeriv (τ, S (τ, y)) hq).comp_hasDerivAt y ((hasDerivAt_const y τ).prodMk hSyD)
    have hChainT := (hHFDeriv (τ, S (τ, y)) hq).comp_hasDerivAt τ ((hasDerivAt_id' τ).prodMk hStD)
    have hEqY : (-ρ_real (τ, S (τ, y))) * deriv (fun y' : ℝ => S (τ, y')) y = 1 := by
      have h1 := hChainY.deriv
      change deriv (fun y' : ℝ => H_real (τ, S (τ, y'))) y = _ at h1
      rw [hIdY.deriv_eq, deriv_id''] at h1
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, zero_add] at h1
      exact h1.symm
    have hEqT : (-u_real (τ, S (τ, y)) * ρ_real (τ, S (τ, y))) +
        (-ρ_real (τ, S (τ, y))) * deriv (fun t' : ℝ => S (t', y)) τ = 0 := by
      have h1 := hChainT.deriv
      change deriv (fun t' : ℝ => H_real (t', S (t', y))) τ = _ at h1
      rw [hIdT.deriv_eq, deriv_const] at h1
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one] at h1
      exact h1.symm
    constructor
    · field_simp [hρP.ne']; linarith
    · apply mul_left_cancel₀ hρP.ne'; linarith
  refine ⟨(hFirst p hp).1, (hFirst p hp).2, ?_⟩
  rcases p with ⟨τ, y⟩
  have hq : (τ, S (τ, y)) ∈ Ω_H := hSMaps (τ, y) hp
  have hρP : 0 < ρ_real (τ, S (τ, y)) := hρPos _ hq
  have huD_t := hasDerivAt_slice_fst (huCD.contDiffAt (hΩH.mem_nhds hq))
  have huD_x := hasDerivAt_slice_snd (huCD.contDiffAt (hΩH.mem_nhds hq))
  have hρD_t := hasDerivAt_slice_fst (hρCD.contDiffAt (hΩH.mem_nhds hq))
  have hρD_x := hasDerivAt_slice_snd (hρCD.contDiffAt (hΩH.mem_nhds hq))
  have hmDtEq : deriv (fun t : ℝ => m_real (t, S (τ, y))) τ =
      Complex.ofReal (deriv (fun t : ℝ => u_real (t, S (τ, y))) τ) +
      Complex.ofReal (Real.pi * deriv (fun t : ℝ => ρ_real (t, S (τ, y))) τ) * Complex.I := by
    have hD : HasDerivAt (fun t : ℝ => Complex.ofReal (u_real (t, S (τ, y))) +
        Complex.ofReal (Real.pi * ρ_real (t, S (τ, y))) * Complex.I)
        (Complex.ofReal (deriv (fun t : ℝ => u_real (t, S (τ, y))) τ) +
         Complex.ofReal (Real.pi * deriv (fun t : ℝ => ρ_real (t, S (τ, y))) τ) * Complex.I) τ := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.ofReal (u_real (t, S (τ, y))))
          (Complex.ofReal (deriv (fun t : ℝ => u_real (t, S (τ, y))) τ)) τ :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ huD_t
      have h2 : HasDerivAt (fun t : ℝ => Complex.ofReal (Real.pi * ρ_real (t, S (τ, y))) * Complex.I)
          (Complex.ofReal (Real.pi * deriv (fun t : ℝ => ρ_real (t, S (τ, y))) τ) * Complex.I) τ :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hρD_t.const_mul Real.pi)).mul_const Complex.I
      exact h1.add h2
    have hFun : (fun t : ℝ => m_real (t, S (τ, y))) =
        fun t : ℝ => Complex.ofReal (u_real (t, S (τ, y))) +
          Complex.ofReal (Real.pi * ρ_real (t, S (τ, y))) * Complex.I :=
      funext fun t => hmReIm (t, S (τ, y))
    rw [hFun]; exact hD.deriv
  have hmDxEq : deriv (fun x : ℝ => m_real (τ, x)) (S (τ, y)) =
      Complex.ofReal (deriv (fun x : ℝ => u_real (τ, x)) (S (τ, y))) +
      Complex.ofReal (Real.pi * deriv (fun x : ℝ => ρ_real (τ, x)) (S (τ, y))) * Complex.I := by
    have hD : HasDerivAt (fun x : ℝ => Complex.ofReal (u_real (τ, x)) +
        Complex.ofReal (Real.pi * ρ_real (τ, x)) * Complex.I)
        (Complex.ofReal (deriv (fun x : ℝ => u_real (τ, x)) (S (τ, y))) +
         Complex.ofReal (Real.pi * deriv (fun x : ℝ => ρ_real (τ, x)) (S (τ, y))) * Complex.I) (S (τ, y)) := by
      have h1 : HasDerivAt (fun x : ℝ => Complex.ofReal (u_real (τ, x)))
          (Complex.ofReal (deriv (fun x : ℝ => u_real (τ, x)) (S (τ, y)))) (S (τ, y)) :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (S (τ, y)) huD_x
      have h2 : HasDerivAt (fun x : ℝ => Complex.ofReal (Real.pi * ρ_real (τ, x)) * Complex.I)
          (Complex.ofReal (Real.pi * deriv (fun x : ℝ => ρ_real (τ, x)) (S (τ, y))) * Complex.I) (S (τ, y)) :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (S (τ, y)) (hρD_x.const_mul Real.pi)).mul_const Complex.I
      exact h1.add h2
    have hFun : (fun x : ℝ => m_real (τ, x)) =
        fun x : ℝ => Complex.ofReal (u_real (τ, x)) +
          Complex.ofReal (Real.pi * ρ_real (τ, x)) * Complex.I :=
      funext fun x => hmReIm (τ, x)
    rw [hFun]; exact hD.deriv
  have huBurgers : deriv (fun t : ℝ => u_real (t, S (τ, y))) τ =
      u_real (τ, S (τ, y)) * deriv (fun x : ℝ => u_real (τ, x)) (S (τ, y)) -
      Real.pi ^ 2 * ρ_real (τ, S (τ, y)) * deriv (fun x : ℝ => ρ_real (τ, x)) (S (τ, y)) := by
    have hB' := hmBurgers (τ, y) hp
    rw [hmDtEq, hmDxEq, hmReIm] at hB'
    have hRe := congrArg Complex.re hB'
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add] at hRe
    linear_combination hRe
  have hAt : ContDiffAt ℝ (⊤ : ℕ∞) S (τ, y) := hSCD.contDiffAt (hΩS.mem_nhds hp)
  have hStD : HasDerivAt (fun t : ℝ => S (t, y)) (-u_real (τ, S (τ, y))) τ := by
    rw [← (hFirst (τ, y) hp).2]; exact hasDerivAt_slice_fst hAt
  have hSyD : HasDerivAt (fun y' : ℝ => S (τ, y')) (-(ρ_real (τ, S (τ, y)))⁻¹) y := by
    rw [← (hFirst (τ, y) hp).1]; exact hasDerivAt_slice_snd hAt
  have hEvSt : deriv (fun t : ℝ => S (t, y)) =ᶠ[𝓝 τ] (fun t : ℝ => -u_real (t, S (t, y))) := by
    filter_upwards [hIt.mem_nhds hp.1] with t ht
    exact (hFirst (t, y) ⟨ht, hp.2⟩).2
  have hEvSy : deriv (fun y' : ℝ => S (τ, y')) =ᶠ[𝓝 y] (fun y' : ℝ => -(ρ_real (τ, S (τ, y')))⁻¹) := by
    filter_upwards [hIy.mem_nhds hp.2] with y' hy'
    exact (hFirst (τ, y') ⟨hp.1, hy'⟩).1
  have hStt : inverseHeightSecondT S (τ, y) =
      Real.pi ^ 2 * ρ_real (τ, S (τ, y)) * deriv (fun x : ℝ => ρ_real (τ, x)) (S (τ, y)) := by
    dsimp only [inverseHeightSecondT]
    rw [hEvSt.deriv_eq]
    have huF : HasFDerivAt u_real (fderiv ℝ u_real (τ, S (τ, y))) (τ, S (τ, y)) :=
      ((huCD.contDiffAt (hΩH.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hChain : HasDerivAt (fun t : ℝ => -u_real (t, S (t, y)))
        (-(fderiv ℝ u_real (τ, S (τ, y)) (1, -u_real (τ, S (τ, y))))) τ :=
      (huF.comp_hasDerivAt τ ((hasDerivAt_id' τ).prodMk hStD)).neg
    rw [hChain.deriv]
    have hSplit : fderiv ℝ u_real (τ, S (τ, y)) (1, -u_real (τ, S (τ, y))) =
        deriv (fun t : ℝ => u_real (t, S (τ, y))) τ +
        (-u_real (τ, S (τ, y))) * deriv (fun x : ℝ => u_real (τ, x)) (S (τ, y)) := by
      have h1 : (1, -u_real (τ, S (τ, y))) =
          (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (-u_real (τ, S (τ, y))) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [h1, map_add, map_smul, map_smul, one_smul, smul_eq_mul]
      have hFt := (huF.comp_hasDerivAt τ ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ (S (τ, y))))).deriv
      have hFx := (huF.comp_hasDerivAt (S (τ, y)) ((hasDerivAt_const (S (τ, y)) τ).prodMk (hasDerivAt_id' (S (τ, y))))).deriv
      rw [← hFt, ← hFx]; rfl
    rw [hSplit, huBurgers]; ring
  have hSyy : inverseHeightSecondY S (τ, y) =
      -(ρ_real (τ, S (τ, y)))⁻¹ ^ 3 * deriv (fun x : ℝ => ρ_real (τ, x)) (S (τ, y)) := by
    dsimp only [inverseHeightSecondY]
    rw [hEvSy.deriv_eq]
    have hComp1 := HasDerivAt.comp y hρD_x hSyD
    have hComp := (hComp1.inv hρP.ne').neg
    have hEqF : (fun y' : ℝ => -(ρ_real (τ, S (τ, y')))⁻¹) =
        -((fun x : ℝ => ρ_real (τ, x)) ∘ fun y' : ℝ => S (τ, y'))⁻¹ := rfl
    rw [hEqF, hComp.deriv]; dsimp only [Function.comp_apply]; field_simp [hρP.ne']
  dsimp only [SatisfiesInverseHeightEquation, inverseHeightPartialY]
  rw [(hFirst (τ, y) hp).1, hStt, hSyy]
  field_simp [hρP.ne']; ring

/-! ### Part 2: Local Holomorphic Subordination and Inverse-Height PDE Solution -/

set_option maxHeartbeats 3200000 in
/-- **Holomorphic Local Subordination and Inverse-Height PDE:**
Given a compactly supported probability measure `μ₀` whose Stieltjes transform at
`ws = (x_star + τs * us) + i * (π * τs * ρs)` (`τs = c₀ * L⁻¹`) satisfies
`m₀(ws) = us + i π ρs` and `τs * ‖m₀'(w)‖ ≤ 1 / 4` on `Metric.ball ws (η / 2)`,
there exist `L`-independent positive constants `r_t, r_y` and ray-derivative constants
`C_ray : ℕ → ℝ` (depending ONLY on `B, c₀`) and a local smooth inverse-height function `S` on
`Ω_S = (τs - r_t L⁻¹, τs + r_t L⁻¹) × (y_star - r_y L⁻¹, y_star + r_y L⁻¹)` satisfying:
- `4 * r_y * L⁻¹ ≤ y_star` and `4 * r_y * L⁻¹ ≤ 1 - y_star`,
- `ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S`,
- `SatisfiesInverseHeightEquation S p` and `(2 * B)⁻¹ ≤ -inverseHeightPartialY S p ≤ 2 * B` on `Ω_S`,
- exact quantile identity `(semicircleFreeConvolutionMeasure μ₀ hμ₀ hp).real (Ioi (S p)) = p.2`,
- exact initial-time velocity `deriv (fun t => S (t, y)) τs = -(semicircleSubordinationTransform μ₀ hμ₀ hτs (S (τs, y) : ℂ)).re`,
- uniform `k`-th derivative bounds along EVERY 1D space-time ray `t ↦ S (τs + t Δt, y_star + t Δy)`
  for all `k ≥ 1`, `u ∈ [0, 1]`, `|Δt| ≤ (r_t / 4) L⁻¹`, `|Δy| ≤ (r_y / 4) L⁻¹`. -/
theorem holomorphic_local_subordination_and_inverseHeight
    {B c₀ : ℝ} (hB : 2 ≤ B) (hc₀Pos : 0 < c₀) (_hc₀Le : c₀ ≤ 1 / (8 * B)) :
    ∃ (r_t r_y : ℝ) (C_ray : ℕ → ℝ),
      0 < r_t ∧ r_t ≤ c₀ / 2 ∧ 0 < r_y ∧ (∀ k, 0 < C_ray k) ∧
      ∀ {L x_star ρs us : ℝ},
        B⁻¹ ≤ L → B⁻¹ ≤ ρs → ρs ≤ B → |us| ≤ B →
        ∀ (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀],
          (∃ R_supp : ℝ, ∀ᵐ ξ : ℝ ∂μ₀, |ξ| ≤ R_supp) →
          let τs : ℝ := c₀ * L⁻¹
          let η : ℝ := Real.pi * τs * ρs
          let x_c : ℝ := x_star + τs * us
          let ws : ℂ := (x_c : ℂ) + (η : ℂ) * Complex.I
          stieltjesTransform μ₀ ws = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I →
          (∀ w ∈ Metric.ball ws (η / 2), 0 < w.im ∧ τs * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 1 / 4) →
          ∀ (hμ₀ : μ₀ ≠ 0) (hτsPos : 0 < τs),
            let y_star : ℝ := (semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsPos).real (Ioi x_star)
            let Ω_S : Set (ℝ × ℝ) :=
              Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) ×ˢ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹)
            ∃ S : ℝ × ℝ → ℝ,
              4 * r_y * L⁻¹ ≤ y_star ∧
              4 * r_y * L⁻¹ ≤ 1 - y_star ∧
              S (τs, y_star) = x_star ∧
              ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S ∧
              (∀ p ∈ Ω_S,
                0 < p.1 ∧
                SatisfiesInverseHeightEquation S p ∧
                (2 * B)⁻¹ ≤ -inverseHeightPartialY S p ∧
                -inverseHeightPartialY S p ≤ 2 * B ∧
                ∀ (hp1 : 0 < p.1),
                  (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi (S p)) = p.2 ∧
                  deriv (fun t : ℝ => S (t, p.2)) p.1 =
                    -(semicircleSubordinationTransform μ₀ hμ₀ hp1 (S p : ℂ)).re ∧
                  stieltjesSubordination μ₀ hμ₀ hp1 (S p : ℂ) ∈ Metric.ball ws (η / 2)) ∧
              (∀ (k : ℕ), 1 ≤ k →
                ∀ (Δt Δy : ℝ), |Δt| ≤ (r_t / 4) * L⁻¹ → |Δy| ≤ (r_y / 4) * L⁻¹ →
                  ∀ u ∈ Icc (0 : ℝ) 1,
                    |iteratedDeriv k (fun t : ℝ => S (τs + t * Δt, y_star + t * Δy)) u| ≤
                      C_ray k * L⁻¹ * (L * max |Δt| |Δy|) ^ k) := by
  have hBPos : 0 < B := by linarith
  -- Universal `L`-independent radii depending only on `B, c₀`:
  let η_lo : ℝ := Real.pi * c₀ * B⁻¹
  have hηLoPos : 0 < η_lo := by dsimp only [η_lo]; positivity
  let r_w : ℝ := η_lo / 2
  have hrwPos : 0 < r_w := half_pos hηLoPos
  let M_m : ℝ := (1 + 2 * Real.pi) * B
  have hMmPos : 0 < M_m := by dsimp only [M_m]; positivity
  let r_s0 : ℝ := min (c₀ / 4) (r_w / (6 * M_m))
  have hrs0Pos : 0 < r_s0 := lt_min (by positivity) (by positivity)
  let r_z0 : ℝ := r_w / 6
  have hrz0Pos : 0 < r_z0 := div_pos hrwPos (by norm_num)
  let M_uρ : ℝ := M_m * (2 * B)
  have hMuρPos : 0 < M_uρ := mul_pos hMmPos (by positivity)
  let r_t : ℝ := min (r_s0 / 2) (r_z0 / (6 * B * M_uρ))
  have hrtPos : 0 < r_t := lt_min (by positivity) (by positivity)
  have hrtLeHalfC : r_t ≤ c₀ / 2 := by
    have h1 : r_t ≤ r_s0 / 2 := min_le_left _ _
    have h2 : r_s0 ≤ c₀ / 4 := min_le_left _ _
    linarith
  let r_y : ℝ := min (r_z0 / (6 * B)) (B⁻¹ * r_z0 / 32)
  have hryPos : 0 < r_y := lt_min (by positivity) (by positivity)
  let C_ray : ℕ → ℝ := fun k => cauchyConst k * r_z0 * (4 / min r_t r_y) ^ k
  have hCrayPos (k : ℕ) : 0 < C_ray k := by
    have hc := cauchyConst_pos k
    have hm : 0 < min r_t r_y := lt_min hrtPos hryPos
    dsimp only [C_ray]; positivity
  refine ⟨r_t, r_y, C_ray, hrtPos, hrtLeHalfC, hryPos, hCrayPos, ?_⟩
  intro L x_star ρs us hL hρLo hρHi hu μ₀ hProb ⟨R_supp, hSupp⟩
  intro τs η x_c ws hm0Ws hm0Ball hμ₀ hτsPos y_star Ω_S
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hL
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLPos.ne'
  have hρPos : 0 < ρs := lt_of_lt_of_le (inv_pos.mpr hBPos) hρLo
  have hηPos : 0 < η := by dsimp only [η]; positivity
  let η_tilde : ℝ := Real.pi * c₀ * ρs
  have hηTildeEq : η_tilde = L * η := by
    dsimp only [η_tilde, η, τs]; field_simp [hLPos.ne']
  have hηLoLe : η_lo ≤ η_tilde := by
    dsimp only [η_lo, η_tilde]
    exact mul_le_mul_of_nonneg_left hρLo (by positivity)
  have hrwLeHalf : r_w ≤ η_tilde / 2 := by dsimp only [r_w]; linarith
  -- Step 1: Rescaled Stieltjes transform `m̃₀(wt) := stieltjesTransform μ₀ (x_star + L⁻¹ * wt)`.
  let w_tilde_s : ℂ := ((c₀ * us : ℝ) : ℂ) + (η_tilde : ℂ) * Complex.I
  have hWsScale : (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * w_tilde_s = ws := by
    dsimp only [ws, x_c, η, τs, w_tilde_s, η_tilde]
    push_cast; field_simp [hLC]; ring
  let m0_tilde (wt : ℂ) : ℂ := stieltjesTransform μ₀ ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * wt)
  have hScaleIn (wt : ℂ) (hw : wt ∈ Metric.ball w_tilde_s r_w) :
      (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * wt ∈ Metric.ball ws (η / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, ← hWsScale]
    have hSub : (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * wt - ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * w_tilde_s) =
        ((L⁻¹ : ℝ) : ℂ) * (wt - w_tilde_s) := by ring
    rw [hSub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hLPos.le)]
    have h1 : ‖wt - w_tilde_s‖ < r_w := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    calc L⁻¹ * ‖wt - w_tilde_s‖ < L⁻¹ * r_w := by gcongr
      _ ≤ L⁻¹ * (η_tilde / 2) := by gcongr
      _ = η / 2 := by rw [hηTildeEq]; field_simp [hLPos.ne']
  have hm0TildeDiff : DifferentiableOn ℂ m0_tilde (Metric.ball w_tilde_s r_w) := by
    intro wt hw
    have hImPos : 0 < ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * wt).im := (hm0Ball _ (hScaleIn wt hw)).1
    have hDm0 : DifferentiableAt ℂ (stieltjesTransform μ₀) ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * wt) := by
      have h := hasDerivAt_stieltjesPowerIntegral μ₀ 0 hImPos
      change HasDerivAt (stieltjesTransform μ₀) _ _ at h
      exact h.differentiableAt
    have hLin : DifferentiableAt ℂ (fun z : ℂ => (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * z) wt :=
      (differentiableAt_const _).add (differentiableAt_id.const_mul _)
    exact (hDm0.comp wt hLin).differentiableWithinAt
  have hm0TildeWs : m0_tilde w_tilde_s = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I := by
    dsimp only [m0_tilde]; rw [hWsScale, hm0Ws]
  have hm0TildeDerivBd (wt : ℂ) (hw : wt ∈ Metric.ball w_tilde_s r_w) :
      c₀ * ‖deriv m0_tilde wt‖ ≤ 1 / 4 := by
    have hIn := hScaleIn wt hw
    have hImPos : 0 < ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * wt).im := (hm0Ball _ hIn).1
    have hDm0 : HasDerivAt (stieltjesTransform μ₀)
        (deriv (stieltjesTransform μ₀) ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * wt))
        ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * wt) := by
      have h := hasDerivAt_stieltjesPowerIntegral μ₀ 0 hImPos
      change HasDerivAt (stieltjesTransform μ₀) _ _ at h
      exact h.differentiableAt.hasDerivAt
    have hLin : HasDerivAt (fun z : ℂ => (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * z) ((L⁻¹ : ℝ) : ℂ) wt := by
      simpa only [mul_one] using ((hasDerivAt_id' wt).const_mul ((L⁻¹ : ℝ) : ℂ)).const_add (x_star : ℂ)
    have hComp : HasDerivAt m0_tilde
        (deriv (stieltjesTransform μ₀) ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * wt) * ((L⁻¹ : ℝ) : ℂ)) wt :=
      hDm0.comp wt hLin
    rw [hComp.deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hLPos.le),
      mul_comm ‖deriv _ _‖ L⁻¹, ← mul_assoc]
    exact (hm0Ball _ hIn).2
  have hm0TildeSub (wt : ℂ) (hw : wt ∈ Metric.ball w_tilde_s r_w) :
      ‖m0_tilde wt - m0_tilde w_tilde_s‖ ≤ Real.pi * ρs / 8 := by
    have hMVT := (convex_ball w_tilde_s r_w).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hm0TildeDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      (fun z hz => by
        have h1 := hm0TildeDerivBd z hz
        have h2 : ‖deriv m0_tilde z‖ ≤ 1 / (4 * c₀) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        exact h2)
      (Metric.mem_ball_self hrwPos) hw
    have hDist : ‖wt - w_tilde_s‖ < r_w := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    calc ‖m0_tilde wt - m0_tilde w_tilde_s‖ ≤ (1 / (4 * c₀)) * ‖wt - w_tilde_s‖ := hMVT
      _ ≤ (1 / (4 * c₀)) * (η_tilde / 2) :=
          mul_le_mul_of_nonneg_left (hDist.le.trans hrwLeHalf) (by positivity)
      _ = Real.pi * ρs / 8 := by dsimp only [η_tilde]; field_simp [hc₀Pos.ne']; ring
  have hm0TildeNorm (wt : ℂ) (hw : wt ∈ Metric.ball w_tilde_s r_w) : ‖m0_tilde wt‖ ≤ M_m := by
    have h0 : ‖m0_tilde w_tilde_s‖ ≤ B + Real.pi * B := by
      rw [hm0TildeWs]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by positivity)]
      nlinarith [Real.pi_pos]
    have h1 := hm0TildeSub wt hw
    calc ‖m0_tilde wt‖ = ‖(m0_tilde wt - m0_tilde w_tilde_s) + m0_tilde w_tilde_s‖ := by ring_nf
      _ ≤ ‖m0_tilde wt - m0_tilde w_tilde_s‖ + ‖m0_tilde w_tilde_s‖ := norm_add_le _ _
      _ ≤ Real.pi * ρs / 8 + (B + Real.pi * B) := add_le_add h1 h0
      _ ≤ Real.pi * B + (B + Real.pi * B) := by nlinarith [Real.pi_pos, hρHi]
      _ = M_m := by dsimp only [M_m]; ring
  -- Step 2: Complexified subordination `wt_hol(s, z)` solving `wt - (c₀ + s) m̃₀(wt) = z`!
  let Φ_s (s wt : ℂ) : ℂ := wt - ((c₀ : ℂ) + s) * m0_tilde wt
  have hΦsDiff (s : ℂ) : DifferentiableOn ℂ (Φ_s s) (Metric.ball w_tilde_s r_w) :=
    differentiableOn_id.sub (hm0TildeDiff.const_mul _)
  have hΦsLip (s : ℂ) (hs : ‖s‖ < c₀ / 2) (wt : ℂ) (hw : wt ∈ Metric.ball w_tilde_s r_w) :
      ‖deriv (Φ_s s) wt - 1‖ ≤ 3 / 8 := by
    have hD : HasDerivAt (Φ_s s) (1 - ((c₀ : ℂ) + s) * deriv m0_tilde wt) wt :=
      (hasDerivAt_id' wt).sub
        ((hm0TildeDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul _)
    rw [hD.deriv, sub_sub_cancel_left, norm_neg, norm_mul]
    have hcs : ‖(c₀ : ℂ) + s‖ ≤ 3 / 2 * c₀ := by
      calc ‖(c₀ : ℂ) + s‖ ≤ ‖(c₀ : ℂ)‖ + ‖s‖ := norm_add_le _ _
        _ = c₀ + ‖s‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hc₀Pos.le]
        _ ≤ 3 / 2 * c₀ := by linarith
    calc ‖(c₀ : ℂ) + s‖ * ‖deriv m0_tilde wt‖ ≤ (3 / 2 * c₀) * ‖deriv m0_tilde wt‖ :=
          mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ = 3 / 2 * (c₀ * ‖deriv m0_tilde wt‖) := by ring
      _ ≤ 3 / 2 * (1 / 4) := by gcongr; exact hm0TildeDerivBd wt hw
      _ = 3 / 8 := by norm_num
  have hΦsCenter (s : ℂ) : Φ_s s w_tilde_s = -s * m0_tilde w_tilde_s := by
    dsimp only [Φ_s, w_tilde_s, η_tilde]
    rw [hm0TildeWs]; push_cast; ring
  have hInvEx (s : ℂ) (hs : ‖s‖ < c₀ / 2) :=
    complex_ball_inverse hrwPos (hΦsDiff s) rfl (hΦsLip s hs)
  let w_hol (s z : ℂ) : ℂ :=
    if hs : ‖s‖ < c₀ / 2 then (hInvEx s hs).2.choose z else w_tilde_s
  have hsSmall (s : ℂ) (hs : s ∈ Metric.ball 0 r_s0) : ‖s‖ < c₀ / 2 := by
    have h1 : ‖s‖ < r_s0 := by simpa only [Metric.mem_ball, dist_zero_right] using hs
    have h2 : r_s0 ≤ c₀ / 4 := min_le_left _ _
    linarith
  have hzInBallΦ (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      z ∈ Metric.ball (Φ_s s w_tilde_s) (r_w / 3) := by
    rw [Metric.mem_ball, dist_eq_norm, hΦsCenter]
    have hs1 : ‖s‖ < r_s0 := by simpa only [Metric.mem_ball, dist_zero_right] using hs
    have hs2 : r_s0 ≤ r_w / (6 * M_m) := min_le_right _ _
    have hz1 : ‖z‖ < r_z0 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hSProd : ‖s‖ * ‖m0_tilde w_tilde_s‖ < r_w / 6 := by
      have hm := hm0TildeNorm w_tilde_s (Metric.mem_ball_self hrwPos)
      calc ‖s‖ * ‖m0_tilde w_tilde_s‖ ≤ ‖s‖ * M_m := by gcongr
        _ < (r_w / (6 * M_m)) * M_m := by gcongr; exact hs1.trans_le hs2
        _ = r_w / 6 := by field_simp [hMmPos.ne']
    calc ‖z - -s * m0_tilde w_tilde_s‖ = ‖z + s * m0_tilde w_tilde_s‖ := by ring_nf
      _ ≤ ‖z‖ + ‖s * m0_tilde w_tilde_s‖ := norm_add_le _ _
      _ = ‖z‖ + ‖s‖ * ‖m0_tilde w_tilde_s‖ := by rw [norm_mul]
      _ < r_z0 + r_w / 6 := add_lt_add hz1 hSProd
      _ = r_w / 3 := by dsimp only [r_z0]; ring
  have hwHolSpec (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      w_hol s z ∈ Metric.ball w_tilde_s (3 * r_w / 4) ∧
      Φ_s s (w_hol s z) = z := by
    have hsp := (hInvEx s (hsSmall s hs)).2.choose_spec.2.2 z (hzInBallΦ s z hs hz)
    simp only [w_hol, dif_pos (hsSmall s hs)]
    exact ⟨hsp.1, hsp.2.1⟩
  have hwHolUniq (s z wt : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0)
      (hw : wt ∈ Metric.ball w_tilde_s r_w) (hEq : Φ_s s wt = z) : wt = w_hol s z := by
    have hExp := (hInvEx s (hsSmall s hs)).1
    have ⟨hIn, hEq0⟩ := hwHolSpec s z hs hz
    have h0 := hExp wt hw (w_hol s z) (Metric.ball_subset_ball (by linarith) hIn)
    rw [hEq, hEq0, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  have hwHol00 : w_hol 0 0 = w_tilde_s := by
    symm
    exact hwHolUniq 0 0 w_tilde_s (Metric.mem_ball_self hrs0Pos) (Metric.mem_ball_self hrz0Pos)
      (Metric.mem_ball_self hrwPos) (by simp [hΦsCenter])
  -- Complex ray derivative of `u ↦ w_hol (s₀ + u Δs) (z₀ + u Δz)` via `complex_ray_deriv_of_implicit`!
  have hwHolRayDeriv (s₀ Δs z₀ Δz u₀ : ℂ) {ρ_u : ℝ} (hρuPos : 0 < ρ_u)
      (hInS : ∀ u ∈ Metric.ball u₀ ρ_u, s₀ + u * Δs ∈ Metric.ball 0 r_s0)
      (hInZ : ∀ u ∈ Metric.ball u₀ ρ_u, z₀ + u * Δz ∈ Metric.ball 0 r_z0) :
      HasDerivAt (fun u : ℂ => w_hol (s₀ + u * Δs) (z₀ + u * Δz))
        ((Δz + Δs * m0_tilde (w_hol (s₀ + u₀ * Δs) (z₀ + u₀ * Δz))) *
          (1 - ((c₀ : ℂ) + (s₀ + u₀ * Δs)) * deriv m0_tilde (w_hol (s₀ + u₀ * Δs) (z₀ + u₀ * Δz)))⁻¹)
        u₀ := by
    let G (u wt : ℂ) : ℂ := Φ_s (s₀ + u * Δs) wt - (z₀ + u * Δz)
    have hGuD (wt : ℂ) (u : ℂ) : HasDerivAt (fun t : ℂ => G t wt) (-Δs * m0_tilde wt - Δz) u := by
      dsimp only [G, Φ_s]
      have h1 : HasDerivAt (fun t : ℂ => ((c₀ : ℂ) + (s₀ + t * Δs)) * m0_tilde wt) (Δs * m0_tilde wt) u := by
        have hA : HasDerivAt (fun t : ℂ => (c₀ : ℂ) + (s₀ + t * Δs)) Δs u := by
          simpa only [one_mul] using (((hasDerivAt_id' u).mul_const Δs).const_add s₀).const_add (c₀ : ℂ)
        exact hA.mul_const _
      have h2 : HasDerivAt (fun t : ℂ => z₀ + t * Δz) Δz u := by
        simpa only [one_mul] using ((hasDerivAt_id' u).mul_const Δz).const_add z₀
      have h3 := (h1.const_sub wt).sub h2
      convert h3 using 1; ring
    have hGwD (u wt : ℂ) (hw : wt ∈ Metric.ball w_tilde_s r_w) :
        HasDerivAt (G u) (1 - ((c₀ : ℂ) + (s₀ + u * Δs)) * deriv m0_tilde wt) wt := by
      dsimp only [G, Φ_s]
      exact ((hasDerivAt_id' wt).sub
        ((hm0TildeDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul _)).sub_const _
    have hImp := (complex_ray_deriv_of_implicit (G := G)
      (g := fun u => w_hol (s₀ + u * Δs) (z₀ + u * Δz)) (M_u := ‖Δs‖ * M_m + ‖Δz‖)
      hρuPos hrwPos (by positivity)
      (fun u _ wt hw => (hGwD u wt hw).differentiableAt.differentiableWithinAt)
      (fun u hu wt hw => by
        rw [(hGwD u wt hw).deriv]
        have hEq : deriv (Φ_s (s₀ + u * Δs)) wt = 1 - ((c₀ : ℂ) + (s₀ + u * Δs)) * deriv m0_tilde wt :=
          ((hasDerivAt_id' wt).sub ((hm0TildeDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul _)).deriv
        rw [← hEq]; exact hΦsLip _ (hsSmall _ (hInS u hu)) wt hw)
      (fun wt _ u _ => (hGuD wt u).differentiableAt.differentiableWithinAt)
      (fun wt hw u _ => by
        rw [(hGuD wt u).deriv]
        calc ‖-Δs * m0_tilde wt - Δz‖ ≤ ‖-Δs * m0_tilde wt‖ + ‖Δz‖ := norm_sub_le _ _
          _ = ‖Δs‖ * ‖m0_tilde wt‖ + ‖Δz‖ := by rw [norm_mul, norm_neg]
          _ ≤ ‖Δs‖ * M_m + ‖Δz‖ := by gcongr; exact hm0TildeNorm wt hw)
      (fun u hu => (hwHolSpec _ _ (hInS u hu) (hInZ u hu)).1)
      (fun u hu => by dsimp only [G]; rw [(hwHolSpec _ _ (hInS u hu) (hInZ u hu)).2, sub_self])).2
      u₀ (Metric.mem_ball_self hρuPos)
    have hw0 : w_hol (s₀ + u₀ * Δs) (z₀ + u₀ * Δz) ∈ Metric.ball w_tilde_s r_w :=
      Metric.ball_subset_ball (by linarith [hrwPos])
        (hwHolSpec _ _ (hInS u₀ (Metric.mem_ball_self hρuPos)) (hInZ u₀ (Metric.mem_ball_self hρuPos))).1
    rw [(hGuD _ u₀).deriv, (hGwD u₀ _ hw0).deriv] at hImp
    convert hImp using 1; ring
  -- Step 3: `m_plus`, `m_minus`, `u_hol`, `ρ_hol` and explicit complex Burgers identity!
  let m_plus (s z : ℂ) : ℂ := m0_tilde (w_hol s z)
  let m_minus (s z : ℂ) : ℂ := conj (m_plus (conj s) (conj z))
  let u_hol (s z : ℂ) : ℂ := (1 / 2 : ℂ) * (m_plus s z + m_minus s z)
  let ρ_hol (s z : ℂ) : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (-Complex.I) * (m_plus s z - m_minus s z)
  -- Explicit partial derivative formulas for `m_plus`, `m_minus`, `u_hol`, `ρ_hol`:
  let m_plus_z (s z : ℂ) : ℂ :=
    deriv m0_tilde (w_hol s z) * (1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z))⁻¹
  let m_plus_s (s z : ℂ) : ℂ := m_plus s z * m_plus_z s z
  let m_minus_z (s z : ℂ) : ℂ := conj (m_plus_z (conj s) (conj z))
  let m_minus_s (s z : ℂ) : ℂ := m_minus s z * m_minus_z s z
  let u_hol_z (s z : ℂ) : ℂ := (1 / 2 : ℂ) * (m_plus_z s z + m_minus_z s z)
  let ρ_hol_z (s z : ℂ) : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (-Complex.I) * (m_plus_z s z - m_minus_z s z)
  let ρ_hol_s (s z : ℂ) : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (-Complex.I) * (m_plus_s s z - m_minus_s s z)
  have hConjBall {r : ℝ} {z : ℂ} (hz : z ∈ Metric.ball 0 r) : conj z ∈ Metric.ball 0 r := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hz
  have hmPlusRay (s₀ Δs z₀ Δz u₀ : ℂ) {ρ_u : ℝ} (hρuPos : 0 < ρ_u)
      (hInS : ∀ u ∈ Metric.ball u₀ ρ_u, s₀ + u * Δs ∈ Metric.ball 0 r_s0)
      (hInZ : ∀ u ∈ Metric.ball u₀ ρ_u, z₀ + u * Δz ∈ Metric.ball 0 r_z0) :
      HasDerivAt (fun u : ℂ => m_plus (s₀ + u * Δs) (z₀ + u * Δz))
        (Δz * m_plus_z (s₀ + u₀ * Δs) (z₀ + u₀ * Δz) +
         Δs * m_plus_s (s₀ + u₀ * Δs) (z₀ + u₀ * Δz)) u₀ := by
    have hW := hwHolRayDeriv s₀ Δs z₀ Δz u₀ hρuPos hInS hInZ
    have hMem : w_hol (s₀ + u₀ * Δs) (z₀ + u₀ * Δz) ∈ Metric.ball w_tilde_s r_w :=
      Metric.ball_subset_ball (by linarith)
        (hwHolSpec _ _ (hInS u₀ (Metric.mem_ball_self hρuPos)) (hInZ u₀ (Metric.mem_ball_self hρuPos))).1
    have hM := (hm0TildeDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hMem)).hasDerivAt
    have hComp := hM.comp u₀ hW
    refine hComp.congr_deriv ?_
    dsimp only [m_plus, m_plus_z, m_plus_s]
    ring
  have hmMinusRay (s₀ Δs z₀ Δz u₀ : ℂ) {ρ_u : ℝ} (hρuPos : 0 < ρ_u)
      (hInS : ∀ u ∈ Metric.ball u₀ ρ_u, s₀ + u * Δs ∈ Metric.ball 0 r_s0)
      (hInZ : ∀ u ∈ Metric.ball u₀ ρ_u, z₀ + u * Δz ∈ Metric.ball 0 r_z0) :
      HasDerivAt (fun u : ℂ => m_minus (s₀ + u * Δs) (z₀ + u * Δz))
        (Δz * m_minus_z (s₀ + u₀ * Δs) (z₀ + u₀ * Δz) +
         Δs * m_minus_s (s₀ + u₀ * Δs) (z₀ + u₀ * Δz)) u₀ := by
    have hPlusC := hmPlusRay (conj s₀) (conj Δs) (conj z₀) (conj Δz) (conj u₀) hρuPos
      (fun u hu => by
        have hcu : conj u ∈ Metric.ball u₀ ρ_u := by
          rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
          have h1 : ‖conj u - u₀‖ = ‖u - conj u₀‖ := by
            rw [← Complex.norm_conj (u - conj u₀), map_sub, Complex.conj_conj]
          rwa [h1]
        have hEq : conj s₀ + u * conj Δs = conj (s₀ + conj u * Δs) := by
          simp only [map_add, map_mul, Complex.conj_conj]
        rw [hEq]; exact hConjBall (hInS _ hcu))
      (fun u hu => by
        have hcu : conj u ∈ Metric.ball u₀ ρ_u := by
          rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
          have h1 : ‖conj u - u₀‖ = ‖u - conj u₀‖ := by
            rw [← Complex.norm_conj (u - conj u₀), map_sub, Complex.conj_conj]
          rwa [h1]
        have hEq : conj z₀ + u * conj Δz = conj (z₀ + conj u * Δz) := by
          simp only [map_add, map_mul, Complex.conj_conj]
        rw [hEq]; exact hConjBall (hInZ _ hcu))
    have hRefl := hasDerivAt_conj_conj hPlusC
    have hFunEq : (fun u : ℂ => conj (m_plus (conj s₀ + conj u * conj Δs) (conj z₀ + conj u * conj Δz))) =
        (fun u : ℂ => m_minus (s₀ + u * Δs) (z₀ + u * Δz)) := by
      funext u; dsimp only [m_minus]; simp only [map_add, map_mul]
    rw [hFunEq] at hRefl
    convert hRefl using 1
    dsimp only [m_minus, m_minus_z, m_minus_s, m_plus_s]
    simp only [map_add, map_mul, Complex.conj_conj]
  have hρHolRay (s₀ Δs z₀ Δz u₀ : ℂ) {ρ_u : ℝ} (hρuPos : 0 < ρ_u)
      (hInS : ∀ u ∈ Metric.ball u₀ ρ_u, s₀ + u * Δs ∈ Metric.ball 0 r_s0)
      (hInZ : ∀ u ∈ Metric.ball u₀ ρ_u, z₀ + u * Δz ∈ Metric.ball 0 r_z0) :
      HasDerivAt (fun u : ℂ => ρ_hol (s₀ + u * Δs) (z₀ + u * Δz))
        (Δz * ρ_hol_z (s₀ + u₀ * Δs) (z₀ + u₀ * Δz) +
         Δs * ρ_hol_s (s₀ + u₀ * Δs) (z₀ + u₀ * Δz)) u₀ := by
    have h1 := ((hmPlusRay s₀ Δs z₀ Δz u₀ hρuPos hInS hInZ).sub
      (hmMinusRay s₀ Δs z₀ Δz u₀ hρuPos hInS hInZ)).const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (-Complex.I))
    convert h1 using 1
    dsimp only [ρ_hol_z, ρ_hol_s]; ring
  -- Complex Burgers continuity identity: `ρ_hol_s s z = u_hol_z s z * ρ_hol s z + u_hol s z * ρ_hol_z s z`!
  have hBurgersCont (s z : ℂ) :
      ρ_hol_s s z = u_hol_z s z * ρ_hol s z + u_hol s z * ρ_hol_z s z := by
    dsimp only [ρ_hol_s, m_plus_s, m_minus_s, u_hol_z, ρ_hol, u_hol, ρ_hol_z]
    ring
  -- Uniform bounds on `ρ_hol`, `u_hol`, `ρ_hol_z`, `ρ_hol_s` on `Metric.ball 0 r_s0 × Metric.ball 0 r_z0`!
  have hρHolSub (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      ‖ρ_hol s z - (ρs : ℂ)‖ ≤ ρs / 8 := by
    have hP : ‖m_plus s z - ((us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I)‖ ≤ Real.pi * ρs / 8 := by
      dsimp only [m_plus]; rw [← hm0TildeWs]
      exact hm0TildeSub _ (Metric.ball_subset_ball (by linarith) (hwHolSpec s z hs hz).1)
    have hM : ‖m_minus s z - ((us : ℂ) - ((Real.pi * ρs : ℝ) : ℂ) * Complex.I)‖ ≤ Real.pi * ρs / 8 := by
      have hEq : m_minus s z - ((us : ℂ) - ((Real.pi * ρs : ℝ) : ℂ) * Complex.I) =
          conj (m_plus (conj s) (conj z) - ((us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I)) := by
        dsimp only [m_minus]
        simp only [map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [hEq, Complex.norm_conj, ← hm0TildeWs]
      exact hm0TildeSub _ (Metric.ball_subset_ball (by linarith)
        (hwHolSpec (conj s) (conj z) (hConjBall hs) (hConjBall hz)).1)
    have hSplit : ρ_hol s z - (ρs : ℂ) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (-Complex.I) *
          ((m_plus s z - ((us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I)) -
           (m_minus s z - ((us : ℂ) - ((Real.pi * ρs : ℝ) : ℂ) * Complex.I))) := by
      dsimp only [ρ_hol]
      have hPiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp [hPiC]
      push_cast
      linear_combination -(2 * (Real.pi : ℂ) * (ρs : ℂ)) * Complex.I_sq
    rw [hSplit, norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), norm_neg, Complex.norm_I, mul_one]
    have hTri := (norm_sub_le _ _).trans (add_le_add hP hM)
    calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (Real.pi * ρs / 8 + Real.pi * ρs / 8) := by gcongr
      _ = ρs / 8 := by field_simp [Real.pi_ne_zero]; ring
  have hρHolNorm (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      ‖ρ_hol s z‖ ≤ 2 * B := by
    have h1 := hρHolSub s z hs hz
    calc ‖ρ_hol s z‖ = ‖(ρ_hol s z - (ρs : ℂ)) + (ρs : ℂ)‖ := by ring_nf
      _ ≤ ‖ρ_hol s z - (ρs : ℂ)‖ + ‖(ρs : ℂ)‖ := norm_add_le _ _
      _ ≤ ρs / 8 + ρs := by rw [Complex.norm_real, Real.norm_of_nonneg hρPos.le]; linarith
      _ ≤ 2 * B := by linarith
  have huHolNorm (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      ‖u_hol s z‖ ≤ M_m := by
    dsimp only [u_hol]
    have hP : ‖m_plus s z‖ ≤ M_m :=
      hm0TildeNorm _ (Metric.ball_subset_ball (by linarith [hrwPos]) (hwHolSpec s z hs hz).1)
    have hM : ‖m_minus s z‖ ≤ M_m := by
      dsimp only [m_minus]; rw [Complex.norm_conj]
      exact hm0TildeNorm _ (Metric.ball_subset_ball (by linarith [hrwPos])
        (hwHolSpec _ _ (hConjBall hs) (hConjBall hz)).1)
    rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le (m_plus s z) (m_minus s z)]
  have hmPlusZNorm (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      ‖m_plus_z s z‖ ≤ 2 / (5 * c₀) := by
    dsimp only [m_plus_z]
    have hw : w_hol s z ∈ Metric.ball w_tilde_s r_w :=
      Metric.ball_subset_ball (by linarith [hrwPos]) (hwHolSpec s z hs hz).1
    have hDm : ‖deriv m0_tilde (w_hol s z)‖ ≤ 1 / (4 * c₀) := by
      rw [le_div_iff₀ (by positivity)]; linarith [hm0TildeDerivBd _ hw]
    have hLip : ‖(1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z)) - 1‖ ≤ 3 / 8 := by
      have h1 := hΦsLip s (hsSmall s hs) (w_hol s z) hw
      have hEq : deriv (Φ_s s) (w_hol s z) = 1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z) := by
        have hD : HasDerivAt (Φ_s s) (1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z)) (w_hol s z) :=
          (hasDerivAt_id' _).sub
            ((hm0TildeDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul _)
        exact hD.deriv
      rwa [← hEq]
    have hGe : (5 / 8 : ℝ) ≤ ‖1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z)‖ := by
      have h2 := norm_sub_norm_le (1 : ℂ) (1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z))
      have hRev : ‖(1 : ℂ) - (1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z))‖ =
          ‖(1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z)) - 1‖ := norm_sub_rev _ _
      rw [norm_one, hRev] at h2; linarith
    have hInv : ‖(1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z))⁻¹‖ ≤ 8 / 5 := by
      rw [norm_inv, show (8 / 5 : ℝ) = (5 / 8 : ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr hGe
    rw [norm_mul]
    calc ‖deriv m0_tilde (w_hol s z)‖ * ‖(1 - ((c₀ : ℂ) + s) * deriv m0_tilde (w_hol s z))⁻¹‖
        ≤ (1 / (4 * c₀)) * (8 / 5) := mul_le_mul hDm hInv (norm_nonneg _) (by positivity)
      _ = 2 / (5 * c₀) := by field_simp [hc₀Pos.ne']; ring
  have hρHolZNorm (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      ‖ρ_hol_z s z‖ ≤ 2 / (5 * Real.pi * c₀) := by
    dsimp only [ρ_hol_z]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), norm_neg, Complex.norm_I, mul_one]
    have hM : ‖m_minus_z s z‖ ≤ 2 / (5 * c₀) := by
      dsimp only [m_minus_z]; rw [Complex.norm_conj]
      exact hmPlusZNorm _ _ (hConjBall hs) (hConjBall hz)
    calc (2 * Real.pi)⁻¹ * ‖m_plus_z s z - m_minus_z s z‖
        ≤ (2 * Real.pi)⁻¹ * (2 / (5 * c₀) + 2 / (5 * c₀)) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hmPlusZNorm s z hs hz) hM))
            (by positivity)
      _ = 2 / (5 * Real.pi * c₀) := by field_simp [Real.pi_ne_zero, hc₀Pos.ne']; ring
  have hρHolSNorm (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      ‖ρ_hol_s s z‖ ≤ 2 * M_m / (5 * Real.pi * c₀) := by
    dsimp only [ρ_hol_s, m_plus_s, m_minus_s]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), norm_neg, Complex.norm_I, mul_one]
    have hP : ‖m_plus s z * m_plus_z s z‖ ≤ M_m * (2 / (5 * c₀)) := by
      rw [norm_mul]
      exact mul_le_mul (hm0TildeNorm _ (Metric.ball_subset_ball (by linarith) (hwHolSpec s z hs hz).1))
        (hmPlusZNorm s z hs hz) (norm_nonneg _) hMmPos.le
    have hM : ‖m_minus s z * m_minus_z s z‖ ≤ M_m * (2 / (5 * c₀)) := by
      rw [norm_mul]
      have h1 : ‖m_minus s z‖ ≤ M_m := by
        dsimp only [m_minus]; rw [Complex.norm_conj]
        exact hm0TildeNorm _ (Metric.ball_subset_ball (by linarith)
          (hwHolSpec _ _ (hConjBall hs) (hConjBall hz)).1)
      have h2 : ‖m_minus_z s z‖ ≤ 2 / (5 * c₀) := by
        dsimp only [m_minus_z]; rw [Complex.norm_conj]
        exact hmPlusZNorm _ _ (hConjBall hs) (hConjBall hz)
      exact mul_le_mul h1 h2 (norm_nonneg _) hMmPos.le
    calc (2 * Real.pi)⁻¹ * ‖m_plus s z * m_plus_z s z - m_minus s z * m_minus_z s z‖
        ≤ (2 * Real.pi)⁻¹ * (M_m * (2 / (5 * c₀)) + M_m * (2 / (5 * c₀))) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hP hM)) (by positivity)
      _ = 2 * M_m / (5 * Real.pi * c₀) := by field_simp [Real.pi_ne_zero, hc₀Pos.ne']; ring
  -- Step 4: Holomorphic rescaled height `H_hol(s, z)` and unified complex ray derivative!
  let H_hol (s z : ℂ) : ℂ :=
    -(∫ t in (0 : ℝ)..1, z * ρ_hol s ((t : ℂ) * z)) -
    (∫ t in (0 : ℝ)..1, s * (u_hol ((t : ℂ) * s) 0 * ρ_hol ((t : ℂ) * s) 0))
  have hHHolRayDeriv (s₀ Δs z₀ Δz u₀ : ℂ) {ρ_u : ℝ} (hρuPos : 0 < ρ_u)
      (hInS : ∀ u ∈ Metric.ball u₀ ρ_u, s₀ + u * Δs ∈ Metric.ball 0 r_s0)
      (hInZ : ∀ u ∈ Metric.ball u₀ ρ_u, z₀ + u * Δz ∈ Metric.ball 0 r_z0) :
      HasDerivAt (fun u : ℂ => H_hol (s₀ + u * Δs) (z₀ + u * Δz))
        (-Δz * ρ_hol (s₀ + u₀ * Δs) (z₀ + u₀ * Δz) -
         Δs * (u_hol (s₀ + u₀ * Δs) (z₀ + u₀ * Δz) * ρ_hol (s₀ + u₀ * Δs) (z₀ + u₀ * Δz))) u₀ := by
    have htInZ (u : ℂ) (hu : u ∈ Metric.ball u₀ ρ_u) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (t : ℂ) * (z₀ + u * Δz) ∈ Metric.ball 0 r_z0 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hz := hInZ u hu
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
    -- Part A: Differentiate `u ↦ ∫ t in 0..1, (z₀ + u * Δz) * ρ_hol (s₀ + u * Δs) (t * (z₀ + u * Δz))`!
    let ν_01 : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    haveI : IsFiniteMeasure ν_01 := ⟨by simp [ν_01, Real.volume_Ioc]⟩
    let F_int (u : ℂ) (t : ℝ) : ℂ :=
      (z₀ + u * Δz) * ρ_hol (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz))
    let F_int' (u : ℂ) (t : ℝ) : ℂ :=
      Δz * ρ_hol (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz)) +
      (z₀ + u * Δz) *
        (((t : ℂ) * Δz) * ρ_hol_z (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz)) +
         Δs * ρ_hol_s (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz)))
    let C_F : ℝ :=
      ‖Δz‖ * (2 * B) + r_z0 * (‖Δz‖ * (2 / (5 * Real.pi * c₀)) + ‖Δs‖ * (2 * M_m / (5 * Real.pi * c₀)))
    have hDerivPt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (u : ℂ) (hu : u ∈ Metric.ball u₀ ρ_u) :
        HasDerivAt (fun u' : ℂ => F_int u' t) (F_int' u t) u ∧ ‖F_int' u t‖ ≤ C_F := by
      have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
      obtain ⟨δu, hδuPos, hδuSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hu)
      have hρD := hρHolRay s₀ Δs ((t : ℂ) * z₀) ((t : ℂ) * Δz) u hδuPos
        (fun u' hu' => hInS u' (hδuSub hu'))
        (fun u' hu' => by
          have hEq : (t : ℂ) * z₀ + u' * ((t : ℂ) * Δz) = (t : ℂ) * (z₀ + u' * Δz) := by ring
          rw [hEq]; exact htInZ u' (hδuSub hu') t htIcc)
      have hρD' : HasDerivAt (fun u' : ℂ => ρ_hol (s₀ + u' * Δs) ((t : ℂ) * (z₀ + u' * Δz)))
          (((t : ℂ) * Δz) * ρ_hol_z (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz)) +
           Δs * ρ_hol_s (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz))) u := by
        have hArg (v : ℂ) : (t : ℂ) * z₀ + v * ((t : ℂ) * Δz) =
            (t : ℂ) * (z₀ + v * Δz) := by ring
        simpa only [hArg] using hρD
      have hLinZ : HasDerivAt (fun u' : ℂ => z₀ + u' * Δz) Δz u := by
        simpa only [one_mul] using ((hasDerivAt_id' u).mul_const Δz).const_add z₀
      have hProd : HasDerivAt (fun u' : ℂ => F_int u' t) (F_int' u t) u := by
        have h := hLinZ.mul hρD'
        simpa only [F_int, F_int', Pi.mul_def] using h
      have hBnd : ‖F_int' u t‖ ≤ C_F := by
        dsimp only [F_int', C_F]
        have hS := hInS u hu
        have hZ := htInZ u hu t htIcc
        have hzNorm : ‖z₀ + u * Δz‖ ≤ r_z0 := by
          have h1 := hInZ u hu; rw [Metric.mem_ball, dist_zero_right] at h1; exact h1.le
        have h1 : ‖Δz * ρ_hol (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz))‖ ≤ ‖Δz‖ * (2 * B) := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hρHolNorm _ _ hS hZ) (norm_nonneg _)
        have h2 : ‖((t : ℂ) * Δz) * ρ_hol_z (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz))‖ ≤
            ‖Δz‖ * (2 / (5 * Real.pi * c₀)) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg htIcc.1]
          have htLe : t * ‖Δz‖ ≤ ‖Δz‖ := mul_le_of_le_one_left (norm_nonneg _) htIcc.2
          exact mul_le_mul htLe (hρHolZNorm _ _ hS hZ) (norm_nonneg _) (norm_nonneg _)
        have h3 : ‖Δs * ρ_hol_s (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz))‖ ≤
            ‖Δs‖ * (2 * M_m / (5 * Real.pi * c₀)) := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hρHolSNorm _ _ hS hZ) (norm_nonneg _)
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_mul]
        exact mul_le_mul hzNorm ((norm_add_le _ _).trans (add_le_add h2 h3)) (norm_nonneg _) hrz0Pos.le
      exact ⟨hProd, hBnd⟩
    have hContSlice (s : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (z : ℂ) (hz : z ∈ Metric.ball 0 r_z0) :
        ContinuousOn (fun t : ℝ => w_hol s ((t : ℂ) * z)) (Icc 0 1) := by
      intro t ht
      have htz : (t : ℂ) * z ∈ Metric.ball 0 r_z0 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
      obtain ⟨δz, hδzPos, hδzSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds htz)
      have hWD : DifferentiableAt ℂ (w_hol s) ((t : ℂ) * z) := by
        have hD := hwHolRayDeriv s 0 ((t : ℂ) * z) 1 0 hδzPos
          (fun _ _ => by simpa only [mul_zero, add_zero] using hs)
          (fun v hv => hδzSub (by simpa only [Metric.mem_ball, dist_eq_norm, mul_one, add_sub_cancel_left,
            sub_zero] using hv))
        have hEq : (fun v : ℂ => w_hol (s + v * 0) ((t : ℂ) * z + v * 1)) =
            (fun v : ℂ => w_hol s ((t : ℂ) * z + v)) := by funext v; simp
        rw [hEq] at hD
        have hEq2 : w_hol s =
            (fun v : ℂ => w_hol s ((t : ℂ) * z + v)) ∘ (fun z' : ℂ => z' - (t : ℂ) * z) := by
          funext z'; simp
        rw [hEq2]
        exact DifferentiableAt.comp ((t : ℂ) * z)
          (by simpa only [sub_self] using hD.differentiableAt)
          (differentiableAt_id.sub_const ((t : ℂ) * z))
      have hLin : ContinuousAt (fun r : ℝ => (r : ℂ) * z) t :=
        Complex.continuous_ofReal.continuousAt.mul continuousAt_const
      exact (ContinuousAt.comp (g := w_hol s) (f := fun r : ℝ => (r : ℂ) * z) hWD.continuousAt hLin).continuousWithinAt
    have hContF (u : ℂ) (hu : u ∈ Metric.ball u₀ ρ_u) : ContinuousOn (F_int u) (Icc 0 1) := by
      have hW1 := hContSlice (s₀ + u * Δs) (hInS u hu) (z₀ + u * Δz) (hInZ u hu)
      have hW2 := hContSlice (conj (s₀ + u * Δs)) (hConjBall (hInS u hu))
        (conj (z₀ + u * Δz)) (hConjBall (hInZ u hu))
      have hM1 : ContinuousOn (fun t : ℝ => m_plus (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz))) (Icc 0 1) :=
        hm0TildeDiff.continuousOn.comp hW1 fun t ht =>
          Metric.ball_subset_ball (by linarith) (hwHolSpec _ _ (hInS u hu) (htInZ u hu t ht)).1
      have hM2 : ContinuousOn (fun t : ℝ => m_minus (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz))) (Icc 0 1) := by
        have hEq : (fun t : ℝ => m_minus (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz))) =
            fun t : ℝ => conj (m0_tilde (w_hol (conj (s₀ + u * Δs)) ((t : ℂ) * conj (z₀ + u * Δz)))) := by
          funext t; dsimp only [m_minus, m_plus]; simp only [map_mul, Complex.conj_ofReal]
        rw [hEq]
        exact Complex.continuous_conj.comp_continuousOn
          (hm0TildeDiff.continuousOn.comp hW2 fun t ht =>
            Metric.ball_subset_ball (by linarith)
              (hwHolSpec _ _ (hConjBall (hInS u hu))
                (by simpa only [map_mul, Complex.conj_ofReal] using hConjBall (htInZ u hu t ht))).1)
      have hRho := (continuousOn_const (c := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (-Complex.I))).mul
        (hM1.sub hM2)
      exact (continuousOn_const (c := z₀ + u * Δz)).mul hRho
    have hContF' : ContinuousOn (F_int' u₀) (Icc 0 1) := by
      have hu₀ : u₀ ∈ Metric.ball u₀ ρ_u := Metric.mem_ball_self hρuPos
      have hW1 := hContSlice (s₀ + u₀ * Δs) (hInS u₀ hu₀) (z₀ + u₀ * Δz) (hInZ u₀ hu₀)
      have hW2 := hContSlice (conj (s₀ + u₀ * Δs)) (hConjBall (hInS u₀ hu₀))
        (conj (z₀ + u₀ * Δz)) (hConjBall (hInZ u₀ hu₀))
      have hM1 : ContinuousOn (fun t : ℝ => m_plus (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) (Icc 0 1) :=
        hm0TildeDiff.continuousOn.comp hW1 fun t ht =>
          Metric.ball_subset_ball (by linarith) (hwHolSpec _ _ (hInS u₀ hu₀) (htInZ u₀ hu₀ t ht)).1
      have hM2 : ContinuousOn (fun t : ℝ => m_minus (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) (Icc 0 1) := by
        have hEq : (fun t : ℝ => m_minus (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) =
            fun t : ℝ => conj (m0_tilde (w_hol (conj (s₀ + u₀ * Δs)) ((t : ℂ) * conj (z₀ + u₀ * Δz)))) := by
          funext t; dsimp only [m_minus, m_plus]; simp only [map_mul, Complex.conj_ofReal]
        rw [hEq]
        exact Complex.continuous_conj.comp_continuousOn
          (hm0TildeDiff.continuousOn.comp hW2 fun t ht =>
            Metric.ball_subset_ball (by linarith)
              (hwHolSpec _ _ (hConjBall (hInS u₀ hu₀))
                (by simpa only [map_mul, Complex.conj_ofReal] using hConjBall (htInZ u₀ hu₀ t ht))).1)
      have hDm1 : ContinuousOn (fun t : ℝ => deriv m0_tilde (w_hol (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz)))) (Icc 0 1) :=
        (hm0TildeDiff.deriv Metric.isOpen_ball).continuousOn.comp hW1 fun t ht =>
          Metric.ball_subset_ball (by linarith) (hwHolSpec _ _ (hInS u₀ hu₀) (htInZ u₀ hu₀ t ht)).1
      have hDm2 : ContinuousOn (fun t : ℝ => deriv m0_tilde (w_hol (conj (s₀ + u₀ * Δs)) ((t : ℂ) * conj (z₀ + u₀ * Δz)))) (Icc 0 1) :=
        (hm0TildeDiff.deriv Metric.isOpen_ball).continuousOn.comp hW2 fun t ht =>
          Metric.ball_subset_ball (by linarith)
            (hwHolSpec _ _ (hConjBall (hInS u₀ hu₀))
              (by simpa only [map_mul, Complex.conj_ofReal] using hConjBall (htInZ u₀ hu₀ t ht))).1
      have hDen1Ne : ∀ t ∈ Icc (0 : ℝ) 1,
          1 - ((c₀ : ℂ) + (s₀ + u₀ * Δs)) * deriv m0_tilde (w_hol (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) ≠ 0 := by
        intro t ht h0
        have hw : w_hol (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz)) ∈ Metric.ball w_tilde_s r_w :=
          Metric.ball_subset_ball (by linarith [hrwPos]) (hwHolSpec _ _ (hInS u₀ hu₀) (htInZ u₀ hu₀ t ht)).1
        have hLip := hΦsLip _ (hsSmall _ (hInS u₀ hu₀)) _ hw
        have hEq : deriv (Φ_s (s₀ + u₀ * Δs)) _ = 1 - ((c₀ : ℂ) + (s₀ + u₀ * Δs)) * deriv m0_tilde _ :=
          ((hasDerivAt_id' _).sub ((hm0TildeDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul _)).deriv
        rw [hEq, h0, zero_sub, norm_neg, norm_one] at hLip; norm_num at hLip
      have hDen2Ne : ∀ t ∈ Icc (0 : ℝ) 1,
          1 - ((c₀ : ℂ) + conj (s₀ + u₀ * Δs)) * deriv m0_tilde (w_hol (conj (s₀ + u₀ * Δs)) ((t : ℂ) * conj (z₀ + u₀ * Δz))) ≠ 0 := by
        intro t ht h0
        have hw : w_hol (conj (s₀ + u₀ * Δs)) ((t : ℂ) * conj (z₀ + u₀ * Δz)) ∈ Metric.ball w_tilde_s r_w :=
          Metric.ball_subset_ball (by linarith [hrwPos])
            (hwHolSpec _ _ (hConjBall (hInS u₀ hu₀))
              (by simpa only [map_mul, Complex.conj_ofReal] using hConjBall (htInZ u₀ hu₀ t ht))).1
        have hLip := hΦsLip _ (hsSmall _ (hConjBall (hInS u₀ hu₀))) _ hw
        have hEq : deriv (Φ_s (conj (s₀ + u₀ * Δs))) _ = 1 - ((c₀ : ℂ) + conj (s₀ + u₀ * Δs)) * deriv m0_tilde _ :=
          ((hasDerivAt_id' _).sub ((hm0TildeDiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul _)).deriv
        rw [hEq, h0, zero_sub, norm_neg, norm_one] at hLip; norm_num at hLip
      have hMpZ : ContinuousOn (fun t : ℝ => m_plus_z (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) (Icc 0 1) :=
        hDm1.mul ((continuousOn_const.sub (continuousOn_const.mul hDm1)).inv₀ hDen1Ne)
      have hMmZ : ContinuousOn (fun t : ℝ => m_minus_z (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) (Icc 0 1) := by
        have hEq : (fun t : ℝ => m_minus_z (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) =
            fun t : ℝ => conj (deriv m0_tilde (w_hol (conj (s₀ + u₀ * Δs)) ((t : ℂ) * conj (z₀ + u₀ * Δz))) *
              (1 - ((c₀ : ℂ) + conj (s₀ + u₀ * Δs)) *
                deriv m0_tilde (w_hol (conj (s₀ + u₀ * Δs)) ((t : ℂ) * conj (z₀ + u₀ * Δz))))⁻¹) := by
          funext t; dsimp only [m_minus_z, m_plus_z]; simp only [map_mul, Complex.conj_ofReal]
        rw [hEq]
        exact Complex.continuous_conj.comp_continuousOn
          (hDm2.mul ((continuousOn_const.sub (continuousOn_const.mul hDm2)).inv₀ hDen2Ne))
      have hρC : ContinuousOn (fun t : ℝ => ρ_hol (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) (Icc 0 1) :=
        continuousOn_const.mul (hM1.sub hM2)
      have hρZC : ContinuousOn (fun t : ℝ => ρ_hol_z (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) (Icc 0 1) :=
        continuousOn_const.mul (hMpZ.sub hMmZ)
      have hρSC : ContinuousOn (fun t : ℝ => ρ_hol_s (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) (Icc 0 1) :=
        continuousOn_const.mul ((hM1.mul hMpZ).sub (hM2.mul hMmZ))
      have hCast : ContinuousOn (fun t : ℝ => (t : ℂ)) (Icc 0 1) :=
        Complex.continuous_ofReal.continuousOn
      have hZD : ContinuousOn (fun t : ℝ => (t : ℂ) * Δz *
          ρ_hol_z (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) (Icc 0 1) :=
        (hCast.mul continuousOn_const).mul hρZC
      have hSD : ContinuousOn (fun t : ℝ => Δs *
          ρ_hol_s (s₀ + u₀ * Δs) ((t : ℂ) * (z₀ + u₀ * Δz))) (Icc 0 1) :=
        continuousOn_const.mul hρSC
      have hTerm1 := (continuousOn_const (c := Δz)).mul hρC
      have hTerm2 := (continuousOn_const (c := z₀ + u₀ * Δz)).mul (hZD.add hSD)
      exact hTerm1.add hTerm2
    have hDom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F_int) (F' := F_int') (μ := ν_01) (s := Metric.ball u₀ ρ_u)
      (Metric.ball_mem_nhds u₀ hρuPos)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds u₀ hρuPos) fun u hu =>
        ((hContF u hu).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hContF u₀ (Metric.mem_ball_self hρuPos)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hContF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht u hu => (hDerivPt t ht u hu).2))
      (integrable_const C_F)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun t ht u hu => (hDerivPt t ht u hu).1))).2
    -- Evaluate `∫ t, F_int' u₀ t ∂ν_01` by FTC + complex Burgers!
    let s₁ : ℂ := s₀ + u₀ * Δs
    let z₁ : ℂ := z₀ + u₀ * Δz
    have hs₁ : s₁ ∈ Metric.ball 0 r_s0 := hInS u₀ (Metric.mem_ball_self hρuPos)
    have hz₁ : z₁ ∈ Metric.ball 0 r_z0 := hInZ u₀ (Metric.mem_ball_self hρuPos)
    have hEval : ∫ t, F_int' u₀ t ∂ν_01 =
        Δz * ρ_hol s₁ z₁ + Δs * (u_hol s₁ z₁ * ρ_hol s₁ z₁) - Δs * (u_hol s₁ 0 * ρ_hol s₁ 0) := by
      dsimp only [ν_01]
      rw [← intervalIntegral.integral_of_le zero_le_one]
      let G_ftc (t : ℝ) : ℂ :=
        (t : ℂ) * Δz * ρ_hol s₁ ((t : ℂ) * z₁) +
        Δs * (u_hol s₁ ((t : ℂ) * z₁) * ρ_hol s₁ ((t : ℂ) * z₁))
      have hFTC (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt G_ftc (F_int' u₀ t) t := by
        rw [Set.uIcc_of_le zero_le_one] at ht
        have htz : (t : ℂ) * z₁ ∈ Metric.ball 0 r_z0 := htInZ u₀ (Metric.mem_ball_self hρuPos) t ht
        obtain ⟨δt, hδtPos, hδtSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds htz)
        let ρ_r : ℝ := δt / (‖z₁‖ + 1)
        have hρrPos : 0 < ρ_r := div_pos hδtPos (by positivity)
        have hInR (r : ℂ) (hr : r ∈ Metric.ball (t : ℂ) ρ_r) : 0 + r * z₁ ∈ Metric.ball 0 r_z0 := by
          rw [zero_add]
          apply hδtSub
          rw [Metric.mem_ball, dist_eq_norm, ← sub_mul, norm_mul]
          have hr1 : ‖r - (t : ℂ)‖ < ρ_r := by simpa only [Metric.mem_ball, dist_eq_norm] using hr
          calc ‖r - (t : ℂ)‖ * ‖z₁‖ ≤ ‖r - (t : ℂ)‖ * (‖z₁‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            _ < ρ_r * (‖z₁‖ + 1) := by gcongr
            _ = δt := div_mul_cancel₀ δt (by positivity)
        have hInS0 (r : ℂ) (_ : r ∈ Metric.ball (t : ℂ) ρ_r) : s₁ + r * 0 ∈ Metric.ball 0 r_s0 := by
          simpa only [mul_zero, add_zero] using hs₁
        have hρT := hρHolRay s₁ 0 0 z₁ (t : ℂ) hρrPos hInS0 hInR
        have huT : HasDerivAt (fun r : ℂ => u_hol s₁ (r * z₁)) (z₁ * u_hol_z s₁ ((t : ℂ) * z₁)) (t : ℂ) := by
          have h1 := ((hmPlusRay s₁ 0 0 z₁ (t : ℂ) hρrPos hInS0 hInR).add
            (hmMinusRay s₁ 0 0 z₁ (t : ℂ) hρrPos hInS0 hInR)).const_mul (1 / 2 : ℂ)
          convert h1 using 1
          · funext r; dsimp only [u_hol, Pi.add_apply]; simp only [mul_zero, add_zero, zero_add]
          · dsimp only [u_hol_z]; simp only [mul_zero, zero_mul, add_zero, zero_add]; ring
        have hρT' : HasDerivAt (fun r : ℂ => ρ_hol s₁ (r * z₁)) (z₁ * ρ_hol_z s₁ ((t : ℂ) * z₁)) (t : ℂ) := by
          convert hρT using 1
          · funext r; simp only [mul_zero, add_zero, zero_add]
          · simp only [mul_zero, zero_mul, add_zero, zero_add]
        have hTerm1 : HasDerivAt (fun r : ℂ => r * Δz * ρ_hol s₁ (r * z₁))
            (Δz * ρ_hol s₁ ((t : ℂ) * z₁) + (t : ℂ) * Δz * (z₁ * ρ_hol_z s₁ ((t : ℂ) * z₁))) (t : ℂ) := by
          have hLin : HasDerivAt (fun r : ℂ => r * Δz) Δz (t : ℂ) := by
            simpa only [one_mul] using (hasDerivAt_id' (t : ℂ)).mul_const Δz
          exact hLin.mul hρT'
        have hTerm2 : HasDerivAt (fun r : ℂ => Δs * (u_hol s₁ (r * z₁) * ρ_hol s₁ (r * z₁)))
            (Δs * (z₁ * ρ_hol_s s₁ ((t : ℂ) * z₁))) (t : ℂ) := by
          have hP := (huT.mul hρT').const_mul Δs
          convert hP using 1
          rw [hBurgersCont s₁ ((t : ℂ) * z₁)]; ring
        have hAll : HasDerivAt (fun r : ℂ => r * Δz * ρ_hol s₁ (r * z₁) +
            Δs * (u_hol s₁ (r * z₁) * ρ_hol s₁ (r * z₁))) (F_int' u₀ t) (t : ℂ) := by
          convert hTerm1.add hTerm2 using 1
          dsimp only [F_int', s₁, z₁]; ring
        exact hAll.comp_ofReal
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC
        (hContF'.intervalIntegrable_of_Icc zero_le_one)]
      dsimp only [G_ftc]
      simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul]
      ring
    rw [hEval] at hDom
    have hEqInt1 : (fun u : ℂ => ∫ t in (0 : ℝ)..1, (z₀ + u * Δz) * ρ_hol (s₀ + u * Δs) ((t : ℂ) * (z₀ + u * Δz))) =
        (fun u : ℂ => ∫ t, F_int u t ∂ν_01) := by
      funext u; exact intervalIntegral.integral_of_le zero_le_one
    rw [← hEqInt1] at hDom
    -- Part B: Differentiate Term 2 via `hasDerivAt_parametric_radial_integral`!
    have huρDiff : DifferentiableOn ℂ (fun s : ℂ => u_hol s 0 * ρ_hol s 0) (Metric.ball 0 r_s0) := by
      intro s hs
      obtain ⟨δs, hδsPos, hδsSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hs)
      have hInS' (v : ℂ) (hv : v ∈ Metric.ball 0 δs) : s + v * 1 ∈ Metric.ball 0 r_s0 :=
        hδsSub (by simpa only [Metric.mem_ball, dist_eq_norm, mul_one, add_sub_cancel_left, sub_zero] using hv)
      have hInZ' (v : ℂ) (_ : v ∈ Metric.ball 0 δs) : (0 : ℂ) + v * 0 ∈ Metric.ball 0 r_z0 := by
        simpa only [mul_zero, add_zero] using Metric.mem_ball_self hrz0Pos
      have hP := hmPlusRay s 1 0 0 0 hδsPos hInS' hInZ'
      have hM := hmMinusRay s 1 0 0 0 hδsPos hInS' hInZ'
      have hρD := hρHolRay s 1 0 0 0 hδsPos hInS' hInZ'
      have huDiff : DifferentiableAt ℂ (fun v : ℂ => u_hol (s + v) 0) 0 := by
        have h1 := ((hP.add hM).const_mul (1 / 2 : ℂ)).differentiableAt
        have hEq : (fun v : ℂ => (1 / 2 : ℂ) * (m_plus (s + v * 1) (0 + v * 0) +
            m_minus (s + v * 1) (0 + v * 0))) = fun v : ℂ => u_hol (s + v) 0 := by
          funext v; dsimp only [u_hol]; simp
        exact hEq ▸ h1
      have hρDiff : DifferentiableAt ℂ (fun v : ℂ => ρ_hol (s + v) 0) 0 := by
        have hEq : (fun v : ℂ => ρ_hol (s + v * 1) (0 + v * 0)) = fun v : ℂ => ρ_hol (s + v) 0 := by
          funext v; simp
        exact hEq ▸ hρD.differentiableAt
      have hFun : (fun w : ℂ => u_hol w 0 * ρ_hol w 0) =
          (fun v : ℂ => u_hol (s + v) 0 * ρ_hol (s + v) 0) ∘ (fun w : ℂ => w - s) := by
        funext w; simp
      have hSubS : DifferentiableAt ℂ (fun w : ℂ => w - s) s := differentiableAt_id.sub_const s
      have hMul0 : DifferentiableAt ℂ (fun v : ℂ => u_hol (s + v) 0 * ρ_hol (s + v) 0) ((fun w : ℂ => w - s) s) := by
        simpa only [sub_self, Pi.mul_def] using huDiff.mul hρDiff
      rw [hFun]
      exact (DifferentiableAt.comp (g := fun v : ℂ => u_hol (s + v) 0 * ρ_hol (s + v) 0)
        (f := fun w : ℂ => w - s) s hMul0 hSubS).differentiableWithinAt
    have hTerm2D := (hasDerivAt_parametric_radial_integral hrs0Pos huρDiff hs₁).comp u₀
      (by simpa only [one_mul] using ((hasDerivAt_id' u₀).mul_const Δs).const_add s₀)
    have hComb := hDom.neg.sub hTerm2D
    convert hComb using 1
    · rfl
    · dsimp only [s₁, z₁]
      ring
  -- Step 5: Invert `F_s(z) := -(ρs⁻¹) * H_hol s z` via `complex_ball_inverse` to get `S_hol(s, v)`!
  let F_s (s z : ℂ) : ℂ := -((ρs⁻¹ : ℝ) : ℂ) * H_hol s z
  have hFsDeriv (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      HasDerivAt (F_s s) (((ρs⁻¹ : ℝ) : ℂ) * ρ_hol s z) z := by
    obtain ⟨δz, hδzPos, hδzSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hz)
    have hD := hHHolRayDeriv s 0 z 1 0 hδzPos
      (fun _ _ => by simpa only [mul_zero, add_zero] using hs)
      (fun v hv => hδzSub (by simpa only [Metric.mem_ball, dist_eq_norm, mul_one, add_sub_cancel_left,
        sub_zero] using hv))
    have hD1 : HasDerivAt (fun u : ℂ => H_hol s (z + u)) (-ρ_hol s z) 0 := by
      convert hD using 1
      · funext u; simp
      · simp
    have hEq : F_s s = (fun u : ℂ => -((ρs⁻¹ : ℝ) : ℂ) * H_hol s (z + u)) ∘ (fun v : ℂ => v - z) := by
      funext v; dsimp only [F_s, Function.comp_apply]; simp
    have hDerivEq : ((ρs⁻¹ : ℝ) : ℂ) * ρ_hol s z = (-((ρs⁻¹ : ℝ) : ℂ) * (-ρ_hol s z)) * 1 := by ring
    rw [hEq, hDerivEq]
    exact HasDerivAt.comp z (by simpa only [sub_self] using hD1.const_mul (-((ρs⁻¹ : ℝ) : ℂ)))
      ((hasDerivAt_id' z).sub_const z)
  have hFsDiff (s : ℂ) (hs : s ∈ Metric.ball 0 r_s0) : DifferentiableOn ℂ (F_s s) (Metric.ball 0 r_z0) :=
    fun z hz => (hFsDeriv s z hs hz).differentiableAt.differentiableWithinAt
  have hFsLip (s : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (z : ℂ) (hz : z ∈ Metric.ball 0 r_z0) :
      ‖deriv (F_s s) z - 1‖ ≤ 3 / 8 := by
    rw [(hFsDeriv s z hs hz).deriv]
    have hSub : ((ρs⁻¹ : ℝ) : ℂ) * ρ_hol s z - 1 = ((ρs⁻¹ : ℝ) : ℂ) * (ρ_hol s z - (ρs : ℂ)) := by
      have hρC : (ρs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρPos.ne'
      push_cast; field_simp [hρC]
    rw [hSub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρPos.le)]
    calc ρs⁻¹ * ‖ρ_hol s z - (ρs : ℂ)‖ ≤ ρs⁻¹ * (ρs / 8) := by gcongr; exact hρHolSub s z hs hz
      _ = 1 / 8 := by field_simp [hρPos.ne']
      _ ≤ 3 / 8 := by norm_num
  have hFs0Norm (s : ℂ) (hs : s ∈ Metric.ball 0 r_s0) : ‖F_s s 0‖ ≤ B * M_uρ * ‖s‖ := by
    dsimp only [F_s, H_hol]
    simp only [zero_mul, intervalIntegral.integral_zero, neg_zero, zero_sub, mul_neg, neg_mul, neg_neg]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρPos.le)]
    have hIntLe : ‖∫ t in (0 : ℝ)..1, s * (u_hol ((t : ℂ) * s) 0 * ρ_hol ((t : ℂ) * s) 0)‖ ≤ M_uρ * ‖s‖ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t : ℝ => s * (u_hol ((t : ℂ) * s) 0 * ρ_hol ((t : ℂ) * s) 0)) (C := ‖s‖ * M_uρ)
        fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          have hts : (t : ℂ) * s ∈ Metric.ball 0 r_s0 := by
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ht.1.le]
            rw [Metric.mem_ball, dist_zero_right] at hs
            exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hs
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (huHolNorm _ _ hts (Metric.mem_ball_self hrz0Pos))
              (hρHolNorm _ _ hts (Metric.mem_ball_self hrz0Pos)) (norm_nonneg _) hMmPos.le)
            (norm_nonneg _)
      simpa only [sub_zero, abs_one, mul_one, mul_comm ‖s‖ M_uρ] using h1
    have hρInvLe : ρs⁻¹ ≤ B := by
      rw [inv_le_comm₀ hρPos hBPos]; exact hρLo
    calc ρs⁻¹ * ‖∫ t in (0 : ℝ)..1, s * (u_hol ((t : ℂ) * s) 0 * ρ_hol ((t : ℂ) * s) 0)‖
        ≤ B * (M_uρ * ‖s‖) := mul_le_mul hρInvLe hIntLe (norm_nonneg _) hBPos.le
      _ = B * M_uρ * ‖s‖ := by ring
  have hSInvEx (s : ℂ) (hs : s ∈ Metric.ball 0 r_s0) :=
    complex_ball_inverse hrz0Pos (hFsDiff s hs) rfl (hFsLip s hs)
  let S_hol (s v : ℂ) : ℂ :=
    if hs : s ∈ Metric.ball 0 r_s0 then
      (hSInvEx s hs).2.choose (-((ρs⁻¹ : ℝ) : ℂ) * v)
    else 0
  have hrtSub : ∀ s ∈ Metric.ball (0 : ℂ) r_t, s ∈ Metric.ball 0 r_s0 :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))
  have hvInBallF (s v : ℂ) (hs : s ∈ Metric.ball 0 r_t) (hv : v ∈ Metric.ball 0 r_y) :
      -((ρs⁻¹ : ℝ) : ℂ) * v ∈ Metric.ball (F_s s 0) (r_z0 / 3) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hs1 : ‖s‖ < r_t := by simpa only [Metric.mem_ball, dist_zero_right] using hs
    have hs2 : r_t ≤ r_z0 / (6 * B * M_uρ) := min_le_right _ _
    have hv1 : ‖v‖ < r_y := by simpa only [Metric.mem_ball, dist_zero_right] using hv
    have hv2 : r_y ≤ r_z0 / (6 * B) := min_le_left _ _
    have hρInvLe : ρs⁻¹ ≤ B := by rw [inv_le_comm₀ hρPos hBPos]; exact hρLo
    have hT1 : ‖-((ρs⁻¹ : ℝ) : ℂ) * v‖ < r_z0 / 6 := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρPos.le)]
      calc ρs⁻¹ * ‖v‖ ≤ B * ‖v‖ := mul_le_mul_of_nonneg_right hρInvLe (norm_nonneg _)
        _ < B * (r_z0 / (6 * B)) := by gcongr; exact hv1.trans_le hv2
        _ = r_z0 / 6 := by field_simp [hBPos.ne']
    have hT2 : ‖F_s s 0‖ < r_z0 / 6 := by
      calc ‖F_s s 0‖ ≤ B * M_uρ * ‖s‖ := hFs0Norm s (hrtSub s hs)
        _ < B * M_uρ * (r_z0 / (6 * B * M_uρ)) := by gcongr; exact hs1.trans_le hs2
        _ = r_z0 / 6 := by field_simp [hBPos.ne', hMuρPos.ne']
    calc ‖-((ρs⁻¹ : ℝ) : ℂ) * v - F_s s 0‖ ≤ ‖-((ρs⁻¹ : ℝ) : ℂ) * v‖ + ‖F_s s 0‖ := norm_sub_le _ _
      _ < r_z0 / 6 + r_z0 / 6 := add_lt_add hT1 hT2
      _ = r_z0 / 3 := by ring
  have hSHolSpec (s v : ℂ) (hs : s ∈ Metric.ball 0 r_t) (hv : v ∈ Metric.ball 0 r_y) :
      S_hol s v ∈ Metric.ball 0 (3 * r_z0 / 4) ∧ H_hol s (S_hol s v) = v := by
    have hs0 := hrtSub s hs
    have hsp := (hSInvEx s hs0).2.choose_spec.2.2 (-((ρs⁻¹ : ℝ) : ℂ) * v) (hvInBallF s v hs hv)
    simp only [S_hol, dif_pos hs0]
    refine ⟨hsp.1, ?_⟩
    have hEq := hsp.2.1
    dsimp only [F_s] at hEq
    have hNe : -((ρs⁻¹ : ℝ) : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (inv_ne_zero hρPos.ne'))
    exact mul_left_cancel₀ hNe hEq
  have hSHolUniq (s v z : ℂ) (hs : s ∈ Metric.ball 0 r_t) (hv : v ∈ Metric.ball 0 r_y)
      (hz : z ∈ Metric.ball 0 r_z0) (hEq : H_hol s z = v) : z = S_hol s v := by
    have hs0 := hrtSub s hs
    have hExp := (hSInvEx s hs0).1
    have ⟨hIn, hEq0⟩ := hSHolSpec s v hs hv
    have h0 := hExp z hz (S_hol s v) (Metric.ball_subset_ball (by linarith) hIn)
    have hFEq : F_s s z = F_s s (S_hol s v) := by dsimp only [F_s]; rw [hEq, hEq0]
    rw [hFEq, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  have hSHol00 : S_hol 0 0 = 0 := by
    symm
    exact hSHolUniq 0 0 0 (Metric.mem_ball_self hrtPos) (Metric.mem_ball_self hryPos)
      (Metric.mem_ball_self hrz0Pos) (by simp [H_hol])
  -- Holomorphicity of `u ↦ S_hol (u * Δs) (u * Δv)` along EVERY complex ray via `complex_ray_deriv_of_implicit`!
  have hSHolRayDiff (Δs Δv : ℂ) (u₀ : ℂ) {ρ_u : ℝ} (hρuPos : 0 < ρ_u)
      (hInS : ∀ u ∈ Metric.ball u₀ ρ_u, u * Δs ∈ Metric.ball 0 r_t)
      (hInV : ∀ u ∈ Metric.ball u₀ ρ_u, u * Δv ∈ Metric.ball 0 r_y) :
      DifferentiableOn ℂ (fun u : ℂ => S_hol (u * Δs) (u * Δv)) (Metric.ball u₀ ρ_u) := by
    let G (w z : ℂ) : ℂ := F_s (w * Δs) z + ((ρs⁻¹ : ℝ) : ℂ) * (w * Δv)
    have hGuD (z : ℂ) (hz : z ∈ Metric.ball 0 r_z0) (w : ℂ) (hw : w ∈ Metric.ball u₀ ρ_u) :
        HasDerivAt (fun w' : ℂ => G w' z)
          (((ρs⁻¹ : ℝ) : ℂ) * (Δs * (u_hol (w * Δs) z * ρ_hol (w * Δs) z) + Δv)) w := by
      obtain ⟨δw, hδwPos, hδwSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw)
      have hHD := hHHolRayDeriv 0 Δs z 0 w hδwPos
        (fun w' hw' => by simpa only [zero_add] using hrtSub _ (hInS w' (hδwSub hw')))
        (fun _ _ => by simpa only [mul_zero, add_zero] using hz)
      have hLinV : HasDerivAt (fun w' : ℂ => ((ρs⁻¹ : ℝ) : ℂ) * (w' * Δv)) (((ρs⁻¹ : ℝ) : ℂ) * Δv) w := by
        simpa only [one_mul] using ((hasDerivAt_id' w).mul_const Δv).const_mul ((ρs⁻¹ : ℝ) : ℂ)
      have hComb := (hHD.const_mul (-((ρs⁻¹ : ℝ) : ℂ))).add hLinV
      convert hComb using 1
      · funext w'; dsimp only [G, F_s, Pi.add_apply]; simp only [zero_add, mul_zero, add_zero]
      · simp only [zero_add, mul_zero, add_zero, neg_zero, zero_mul, zero_sub]; ring
    have hGwD (w : ℂ) (hw : w ∈ Metric.ball u₀ ρ_u) (z : ℂ) (hz : z ∈ Metric.ball 0 r_z0) :
        HasDerivAt (G w) (((ρs⁻¹ : ℝ) : ℂ) * ρ_hol (w * Δs) z) z :=
      (hFsDeriv (w * Δs) z (hrtSub _ (hInS w hw)) hz).add_const _
    exact (complex_ray_deriv_of_implicit (G := G)
      (g := fun w => S_hol (w * Δs) (w * Δv)) (M_u := ρs⁻¹ * (‖Δs‖ * M_uρ + ‖Δv‖))
      hρuPos hrz0Pos (by positivity)
      (fun w hw z hz => (hGwD w hw z hz).differentiableAt.differentiableWithinAt)
      (fun w hw z hz => by
        rw [(hGwD w hw z hz).deriv, ← (hFsDeriv (w * Δs) z (hrtSub _ (hInS w hw)) hz).deriv]
        exact hFsLip (w * Δs) (hrtSub _ (hInS w hw)) z hz)
      (fun z hz w hw => (hGuD z hz w hw).differentiableAt.differentiableWithinAt)
      (fun z hz w hw => by
        rw [(hGuD z hz w hw).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hρPos.le)]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) (inv_nonneg.mpr hρPos.le)
        rw [norm_mul, norm_mul]
        have hs := hrtSub _ (hInS w hw)
        dsimp only [M_uρ]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (huHolNorm _ _ hs hz) (hρHolNorm _ _ hs hz) (norm_nonneg _) hMmPos.le) (norm_nonneg _))
      (fun w hw => (hSHolSpec _ _ (hInS w hw) (hInV w hw)).1)
      (fun w hw => by dsimp only [G, F_s]; rw [(hSHolSpec _ _ (hInS w hw) (hInV w hw)).2]; ring)).1
  -- Step 6: Connect real restriction of `w_hol, u_hol, ρ_hol, H_hol, S_hol` to exact semicircle convolution!
  let Ω_H : Set (ℝ × ℝ) :=
    Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) ×ˢ Ioo (x_star - r_z0 * L⁻¹) (x_star + r_z0 * L⁻¹)
  have hΩHOpen : IsOpen Ω_H := isOpen_Ioo.prod isOpen_Ioo
  have hΩSOpen : IsOpen Ω_S := isOpen_Ioo.prod isOpen_Ioo
  have hτPosOfMem {τ : ℝ} (hτ : τ ∈ Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹)) : 0 < τ := by
    have h1 : (c₀ / 2) * L⁻¹ ≤ τs - r_t * L⁻¹ := by
      dsimp only [τs]; nlinarith [hrtLeHalfC, inv_pos.mpr hLPos]
    linarith [hτ.1, mul_pos (half_pos hc₀Pos) (inv_pos.mpr hLPos)]
  have hMapS {τ : ℝ} (hτ : τ ∈ Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹)) :
      ((L * (τ - τs) : ℝ) : ℂ) ∈ Metric.ball 0 r_t := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hLPos]
    have hAbs : |τ - τs| < r_t * L⁻¹ := abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    calc L * |τ - τs| < L * (r_t * L⁻¹) := by gcongr
      _ = r_t := by field_simp [hLPos.ne']
  have hMapZ {x : ℝ} (hx : x ∈ Ioo (x_star - r_z0 * L⁻¹) (x_star + r_z0 * L⁻¹)) :
      ((L * (x - x_star) : ℝ) : ℂ) ∈ Metric.ball 0 r_z0 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hLPos]
    have hAbs : |x - x_star| < r_z0 * L⁻¹ := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc L * |x - x_star| < L * (r_z0 * L⁻¹) := by gcongr
      _ = r_z0 := by field_simp [hLPos.ne']
  have hMapV {y : ℝ} (hy : y ∈ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹)) :
      ((L * (y - y_star) : ℝ) : ℂ) ∈ Metric.ball 0 r_y := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hLPos]
    have hAbs : |y - y_star| < r_y * L⁻¹ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    calc L * |y - y_star| < L * (r_y * L⁻¹) := by gcongr
      _ = r_y := by field_simp [hLPos.ne']
  let w_real (p : ℝ × ℝ) : ℂ :=
    (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * w_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - x_star) : ℝ) : ℂ)
  have hwRealSpec (p : ℝ × ℝ) (hp : p ∈ Ω_H) :
      w_real p ∈ Metric.ball ws (η / 2) ∧
      stieltjesCharacteristic μ₀ p.1 (w_real p) = (p.2 : ℂ) := by
    have hs := hrtSub _ (hMapS hp.1)
    have hz := hMapZ hp.2
    obtain ⟨hIn, hEq⟩ := hwHolSpec _ _ hs hz
    refine ⟨hScaleIn _ (Metric.ball_subset_ball (by linarith) hIn), ?_⟩
    dsimp only [stieltjesCharacteristic, w_real]
    dsimp only [Φ_s, m0_tilde] at hEq
    have hτSc : ((c₀ : ℂ) + ((L * (p.1 - τs) : ℝ) : ℂ)) = (L : ℂ) * (p.1 : ℂ) := by
      dsimp only [τs]; push_cast; field_simp [hLC]; ring
    rw [hτSc] at hEq
    have h1 := congrArg (fun z : ℂ => (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * z) hEq
    rw [mul_sub] at h1
    have hA : ((L⁻¹ : ℝ) : ℂ) * ((L : ℂ) * (p.1 : ℂ) * stieltjesTransform μ₀
        ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * w_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - x_star) : ℝ) : ℂ))) =
        (p.1 : ℂ) * stieltjesTransform μ₀
        ((x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * w_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - x_star) : ℝ) : ℂ)) := by
      push_cast; field_simp [hLC]
    have hB' : (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) * ((L * (p.2 - x_star) : ℝ) : ℂ) = (p.2 : ℂ) := by
      push_cast; field_simp [hLC]; ring
    rw [hA, hB'] at h1
    linear_combination h1
  have hwRealEqSub (p : ℝ × ℝ) (hp : p ∈ Ω_H) (hp1 : 0 < p.1) :
      w_real p = stieltjesSubordination μ₀ hμ₀ hp1 (p.2 : ℂ) :=
    stieltjesSubordination_eq_of_characteristic_eq μ₀ hμ₀ hp1 (hm0Ball _ (hwRealSpec p hp).1).1
      (hwRealSpec p hp).2
  have huρRealEq (p : ℝ × ℝ) (hp : p ∈ Ω_H) (hp1 : 0 < p.1) :
      u_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - x_star) : ℝ) : ℂ) =
        ((semicircleSubordinationTransform μ₀ hμ₀ hp1 (p.2 : ℂ)).re : ℂ) ∧
      ρ_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - x_star) : ℝ) : ℂ) =
        ((semicircleConvolutionDensity μ₀ hμ₀ hp1 p.2 : ℝ) : ℂ) := by
    have hmEq : m_plus ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - x_star) : ℝ) : ℂ) =
        semicircleSubordinationTransform μ₀ hμ₀ hp1 (p.2 : ℂ) := by
      dsimp only [m_plus, m0_tilde, semicircleSubordinationTransform, Function.comp_apply]
      rw [← hwRealEqSub p hp hp1]
    have hmMinusEq : m_minus ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - x_star) : ℝ) : ℂ) =
        conj (semicircleSubordinationTransform μ₀ hμ₀ hp1 (p.2 : ℂ)) := by
      dsimp only [m_minus]; simp only [Complex.conj_ofReal, hmEq]
    constructor
    · dsimp only [u_hol]; rw [hmEq, hmMinusEq, Complex.add_conj]
      push_cast; ring
    · dsimp only [ρ_hol, semicircleConvolutionDensity]; rw [hmEq, hmMinusEq, Complex.sub_conj]
      have hPiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hPiC]
      linear_combination -(semicircleSubordinationTransform μ₀ hμ₀ hp1 (p.2 : ℂ)).im * Complex.I_sq
  have hHHolEqReal (p : ℝ × ℝ) (hp : p ∈ Ω_H) (hp1 : 0 < p.1) :
      H_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - x_star) : ℝ) : ℂ) =
        ((L * ((semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi p.2) - y_star) : ℝ) : ℂ) := by
    let ν_p := semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1
    haveI : IsFiniteMeasure ν_p := isFiniteMeasure_semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1 hSupp
    -- Part 1: Spatial integral `-(∫ t in 0..1, L*(x - x_star) * ρ(τ, x_star + t(x - x_star))) = L*(ν_p(Ioi x) - ν_p(Ioi x_star))`!
    have hSpaceEq : -(∫ t in (0 : ℝ)..1,
        ((L * (p.2 - x_star) : ℝ) : ℂ) *
          ρ_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((t : ℂ) * ((L * (p.2 - x_star) : ℝ) : ℂ))) =
        ((L * (ν_p.real (Ioi p.2) - ν_p.real (Ioi x_star)) : ℝ) : ℂ) := by
      have hCon : ∀ t ∈ Icc (0 : ℝ) 1,
          ((L * (p.2 - x_star) : ℝ) : ℂ) *
            ρ_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((t : ℂ) * ((L * (p.2 - x_star) : ℝ) : ℂ)) =
          (((L * (p.2 - x_star)) * semicircleConvolutionDensity μ₀ hμ₀ hp1 (x_star + t * (p.2 - x_star)) : ℝ) : ℂ) := by
        intro t ht
        have hxIn : x_star + t * (p.2 - x_star) ∈ Ioo (x_star - r_z0 * L⁻¹) (x_star + r_z0 * L⁻¹) := by
          have hAbs : |p.2 - x_star| < r_z0 * L⁻¹ := abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
          have h1 : |t * (p.2 - x_star)| < r_z0 * L⁻¹ := by
            rw [abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hAbs
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
        have hArg : (t : ℂ) * ((L * (p.2 - x_star) : ℝ) : ℂ) =
            ((L * ((x_star + t * (p.2 - x_star)) - x_star) : ℝ) : ℂ) := by push_cast; ring
        rw [hArg, (huρRealEq (p.1, x_star + t * (p.2 - x_star)) ⟨hp.1, hxIn⟩ hp1).2]
        push_cast; rfl
      have hIntEq : (∫ t in (0 : ℝ)..1,
          ((L * (p.2 - x_star) : ℝ) : ℂ) *
            ρ_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((t : ℂ) * ((L * (p.2 - x_star) : ℝ) : ℂ))) =
          ((∫ t in (0 : ℝ)..1, (L * (p.2 - x_star)) *
            semicircleConvolutionDensity μ₀ hμ₀ hp1 (x_star + t * (p.2 - x_star)) : ℝ) : ℂ) := by
        have hIntR : IntervalIntegrable (fun t : ℝ => (L * (p.2 - x_star)) *
            semicircleConvolutionDensity μ₀ hμ₀ hp1 (x_star + t * (p.2 - x_star))) volume 0 1 :=
          (continuous_const.mul ((continuous_semicircleConvolutionDensity μ₀ hμ₀ hp1).comp
            (continuous_const.add (continuous_id.mul continuous_const)))).intervalIntegrable (μ := volume) 0 1
        change (∫ t in (0 : ℝ)..1,
            ((L * (p.2 - x_star) : ℝ) : ℂ) *
              ρ_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((t : ℂ) * ((L * (p.2 - x_star) : ℝ) : ℂ))) =
          Complex.ofRealCLM (∫ t in (0 : ℝ)..1, (L * (p.2 - x_star)) *
            semicircleConvolutionDensity μ₀ hμ₀ hp1 (x_star + t * (p.2 - x_star)))
        rw [← Complex.ofRealCLM.intervalIntegral_comp_comm hIntR]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        simpa only [Complex.ofRealCLM_apply] using hCon t ht
      rw [hIntEq, ← Complex.ofReal_neg]
      congr 1
      -- Change of variables `ξ = x_star + t * (p.2 - x_star)`:
      have hCov : (∫ t in (0 : ℝ)..1, (L * (p.2 - x_star)) *
          semicircleConvolutionDensity μ₀ hμ₀ hp1 (x_star + t * (p.2 - x_star))) =
          L * ∫ ξ in x_star..p.2, semicircleConvolutionDensity μ₀ hμ₀ hp1 ξ := by
        have h1 : (fun t : ℝ => (L * (p.2 - x_star)) *
            semicircleConvolutionDensity μ₀ hμ₀ hp1 (x_star + t * (p.2 - x_star))) =
            fun t : ℝ => L * ((p.2 - x_star) *
              semicircleConvolutionDensity μ₀ hμ₀ hp1 ((p.2 - x_star) * t + x_star)) := by
          funext t; ring_nf
        rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        congr 1
        by_cases hEqX : p.2 - x_star = 0
        · have hx : p.2 = x_star := by linarith
          rw [hx]; simp
        · have hSub := intervalIntegral.integral_comp_mul_add
            (f := semicircleConvolutionDensity μ₀ hμ₀ hp1) (a := (0 : ℝ)) (b := 1) hEqX x_star
          rw [mul_zero, zero_add, mul_one, show p.2 - x_star + x_star = p.2 by ring] at hSub
          rw [hSub, smul_eq_mul, mul_inv_cancel_left₀ hEqX]
      rw [hCov, ← mul_neg]
      congr 1
      -- Evaluate `-(∫ ξ in x_star..p.2, ρ_p ξ) = ν_p.real (Ioi p.2) - ν_p.real (Ioi x_star)`!
      have hTailDiff (a b : ℝ) (hab : a ≤ b) :
          ν_p.real (Ioi a) - ν_p.real (Ioi b) = ∫ ξ in a..b, semicircleConvolutionDensity μ₀ hμ₀ hp1 ξ := by
        have hUnion : Ioi a = Ioc a b ∪ Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
        have hDisj : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr fun ξ h1 h2 => not_lt_of_ge h1.2 h2
        have hAdd : ν_p.real (Ioi a) = ν_p.real (Ioc a b) + ν_p.real (Ioi b) := by
          rw [hUnion, measureReal_union hDisj measurableSet_Ioi]
        have hIoc : ν_p.real (Ioc a b) = ∫ ξ in a..b, semicircleConvolutionDensity μ₀ hμ₀ hp1 ξ := by
          rw [intervalIntegral.integral_of_le hab]
          dsimp only [ν_p, semicircleFreeConvolutionMeasure]
          rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
            ← integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun ξ => semicircleConvolutionDensity_nonneg μ₀ hμ₀ hp1 ξ)
              (continuous_semicircleConvolutionDensity μ₀ hμ₀ hp1).aestronglyMeasurable]
        linarith
      rcases le_total x_star p.2 with hle | hle
      · linarith [hTailDiff x_star p.2 hle]
      · rw [intervalIntegral.integral_symm]; linarith [hTailDiff p.2 x_star hle]
    -- Part 2: Time integral `-(∫ t in 0..1, L*(τ - τs) * (u ρ)(τs + t(τ - τs), x_star)) = L*(ν_p(Ioi x_star) - y_star)`!
    have hTimeEq : -(∫ t in (0 : ℝ)..1,
        ((L * (p.1 - τs) : ℝ) : ℂ) *
          (u_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0 *
           ρ_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0)) =
        ((L * (ν_p.real (Ioi x_star) - y_star) : ℝ) : ℂ) := by
      let f_t (s : ℝ) : ℝ :=
        if hs : 0 < s then
          -(semicircleSubordinationTransform μ₀ hμ₀ hs (x_star : ℂ)).re *
            semicircleConvolutionDensity μ₀ hμ₀ hs x_star
        else 0
      have hCon (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          -((L * (p.1 - τs) : ℝ) : ℂ) *
            (u_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0 *
             ρ_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0) =
          (((L * (p.1 - τs)) * f_t (τs + t * (p.1 - τs)) : ℝ) : ℂ) := by
        have hτIn : τs + t * (p.1 - τs) ∈ Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) := by
          have hAbs : |p.1 - τs| < r_t * L⁻¹ := abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
          have h1 : |t * (p.1 - τs)| < r_t * L⁻¹ := by
            rw [abs_mul, abs_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hAbs
          exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
        have hτP : 0 < τs + t * (p.1 - τs) := hτPosOfMem hτIn
        have hx0In : x_star ∈ Ioo (x_star - r_z0 * L⁻¹) (x_star + r_z0 * L⁻¹) :=
          ⟨by linarith [mul_pos hrz0Pos (inv_pos.mpr hLPos)],
           by linarith [mul_pos hrz0Pos (inv_pos.mpr hLPos)]⟩
        have hArg : (t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ) =
            ((L * ((τs + t * (p.1 - τs)) - τs) : ℝ) : ℂ) := by push_cast; ring
        have h0Arg : (0 : ℂ) = ((L * (x_star - x_star) : ℝ) : ℂ) := by simp
        rw [hArg, h0Arg]
        have ⟨hU, hR⟩ := huρRealEq (τs + t * (p.1 - τs), x_star) ⟨hτIn, hx0In⟩ hτP
        rw [hU, hR]
        dsimp only [f_t]; rw [dif_pos hτP]
        push_cast; ring
      have hIntEq : -(∫ t in (0 : ℝ)..1,
          ((L * (p.1 - τs) : ℝ) : ℂ) *
            (u_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0 *
             ρ_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0)) =
          ((∫ t in (0 : ℝ)..1, (L * (p.1 - τs)) * f_t (τs + t * (p.1 - τs)) : ℝ) : ℂ) := by
        have hContFt : ContinuousOn (fun t : ℝ => (L * (p.1 - τs)) * f_t (τs + t * (p.1 - τs))) (Icc 0 1) := by
          have hContC : ContinuousOn (fun t : ℝ =>
              (-((L * (p.1 - τs) : ℝ) : ℂ) *
                (u_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0 *
                 ρ_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0)).re) (Icc 0 1) := by
            intro t ht
            let s_val : ℂ := ((L * (p.1 - τs) : ℝ) : ℂ)
            have hsVal : s_val ∈ Metric.ball 0 r_s0 := hrtSub _ (hMapS hp.1)
            have hts : (t : ℂ) * s_val ∈ Metric.ball 0 r_s0 := by
              rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
              rw [Metric.mem_ball, dist_zero_right] at hsVal
              exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hsVal
            obtain ⟨δt, hδtPos, hδtSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hts)
            have hInR (r : ℂ) (hr : r ∈ Metric.ball (t : ℂ) (δt / (‖s_val‖ + 1))) : 0 + r * s_val ∈ Metric.ball 0 r_s0 := by
              rw [zero_add]; apply hδtSub
              rw [Metric.mem_ball, dist_eq_norm, ← sub_mul, norm_mul]
              have hr1 : ‖r - (t : ℂ)‖ < δt / (‖s_val‖ + 1) := by simpa only [Metric.mem_ball, dist_eq_norm] using hr
              calc ‖r - (t : ℂ)‖ * ‖s_val‖ ≤ ‖r - (t : ℂ)‖ * (‖s_val‖ + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
                _ < (δt / (‖s_val‖ + 1)) * (‖s_val‖ + 1) := by gcongr
                _ = δt := div_mul_cancel₀ δt (by positivity)
            have hInZ0 (r : ℂ) (_ : r ∈ Metric.ball (t : ℂ) (δt / (‖s_val‖ + 1))) : (0 : ℂ) + r * 0 ∈ Metric.ball 0 r_z0 := by
              simpa only [mul_zero, add_zero] using Metric.mem_ball_self hrz0Pos
            have hρD := hρHolRay 0 s_val 0 0 (t : ℂ) (div_pos hδtPos (by positivity)) hInR hInZ0
            have huD := ((hmPlusRay 0 s_val 0 0 (t : ℂ) (div_pos hδtPos (by positivity)) hInR hInZ0).add
              (hmMinusRay 0 s_val 0 0 (t : ℂ) (div_pos hδtPos (by positivity)) hInR hInZ0)).const_mul (1 / 2 : ℂ)
            have hC : ContinuousAt (fun r : ℝ =>
                (-s_val * (u_hol ((r : ℂ) * s_val) 0 * ρ_hol ((r : ℂ) * s_val) 0)).re) t := by
              have h0 : ContinuousAt (fun r : ℝ =>
                  (-s_val * ((1 / 2 : ℂ) * (m_plus (0 + (r : ℂ) * s_val) (0 + (r : ℂ) * 0) +
                    m_minus (0 + (r : ℂ) * s_val) (0 + (r : ℂ) * 0)) *
                    ρ_hol (0 + (r : ℂ) * s_val) (0 + (r : ℂ) * 0))).re) t :=
                Complex.continuous_re.continuousAt.comp
                  (continuousAt_const.mul ((huD.comp_ofReal.continuousAt).mul (hρD.comp_ofReal.continuousAt)))
              exact h0.congr (Eventually.of_forall fun r => by dsimp only [u_hol]; simp)
            exact hC.continuousWithinAt
          exact hContC.congr fun t ht => by
            have h1 := congrArg Complex.re (hCon t ht)
            simpa only [Complex.ofReal_re] using h1.symm
        change -(∫ t in (0 : ℝ)..1,
            ((L * (p.1 - τs) : ℝ) : ℂ) *
              (u_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0 *
                ρ_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0)) =
          Complex.ofRealCLM (∫ t in (0 : ℝ)..1, (L * (p.1 - τs)) * f_t (τs + t * (p.1 - τs)))
        rw [← intervalIntegral.integral_neg,
          ← Complex.ofRealCLM.intervalIntegral_comp_comm (hContFt.intervalIntegrable_of_Icc zero_le_one)]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        simpa only [Complex.ofRealCLM_apply, neg_mul] using hCon t ht
      rw [hIntEq]
      congr 1
      have hCov : (∫ t in (0 : ℝ)..1, (L * (p.1 - τs)) * f_t (τs + t * (p.1 - τs))) =
          L * ∫ s in τs..p.1, f_t s := by
        have h1 : (fun t : ℝ => (L * (p.1 - τs)) * f_t (τs + t * (p.1 - τs))) =
            fun t : ℝ => L * ((p.1 - τs) * f_t ((p.1 - τs) * t + τs)) := by funext t; ring_nf
        rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        congr 1
        by_cases hEqT : p.1 - τs = 0
        · have ht : p.1 = τs := by linarith
          rw [ht]; simp
        · have hSub := intervalIntegral.integral_comp_mul_add
            (f := f_t) (a := (0 : ℝ)) (b := 1) hEqT τs
          rw [mul_zero, zero_add, mul_one, show p.1 - τs + τs = p.1 by ring] at hSub
          rw [hSub, smul_eq_mul, mul_inv_cancel_left₀ hEqT]
      rw [hCov]
      congr 1
      rcases le_total τs p.1 with hle | hle
      · exact (semicircleFreeConvolution_tail_sub_eq_integral μ₀ hμ₀ hSupp hτsPos hle x_star).symm
      · rw [intervalIntegral.integral_symm]
        have hEq := semicircleFreeConvolution_tail_sub_eq_integral μ₀ hμ₀ hSupp hp1 hle x_star
        dsimp only [y_star, ν_p, f_t] at hEq ⊢
        linarith
    dsimp only [H_hol]
    rw [show -(∫ t in (0 : ℝ)..1, ((L * (p.2 - x_star) : ℝ) : ℂ) *
        ρ_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((t : ℂ) * ((L * (p.2 - x_star) : ℝ) : ℂ))) -
        (∫ t in (0 : ℝ)..1, ((L * (p.1 - τs) : ℝ) : ℂ) *
          (u_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0 *
           ρ_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0)) =
        -(∫ t in (0 : ℝ)..1, ((L * (p.2 - x_star) : ℝ) : ℂ) *
          ρ_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((t : ℂ) * ((L * (p.2 - x_star) : ℝ) : ℂ))) +
        -(∫ t in (0 : ℝ)..1, ((L * (p.1 - τs) : ℝ) : ℂ) *
          (u_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0 *
           ρ_hol ((t : ℂ) * ((L * (p.1 - τs) : ℝ) : ℂ)) 0)) by ring]
    rw [hSpaceEq, hTimeEq]
    push_cast; ring
  -- Reality of `S_hol (s : ℝ) (v : ℝ)` and definition of `S : ℝ × ℝ → ℝ`!
  have hHHolConj (s z : ℂ) (hs : s ∈ Metric.ball 0 r_s0) (hz : z ∈ Metric.ball 0 r_z0) :
      H_hol (conj s) (conj z) = conj (H_hol s z) := by
    have hρC (a b : ℂ) : ρ_hol (conj a) (conj b) = conj (ρ_hol a b) := by
      dsimp only [ρ_hol, m_minus]; simp only [Complex.conj_conj, map_mul, map_inv₀, map_neg,
        Complex.conj_ofReal, Complex.conj_I, map_sub]; ring
    have huC (a b : ℂ) : u_hol (conj a) (conj b) = conj (u_hol a b) := by
      dsimp only [u_hol, m_minus]; simp only [Complex.conj_conj, map_mul, map_add,
        map_div₀, map_one, map_ofNat]; ring
    have hInt1 : IntervalIntegrable (fun t : ℝ => z * ρ_hol s ((t : ℂ) * z)) volume 0 1 := by
      have hCont : ContinuousOn (fun t : ℝ => z * ρ_hol s ((t : ℂ) * z)) (Icc 0 1) := by
        intro t ht
        have htz : (t : ℂ) * z ∈ Metric.ball 0 r_z0 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          rw [Metric.mem_ball, dist_zero_right] at hz
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hz
        obtain ⟨δt, hδtPos, hδtSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds htz)
        have hD := hρHolRay s 0 0 z (t : ℂ) (div_pos hδtPos (by positivity : (0 : ℝ) < ‖z‖ + 1))
          (fun _ _ => by simpa only [mul_zero, add_zero] using hs)
          (fun r hr => by
            rw [zero_add]; apply hδtSub
            rw [Metric.mem_ball, dist_eq_norm, ← sub_mul, norm_mul]
            have hr1 : ‖r - (t : ℂ)‖ < δt / (‖z‖ + 1) := by simpa only [Metric.mem_ball, dist_eq_norm] using hr
            calc ‖r - (t : ℂ)‖ * ‖z‖ ≤ ‖r - (t : ℂ)‖ * (‖z‖ + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
              _ < (δt / (‖z‖ + 1)) * (‖z‖ + 1) := by gcongr
              _ = δt := div_mul_cancel₀ δt (by positivity))
        have hC : ContinuousAt (fun r : ℝ => z * ρ_hol s ((r : ℂ) * z)) t :=
          ((continuousAt_const : ContinuousAt (fun _ : ℝ => z) t).mul hD.comp_ofReal.continuousAt).congr
            (Eventually.of_forall fun r => by simp)
        exact hC.continuousWithinAt
      exact hCont.intervalIntegrable_of_Icc zero_le_one
    have hInt2 : IntervalIntegrable (fun t : ℝ => s * (u_hol ((t : ℂ) * s) 0 * ρ_hol ((t : ℂ) * s) 0)) volume 0 1 := by
      have hCont : ContinuousOn (fun t : ℝ => s * (u_hol ((t : ℂ) * s) 0 * ρ_hol ((t : ℂ) * s) 0)) (Icc 0 1) := by
        intro t ht
        have hts : (t : ℂ) * s ∈ Metric.ball 0 r_s0 := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          rw [Metric.mem_ball, dist_zero_right] at hs
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hs
        obtain ⟨δt, hδtPos, hδtSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hts)
        have hInR (r : ℂ) (hr : r ∈ Metric.ball (t : ℂ) (δt / (‖s‖ + 1))) : 0 + r * s ∈ Metric.ball 0 r_s0 := by
          rw [zero_add]; apply hδtSub
          rw [Metric.mem_ball, dist_eq_norm, ← sub_mul, norm_mul]
          have hr1 : ‖r - (t : ℂ)‖ < δt / (‖s‖ + 1) := by simpa only [Metric.mem_ball, dist_eq_norm] using hr
          calc ‖r - (t : ℂ)‖ * ‖s‖ ≤ ‖r - (t : ℂ)‖ * (‖s‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
            _ < (δt / (‖s‖ + 1)) * (‖s‖ + 1) := by gcongr
            _ = δt := div_mul_cancel₀ δt (by positivity)
        have hInZ0 (r : ℂ) (_ : r ∈ Metric.ball (t : ℂ) (δt / (‖s‖ + 1))) : (0 : ℂ) + r * 0 ∈ Metric.ball 0 r_z0 := by
          simpa only [mul_zero, add_zero] using Metric.mem_ball_self hrz0Pos
        have hρD := hρHolRay 0 s 0 0 (t : ℂ) (div_pos hδtPos (by positivity)) hInR hInZ0
        have huD := ((hmPlusRay 0 s 0 0 (t : ℂ) (div_pos hδtPos (by positivity)) hInR hInZ0).add
          (hmMinusRay 0 s 0 0 (t : ℂ) (div_pos hδtPos (by positivity)) hInR hInZ0)).const_mul (1 / 2 : ℂ)
        have hC : ContinuousAt (fun r : ℝ => s * (u_hol ((r : ℂ) * s) 0 * ρ_hol ((r : ℂ) * s) 0)) t :=
          ((continuousAt_const : ContinuousAt (fun _ : ℝ => s) t).mul
            ((huD.comp_ofReal.continuousAt).mul (hρD.comp_ofReal.continuousAt))).congr
            (Eventually.of_forall fun r => by dsimp only [u_hol]; simp)
        exact hC.continuousWithinAt
      exact hCont.intervalIntegrable_of_Icc zero_le_one
    have hC1 : (∫ t in (0 : ℝ)..1, conj z * ρ_hol (conj s) ((t : ℂ) * conj z)) =
        conj (∫ t in (0 : ℝ)..1, z * ρ_hol s ((t : ℂ) * z)) := by
      have hFun : (fun t : ℝ => conj z * ρ_hol (conj s) ((t : ℂ) * conj z)) =
          fun t : ℝ => Complex.conjCLE (z * ρ_hol s ((t : ℂ) * z)) := by
        funext t
        change conj z * ρ_hol (conj s) ((t : ℂ) * conj z) = conj (z * ρ_hol s ((t : ℂ) * z))
        rw [map_mul, ← hρC, map_mul, Complex.conj_ofReal]
      rw [hFun]
      exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hInt1
    have hC2 : (∫ t in (0 : ℝ)..1, conj s * (u_hol ((t : ℂ) * conj s) 0 * ρ_hol ((t : ℂ) * conj s) 0)) =
        conj (∫ t in (0 : ℝ)..1, s * (u_hol ((t : ℂ) * s) 0 * ρ_hol ((t : ℂ) * s) 0)) := by
      have hFun : (fun t : ℝ => conj s * (u_hol ((t : ℂ) * conj s) 0 * ρ_hol ((t : ℂ) * conj s) 0)) =
          fun t : ℝ => Complex.conjCLE (s * (u_hol ((t : ℂ) * s) 0 * ρ_hol ((t : ℂ) * s) 0)) := by
        funext t
        change conj s * (u_hol ((t : ℂ) * conj s) 0 * ρ_hol ((t : ℂ) * conj s) 0) =
          conj (s * (u_hol ((t : ℂ) * s) 0 * ρ_hol ((t : ℂ) * s) 0))
        rw [map_mul, map_mul, ← huC, ← hρC, map_mul, Complex.conj_ofReal, map_zero]
      rw [hFun]
      exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hInt2
    dsimp only [H_hol]; rw [hC1, hC2, map_sub, map_neg]
  have hSHolReal (s v : ℝ) (hs : (s : ℂ) ∈ Metric.ball 0 r_t) (hv : (v : ℂ) ∈ Metric.ball 0 r_y) :
      (S_hol (s : ℂ) (v : ℂ)).im = 0 := by
    have ⟨hIn, hEq⟩ := hSHolSpec (s : ℂ) (v : ℂ) hs hv
    have hInConj : conj (S_hol (s : ℂ) (v : ℂ)) ∈ Metric.ball 0 r_z0 :=
      hConjBall (Metric.ball_subset_ball (by linarith) hIn)
    have hEqC : H_hol (s : ℂ) (conj (S_hol (s : ℂ) (v : ℂ))) = (v : ℂ) := by
      have h1 := hHHolConj (s : ℂ) (S_hol (s : ℂ) (v : ℂ)) (hrtSub _ hs)
        (Metric.ball_subset_ball (by linarith) hIn)
      rw [Complex.conj_ofReal, hEq, Complex.conj_ofReal] at h1
      exact h1
    have hSame := hSHolUniq (s : ℂ) (v : ℂ) (conj (S_hol (s : ℂ) (v : ℂ))) hs hv hInConj hEqC
    have hIm := congrArg Complex.im hSame
    simp only [Complex.conj_im] at hIm
    linarith
  -- Define `S : ℝ × ℝ → ℝ`!
  let S (p : ℝ × ℝ) : ℝ :=
    x_star + L⁻¹ * (S_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - y_star) : ℝ) : ℂ)).re
  have hS0 : S (τs, y_star) = x_star := by simp [S, hSHol00]
  have hSMaps (p : ℝ × ℝ) (hp : p ∈ Ω_S) : (p.1, S p) ∈ Ω_H := by
    refine ⟨hp.1, ?_⟩
    have ⟨hIn, _⟩ := hSHolSpec _ _ (hMapS hp.1) (hMapV hp.2)
    have hAbs : |(S_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - y_star) : ℝ) : ℂ)).re| < r_z0 := by
      have h1 := Complex.abs_re_le_norm (S_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - y_star) : ℝ) : ℂ))
      have h2 : ‖S_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - y_star) : ℝ) : ℂ)‖ < 3 * r_z0 / 4 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hIn
      linarith
    have hAbsS : |S p - x_star| < r_z0 * L⁻¹ := by
      dsimp only [S]; rw [add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hLPos), mul_comm]
      exact mul_lt_mul_of_pos_right hAbs (inv_pos.mpr hLPos)
    exact ⟨by linarith [(abs_lt.mp hAbsS).1], by linarith [(abs_lt.mp hAbsS).2]⟩
  have hSTail (p : ℝ × ℝ) (hp : p ∈ Ω_S) (hp1 : 0 < p.1) :
      (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi (S p)) = p.2 := by
    have hs := hMapS hp.1
    have hv := hMapV hp.2
    have hIm0 := hSHolReal (L * (p.1 - τs)) (L * (p.2 - y_star)) hs hv
    have hArg : ((L * (S p - x_star) : ℝ) : ℂ) =
        S_hol ((L * (p.1 - τs) : ℝ) : ℂ) ((L * (p.2 - y_star) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.ofReal_re, S, add_sub_cancel_left]; field_simp [hLPos.ne']
      · simp only [Complex.ofReal_im, hIm0]
    have hH := hHHolEqReal (p.1, S p) (hSMaps p hp) hp1
    rw [hArg, (hSHolSpec _ _ hs hv).2] at hH
    have hRe := congrArg Complex.re hH
    simp only [Complex.ofReal_re] at hRe
    have hSub : p.2 - y_star = (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi (S p)) - y_star :=
      mul_left_cancel₀ hLPos.ne' hRe
    linarith
  -- Step 7: Margin lower bounds `4 * r_y * L⁻¹ ≤ y_star` and `4 * r_y * L⁻¹ ≤ 1 - y_star`!
  have hMargin : 4 * r_y * L⁻¹ ≤ y_star ∧ 4 * r_y * L⁻¹ ≤ 1 - y_star := by
    let ν_s := semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsPos
    haveI : IsFiniteMeasure ν_s := isFiniteMeasure_semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsPos hSupp
    have hνUniv : ν_s.real univ = 1 := by
      rw [measureReal_def, semicircleFreeConvolutionMeasure_univ μ₀ hμ₀ hτsPos hSupp, measure_univ,
        ENNReal.toReal_one]
    have hDensGe (x : ℝ) (hx : x ∈ Icc (x_star - r_z0 * L⁻¹ / 2) (x_star + r_z0 * L⁻¹ / 2)) :
        7 / 8 * ρs ≤ semicircleConvolutionDensity μ₀ hμ₀ hτsPos x := by
      have hxIn : x ∈ Ioo (x_star - r_z0 * L⁻¹) (x_star + r_z0 * L⁻¹) :=
        ⟨by linarith [hx.1, mul_pos hrz0Pos (inv_pos.mpr hLPos)],
         by linarith [hx.2, mul_pos hrz0Pos (inv_pos.mpr hLPos)]⟩
      have hτIn : τs ∈ Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) :=
        ⟨by linarith [mul_pos hrtPos (inv_pos.mpr hLPos)],
         by linarith [mul_pos hrtPos (inv_pos.mpr hLPos)]⟩
      have hEq := (huρRealEq (τs, x) ⟨hτIn, hxIn⟩ hτsPos).2
      have hSub := hρHolSub ((L * (τs - τs) : ℝ) : ℂ) ((L * (x - x_star) : ℝ) : ℂ)
        (hrtSub _ (hMapS hτIn)) (hMapZ hxIn)
      rw [hEq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hSub
      linarith [(abs_le.mp hSub).1]
    have hStepMass (a b : ℝ) (hab : a ≤ b)
        (hSub : Icc a b ⊆ Icc (x_star - r_z0 * L⁻¹ / 2) (x_star + r_z0 * L⁻¹ / 2)) :
        7 / 8 * ρs * (b - a) ≤ ν_s.real (Ioi a) - ν_s.real (Ioi b) := by
      have hUnion : Ioi a = Ioc a b ∪ Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
      have hDisj : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr fun ξ h1 h2 => not_lt_of_ge h1.2 h2
      have hAdd : ν_s.real (Ioi a) = ν_s.real (Ioc a b) + ν_s.real (Ioi b) := by
        rw [hUnion, measureReal_union hDisj measurableSet_Ioi]
      have hIoc : ν_s.real (Ioc a b) = ∫ ξ in a..b, semicircleConvolutionDensity μ₀ hμ₀ hτsPos ξ := by
        rw [intervalIntegral.integral_of_le hab]
        dsimp only [ν_s, semicircleFreeConvolutionMeasure]
        rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
          ← integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun ξ => semicircleConvolutionDensity_nonneg μ₀ hμ₀ hτsPos ξ)
            (continuous_semicircleConvolutionDensity μ₀ hμ₀ hτsPos).aestronglyMeasurable]
      have hMono := intervalIntegral.integral_mono_on (μ := volume) hab
        (continuous_const.intervalIntegrable (μ := volume) a b)
        ((continuous_semicircleConvolutionDensity μ₀ hμ₀ hτsPos).intervalIntegrable (μ := volume) a b)
        (fun ξ hξ => hDensGe ξ (hSub hξ))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hMono
      linarith
    have hHalfPos : 0 < r_z0 * L⁻¹ / 2 := by positivity
    have hLow : 4 * r_y * L⁻¹ ≤ 7 / 8 * ρs * (r_z0 * L⁻¹ / 2) := by
      have hry2 : r_y ≤ B⁻¹ * r_z0 / 32 := min_le_right _ _
      calc 4 * r_y * L⁻¹ ≤ 4 * (B⁻¹ * r_z0 / 32) * L⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hry2 (by norm_num)) (inv_nonneg.mpr hLPos.le)
        _ = (1 / 8) * B⁻¹ * r_z0 * L⁻¹ := by ring
        _ ≤ (7 / 16) * ρs * r_z0 * L⁻¹ := by nlinarith [hρLo, mul_pos hrz0Pos (inv_pos.mpr hLPos)]
        _ = 7 / 8 * ρs * (r_z0 * L⁻¹ / 2) := by ring
    constructor
    · have h1 := hStepMass x_star (x_star + r_z0 * L⁻¹ / 2) (by linarith)
        (fun ξ hξ => ⟨by linarith [hξ.1], hξ.2⟩)
      have hNN : 0 ≤ ν_s.real (Ioi (x_star + r_z0 * L⁻¹ / 2)) := measureReal_nonneg
      dsimp only [y_star, ν_s] at h1 hNN ⊢
      linarith
    · have h1 := hStepMass (x_star - r_z0 * L⁻¹ / 2) x_star (by linarith)
        (fun ξ hξ => ⟨hξ.1, by linarith [hξ.2]⟩)
      have hLe1 : ν_s.real (Ioi (x_star - r_z0 * L⁻¹ / 2)) ≤ 1 := by
        rw [← hνUniv]; exact measureReal_mono (subset_univ _)
      dsimp only [y_star, ν_s] at h1 hLe1 ⊢
      linarith
  -- Step 8: `ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S` + `SatisfiesInverseHeightEquation S p` + exact velocity/slope bounds!
  -- 8A. `ContDiffOn ℝ (⊤ : ℕ∞) w_real Ω_H` via `ContDiffAt.to_localInverse` on `Φ_R(τ, w) = (τ, w - τ m₀(w))`!
  have hwRealContDiff : ContDiffOn ℝ (⊤ : ℕ∞) w_real Ω_H := by
    let Φ_R (q : ℝ × ℂ) : ℝ × ℂ := (q.1, q.2 - (q.1 : ℂ) * stieltjesTransform μ₀ q.2)
    have hm0Open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hm0Hol : DifferentiableOn ℂ (stieltjesTransform μ₀) {z : ℂ | 0 < z.im} := fun z hz => by
      have h := hasDerivAt_stieltjesPowerIntegral μ₀ 0 hz
      change HasDerivAt (stieltjesTransform μ₀) _ _ at h
      exact h.differentiableAt.differentiableWithinAt
    intro p₀ hp₀
    have hw₀Ball := (hwRealSpec p₀ hp₀).1
    have hw₀Im : 0 < (w_real p₀).im := (hm0Ball _ hw₀Ball).1
    have hm0CD : ContDiffAt ℝ (⊤ : ℕ∞) (stieltjesTransform μ₀) (w_real p₀) :=
      (((hm0Hol.analyticAt (hm0Open.mem_nhds hw₀Im)).contDiffAt).restrict_scalars ℝ).of_le le_top
    have hΦCD : ContDiffAt ℝ (⊤ : ℕ∞) Φ_R (p₀.1, w_real p₀) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.sub
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp (p₀.1, w_real p₀) contDiffAt_fst).mul
          (hm0CD.comp (p₀.1, w_real p₀) contDiffAt_snd)))
    let a₀ : ℂ := 1 - (p₀.1 : ℂ) * deriv (stieltjesTransform μ₀) (w_real p₀)
    let b₀ : ℂ := -stieltjesTransform μ₀ (w_real p₀)
    have ha₀Ne : a₀ ≠ 0 := by
      intro h0
      have hτBound : p₀.1 ≤ 3 / 2 * τs := by
        have h1 : p₀.1 < τs + r_t * L⁻¹ := hp₀.1.2
        have h2 : r_t * L⁻¹ ≤ (c₀ / 2) * L⁻¹ := mul_le_mul_of_nonneg_right hrtLeHalfC (inv_nonneg.mpr hLPos.le)
        dsimp only [τs] at h1 ⊢; linarith
      have hNorm : ‖(p₀.1 : ℂ) * deriv (stieltjesTransform μ₀) (w_real p₀)‖ ≤ 3 / 8 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hτPosOfMem hp₀.1).le]
        calc p₀.1 * ‖deriv (stieltjesTransform μ₀) (w_real p₀)‖
            ≤ (3 / 2 * τs) * ‖deriv (stieltjesTransform μ₀) (w_real p₀)‖ :=
              mul_le_mul_of_nonneg_right hτBound (norm_nonneg _)
          _ = 3 / 2 * (τs * ‖deriv (stieltjesTransform μ₀) (w_real p₀)‖) := by ring
          _ ≤ 3 / 2 * (1 / 4) := by gcongr; exact (hm0Ball _ hw₀Ball).2
          _ = 3 / 8 := by norm_num
      have hEq1 : (p₀.1 : ℂ) * deriv (stieltjesTransform μ₀) (w_real p₀) = 1 := sub_eq_zero.mp h0 |>.symm
      rw [hEq1, norm_one] at hNorm; norm_num at hNorm
    let L_lin : (ℝ × ℂ) ≃ₗ[ℝ] (ℝ × ℂ) :=
      { toFun := fun v => (v.1, (v.1 : ℂ) * b₀ + a₀ * v.2)
        invFun := fun v => (v.1, a₀⁻¹ * (v.2 - (v.1 : ℂ) * b₀))
        map_add' := fun x y => Prod.ext rfl (by simp; ring)
        map_smul' := fun r x => Prod.ext rfl (by dsimp only; simp [Complex.real_smul]; ring)
        left_inv := fun v => Prod.ext rfl (by dsimp only; field_simp [ha₀Ne]; ring)
        right_inv := fun v => Prod.ext rfl (by dsimp only; field_simp [ha₀Ne]; ring) }
    let L_clm : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := L_lin.toContinuousLinearEquiv
    have hΦFDeriv : HasFDerivAt Φ_R (L_clm : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (p₀.1, w_real p₀) := by
      have hmD : HasDerivAt (stieltjesTransform μ₀) (deriv (stieltjesTransform μ₀) (w_real p₀)) (w_real p₀) :=
        (hm0Hol.differentiableAt (hm0Open.mem_nhds hw₀Im)).hasDerivAt
      have hmFD := (hmD.hasFDerivAt.restrictScalars ℝ).comp (p₀.1, w_real p₀)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := (p₀.1, w_real p₀)))
      have hτFD := Complex.ofRealCLM.hasFDerivAt.comp (p₀.1, w_real p₀)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := (p₀.1, w_real p₀)))
      have hAll := hasFDerivAt_fst.prodMk (hasFDerivAt_snd.sub (hτFD.mul hmFD))
      convert hAll using 1
      · rfl
      · apply ContinuousLinearMap.ext
        rintro ⟨dt, dw⟩
        apply Prod.ext
        · simp [L_clm, L_lin]
        · simp [L_clm, L_lin, a₀, b₀, ContinuousLinearMap.toSpanSingleton_apply]; ring
    let f_inv : ℝ × ℂ → ℝ × ℂ := hΦCD.localInverse hΦFDeriv (by simp)
    have hInvCD : ContDiffAt ℝ (⊤ : ℕ∞) f_inv (Φ_R (p₀.1, w_real p₀)) :=
      hΦCD.to_localInverse hΦFDeriv (by simp)
    have hΦVal : Φ_R (p₀.1, w_real p₀) = (p₀.1, (p₀.2 : ℂ)) := by
      ext; rfl; exact (hwRealSpec p₀ hp₀).2
    rw [hΦVal] at hInvCD
    have hEvRight : ∀ᶠ q in 𝓝 (p₀.1, (p₀.2 : ℂ)), Φ_R (f_inv q) = q := by
      have h1 := (hΦCD.hasStrictFDerivAt' hΦFDeriv (by simp)).eventually_right_inverse
      rwa [hΦVal] at h1
    have hInvCont : ContinuousAt f_inv (p₀.1, (p₀.2 : ℂ)) := by
      have h1 := (hΦCD.hasStrictFDerivAt' hΦFDeriv (by simp)).localInverse_continuousAt
      rwa [hΦVal] at h1
    have hInvAt0 : f_inv (p₀.1, (p₀.2 : ℂ)) = (p₀.1, w_real p₀) := by
      have h1 := hΦCD.localInverse_apply_image hΦFDeriv (by simp)
      change f_inv (Φ_R (p₀.1, w_real p₀)) = (p₀.1, w_real p₀) at h1
      rwa [hΦVal] at h1
    -- Show `w_real p = (f_inv (p.1, (p.2 : ℂ))).2` on a neighborhood of `p₀` by `hwHolUniq`!
    have hMapCont : ContinuousAt (fun p : ℝ × ℝ => (p.1, (p.2 : ℂ))) p₀ :=
      continuousAt_fst.prodMk (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd)
    have hPullRight : ∀ᶠ p in 𝓝 p₀,
        Φ_R (f_inv (p.1, (p.2 : ℂ))) = (p.1, (p.2 : ℂ)) :=
      hMapCont.eventually hEvRight
    have hW0Scale : (L : ℂ) * (w_real p₀ - (x_star : ℂ)) ∈ Metric.ball w_tilde_s r_w := by
      have hEq : (L : ℂ) * (w_real p₀ - (x_star : ℂ)) =
          w_hol ((L * (p₀.1 - τs) : ℝ) : ℂ) ((L * (p₀.2 - x_star) : ℝ) : ℂ) := by
        dsimp only [w_real]; push_cast; field_simp [hLC]; ring
      rw [hEq]
      exact Metric.ball_subset_ball (by linarith) (hwHolSpec _ _ (hrtSub _ (hMapS hp₀.1)) (hMapZ hp₀.2)).1
    have hPullBall : ∀ᶠ p in 𝓝 p₀,
        (L : ℂ) * ((f_inv (p.1, (p.2 : ℂ))).2 - (x_star : ℂ)) ∈
          Metric.ball w_tilde_s r_w := by
      have hCompCont : ContinuousAt (fun p : ℝ × ℝ => f_inv (p.1, (p.2 : ℂ))) p₀ :=
        ContinuousAt.comp (g := f_inv) (f := fun p : ℝ × ℝ => (p.1, (p.2 : ℂ))) hInvCont hMapCont
      have hC : ContinuousAt (fun p : ℝ × ℝ =>
          (L : ℂ) * ((f_inv (p.1, (p.2 : ℂ))).2 - (x_star : ℂ))) p₀ :=
        continuousAt_const.mul ((continuousAt_snd.comp hCompCont).sub continuousAt_const)
      have hMem : (L : ℂ) * ((f_inv (p₀.1, (p₀.2 : ℂ))).2 - (x_star : ℂ)) ∈
          Metric.ball w_tilde_s r_w := by
        rw [hInvAt0]
        exact hW0Scale
      exact hC.eventually (Metric.isOpen_ball.mem_nhds hMem)
    have hEqLocal : w_real =ᶠ[𝓝 p₀]
        (fun p : ℝ × ℝ => (f_inv (p.1, (p.2 : ℂ))).2) := by
      filter_upwards [hΩHOpen.mem_nhds hp₀, hPullRight, hPullBall] with p hp hR hB'
      have h1 : (f_inv (p.1, (p.2 : ℂ))).1 = p.1 := by simpa only [Φ_R] using congrArg Prod.fst hR
      have h2 : (f_inv (p.1, (p.2 : ℂ))).2 -
          (p.1 : ℂ) * stieltjesTransform μ₀ (f_inv (p.1, (p.2 : ℂ))).2 = (p.2 : ℂ) := by
        have hSnd : (f_inv (p.1, (p.2 : ℂ))).2 -
            ((f_inv (p.1, (p.2 : ℂ))).1 : ℂ) * stieltjesTransform μ₀ (f_inv (p.1, (p.2 : ℂ))).2 = (p.2 : ℂ) := by
          simpa only [Φ_R] using congrArg Prod.snd hR
        rwa [h1] at hSnd
      let wt := (L : ℂ) * ((f_inv (p.1, (p.2 : ℂ))).2 - (x_star : ℂ))
      have hwtEq : Φ_s ((L * (p.1 - τs) : ℝ) : ℂ) wt = ((L * (p.2 - x_star) : ℝ) : ℂ) := by
        dsimp only [Φ_s, m0_tilde, wt]
        have hArg : (x_star : ℂ) + ((L⁻¹ : ℝ) : ℂ) *
            ((L : ℂ) * ((f_inv (p.1, (p.2 : ℂ))).2 - (x_star : ℂ))) =
            (f_inv (p.1, (p.2 : ℂ))).2 := by
          push_cast; field_simp [hLC]; ring
        have hτSc : ((c₀ : ℂ) + ((L * (p.1 - τs) : ℝ) : ℂ)) = (L : ℂ) * (p.1 : ℂ) := by
          dsimp only [τs]; push_cast; field_simp [hLC]; ring
        rw [hArg, hτSc]; push_cast; linear_combination (L : ℂ) * h2
      have hUniq := hwHolUniq _ _ wt (hrtSub _ (hMapS hp.1)) (hMapZ hp.2) hB' hwtEq
      dsimp only [w_real]; rw [← hUniq]; dsimp only [wt]
      push_cast; field_simp [hLC]; ring
    have hCompCD : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => (f_inv (p.1, (p.2 : ℂ))).2) p₀ :=
      contDiffAt_snd.comp _ (hInvCD.comp p₀
        (contDiffAt_fst.prodMk (Complex.ofRealCLM.contDiff.contDiffAt.comp _ contDiffAt_snd)))
    exact (hCompCD.congr_of_eventuallyEq hEqLocal).contDiffWithinAt
  -- 8B. `u_real, ρ_real` are `C^∞` on `Ω_H`, hence `H_real` has `C^∞` Fréchet derivative, hence `C^∞`!
  let u_real (p : ℝ × ℝ) : ℝ := (stieltjesTransform μ₀ (w_real p)).re
  let ρ_real (p : ℝ × ℝ) : ℝ := (stieltjesTransform μ₀ (w_real p)).im / Real.pi
  have huρRealMatch (p : ℝ × ℝ) (hp : p ∈ Ω_H) (hp1 : 0 < p.1) :
      u_real p = (semicircleSubordinationTransform μ₀ hμ₀ hp1 (p.2 : ℂ)).re ∧
      ρ_real p = semicircleConvolutionDensity μ₀ hμ₀ hp1 p.2 := by
    have hW := hwRealEqSub p hp hp1
    exact ⟨by dsimp only [u_real, semicircleSubordinationTransform, Function.comp_apply]; rw [hW],
           by dsimp only [ρ_real, semicircleConvolutionDensity, semicircleSubordinationTransform, Function.comp_apply]; rw [hW]⟩
  have huρContDiff : ContDiffOn ℝ (⊤ : ℕ∞) u_real Ω_H ∧ ContDiffOn ℝ (⊤ : ℕ∞) ρ_real Ω_H := by
    have hm0Open : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hm0Hol : DifferentiableOn ℂ (stieltjesTransform μ₀) {z : ℂ | 0 < z.im} := fun z hz => by
      have h := hasDerivAt_stieltjesPowerIntegral μ₀ 0 hz
      change HasDerivAt (stieltjesTransform μ₀) _ _ at h
      exact h.differentiableAt.differentiableWithinAt
    have hmComp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => stieltjesTransform μ₀ (w_real p)) Ω_H := fun p hp =>
      (((((hm0Hol.analyticAt (hm0Open.mem_nhds (hm0Ball _ (hwRealSpec p hp).1).1)).contDiffAt).restrict_scalars ℝ).of_le le_top).comp p
        (hwRealContDiff.contDiffAt (hΩHOpen.mem_nhds hp))).contDiffWithinAt
    exact ⟨Complex.reCLM.contDiff.comp_contDiffOn hmComp,
      (Complex.imCLM.contDiff.comp_contDiffOn hmComp).div_const Real.pi⟩
  let H_real (p : ℝ × ℝ) : ℝ :=
    if hp1 : 0 < p.1 then (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi p.2) else 0
  have hHFDeriv (p₀ : ℝ × ℝ) (hp₀ : p₀ ∈ Ω_H) :
      HasFDerivAt H_real
        ((-u_real p₀ * ρ_real p₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (-ρ_real p₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have huρCont : ContinuousAt (fun p : ℝ × ℝ => u_real p * ρ_real p) p₀ :=
      (huρContDiff.1.continuousOn.continuousAt (hΩHOpen.mem_nhds hp₀)).mul
        (huρContDiff.2.continuousOn.continuousAt (hΩHOpen.mem_nhds hp₀))
    have hρCont : ContinuousAt ρ_real p₀ :=
      huρContDiff.2.continuousOn.continuousAt (hΩHOpen.mem_nhds hp₀)
    obtain ⟨r₁, hr₁Pos, hr₁Sub⟩ := Metric.mem_nhds_iff.mp (hΩHOpen.mem_nhds hp₀)
    obtain ⟨r₂, hr₂Pos, hr₂⟩ := Metric.continuousAt_iff.mp huρCont (c / 2) (half_pos hc)
    obtain ⟨r₃, hr₃Pos, hr₃⟩ := Metric.continuousAt_iff.mp hρCont (c / 2) (half_pos hc)
    let r : ℝ := min r₁ (min r₂ r₃)
    have hrPos : 0 < r := lt_min hr₁Pos (lt_min hr₂Pos hr₃Pos)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hrPos] with h hh
    have hhNorm : ‖h‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hh
    have hpIn : p₀ + h ∈ Ω_H := hr₁Sub (by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hhNorm.trans_le (min_le_left _ _))
    have hSeg1 (s : ℝ) (hs : s ∈ uIcc p₀.1 (p₀.1 + h.1)) : (s, p₀.2) ∈ Ω_H ∧ dist (s, p₀.2) p₀ < r₂ := by
      have hsDist : |s - p₀.1| ≤ |h.1| := by
        rcases le_total p₀.1 (p₀.1 + h.1) with hle | hle
        · rw [Set.uIcc_of_le hle] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (by linarith)]; linarith [hs.2]
        · rw [Set.uIcc_of_ge hle] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (by linarith)]; linarith [hs.1]
      have hD : dist (s, p₀.2) p₀ < r := by
        rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
        exact hsDist.trans_lt ((Real.norm_eq_abs _ ▸ norm_fst_le h).trans_lt hhNorm)
      exact ⟨hr₁Sub (hD.trans_le (min_le_left _ _)), hD.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hSeg2 (ξ : ℝ) (hξ : ξ ∈ uIcc p₀.2 (p₀.2 + h.2)) :
        (p₀.1 + h.1, ξ) ∈ Ω_H ∧ dist (p₀.1 + h.1, ξ) p₀ < r₃ := by
      have hξDist : |ξ - p₀.2| ≤ |h.2| := by
        rcases le_total p₀.2 (p₀.2 + h.2) with hle | hle
        · rw [Set.uIcc_of_le hle] at hξ
          rw [abs_of_nonneg (sub_nonneg.mpr hξ.1), abs_of_nonneg (by linarith)]; linarith [hξ.2]
        · rw [Set.uIcc_of_ge hle] at hξ
          rw [abs_of_nonpos (sub_nonpos.mpr hξ.2), abs_of_nonpos (by linarith)]; linarith [hξ.1]
      have hD : dist (p₀.1 + h.1, ξ) p₀ < r := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        exact max_lt ((Real.norm_eq_abs _ ▸ norm_fst_le h).trans_lt hhNorm)
          (hξDist.trans_lt ((Real.norm_eq_abs _ ▸ norm_snd_le h).trans_lt hhNorm))
      exact ⟨hr₁Sub (hD.trans_le (min_le_left _ _)), hD.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    have hp₀1 : 0 < p₀.1 := hτPosOfMem hp₀.1
    have hp1 : 0 < p₀.1 + h.1 := hτPosOfMem hpIn.1
    have hMid : (p₀.1 + h.1, p₀.2) ∈ Ω_H := ⟨hpIn.1, hp₀.2⟩
    -- Exact difference decomposition `H_real(p₀ + h) - H_real(p₀) = space_int + time_int`:
    have hSpace : H_real (p₀ + h) - H_real (p₀.1 + h.1, p₀.2) =
        -(∫ ξ in p₀.2..(p₀.2 + h.2), ρ_real (p₀.1 + h.1, ξ)) := by
      dsimp only [H_real]
      simp only [Prod.fst_add, Prod.snd_add, dif_pos hp1]
      let ν_1 := semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1
      haveI : IsFiniteMeasure ν_1 := isFiniteMeasure_semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1 hSupp
      have hIntMatch : (∫ ξ in p₀.2..(p₀.2 + h.2), ρ_real (p₀.1 + h.1, ξ)) =
          ∫ ξ in p₀.2..(p₀.2 + h.2), semicircleConvolutionDensity μ₀ hμ₀ hp1 ξ :=
        intervalIntegral.integral_congr fun ξ hξ => (huρRealMatch _ (hSeg2 ξ hξ).1 hp1).2
      rw [hIntMatch]
      have hTD (a b : ℝ) (hab : a ≤ b) :
          ν_1.real (Ioi a) - ν_1.real (Ioi b) = ∫ ξ in a..b, semicircleConvolutionDensity μ₀ hμ₀ hp1 ξ := by
        have hUnion : Ioi a = Ioc a b ∪ Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
        have hDisj : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr fun ξ h1 h2 => not_lt_of_ge h1.2 h2
        have hAdd : ν_1.real (Ioi a) = ν_1.real (Ioc a b) + ν_1.real (Ioi b) := by
          rw [hUnion, measureReal_union hDisj measurableSet_Ioi]
        have hIoc : ν_1.real (Ioc a b) = ∫ ξ in a..b, semicircleConvolutionDensity μ₀ hμ₀ hp1 ξ := by
          rw [intervalIntegral.integral_of_le hab]
          dsimp only [ν_1, semicircleFreeConvolutionMeasure]
          rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
            ← integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun ξ => semicircleConvolutionDensity_nonneg μ₀ hμ₀ hp1 ξ)
              (continuous_semicircleConvolutionDensity μ₀ hμ₀ hp1).aestronglyMeasurable]
        linarith
      rcases le_total p₀.2 (p₀.2 + h.2) with hle | hle
      · linarith [hTD p₀.2 (p₀.2 + h.2) hle]
      · rw [intervalIntegral.integral_symm]; linarith [hTD (p₀.2 + h.2) p₀.2 hle]
    have hTime : H_real (p₀.1 + h.1, p₀.2) - H_real p₀ =
        -(∫ s in p₀.1..(p₀.1 + h.1), u_real (s, p₀.2) * ρ_real (s, p₀.2)) := by
      dsimp only [H_real]; rw [dif_pos hp1, dif_pos hp₀1]
      have hIntMatch : -(∫ s in p₀.1..(p₀.1 + h.1), u_real (s, p₀.2) * ρ_real (s, p₀.2)) =
          ∫ s in p₀.1..(p₀.1 + h.1),
            if hs : 0 < s then
              -(semicircleSubordinationTransform μ₀ hμ₀ hs (p₀.2 : ℂ)).re *
                semicircleConvolutionDensity μ₀ hμ₀ hs p₀.2
            else 0 := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s hs => ?_
        have hsP : 0 < s := hτPosOfMem (hSeg1 s hs).1.1
        rw [dif_pos hsP, (huρRealMatch _ (hSeg1 s hs).1 hsP).1, (huρRealMatch _ (hSeg1 s hs).1 hsP).2, neg_mul]
      rw [hIntMatch]
      rcases le_total p₀.1 (p₀.1 + h.1) with hle | hle
      · exact semicircleFreeConvolution_tail_sub_eq_integral μ₀ hμ₀ hSupp hp₀1 hle p₀.2
      · rw [intervalIntegral.integral_symm]
        linarith [semicircleFreeConvolution_tail_sub_eq_integral μ₀ hμ₀ hSupp hp1 hle p₀.2]
    have hDiffEq : H_real (p₀ + h) - H_real p₀ -
        (((-u_real p₀ * ρ_real p₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-ρ_real p₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) h) =
        -(∫ ξ in p₀.2..(p₀.2 + h.2), (ρ_real (p₀.1 + h.1, ξ) - ρ_real p₀)) -
        (∫ s in p₀.1..(p₀.1 + h.1), (u_real (s, p₀.2) * ρ_real (s, p₀.2) - u_real p₀ * ρ_real p₀)) := by
      have hC1 : ContinuousOn (fun ξ => ρ_real (p₀.1 + h.1, ξ)) (uIcc p₀.2 (p₀.2 + h.2)) :=
        huρContDiff.2.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ => (hSeg2 ξ hξ).1
      have hC2 : ContinuousOn (fun s => u_real (s, p₀.2) * ρ_real (s, p₀.2)) (uIcc p₀.1 (p₀.1 + h.1)) :=
        (huρContDiff.1.continuousOn.mul huρContDiff.2.continuousOn).comp
          (continuousOn_id.prodMk continuousOn_const) fun s hs => (hSeg1 s hs).1
      rw [intervalIntegral.integral_sub (hC1.intervalIntegrable (μ := volume)) (continuous_const.intervalIntegrable (μ := volume) _ _),
        intervalIntegral.integral_sub (hC2.intervalIntegrable (μ := volume)) (continuous_const.intervalIntegrable (μ := volume) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, add_sub_cancel_left]
      linarith [hSpace, hTime]
    rw [hDiffEq, Real.norm_eq_abs]
    have hE1 : |∫ ξ in p₀.2..(p₀.2 + h.2), (ρ_real (p₀.1 + h.1, ξ) - ρ_real p₀)| ≤ (c / 2) * |h.2| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := p₀.2) (b := p₀.2 + h.2)
        (f := fun ξ => ρ_real (p₀.1 + h.1, ξ) - ρ_real p₀) (C := c / 2)
        fun ξ hξ => by
          have hξ' : ξ ∈ uIcc p₀.2 (p₀.2 + h.2) := Set.Ioc_subset_Icc_self hξ
          have hDist := hr₃ (hSeg2 ξ hξ').2
          simpa only [Real.dist_eq, Real.norm_eq_abs] using hDist.le
      simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h1
    have hE2 : |∫ s in p₀.1..(p₀.1 + h.1), (u_real (s, p₀.2) * ρ_real (s, p₀.2) - u_real p₀ * ρ_real p₀)| ≤
        (c / 2) * |h.1| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := p₀.1) (b := p₀.1 + h.1)
        (f := fun s => u_real (s, p₀.2) * ρ_real (s, p₀.2) - u_real p₀ * ρ_real p₀) (C := c / 2)
        fun s hs => by
          have hs' : s ∈ uIcc p₀.1 (p₀.1 + h.1) := Set.Ioc_subset_Icc_self hs
          have hDist := hr₂ (hSeg1 s hs').2
          simpa only [Real.dist_eq, Real.norm_eq_abs] using hDist.le
      simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h1
    have h1Le : |h.1| ≤ ‖h‖ := Real.norm_eq_abs _ ▸ norm_fst_le h
    have h2Le : |h.2| ≤ ‖h‖ := Real.norm_eq_abs _ ▸ norm_snd_le h
    calc |-(∫ ξ in p₀.2..(p₀.2 + h.2), (ρ_real (p₀.1 + h.1, ξ) - ρ_real p₀)) -
          (∫ s in p₀.1..(p₀.1 + h.1), (u_real (s, p₀.2) * ρ_real (s, p₀.2) - u_real p₀ * ρ_real p₀))|
        ≤ |-(∫ ξ in p₀.2..(p₀.2 + h.2), (ρ_real (p₀.1 + h.1, ξ) - ρ_real p₀))| +
          |∫ s in p₀.1..(p₀.1 + h.1), (u_real (s, p₀.2) * ρ_real (s, p₀.2) - u_real p₀ * ρ_real p₀)| :=
          abs_sub _ _
      _ = |∫ ξ in p₀.2..(p₀.2 + h.2), (ρ_real (p₀.1 + h.1, ξ) - ρ_real p₀)| +
          |∫ s in p₀.1..(p₀.1 + h.1), (u_real (s, p₀.2) * ρ_real (s, p₀.2) - u_real p₀ * ρ_real p₀)| := by
          rw [abs_neg]
      _ ≤ (c / 2) * |h.2| + (c / 2) * |h.1| := add_le_add hE1 hE2
      _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by gcongr
      _ = c * ‖h‖ := by ring
  have hHRealContDiff : ContDiffOn ℝ (⊤ : ℕ∞) H_real Ω_H := by
    refine contDiffOn_infty_of_hasFDerivAt hΩHOpen hHFDeriv ?_
    exact ((huρContDiff.1.neg.mul huρContDiff.2).smul contDiffOn_const).add
      (huρContDiff.2.neg.smul contDiffOn_const)
  -- 8C. `ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S` via `ContDiffAt.to_localInverse` on `Ψ_R(τ, x) = (τ, H_real(τ, x))`!
  have hρRealBounds (p : ℝ × ℝ) (hp : p ∈ Ω_H) : 7 / 8 * ρs ≤ ρ_real p ∧ ρ_real p ≤ 9 / 8 * ρs := by
    have hp1 := hτPosOfMem hp.1
    have hEq := (huρRealEq p hp hp1).2
    rw [← (huρRealMatch p hp hp1).2] at hEq
    have hSub := hρHolSub _ _ (hrtSub _ (hMapS hp.1)) (hMapZ hp.2)
    rw [hEq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hSub
    exact ⟨by linarith, by linarith⟩
  have hSContDiff : ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S := by
    let Ψ_R (q : ℝ × ℝ) : ℝ × ℝ := (q.1, H_real q)
    intro p₀ hp₀
    have hq₀ : (p₀.1, S p₀) ∈ Ω_H := hSMaps p₀ hp₀
    have hΨCD : ContDiffAt ℝ (⊤ : ℕ∞) Ψ_R (p₀.1, S p₀) :=
      contDiffAt_fst.prodMk (hHRealContDiff.contDiffAt (hΩHOpen.mem_nhds hq₀))
    let u₀ : ℝ := u_real (p₀.1, S p₀)
    let ρ₀ : ℝ := ρ_real (p₀.1, S p₀)
    have hρ₀Pos : 0 < ρ₀ := lt_of_lt_of_le (by positivity) (hρRealBounds _ hq₀).1
    let M_lin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun v => (v.1, (-u₀ * ρ₀) * v.1 + (-ρ₀) * v.2)
        invFun := fun v => (v.1, (-ρ₀)⁻¹ * (v.2 + u₀ * ρ₀ * v.1))
        map_add' := fun x y => Prod.ext rfl (by simp; ring)
        map_smul' := fun r x => Prod.ext rfl (by dsimp only; simp; ring)
        left_inv := fun v => Prod.ext rfl (by dsimp only; field_simp [hρ₀Pos.ne']; ring)
        right_inv := fun v => Prod.ext rfl (by dsimp only; field_simp [hρ₀Pos.ne']; ring) }
    let M_clm : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := M_lin.toContinuousLinearEquiv
    have hΨFDeriv : HasFDerivAt Ψ_R (M_clm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (p₀.1, S p₀) := by
      have hAll := hasFDerivAt_fst.prodMk (hHFDeriv (p₀.1, S p₀) hq₀)
      convert hAll using 1
      apply ContinuousLinearMap.ext
      rintro ⟨dt, dx⟩
      apply Prod.ext
      · rfl
      · simp [M_clm, M_lin, u₀, ρ₀, smul_eq_mul]
    let g_inv : ℝ × ℝ → ℝ × ℝ := hΨCD.localInverse hΨFDeriv (by simp)
    have hInvCD : ContDiffAt ℝ (⊤ : ℕ∞) g_inv (Ψ_R (p₀.1, S p₀)) :=
      hΨCD.to_localInverse hΨFDeriv (by simp)
    have hΨVal : Ψ_R (p₀.1, S p₀) = p₀ := by
      ext; rfl
      dsimp only [Ψ_R, H_real]; rw [dif_pos (hτPosOfMem hp₀.1)]
      exact hSTail p₀ hp₀ (hτPosOfMem hp₀.1)
    rw [hΨVal] at hInvCD
    have hEvRight : ∀ᶠ p in 𝓝 p₀, Ψ_R (g_inv p) = p := by
      have h1 := (hΨCD.hasStrictFDerivAt' hΨFDeriv (by simp)).eventually_right_inverse
      rwa [hΨVal] at h1
    have hInvCont : ContinuousAt g_inv p₀ := by
      have h1 := (hΨCD.hasStrictFDerivAt' hΨFDeriv (by simp)).localInverse_continuousAt
      rwa [hΨVal] at h1
    have hInvAt0 : g_inv p₀ = (p₀.1, S p₀) := by
      have h1 := hΨCD.localInverse_apply_image hΨFDeriv (by simp)
      change g_inv (Ψ_R (p₀.1, S p₀)) = (p₀.1, S p₀) at h1
      rwa [hΨVal] at h1
    have hPullH : ∀ᶠ p in 𝓝 p₀, g_inv p ∈ Ω_H :=
      hInvCont.eventually (hΩHOpen.mem_nhds (by rwa [hInvAt0]))
    have hEqLocal : S =ᶠ[𝓝 p₀] (fun p : ℝ × ℝ => (g_inv p).2) := by
      filter_upwards [hΩSOpen.mem_nhds hp₀, hEvRight, hPullH] with p hp hR hInH
      have h1 : (g_inv p).1 = p.1 := by simpa only [Ψ_R] using congrArg Prod.fst hR
      have h2 : H_real (g_inv p) = p.2 := by simpa only [Ψ_R] using congrArg Prod.snd hR
      let x' := (g_inv p).2
      have hx'H : (p.1, x') ∈ Ω_H := by rwa [← h1]
      have hp1 : 0 < p.1 := hτPosOfMem hp.1
      have hHx' : (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi x') = p.2 := by
        have h2' : H_real (p.1, x') = p.2 := by rwa [← h1]
        dsimp only [H_real] at h2'; rwa [dif_pos hp1] at h2'
      have hHH := hHHolEqReal (p.1, x') hx'H hp1
      rw [hHx'] at hHH
      have hUniq := hSHolUniq _ _ ((L * (x' - x_star) : ℝ) : ℂ) (hMapS hp.1) (hMapV hp.2)
        (hMapZ hx'H.2) hHH
      dsimp only [S]; rw [← hUniq, Complex.ofReal_re]; field_simp [hLPos.ne']; ring
    exact ((contDiffAt_snd.comp p₀ hInvCD).congr_of_eventuallyEq hEqLocal).contDiffWithinAt
  -- 8D. Exact first derivatives and `SatisfiesInverseHeightEquation S p` via opaque helper!
  let m_real (q : ℝ × ℝ) : ℂ := stieltjesTransform μ₀ (w_real q)
  have hmReIm (q : ℝ × ℝ) : m_real q = (u_real q : ℂ) + ((Real.pi * ρ_real q : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [m_real, u_real]
    · simp only [m_real, ρ_real, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      field_simp [Real.pi_ne_zero]
  have hmBurgers (p : ℝ × ℝ) (hp : p ∈ Ω_S) :
      deriv (fun t : ℝ => m_real (t, S p)) p.1 =
      m_real (p.1, S p) * deriv (fun x : ℝ => m_real (p.1, x)) (S p) := by
    rcases p with ⟨τ, y⟩
    have hq : (τ, S (τ, y)) ∈ Ω_H := hSMaps (τ, y) hp
    let s₀ : ℂ := ((L * (τ - τs) : ℝ) : ℂ)
    let z₀ : ℂ := ((L * (S (τ, y) - x_star) : ℝ) : ℂ)
    obtain ⟨δs, hδsPos, hδsSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds (hrtSub _ (hMapS hq.1)))
    obtain ⟨δz, hδzPos, hδzSub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds (hMapZ hq.2))
    have hDT := hmPlusRay s₀ (L : ℂ) z₀ 0 0 (div_pos hδsPos hLPos)
      (fun u hu => hδsSub (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hLPos.le]
        have h1 : ‖u‖ < δs / L := by simpa only [Metric.mem_ball, dist_zero_right] using hu
        calc ‖u‖ * L < (δs / L) * L := mul_lt_mul_of_pos_right h1 hLPos
          _ = δs := div_mul_cancel₀ δs hLPos.ne'))
      (fun _ _ => by simpa only [mul_zero, add_zero] using hMapZ hq.2)
    have hDX := hmPlusRay s₀ 0 z₀ (L : ℂ) 0 (div_pos hδzPos hLPos)
      (fun _ _ => by simpa only [mul_zero, add_zero] using hrtSub _ (hMapS hq.1))
      (fun u hu => hδzSub (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hLPos.le]
        have h1 : ‖u‖ < δz / L := by simpa only [Metric.mem_ball, dist_zero_right] using hu
        calc ‖u‖ * L < (δz / L) * L := mul_lt_mul_of_pos_right h1 hLPos
          _ = δz := div_mul_cancel₀ δz hLPos.ne'))
    have hDT0 : HasDerivAt (fun x : ℝ => m_plus (s₀ + (x : ℂ) * (L : ℂ)) (z₀ + (x : ℂ) * 0))
        (0 * m_plus_z (s₀ + (0 : ℂ) * (L : ℂ)) (z₀ + (0 : ℂ) * 0) +
         (L : ℂ) * m_plus_s (s₀ + (0 : ℂ) * (L : ℂ)) (z₀ + (0 : ℂ) * 0)) (τ - τ) := by
      simpa only [sub_self] using hDT.comp_ofReal
    have hDX0 : HasDerivAt (fun r : ℝ => m_plus (s₀ + (r : ℂ) * 0) (z₀ + (r : ℂ) * (L : ℂ)))
        ((L : ℂ) * m_plus_z (s₀ + (0 : ℂ) * 0) (z₀ + (0 : ℂ) * (L : ℂ)) +
         0 * m_plus_s (s₀ + (0 : ℂ) * 0) (z₀ + (0 : ℂ) * (L : ℂ))) (S (τ, y) - S (τ, y)) := by
      simpa only [sub_self] using hDX.comp_ofReal
    have hSubT : HasDerivAt (fun t : ℝ => t - τ) 1 τ := (hasDerivAt_id' τ).sub_const τ
    have hSubX : HasDerivAt (fun x : ℝ => x - S (τ, y)) 1 (S (τ, y)) :=
      (hasDerivAt_id' (S (τ, y))).sub_const (S (τ, y))
    have hDTReal := HasDerivAt.scomp (h := fun t : ℝ => t - τ) τ hDT0 hSubT
    have hDXReal := HasDerivAt.scomp (h := fun x : ℝ => x - S (τ, y)) (S (τ, y)) hDX0 hSubX
    have hEqT : (fun t : ℝ => m_real (t, S (τ, y))) =
        (fun x : ℝ => m_plus (s₀ + ((x : ℂ) * (L : ℂ))) (z₀ + ((x : ℂ) * 0))) ∘ (fun t : ℝ => t - τ) := by
      funext t; dsimp only [m_real, m_plus, m0_tilde, w_real, s₀, z₀, Function.comp_apply]
      congr 2; push_cast; ring
    have hEqX : (fun x : ℝ => m_real (τ, x)) =
        (fun r : ℝ => m_plus (s₀ + ((r : ℂ) * 0)) (z₀ + ((r : ℂ) * (L : ℂ)))) ∘ (fun x : ℝ => x - S (τ, y)) := by
      funext x; dsimp only [m_real, m_plus, m0_tilde, w_real, s₀, z₀, Function.comp_apply]
      congr 2; push_cast; ring
    rw [hEqT, hEqX, hDTReal.deriv, hDXReal.deriv]
    dsimp only [m_plus_s, m_real, m_plus, m0_tilde, w_real, s₀, z₀]
    simp only [zero_mul, add_zero, zero_add, one_smul]; ring
  have hSAll (p : ℝ × ℝ) (hp : p ∈ Ω_S) :
      deriv (fun y : ℝ => S (p.1, y)) p.2 = -(ρ_real (p.1, S p))⁻¹ ∧
      deriv (fun t : ℝ => S (t, p.2)) p.1 = -u_real (p.1, S p) ∧
      SatisfiesInverseHeightEquation S p :=
    inverseHeight_pde_of_subordination_real isOpen_Ioo isOpen_Ioo hΩHOpen hSContDiff
      huρContDiff.1 huρContDiff.2 hSMaps
      (fun q hq => lt_of_lt_of_le (by positivity) (hρRealBounds q hq).1)
      hHFDeriv
      (fun q hq => by dsimp only [H_real]; rw [dif_pos (hτPosOfMem hq.1)]; exact hSTail q hq (hτPosOfMem hq.1))
      hmReIm hmBurgers p hp
  have hSFirstDerivs (p : ℝ × ℝ) (hp : p ∈ Ω_S) :=
    And.intro (hSAll p hp).1 (hSAll p hp).2.1
  have hSPDE (p : ℝ × ℝ) (hp : p ∈ Ω_S) := (hSAll p hp).2.2
  -- Step 9: 1D ray `k`-th derivative bound via `hSHolRayDiff` + `complex_cauchy_iteratedDeriv_bound`!
  have hRayBound (k : ℕ) (hk : 1 ≤ k) (Δt Δy : ℝ)
      (hΔt : |Δt| ≤ (r_t / 4) * L⁻¹) (hΔy : |Δy| ≤ (r_y / 4) * L⁻¹)
      (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      |iteratedDeriv k (fun t : ℝ => S (τs + t * Δt, y_star + t * Δy)) u| ≤
        C_ray k * L⁻¹ * (L * max |Δt| |Δy|) ^ k := by
    let Δs : ℝ := L * Δt
    let Δv : ℝ := L * Δy
    let M_Δ : ℝ := max |Δs| |Δv|
    have hMΔEq : M_Δ = L * max |Δt| |Δy| := by
      dsimp only [M_Δ, Δs, Δv]
      rw [abs_mul, abs_mul, abs_of_pos hLPos, mul_max_of_nonneg _ _ hLPos.le]
    by_cases hZero : M_Δ = 0
    · have hΔt0 : Δt = 0 := by
        have h1 : |Δs| ≤ 0 := hZero ▸ le_max_left _ _
        have h2 : Δs = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        exact (mul_eq_zero.mp h2).resolve_left hLPos.ne'
      have hΔy0 : Δy = 0 := by
        have h1 : |Δv| ≤ 0 := hZero ▸ le_max_right _ _
        have h2 : Δv = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
        exact (mul_eq_zero.mp h2).resolve_left hLPos.ne'
      have hConst : (fun t : ℝ => S (τs + t * Δt, y_star + t * Δy)) = fun _ => S (τs, y_star) := by
        funext t; rw [hΔt0, hΔy0]; simp
      rw [hConst, iteratedDeriv_const_zero_of_pos k hk, abs_zero]
      exact mul_nonneg (mul_nonneg (hCrayPos k).le (inv_nonneg.mpr hLPos.le))
        (pow_nonneg (mul_nonneg hLPos.le (le_trans (abs_nonneg Δt) (le_max_left _ _))) k)
    · have hMΔPos : 0 < M_Δ := lt_of_le_of_ne (le_trans (abs_nonneg Δs) (le_max_left _ _)) (Ne.symm hZero)
      have hΔsBd : |Δs| ≤ r_t / 4 := by
        dsimp only [Δs]; rw [abs_mul, abs_of_pos hLPos]
        calc L * |Δt| ≤ L * ((r_t / 4) * L⁻¹) := mul_le_mul_of_nonneg_left hΔt hLPos.le
          _ = r_t / 4 := by field_simp [hLPos.ne']
      have hΔvBd : |Δv| ≤ r_y / 4 := by
        dsimp only [Δv]; rw [abs_mul, abs_of_pos hLPos]
        calc L * |Δy| ≤ L * ((r_y / 4) * L⁻¹) := mul_le_mul_of_nonneg_left hΔy hLPos.le
          _ = r_y / 4 := by field_simp [hLPos.ne']
      let R_ray : ℝ := min r_t r_y / (4 * M_Δ)
      have hRrayPos : 0 < R_ray := div_pos (lt_min hrtPos hryPos) (by positivity)
      let f_ray (w : ℂ) : ℂ := S_hol (w * (Δs : ℂ)) (w * (Δv : ℂ))
      have hInS (w : ℂ) (hw : w ∈ Metric.ball (u : ℂ) R_ray) : w * (Δs : ℂ) ∈ Metric.ball 0 r_t := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hwD : ‖w - (u : ℂ)‖ < R_ray := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
        have hwNorm : ‖w‖ ≤ R_ray + 1 := by
          have h1 : ‖w‖ ≤ ‖(u : ℂ)‖ + ‖w - (u : ℂ)‖ := norm_le_insert' w (u : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg hu.1] at h1
          linarith only [h1, hwD, hu.2]
        have hRmul : R_ray * |Δs| ≤ r_t / 4 := by
          dsimp only [R_ray]
          have h1 : min r_t r_y ≤ r_t := min_le_left _ _
          have h2 : |Δs| ≤ M_Δ := le_max_left _ _
          calc (min r_t r_y / (4 * M_Δ)) * |Δs| ≤ (r_t / (4 * M_Δ)) * M_Δ :=
                mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity)) h2 (abs_nonneg _) (by positivity)
            _ = r_t / 4 := by field_simp [hMΔPos.ne']
        calc ‖w‖ * |Δs| ≤ (R_ray + 1) * |Δs| := mul_le_mul_of_nonneg_right hwNorm (abs_nonneg _)
          _ = R_ray * |Δs| + |Δs| := by ring
          _ ≤ r_t / 4 + r_t / 4 := add_le_add hRmul hΔsBd
          _ < r_t := by linarith only [hrtPos]
      have hInV (w : ℂ) (hw : w ∈ Metric.ball (u : ℂ) R_ray) : w * (Δv : ℂ) ∈ Metric.ball 0 r_y := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hwD : ‖w - (u : ℂ)‖ < R_ray := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
        have hwNorm : ‖w‖ ≤ R_ray + 1 := by
          have h1 : ‖w‖ ≤ ‖(u : ℂ)‖ + ‖w - (u : ℂ)‖ := norm_le_insert' w (u : ℂ)
          rw [Complex.norm_real, Real.norm_of_nonneg hu.1] at h1
          linarith only [h1, hwD, hu.2]
        have hRmul : R_ray * |Δv| ≤ r_y / 4 := by
          dsimp only [R_ray]
          have h1 : min r_t r_y ≤ r_y := min_le_right _ _
          have h2 : |Δv| ≤ M_Δ := le_max_right _ _
          calc (min r_t r_y / (4 * M_Δ)) * |Δv| ≤ (r_y / (4 * M_Δ)) * M_Δ :=
                mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity)) h2 (abs_nonneg _) (by positivity)
            _ = r_y / 4 := by field_simp [hMΔPos.ne']
        calc ‖w‖ * |Δv| ≤ (R_ray + 1) * |Δv| := mul_le_mul_of_nonneg_right hwNorm (abs_nonneg _)
          _ = R_ray * |Δv| + |Δv| := by ring
          _ ≤ r_y / 4 + r_y / 4 := add_le_add hRmul hΔvBd
          _ < r_y := by linarith only [hryPos]
      have hfDiff : DifferentiableOn ℂ f_ray (Metric.ball (u : ℂ) R_ray) :=
        hSHolRayDiff (Δs : ℂ) (Δv : ℂ) (u : ℂ) hRrayPos hInS hInV
      have hfBd (w : ℂ) (hw : w ∈ Metric.ball (u : ℂ) R_ray) : ‖f_ray w‖ ≤ r_z0 := by
        have h1 := (hSHolSpec _ _ (hInS w hw) (hInV w hw)).1
        rw [Metric.mem_ball, dist_zero_right] at h1
        exact h1.le.trans (by linarith only [hrz0Pos])
      have hReIter := (contDiffAt_and_iteratedDeriv_re_of_holomorphic hRrayPos hfDiff).2 k
      have hCauchy := complex_cauchy_iteratedDeriv_bound k hRrayPos hrz0Pos.le hfDiff hfBd
      -- Relate `iteratedDeriv k (fun t => S (τs + t Δt, y_star + t Δy)) u` to `L⁻¹ * iteratedDeriv k (re ∘ f_ray) u`!
      have hFunEq : (fun t : ℝ => S (τs + t * Δt, y_star + t * Δy)) =
          fun t : ℝ => x_star + L⁻¹ * (f_ray (t : ℂ)).re := by
        funext t; dsimp only [S, f_ray, Δs, Δv]
        congr 2; congr 1
        · congr 1 <;> push_cast <;> ring
      have hShiftDeriv : iteratedDeriv k (fun t : ℝ => x_star + L⁻¹ * (f_ray (t : ℂ)).re) u =
          L⁻¹ * iteratedDeriv k (fun t : ℝ => (f_ray (t : ℂ)).re) u := by
        have hDropConst : ∀ (n : ℕ), 1 ≤ n → ∀ (c a : ℝ) (g : ℝ → ℝ) (x : ℝ),
            iteratedDeriv n (fun t => c + a * g t) x = a * iteratedDeriv n g x := by
          intro n hn c a g x
          cases n with
          | zero => omega
          | succ m =>
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            have hD : deriv (fun t => c + a * g t) = fun t => a * deriv g t := by
              ext t; rw [deriv_const_add', deriv_const_mul_field]
            rw [hD]
            clear hD
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [iteratedDeriv_succ', iteratedDeriv_succ']
              have hEq : deriv (fun t => a * deriv g t) = fun t => a * deriv (deriv g) t := by
                ext t; exact deriv_const_mul_field a
              -- Use general `const_mul` induction!
              have hCmul : ∀ (j : ℕ) (h : ℝ → ℝ) (y : ℝ),
                  iteratedDeriv j (fun t => a * h t) y = a * iteratedDeriv j h y := by
                intro j; induction j with
                | zero => intro h y; simp
                | succ j ihj =>
                  intro h y; rw [iteratedDeriv_succ', iteratedDeriv_succ']
                  have hE : deriv (fun t => a * h t) = fun t => a * deriv h t := by
                    ext t; exact deriv_const_mul_field a
                  rw [hE, ihj]
              rw [hEq, hCmul]
        exact hDropConst k hk x_star L⁻¹ (fun t => (f_ray (t : ℂ)).re) u
      rw [hFunEq, hShiftDeriv, abs_mul, abs_of_pos (inv_pos.mpr hLPos), hReIter]
      calc L⁻¹ * |(iteratedDeriv k f_ray (u : ℂ)).re|
          ≤ L⁻¹ * ‖iteratedDeriv k f_ray (u : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (inv_nonneg.mpr hLPos.le)
        _ ≤ L⁻¹ * (cauchyConst k * r_z0 / R_ray ^ k) :=
            mul_le_mul_of_nonneg_left hCauchy (inv_nonneg.mpr hLPos.le)
        _ = C_ray k * L⁻¹ * (L * max |Δt| |Δy|) ^ k := by
            rw [← hMΔEq]; dsimp only [C_ray, R_ray]
            have hMinPos : 0 < min r_t r_y := lt_min hrtPos hryPos
            rw [div_pow, div_pow, mul_pow]
            field_simp [hMinPos.ne', hMΔPos.ne', hLPos.ne']
  -- Assemble all conclusions of `holomorphic_local_subordination_and_inverseHeight`!
  refine ⟨S, hMargin.1, hMargin.2, hS0, hSContDiff, fun p hp => ?_, hRayBound⟩
  have hp1Pos : 0 < p.1 := hτPosOfMem hp.1
  have hq : (p.1, S p) ∈ Ω_H := hSMaps p hp
  have hρB := hρRealBounds (p.1, S p) hq
  have hSlopeLo : (2 * B)⁻¹ ≤ -inverseHeightPartialY S p := by
    dsimp only [inverseHeightPartialY]; rw [(hSFirstDerivs p hp).1, neg_neg]
    rw [inv_le_inv₀ (by positivity) (lt_of_lt_of_le (by positivity) hρB.1)]
    exact hρB.2.trans (by linarith only [hρHi, hBPos])
  have hSlopeHi : -inverseHeightPartialY S p ≤ 2 * B := by
    dsimp only [inverseHeightPartialY]; rw [(hSFirstDerivs p hp).1, neg_neg]
    have h1 : (2 * B)⁻¹ ≤ ρ_real (p.1, S p) := by
      have hHalf : (2 * B)⁻¹ = (1 / 2) * B⁻¹ := by field_simp [hBPos.ne']
      exact (show (2 * B)⁻¹ ≤ 7 / 8 * ρs by linarith only [hρLo, hHalf, hρPos]).trans hρB.1
    have h2 := (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hρB.1) (by positivity : (0 : ℝ) < (2 * B)⁻¹)).mpr h1
    simpa only [inv_inv] using h2
  refine ⟨hp1Pos, hSPDE p hp, hSlopeLo, hSlopeHi, fun hp1 => ⟨hSTail p hp hp1, ?_, ?_⟩⟩
  · rw [(hSFirstDerivs p hp).2, (huρRealMatch (p.1, S p) hq hp1).1]
  · rw [← hwRealEqSub (p.1, S p) hq hp1]; exact (hwRealSpec (p.1, S p) hq).1

/-! ### Part 3: Matching Arbitrary Smooth Cauchy Jets by Compactly Supported Positive Densities -/

set_option maxHeartbeats 1600000 in
/-- **Main Export of `StieltjesSubordinationPDE.lean`:**
For any jet order `K ≥ 2` and parameter bound `B ≥ 2`, there exist universal constants
`c₀, r_t, r_y, C_S > 0` (depending ONLY on `K, B`) such that for ANY scale `L ≥ B⁻¹`,
basepoint `x_star : ℝ`, and bounded Cauchy `K`-jet `(w0_jet, w1_jet)` at `(τs, y_star)`
(`w0_jet 0 = x_star`, `-w0_jet 1 ∈ [B⁻¹, B]`, `|w1_jet 0| ≤ B`,
`|w0_jet j| ≤ B * L^(j - 1)` for `j ≥ 1`, `|w1_jet j| ≤ B * L^j`),
there exist a compactly supported positive probability density `ρ₀` on `[a_box, b_box]`
and a smooth subordinated inverse-height PDE solution `S` on
`Ω_S = (τs - r_t L⁻¹, τs + r_t L⁻¹) × (y_star - r_y L⁻¹, y_star + r_y L⁻¹)` satisfying:
1. All density bounds of `exists_positive_density_matching_stieltjesJet` (`ρs / 2 ≤ ρ₀ ≤ (3 / 2) ρs` on `[a_box, b_box]`, `b_box - a_box = ρs⁻¹`, `∫ ρ₀ = 1`, `τs * ‖m₀'‖ ≤ 1 / 4` on `Metric.ball ws (η / 2)`),
2. `4 * r_y * L⁻¹ ≤ y_star`, `4 * r_y * L⁻¹ ≤ 1 - y_star`, `ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S`,
   `SatisfiesInverseHeightEquation S p`, `(2 * B)⁻¹ ≤ -inverseHeightPartialY S p ≤ 2 * B`,
   and `(semicircleFreeConvolutionMeasure μ₀ hμ₀ hp).real (Ioi (S p)) = p.2` on `Ω_S`,
3. **Exact Cauchy `K`-jet matching at `(τs, y_star)`:**
   `∀ j : Fin K, iteratedDeriv j (fun y => S (τs, y)) y_star = w0_jet j` and
   `∀ j : Fin K, iteratedDeriv j (fun y => deriv (fun t => S (t, y)) τs) y_star = w1_jet j`,
4. **Uniform 1D ray derivative bounds:** for all `1 ≤ k ≤ K`, `|Δt| ≤ (r_t / 4) L⁻¹`,
   `|Δy| ≤ (r_y / 4) L⁻¹`, `u ∈ [0, 1]`,
   `|iteratedDeriv k (fun t => S (τs + t Δt, y_star + t Δy)) u| ≤ C_S * L⁻¹ * (L * max |Δt| |Δy|) ^ k`. -/
theorem exists_subordinated_inverseHeight_matching_cauchyJet
    (K : ℕ) (hK : 2 ≤ K) {B : ℝ} (hB : 2 ≤ B) :
    ∃ (c₀ r_t r_y C_S : ℝ),
      0 < c₀ ∧ c₀ ≤ 1 / (8 * B) ∧ 0 < r_t ∧ r_t ≤ c₀ / 2 ∧ 0 < r_y ∧ 0 < C_S ∧
      ∀ {L x_star : ℝ}, B⁻¹ ≤ L →
        ∀ (w0_jet w1_jet : Fin K → ℝ),
          w0_jet ⟨0, by omega⟩ = x_star →
          B⁻¹ ≤ -w0_jet ⟨1, hK⟩ → -w0_jet ⟨1, hK⟩ ≤ B →
          |w1_jet ⟨0, by omega⟩| ≤ B →
          (∀ j : Fin K, 1 ≤ j.val → |w0_jet j| ≤ B * L ^ (j.val - 1)) →
          (∀ j : Fin K, |w1_jet j| ≤ B * L ^ j.val) →
          let ρs := (-w0_jet ⟨1, hK⟩)⁻¹
          let us := -w1_jet ⟨0, by omega⟩
          let τs := c₀ * L⁻¹
          let η := Real.pi * τs * ρs
          let x_c := x_star + τs * us
          let ws : ℂ := (x_c : ℂ) + (η : ℂ) * Complex.I
          ∃ (ρ₀ : ℝ → ℝ) (a_box b_box : ℝ) (S : ℝ × ℝ → ℝ),
            a_box < x_c ∧ x_c < b_box ∧ b_box - a_box = ρs⁻¹ ∧
            ContinuousOn ρ₀ (Icc a_box b_box) ∧
            Measurable ρ₀ ∧
            (∀ ξ ∈ Icc a_box b_box, ρs / 2 ≤ ρ₀ ξ ∧ ρ₀ ξ ≤ 3 / 2 * ρs) ∧
            (∀ ξ, ξ ∉ Icc a_box b_box → ρ₀ ξ = 0) ∧
            (∫ ξ : ℝ, ρ₀ ξ = 1) ∧
            (let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
             IsProbabilityMeasure μ₀ ∧
             stieltjesTransform μ₀ ws = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I ∧
             (∀ w ∈ Metric.ball ws (η / 2), 0 < w.im ∧ τs * ‖deriv (stieltjesTransform μ₀) w‖ ≤ 1 / 4) ∧
             ∀ [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ ≠ 0) (hτsPos : 0 < τs),
               let y_star : ℝ := (semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsPos).real (Ioi x_star)
               let Ω_S : Set (ℝ × ℝ) :=
                 Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) ×ˢ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹)
               4 * r_y * L⁻¹ ≤ y_star ∧
               4 * r_y * L⁻¹ ≤ 1 - y_star ∧
               S (τs, y_star) = x_star ∧
               ContDiffOn ℝ (⊤ : ℕ∞) S Ω_S ∧
               (∀ p ∈ Ω_S,
                 0 < p.1 ∧
                 SatisfiesInverseHeightEquation S p ∧
                 (2 * B)⁻¹ ≤ -inverseHeightPartialY S p ∧
                 -inverseHeightPartialY S p ≤ 2 * B ∧
                 ∀ (hp1 : 0 < p.1),
                   (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi (S p)) = p.2) ∧
               (∀ j : Fin K, iteratedDeriv j.val (fun y : ℝ => S (τs, y)) y_star = w0_jet j) ∧
               (∀ j : Fin K, iteratedDeriv j.val (fun y : ℝ => deriv (fun t : ℝ => S (t, y)) τs) y_star = w1_jet j) ∧
               (∀ k : ℕ, 1 ≤ k → k ≤ K →
                 ∀ (Δt Δy : ℝ), |Δt| ≤ (r_t / 4) * L⁻¹ → |Δy| ≤ (r_y / 4) * L⁻¹ →
                   ∀ u ∈ Icc (0 : ℝ) 1,
                     |iteratedDeriv k (fun t : ℝ => S (τs + t * Δt, y_star + t * Δy)) u| ≤
                       C_S * L⁻¹ * (L * max |Δt| |Δy|) ^ k)) := by
  have hBPos : 0 < B := by linarith
  obtain ⟨c₁, C_deriv, hc₁Pos, hc₁Le, _, hBasis⟩ :=
    exists_positive_density_matching_stieltjesJet K (by omega) hB
  have hc₁Le1 : c₁ ≤ 1 := hc₁Le.trans (by
    rw [div_le_one (by positivity)]; linarith)
  obtain ⟨M_scale, r_x_tgt, r_m_tgt, hMge1, hrxPos, hrmPos, hTgt⟩ :=
    exists_target_stieltjesJet_from_cauchy K hK hB hc₁Pos hc₁Le1
  have hMPos : 0 < M_scale := lt_of_lt_of_le zero_lt_one hMge1
  let c₀ : ℝ := c₁ / M_scale
  have hc₀Pos : 0 < c₀ := div_pos hc₁Pos hMPos
  have hc₀Le : c₀ ≤ 1 / (8 * B) := (div_le_self hc₁Pos.le hMge1).trans hc₁Le
  obtain ⟨r_t, r_y, C_ray, hrtPos, hrtLe, hryPos, hCrayPos, hSubPDE⟩ :=
    holomorphic_local_subordination_and_inverseHeight hB hc₀Pos hc₀Le
  let C_S : ℝ := ∑ k ∈ Finset.range (K + 1), C_ray k
  have hCSPos : 0 < C_S := by
    have h0 : C_ray 0 ≤ C_S :=
      Finset.single_le_sum (f := C_ray) (fun k _ => (hCrayPos k).le)
        (Finset.mem_range.mpr (Nat.succ_pos K))
    exact (hCrayPos 0).trans_le h0
  refine ⟨c₀, r_t, r_y, C_S, hc₀Pos, hc₀Le, hrtPos, hrtLe, hryPos, hCSPos, ?_⟩
  intro L x_star hL w0_jet w1_jet hw00 hw01Lo hw01Hi hw10 hw0Bd hw1Bd
  intro ρs us τs η x_c ws
  have hLPos : 0 < L := lt_of_lt_of_le (inv_pos.mpr hBPos) hL
  have hρPos : 0 < ρs := inv_pos.mpr (lt_of_lt_of_le (inv_pos.mpr hBPos) hw01Lo)
  have hρLo : B⁻¹ ≤ ρs := by
    dsimp only [ρs]; rw [inv_le_inv₀ hBPos (lt_of_lt_of_le (inv_pos.mpr hBPos) hw01Lo)]; exact hw01Hi
  have hρHi : ρs ≤ B := by
    dsimp only [ρs]; rw [inv_le_comm₀ (lt_of_lt_of_le (inv_pos.mpr hBPos) hw01Lo) hBPos]; exact hw01Lo
  have huBd : |us| ≤ B := by dsimp only [us]; rwa [abs_neg]
  have hτEq : τs = c₁ * (M_scale * L)⁻¹ := by
    dsimp only [τs, c₀]; rw [mul_inv]; field_simp [hMPos.ne', hLPos.ne']
  have hL'Ge : B⁻¹ ≤ M_scale * L := by
    calc B⁻¹ ≤ L := hL
      _ = 1 * L := (one_mul L).symm
      _ ≤ M_scale * L := mul_le_mul_of_nonneg_right hMge1 hLPos.le
  -- Step 1: Build target holomorphic jet `m_tgt` from `(w0_jet, w1_jet)`!
  obtain ⟨y_tgt, m_tgt, hmTgtDiff, hmTgtWs, hmTgtJetBd, hyTgt0, hyTgtCont, hTgtPt⟩ :=
    hTgt hL w0_jet w1_jet hw00 hw01Lo hw01Hi hw10 hw0Bd hw1Bd
  rw [← hτEq] at hmTgtDiff hmTgtWs hmTgtJetBd hTgtPt
  -- Step 2: Match `m_tgt`'s `K`-jet at `ws` with compactly supported positive density `ρ₀` using `L' = M_scale * L`!
  let a_jet : Fin K → ℂ := fun j => iteratedDeriv j.val m_tgt ws
  have ha0 : a_jet ⟨0, by omega⟩ = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I := by
    dsimp only [a_jet]; rw [iteratedDeriv_zero, hmTgtWs]
  have haHi (j : Fin K) (hj : 1 ≤ j.val) :
      (Real.pi * (c₁ * (M_scale * L)⁻¹) * ρs) ^ j.val * ‖a_jet j‖ ≤ c₁ := by
    rw [← hτEq]; exact hmTgtJetBd j hj
  obtain ⟨ρ₀, a_box, b_box, haLt, hLtB, hBoxLen, hρCont, hρMeas, hρBds, hρOut, hρInt1,
      hProb, hJetEq, hBallProp⟩ := hBasis (x_c := x_c) hρLo hρHi huBd hL'Ge a_jet ha0 haHi
  -- Align `τs, η, x_c, ws` from `hBasis` with our `τs, η, x_c, ws`!
  rw [← hτEq] at hJetEq hBallProp
  let μ₀ : Measure ℝ := volume.withDensity (fun ξ => ENNReal.ofReal (ρ₀ ξ))
  have hSupp : ∃ R_supp : ℝ, ∀ᵐ ξ : ℝ ∂μ₀, |ξ| ≤ R_supp := by
    refine ⟨max |a_box| |b_box|, ?_⟩
    rw [ae_iff]
    have hSub : {ξ : ℝ | ¬ |ξ| ≤ max |a_box| |b_box|} ⊆ (Icc a_box b_box)ᶜ := by
      intro ξ hξ hIn
      apply hξ
      rw [abs_le]
      exact ⟨by linarith [hIn.1, neg_abs_le a_box, le_max_left |a_box| |b_box|],
             by linarith [hIn.2, le_abs_self b_box, le_max_right |a_box| |b_box|]⟩
    refine measure_mono_null hSub ?_
    dsimp only [μ₀]
    rw [withDensity_apply _ measurableSet_Icc.compl,
      setLIntegral_eq_zero_iff measurableSet_Icc.compl hρMeas.ennreal_ofReal]
    exact ae_of_all _ fun ξ hξ => by rw [hρOut ξ hξ, ENNReal.ofReal_zero]
  have hm0Ws : stieltjesTransform μ₀ ws = (us : ℂ) + ((Real.pi * ρs : ℝ) : ℂ) * Complex.I := by
    have h0 := hJetEq ⟨0, by omega⟩
    simpa only [iteratedDeriv_zero, ha0] using h0
  have hτsPos : 0 < τs := by dsimp only [τs]; positivity
  have hμ₀Ne : μ₀ ≠ 0 := by
    intro h0; have h1 : μ₀ univ = 1 := hProb.measure_univ; rw [h0] at h1; simp at h1
  -- Step 3: Apply `holomorphic_local_subordination_and_inverseHeight` to `μ₀`!
  obtain ⟨S, hMarg1, hMarg2, hS0, hSCD, hSProp, hSRay⟩ :=
    hSubPDE hL hρLo hρHi huBd μ₀ hSupp hm0Ws
      (fun w hw => ⟨(hBallProp w hw).1, (hBallProp w hw).2.1⟩) hμ₀Ne hτsPos
  refine ⟨ρ₀, a_box, b_box, S, haLt, hLtB, hBoxLen, hρCont, hρMeas, hρBds, hρOut, hρInt1,
    hProb, hm0Ws, fun w hw => ⟨(hBallProp w hw).1, (hBallProp w hw).2.1⟩, ?_⟩
  intro _ hμ₀ hτsP y_star Ω_S
  -- Align proof-irrelevant `y_star` and `τs` so all hypotheses refer to `τs, y_star, Ω_S` directly!
  have hτDef : c₀ * L⁻¹ = τs := rfl
  have hyEq : (semicircleFreeConvolutionMeasure μ₀ hμ₀Ne hτsPos).real (Ioi x_star) = y_star := rfl
  rw [hyEq] at hMarg1 hMarg2 hS0 hSCD hSProp hSRay
  rw [hτDef] at hS0 hSCD hSRay
  change ∀ p ∈ Ω_S, 0 < p.1 ∧ SatisfiesInverseHeightEquation S p ∧
    (2 * B)⁻¹ ≤ -inverseHeightPartialY S p ∧ -inverseHeightPartialY S p ≤ 2 * B ∧
    ∀ (hp1 : 0 < p.1), (semicircleFreeConvolutionMeasure μ₀ hμ₀ hp1).real (Ioi (S p)) = p.2 ∧
      deriv (fun t => S (t, p.2)) p.1 = -(semicircleSubordinationTransform μ₀ hμ₀ hp1 (S p : ℂ)).re ∧
      stieltjesSubordination μ₀ hμ₀ hp1 (S p : ℂ) ∈ Metric.ball ws (η / 2) at hSProp
  obtain ⟨R_supp, hSuppAe⟩ := hSupp
  -- Step 4: Shared `O(|y - y_star|^K)` comparison between `(S, S_t)` and `(P₀, P₁)`!
  have hηPos : 0 < η := by dsimp only [η]; positivity
  let r_both : ℝ := min (η / 4) (r_m_tgt * L⁻¹ / 2)
  have hrBothPos : 0 < r_both := lt_min (by positivity) (by positivity)
  have hrBothSub1 : Metric.ball ws r_both ⊆ Metric.ball ws (η / 2) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))
  have hrBothSub2 : Metric.ball ws r_both ⊆ Metric.ball ws (r_m_tgt * L⁻¹) :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith [mul_pos hrmPos (inv_pos.mpr hLPos)]))
  have hm0HolBall : DifferentiableOn ℂ (stieltjesTransform μ₀) (Metric.ball ws r_both) := fun w hw => by
    have h := hasDerivAt_stieltjesPowerIntegral μ₀ 0 (hBallProp w (hrBothSub1 hw)).1
    change HasDerivAt (stieltjesTransform μ₀) _ _ at h
    exact h.differentiableAt.differentiableWithinAt
  have hDiffHol : DifferentiableOn ℂ (fun w => stieltjesTransform μ₀ w - m_tgt w) (Metric.ball ws r_both) :=
    hm0HolBall.sub (hmTgtDiff.mono hrBothSub2)
  obtain ⟨M_tgtK, hMtgtK⟩ : ∃ M_tgtK : ℝ, 0 ≤ M_tgtK ∧ ∀ w ∈ Metric.ball ws r_both,
      ‖iteratedDeriv K m_tgt w‖ ≤ M_tgtK := by
    have hComp : IsCompact (Metric.closedBall ws r_both) := isCompact_closedBall ws r_both
    have hSub : Metric.closedBall ws r_both ⊆ Metric.ball ws (r_m_tgt * L⁻¹) :=
      Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith [mul_pos hrmPos (inv_pos.mpr hLPos)]))
    have hIterD : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n m_tgt) (Metric.ball ws (r_m_tgt * L⁻¹)) := by
      intro n; induction n with
      | zero => simpa only [iteratedDeriv_zero] using hmTgtDiff
      | succ n ihn =>
        have hEq : iteratedDeriv (n + 1) m_tgt = deriv (iteratedDeriv n m_tgt) := iteratedDeriv_succ
        rw [hEq]; exact ihn.deriv Metric.isOpen_ball
    obtain ⟨M, hM⟩ := (hComp.image_of_continuousOn ((hIterD K).continuousOn.norm.mono hSub)).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun w hw =>
      (hM ⟨w, Metric.ball_subset_closedBall hw, rfl⟩).trans (le_max_left _ _)⟩
  let M_d : ℝ := C_deriv * η⁻¹ ^ K + M_tgtK
  have hMdNN : 0 ≤ M_d := add_nonneg (by positivity) hMtgtK.1
  have hDiffPow := complex_norm_le_pow_of_iteratedDeriv_zero K hrBothPos hMdNN hDiffHol
    (fun w hw => by
      rw [iteratedDeriv_sub_of_holomorphic K hrBothPos hm0HolBall (hmTgtDiff.mono hrBothSub2) w hw]
      exact (norm_sub_le _ _).trans (add_le_add
        ((hBallProp w (hrBothSub1 hw)).2.2 K (by omega) (by omega)) (hMtgtK.2 w hw)))
    (fun j hj => by
      have hw0 : ws ∈ Metric.ball ws r_both := Metric.mem_ball_self hrBothPos
      have hEqJ : iteratedDeriv j (stieltjesTransform μ₀) ws = iteratedDeriv j m_tgt ws := hJetEq ⟨j, hj⟩
      rw [iteratedDeriv_sub_of_holomorphic j hrBothPos hm0HolBall (hmTgtDiff.mono hrBothSub2) ws hw0,
        hEqJ, sub_self])
  let P₀ (z : ℝ) : ℝ := ∑ j : Fin K, (w0_jet j / (j.val.factorial : ℝ)) * z ^ j.val
  let P₁ (z : ℝ) : ℝ := ∑ j : Fin K, (w1_jet j / (j.val.factorial : ℝ)) * z ^ j.val
  have hPolyLip : ∀ (c : Fin K → ℝ), ∃ L_P : ℝ, 0 ≤ L_P ∧
      ∀ a b : ℝ, |a| ≤ 2 * B → |b| ≤ 2 * B →
        |(∑ j : Fin K, (c j / (j.val.factorial : ℝ)) * a ^ j.val) -
         (∑ j : Fin K, (c j / (j.val.factorial : ℝ)) * b ^ j.val)| ≤ L_P * |a - b| := by
    intro c
    let P (z : ℝ) : ℝ := ∑ j : Fin K, (c j / (j.val.factorial : ℝ)) * z ^ j.val
    have hCD : ContDiff ℝ 1 P := ContDiff.sum fun j _ => contDiff_const.mul (contDiff_id.pow j.val)
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -(2 * B)) (b := 2 * B)).image_of_continuousOn
      (hCD.continuous_deriv le_rfl).norm.continuousOn).bddAbove
    refine ⟨max M 0, le_max_right _ _, fun a b ha hb => ?_⟩
    simpa only [Real.norm_eq_abs] using (convex_Icc (-(2 * B)) (2 * B)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hCD.differentiable one_ne_zero).differentiableAt)
      (fun z hz => (hM ⟨z, hz, rfl⟩).trans (le_max_left _ _)) (abs_le.mp hb) (abs_le.mp ha)
  obtain ⟨L_P0, hLP0NN, hLP0⟩ := hPolyLip w0_jet
  obtain ⟨L_P1, hLP1NN, hLP1⟩ := hPolyLip w1_jet
  have hτIn : τs ∈ Ioo (τs - r_t * L⁻¹) (τs + r_t * L⁻¹) :=
    ⟨by linarith [mul_pos hrtPos (inv_pos.mpr hLPos)], by linarith [mul_pos hrtPos (inv_pos.mpr hLPos)]⟩
  have hyStarIn : y_star ∈ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹) :=
    ⟨by linarith [mul_pos hryPos (inv_pos.mpr hLPos)], by linarith [mul_pos hryPos (inv_pos.mpr hLPos)]⟩
  have hSyCont : ContinuousAt (fun y : ℝ => S (τs, y)) y_star :=
    ((hSCD.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hτIn, hyStarIn⟩)).comp y_star
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  let r_x_loc : ℝ := min (r_x_tgt * L⁻¹) (r_both / (2 * B))
  have hrxLocPos : 0 < r_x_loc := lt_min (mul_pos hrxPos (inv_pos.mpr hLPos)) (div_pos hrBothPos (by positivity))
  obtain ⟨δ₁, hδ₁Pos, hδ₁Map⟩ := Metric.continuousAt_iff.mp hSyCont r_x_loc hrxLocPos
  have hyTgtContAt : ContinuousAt (fun y : ℝ => y_tgt (S (τs, y))) y_star := by
    have hY0 : ContinuousAt y_tgt (S (τs, y_star)) := by
      rw [hS0]
      exact (hyTgtCont.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (mul_pos hrxPos (inv_pos.mpr hLPos))))).continuousAt
    exact ContinuousAt.comp (g := y_tgt) (f := fun y : ℝ => S (τs, y)) hY0 hSyCont
  obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.continuousAt_iff.mp hyTgtContAt (2 * B) (by positivity)
  let δ₀ : ℝ := min (min (r_y * L⁻¹ / 2) (min δ₁ 1)) δ₂
  have hδ₀Pos : 0 < δ₀ := lt_min (lt_min (by positivity) (lt_min hδ₁Pos zero_lt_one)) hδ₂Pos
  have hStieltjesBall : ∀ w ∈ Metric.ball ws (η / 2),
      HasDerivAt (fun z : ℂ => z - (τs : ℂ) * stieltjesTransform μ₀ z)
        (1 - (τs : ℂ) * deriv (stieltjesTransform μ₀) w) w := fun w hw => by
    have hD := hasDerivAt_stieltjesPowerIntegral μ₀ 0 (hBallProp w hw).1
    change HasDerivAt (stieltjesTransform μ₀) _ _ at hD
    exact (hasDerivAt_id' w).sub (hD.differentiableAt.hasDerivAt.const_mul (τs : ℂ))
  have hΦ0Exp := (complex_ball_inverse (half_pos hηPos)
    (fun w hw => (hStieltjesBall w hw).differentiableAt.differentiableWithinAt) rfl
    (fun w hw => by
      rw [(hStieltjesBall w hw).deriv, sub_sub_cancel_left, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hτsPos.le]
      exact (hBallProp w hw).2.1.trans (by norm_num))).1
  have hSRealLip (y : ℝ) (hy : y ∈ Metric.ball y_star δ₀) : |S (τs, y) - x_star| ≤ 2 * B * |y - y_star| := by
    have hyD : |y - y_star| < δ₀ := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hδ1 : δ₀ ≤ r_y * L⁻¹ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hSeg : Icc (min y y_star) (max y y_star) ⊆ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹) := fun v hv => by
      have hAbs : |v - y_star| < r_y * L⁻¹ := by
        rw [abs_lt]
        rcases le_total y y_star with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hv
          exact ⟨by linarith [hv.1, (abs_lt.mp hyD).1, hδ1, mul_pos hryPos (inv_pos.mpr hLPos)],
                 by linarith [hv.2, mul_pos hryPos (inv_pos.mpr hLPos)]⟩
        · rw [min_eq_right hle, max_eq_left hle] at hv
          exact ⟨by linarith [hv.1, mul_pos hryPos (inv_pos.mpr hLPos)],
                 by linarith [hv.2, (abs_lt.mp hyD).2, hδ1, mul_pos hryPos (inv_pos.mpr hLPos)]⟩
      exact ⟨by linarith [(abs_lt.mp hAbs).1], by linarith [(abs_lt.mp hAbs).2]⟩
    simpa only [Real.norm_eq_abs, hS0] using
      (convex_Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹)).norm_image_sub_le_of_norm_deriv_le
        (f := fun v : ℝ => S (τs, v))
        (fun v hv => ((hSCD.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hτIn, hv⟩)).comp v
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
        (fun v hv => by
          have ⟨_, _, hLo, hHi, _⟩ := hSProp (τs, v) ⟨hτIn, hv⟩
          dsimp only [inverseHeightPartialY] at hLo hHi
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [inv_pos.mpr (by positivity : (0 : ℝ) < 2 * B)])
        (hSeg ⟨min_le_right _ _, le_max_right _ _⟩) (hSeg ⟨min_le_left _ _, le_max_left _ _⟩)
  let C_x : ℝ := 2 * M_d * (2 * B) ^ K
  have hSubBounds (y : ℝ) (hy : y ∈ Metric.ball y_star δ₀) :
      let x := S (τs, y)
      ‖semicircleSubordinationTransform μ₀ hμ₀ hτsP (x : ℂ) -
        (((-P₁ (y_tgt x) : ℝ) : ℂ) + ((Real.pi * (-deriv y_tgt x) : ℝ) : ℂ) * Complex.I)‖ ≤
        C_x * |x - x_star| ^ K := by
    intro x
    have hyD : |y - y_star| < δ₀ := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hxLoc : x ∈ Metric.ball x_star r_x_loc := by
      rw [← hS0]
      exact hδ₁Map (Metric.mem_ball.mpr (by
        rw [Real.dist_eq]; exact hyD.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have ⟨_, _, _, hmMatch, hwDist⟩ := hTgtPt x (Metric.ball_subset_ball (min_le_left _ _) hxLoc)
    let g_x : ℂ := ((-P₁ (y_tgt x) : ℝ) : ℂ) + ((Real.pi * (-deriv y_tgt x) : ℝ) : ℂ) * Complex.I
    let w_x : ℂ := (x : ℂ) + (τs : ℂ) * g_x
    have hwxInBoth : w_x ∈ Metric.ball ws r_both := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hxD : |x - x_star| < r_x_loc := by simpa only [Metric.mem_ball, Real.dist_eq] using hxLoc
      calc ‖w_x - ws‖ ≤ (2 * B) * |x - x_star| := hwDist
        _ < (2 * B) * (r_both / (2 * B)) := by gcongr; exact hxD.trans_le (min_le_right _ _)
        _ = r_both := by field_simp [hBPos.ne']
    have hyIn : y ∈ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹) := by
      have h1 : δ₀ ≤ r_y * L⁻¹ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      exact ⟨by linarith [(abs_lt.mp hyD).1, mul_pos hryPos (inv_pos.mpr hLPos)],
             by linarith [(abs_lt.mp hyD).2, mul_pos hryPos (inv_pos.mpr hLPos)]⟩
    let w_sub : ℂ := stieltjesSubordination μ₀ hμ₀ hτsP (x : ℂ)
    have hwSubIn : w_sub ∈ Metric.ball ws (η / 2) := (hSProp (τs, y) ⟨hτIn, hyIn⟩).2.2.2.2 hτsP |>.2.2
    have hwSubChar : w_sub - (τs : ℂ) * stieltjesTransform μ₀ w_sub = (x : ℂ) :=
      stieltjesCharacteristic_subordination_eq μ₀ hμ₀ hτsP (by simp : (0 : ℝ) ≤ (x : ℂ).im)
    have hExp := hΦ0Exp w_x (hrBothSub1 hwxInBoth) w_sub hwSubIn
    have hΦDiff : (w_x - (τs : ℂ) * stieltjesTransform μ₀ w_x) -
        (w_sub - (τs : ℂ) * stieltjesTransform μ₀ w_sub) =
        (τs : ℂ) * (m_tgt w_x - stieltjesTransform μ₀ w_x) := by
      have hMatchEq : m_tgt w_x = g_x := hmMatch
      rw [hwSubChar, hMatchEq]; dsimp only [w_x]; ring
    rw [hΦDiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτsPos.le,
      norm_sub_rev (m_tgt w_x)] at hExp
    have hmLip := (convex_ball ws (η / 2)).norm_image_sub_le_of_norm_deriv_le
      (f := stieltjesTransform μ₀)
      (fun w hw => by
        have h := hasDerivAt_stieltjesPowerIntegral μ₀ 0 (hBallProp w hw).1
        change HasDerivAt (stieltjesTransform μ₀) _ _ at h; exact h.differentiableAt)
      (fun w hw => by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * τs)]
        calc ‖deriv (stieltjesTransform μ₀) w‖ * (4 * τs)
            = 4 * (τs * ‖deriv (stieltjesTransform μ₀) w‖) := by ring
          _ ≤ 4 * (1 / 4) := by linarith [(hBallProp w hw).2.1]
          _ = 1 := by norm_num)
      hwSubIn (hrBothSub1 hwxInBoth)
    have hStep1 : ‖stieltjesTransform μ₀ w_x - stieltjesTransform μ₀ w_sub‖ ≤
        (2 / 5) * ‖stieltjesTransform μ₀ w_x - m_tgt w_x‖ := by
      have hwClose : ‖w_x - w_sub‖ ≤ (8 / 5) * τs * ‖stieltjesTransform μ₀ w_x - m_tgt w_x‖ := by
        linarith
      calc ‖stieltjesTransform μ₀ w_x - stieltjesTransform μ₀ w_sub‖
          ≤ (1 / (4 * τs)) * ‖w_x - w_sub‖ := hmLip
        _ ≤ (1 / (4 * τs)) * ((8 / 5) * τs * ‖stieltjesTransform μ₀ w_x - m_tgt w_x‖) :=
            mul_le_mul_of_nonneg_left hwClose (by positivity)
        _ = (2 / 5) * ‖stieltjesTransform μ₀ w_x - m_tgt w_x‖ := by field_simp [hτsPos.ne']; ring
    have hTri : ‖stieltjesTransform μ₀ w_sub - m_tgt w_x‖ ≤
        (7 / 5) * ‖stieltjesTransform μ₀ w_x - m_tgt w_x‖ := by
      calc _ = ‖(stieltjesTransform μ₀ w_sub - stieltjesTransform μ₀ w_x) +
               (stieltjesTransform μ₀ w_x - m_tgt w_x)‖ := by ring_nf
        _ ≤ ‖stieltjesTransform μ₀ w_x - stieltjesTransform μ₀ w_sub‖ +
            ‖stieltjesTransform μ₀ w_x - m_tgt w_x‖ := by rw [← norm_sub_rev]; exact norm_add_le _ _
        _ ≤ (7 / 5) * ‖stieltjesTransform μ₀ w_x - m_tgt w_x‖ := by linarith
    have hFinal : ‖stieltjesTransform μ₀ w_sub - m_tgt w_x‖ ≤ C_x * |x - x_star| ^ K := by
      have hM1 : M_d * ‖w_x - ws‖ ^ K ≤ M_d * (2 * B * |x - x_star|) ^ K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwDist K) hMdNN
      have hCnn : 0 ≤ M_d * (2 * B * |x - x_star|) ^ K :=
        mul_nonneg hMdNN (pow_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) (abs_nonneg _)) K)
      calc _ ≤ (7 / 5) * (M_d * ‖w_x - ws‖ ^ K) :=
            hTri.trans (mul_le_mul_of_nonneg_left (hDiffPow w_x hwxInBoth) (by norm_num))
        _ ≤ (7 / 5) * (M_d * (2 * B * |x - x_star|) ^ K) :=
            mul_le_mul_of_nonneg_left hM1 (by norm_num)
        _ ≤ 2 * (M_d * (2 * B * |x - x_star|) ^ K) :=
            mul_le_mul_of_nonneg_right (by norm_num) hCnn
        _ = C_x * |x - x_star| ^ K := by dsimp only [C_x]; rw [mul_pow]; ring
    have hMatchEq : m_tgt w_x = g_x := hmMatch
    simpa only [semicircleSubordinationTransform, Function.comp_apply, hMatchEq, w_sub, g_x] using hFinal
  have hYClose (y : ℝ) (hy : y ∈ Metric.ball y_star δ₀) :
      |(y - y_star) - y_tgt (S (τs, y))| ≤ (C_x / Real.pi) * (2 * B) ^ (K + 1) * |y - y_star| ^ K := by
    let x := S (τs, y)
    have hyD : |y - y_star| < δ₀ := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hyIn : y ∈ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹) := by
      have h1 : δ₀ ≤ r_y * L⁻¹ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      exact ⟨by linarith [(abs_lt.mp hyD).1, mul_pos hryPos (inv_pos.mpr hLPos)],
             by linarith [(abs_lt.mp hyD).2, mul_pos hryPos (inv_pos.mpr hLPos)]⟩
    have hxLoc : x ∈ Metric.ball x_star r_x_loc := by
      rw [← hS0]
      exact hδ₁Map (Metric.mem_ball.mpr (by
        rw [Real.dist_eq]; exact hyD.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    let ν_s := semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsP
    haveI : IsFiniteMeasure ν_s := isFiniteMeasure_semicircleFreeConvolutionMeasure μ₀ hμ₀ hτsP hSuppAe
    have hTailInt : y - y_star = -(∫ ξ in x_star..x, semicircleConvolutionDensity μ₀ hμ₀ hτsP ξ) := by
      have hEy : ν_s.real (Ioi x) = y := (hSProp (τs, y) ⟨hτIn, hyIn⟩).2.2.2.2 hτsP |>.1
      have hTD (a b : ℝ) (hab : a ≤ b) :
          ν_s.real (Ioi a) - ν_s.real (Ioi b) = ∫ ξ in a..b, semicircleConvolutionDensity μ₀ hμ₀ hτsP ξ := by
        have hUnion : Ioi a = Ioc a b ∪ Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
        have hDisj : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr fun ξ h1 h2 => not_lt_of_ge h1.2 h2
        have hAdd : ν_s.real (Ioi a) = ν_s.real (Ioc a b) + ν_s.real (Ioi b) := by
          rw [hUnion, measureReal_union hDisj measurableSet_Ioi]
        have hIoc : ν_s.real (Ioc a b) = ∫ ξ in a..b, semicircleConvolutionDensity μ₀ hμ₀ hτsP ξ := by
          rw [intervalIntegral.integral_of_le hab]; dsimp only [ν_s, semicircleFreeConvolutionMeasure]
          rw [measureReal_def, withDensity_apply _ measurableSet_Ioc,
            ← integral_eq_lintegral_of_nonneg_ae
              (ae_of_all _ fun ξ => semicircleConvolutionDensity_nonneg μ₀ hμ₀ hτsP ξ)
              (continuous_semicircleConvolutionDensity μ₀ hμ₀ hτsP).aestronglyMeasurable]
        linarith
      dsimp only [y_star, ν_s] at hEy hTD ⊢
      rcases le_total x_star x with hle | hle
      · linarith [hTD x_star x hle]
      · rw [intervalIntegral.integral_symm]; linarith [hTD x x_star hle]
    have hSeg : uIcc x_star x ⊆ Metric.ball x_star (r_x_tgt * L⁻¹) := fun ξ hξ => by
      have hxB : |x - x_star| < r_x_tgt * L⁻¹ := by
        simpa only [Metric.mem_ball, Real.dist_eq] using Metric.ball_subset_ball (min_le_left _ _) hxLoc
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rcases le_total x_star x with hle | hle
      · rw [Set.uIcc_of_le hle] at hξ
        exact ⟨by linarith [hξ.1, hle, (abs_lt.mp hxB).1, (abs_lt.mp hxB).2],
               by linarith [hξ.2, hle, (abs_lt.mp hxB).1, (abs_lt.mp hxB).2]⟩
      · rw [Set.uIcc_of_ge hle] at hξ
        exact ⟨by linarith [hξ.1, hle, (abs_lt.mp hxB).1, (abs_lt.mp hxB).2],
               by linarith [hξ.2, hle, (abs_lt.mp hxB).1, (abs_lt.mp hxB).2]⟩
    have hContD : ContinuousOn (deriv y_tgt) (uIcc x_star x) :=
      ((hyTgtCont.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl).mono hSeg
    have hyTgtInt : y_tgt x = ∫ ξ in x_star..x, deriv y_tgt ξ := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ξ hξ => ((hyTgtCont.contDiffAt (Metric.isOpen_ball.mem_nhds (hSeg hξ))).differentiableAt (by simp)).hasDerivAt)
        (hContD.intervalIntegrable (μ := volume))
      rw [hFTC, hyTgt0, sub_zero]
    have hDiffInt : (y - y_star) - y_tgt x =
        ∫ ξ in x_star..x, (-semicircleConvolutionDensity μ₀ hμ₀ hτsP ξ - deriv y_tgt ξ) := by
      have hNeg : IntervalIntegrable (fun ξ => -semicircleConvolutionDensity μ₀ hμ₀ hτsP ξ)
          volume x_star x :=
        (continuous_semicircleConvolutionDensity μ₀ hμ₀ hτsP).neg.intervalIntegrable _ _
      rw [hTailInt, hyTgtInt, ← intervalIntegral.integral_neg,
        ← intervalIntegral.integral_sub hNeg (hContD.intervalIntegrable (μ := volume))]
    have hIntegrand (ξ : ℝ) (hξ : ξ ∈ uIoc x_star x) :
        ‖-semicircleConvolutionDensity μ₀ hμ₀ hτsP ξ - deriv y_tgt ξ‖ ≤ (C_x / Real.pi) * |x - x_star| ^ K := by
      have hξIcc : ξ ∈ uIcc x_star x := Set.Ioc_subset_Icc_self hξ
      have hSegY : uIcc y_star y ⊆ Metric.ball y_star δ₀ := fun v hv => by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        rcases le_total y_star y with hle | hle
        · rw [Set.uIcc_of_le hle] at hv
          exact ⟨by linarith [hv.1, hle, (abs_lt.mp hyD).1, (abs_lt.mp hyD).2],
                 by linarith [hv.2, hle, (abs_lt.mp hyD).1, (abs_lt.mp hyD).2]⟩
        · rw [Set.uIcc_of_ge hle] at hv
          exact ⟨by linarith [hv.1, hle, (abs_lt.mp hyD).1, (abs_lt.mp hyD).2],
                 by linarith [hv.2, hle, (abs_lt.mp hyD).1, (abs_lt.mp hyD).2]⟩
      have hContS : ContinuousOn (fun v => S (τs, v)) (uIcc y_star y) := fun v hv => by
        have hvD : |v - y_star| < δ₀ := by simpa only [Metric.mem_ball, Real.dist_eq] using hSegY hv
        have h1 : δ₀ ≤ r_y * L⁻¹ / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hvIn : v ∈ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹) :=
          ⟨by linarith [(abs_lt.mp hvD).1, mul_pos hryPos (inv_pos.mpr hLPos)],
           by linarith [(abs_lt.mp hvD).2, mul_pos hryPos (inv_pos.mpr hLPos)]⟩
        exact ((hSCD.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hτIn, hvIn⟩)).comp v
          (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
      obtain ⟨v, hvSeg, hvEq⟩ := (by have h1 := intermediate_value_uIcc hContS; rw [hS0] at h1; exact h1 hξIcc)
      have hSub := hSubBounds v (hSegY hvSeg); dsimp only at hSub hvEq; rw [hvEq] at hSub
      have hImLe := (Complex.abs_im_le_norm _).trans hSub
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at hImLe
      have hAbsEq : |-semicircleConvolutionDensity μ₀ hμ₀ hτsP ξ - deriv y_tgt ξ| =
          |(semicircleSubordinationTransform μ₀ hμ₀ hτsP (ξ : ℂ)).im - Real.pi * (-deriv y_tgt ξ)| / Real.pi := by
        dsimp only [semicircleConvolutionDensity]
        rw [show -((semicircleSubordinationTransform μ₀ hμ₀ hτsP (ξ : ℂ)).im / Real.pi) - deriv y_tgt ξ =
            -((semicircleSubordinationTransform μ₀ hμ₀ hτsP (ξ : ℂ)).im - Real.pi * (-deriv y_tgt ξ)) / Real.pi by
              field_simp [Real.pi_ne_zero]; ring,
          abs_div, abs_neg, abs_of_pos Real.pi_pos]
      have hξDist : |ξ - x_star| ≤ |x - x_star| := by
        rcases le_total x_star x with hle | hle
        · rw [Set.uIcc_of_le hle] at hξIcc
          rw [abs_of_nonneg (sub_nonneg.mpr hξIcc.1), abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [hξIcc.2]
        · rw [Set.uIcc_of_ge hle] at hξIcc
          rw [abs_of_nonpos (sub_nonpos.mpr hξIcc.2), abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [hξIcc.1]
      rw [Real.norm_eq_abs, hAbsEq]
      calc _ ≤ (C_x * |ξ - x_star| ^ K) / Real.pi := div_le_div_of_nonneg_right hImLe Real.pi_pos.le
        _ ≤ (C_x * |x - x_star| ^ K) / Real.pi :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hξDist K) (by dsimp only [C_x]; positivity))
              Real.pi_pos.le
        _ = (C_x / Real.pi) * |x - x_star| ^ K := by ring
    rw [hDiffInt]
    have hIntBd := intervalIntegral.norm_integral_le_of_norm_le_const hIntegrand
    rw [Real.norm_eq_abs] at hIntBd
    have hxLip := hSRealLip y hy
    have hyLe1 : |y - y_star| ≤ 1 := hyD.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc _ ≤ (C_x / Real.pi) * |x - x_star| ^ (K + 1) := by rw [pow_succ]; linarith
      _ ≤ (C_x / Real.pi) * (2 * B * |y - y_star|) ^ (K + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxLip (K + 1)) (by dsimp only [C_x]; positivity)
      _ = (C_x / Real.pi) * (2 * B) ^ (K + 1) * (|y - y_star| ^ K * |y - y_star|) := by rw [mul_pow, pow_succ]; ring
      _ ≤ (C_x / Real.pi) * (2 * B) ^ (K + 1) * (|y - y_star| ^ K * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyLe1 (pow_nonneg (abs_nonneg _) K))
            (by dsimp only [C_x]; positivity)
      _ = (C_x / Real.pi) * (2 * B) ^ (K + 1) * |y - y_star| ^ K := by ring
  refine ⟨hMarg1, hMarg2, hS0, hSCD, fun p hp => ?_, ?_, ?_, ?_⟩
  · obtain ⟨hp1, hPDE, hSLo, hSHi, hP2⟩ := hSProp p hp
    exact ⟨hp1, hPDE, hSLo, hSHi, fun hp1' => (hP2 hp1').1⟩
  -- 4A. Match `w0_jet`:
  · have hEq0 := iteratedDeriv_eq_of_sub_le_pow (K := K) hδ₀Pos
      (f := fun y : ℝ => S (τs, y)) (g := fun y : ℝ => P₀ (y - y_star)) (x₀ := y_star)
      (C := L_P0 * ((C_x / Real.pi) * (2 * B) ^ (K + 1)))
      (((hSCD.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hτIn, hyStarIn⟩)).comp y_star
        (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr le_top))
      (ContDiffAt.sum fun (i : Fin K) _ => contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow i.val))
      (fun y hy => by
        have hyD : |y - y_star| < δ₀ := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
        have hxLoc : S (τs, y) ∈ Metric.ball x_star r_x_loc := by
          rw [← hS0]
          exact hδ₁Map (Metric.mem_ball.mpr (by
            rw [Real.dist_eq]; exact hyD.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
        have hP0S : P₀ (y_tgt (S (τs, y))) = S (τs, y) :=
          (hTgtPt (S (τs, y)) (Metric.ball_subset_ball (min_le_left _ _) hxLoc)).1
        have haBd : |y_tgt (S (τs, y))| ≤ 2 * B := by
          have h1 := hδ₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
          rw [hS0, hyTgt0, Real.dist_eq, sub_zero] at h1; exact h1.le
        have hbBd : |y - y_star| ≤ 2 * B := by
          have h1 : |y - y_star| ≤ 1 := hyD.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          linarith
        rw [← hP0S]
        calc |P₀ (y_tgt (S (τs, y))) - P₀ (y - y_star)|
            ≤ L_P0 * |y_tgt (S (τs, y)) - (y - y_star)| := hLP0 _ _ haBd hbBd
          _ = L_P0 * |(y - y_star) - y_tgt (S (τs, y))| := by rw [abs_sub_comm]
          _ ≤ L_P0 * ((C_x / Real.pi) * (2 * B) ^ (K + 1) * |y - y_star| ^ K) :=
              mul_le_mul_of_nonneg_left (hYClose y hy) hLP0NN
          _ = L_P0 * ((C_x / Real.pi) * (2 * B) ^ (K + 1)) * |y - y_star| ^ K := by ring)
    intro j
    rw [hEq0 j.val j.isLt]
    exact iteratedDeriv_taylor_poly K w0_jet y_star j
  -- 4B. Match `w1_jet`:
  · have hVelCD : ContDiffAt ℝ K (fun y : ℝ => deriv (fun t : ℝ => S (t, y)) τs) y_star := by
      have hEqEv : (fun y : ℝ => deriv (fun t : ℝ => S (t, y)) τs) =ᶠ[𝓝 y_star]
          (fun y : ℝ => fderiv ℝ S (τs, y) (1, 0)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hyStarIn] with y hy
        have hF : HasFDerivAt S (fderiv ℝ S (τs, y)) (τs, y) :=
          ((hSCD.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hτIn, hy⟩)).differentiableAt (by simp)).hasFDerivAt
        exact (hF.comp_hasDerivAt τs ((hasDerivAt_id' τs).prodMk (hasDerivAt_const τs y))).deriv
      have hFD : ContDiffAt ℝ K (fun y : ℝ => fderiv ℝ S (τs, y) (1, 0)) y_star := by
        have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => fderiv ℝ S p) (τs, y_star) :=
          (hSCD.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hτIn, hyStarIn⟩)).fderiv_right (by simp)
        exact ((h1.comp y_star (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const).of_le
          (WithTop.coe_le_coe.mpr le_top)
      exact hFD.congr_of_eventuallyEq hEqEv
    have hEq1 := iteratedDeriv_eq_of_sub_le_pow (K := K) hδ₀Pos
      (f := fun y : ℝ => deriv (fun t : ℝ => S (t, y)) τs)
      (g := fun y : ℝ => P₁ (y - y_star)) (x₀ := y_star)
      (C := C_x * (2 * B) ^ K + L_P1 * ((C_x / Real.pi) * (2 * B) ^ (K + 1)))
      hVelCD
      (ContDiffAt.sum fun (i : Fin K) _ => contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow i.val))
      (fun y hy => by
        have hyD : |y - y_star| < δ₀ := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
        have hyIn : y ∈ Ioo (y_star - r_y * L⁻¹) (y_star + r_y * L⁻¹) := by
          have h1 : δ₀ ≤ r_y * L⁻¹ / 2 := (min_le_left _ _).trans (min_le_left _ _)
          exact ⟨by linarith [(abs_lt.mp hyD).1, mul_pos hryPos (inv_pos.mpr hLPos)],
                 by linarith [(abs_lt.mp hyD).2, mul_pos hryPos (inv_pos.mpr hLPos)]⟩
        have hVel : deriv (fun t : ℝ => S (t, y)) τs =
            -(semicircleSubordinationTransform μ₀ hμ₀ hτsP (S (τs, y) : ℂ)).re :=
          (hSProp (τs, y) ⟨hτIn, hyIn⟩).2.2.2.2 hτsP |>.2.1
        have hReLe := (Complex.abs_re_le_norm _).trans (hSubBounds y hy)
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, Complex.ofReal_im] at hReLe
        have hT1 : |deriv (fun t : ℝ => S (t, y)) τs - P₁ (y_tgt (S (τs, y)))| ≤ C_x * (2 * B) ^ K * |y - y_star| ^ K := by
          rw [hVel, show -(semicircleSubordinationTransform μ₀ hμ₀ hτsP (S (τs, y) : ℂ)).re - P₁ (y_tgt (S (τs, y))) =
              -((semicircleSubordinationTransform μ₀ hμ₀ hτsP (S (τs, y) : ℂ)).re - (-P₁ (y_tgt (S (τs, y))))) by ring,
            abs_neg]
          calc _ ≤ C_x * |S (τs, y) - x_star| ^ K := hReLe
            _ ≤ C_x * (2 * B * |y - y_star|) ^ K :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hSRealLip y hy) K)
                  (by dsimp only [C_x]; positivity)
            _ = C_x * (2 * B) ^ K * |y - y_star| ^ K := by rw [mul_pow]; ring
        have haBd : |y_tgt (S (τs, y))| ≤ 2 * B := by
          have h1 := hδ₂ (Metric.ball_subset_ball (min_le_right _ _) hy)
          rw [hS0, hyTgt0, Real.dist_eq, sub_zero] at h1; exact h1.le
        have hbBd : |y - y_star| ≤ 2 * B := by
          have h1 : |y - y_star| ≤ 1 := hyD.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          linarith
        have hT2 : |P₁ (y_tgt (S (τs, y))) - P₁ (y - y_star)| ≤
            L_P1 * ((C_x / Real.pi) * (2 * B) ^ (K + 1)) * |y - y_star| ^ K := by
          calc _ ≤ L_P1 * |y_tgt (S (τs, y)) - (y - y_star)| := hLP1 _ _ haBd hbBd
            _ = L_P1 * |(y - y_star) - y_tgt (S (τs, y))| := by rw [abs_sub_comm]
            _ ≤ L_P1 * ((C_x / Real.pi) * (2 * B) ^ (K + 1) * |y - y_star| ^ K) :=
                mul_le_mul_of_nonneg_left (hYClose y hy) hLP1NN
            _ = L_P1 * ((C_x / Real.pi) * (2 * B) ^ (K + 1)) * |y - y_star| ^ K := by ring
        calc |deriv (fun t : ℝ => S (t, y)) τs - P₁ (y - y_star)|
            ≤ |deriv (fun t : ℝ => S (t, y)) τs - P₁ (y_tgt (S (τs, y)))| +
              |P₁ (y_tgt (S (τs, y))) - P₁ (y - y_star)| := abs_sub_le _ _ _
          _ ≤ (C_x * (2 * B) ^ K + L_P1 * ((C_x / Real.pi) * (2 * B) ^ (K + 1))) * |y - y_star| ^ K := by linarith)
    intro j
    rw [hEq1 j.val j.isLt]
    exact iteratedDeriv_taylor_poly K w1_jet y_star j
  -- Step 5: Ray derivative bound with uniform `C_S := ∑ k ≤ K, C_ray k`!
  · intro k hk1 hkK Δt Δy hΔt hΔy u hu
    have hCk : C_ray k ≤ C_S :=
      Finset.single_le_sum (f := C_ray) (fun i _ => (hCrayPos i).le) (Finset.mem_range.mpr (by omega))
    exact (hSRay k hk1 Δt Δy hΔt hΔy u hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCk (inv_nonneg.mpr hLPos.le))
        (pow_nonneg (mul_nonneg hLPos.le (le_trans (abs_nonneg Δt) (le_max_left _ _))) k))

end

end AggarwalHuang
