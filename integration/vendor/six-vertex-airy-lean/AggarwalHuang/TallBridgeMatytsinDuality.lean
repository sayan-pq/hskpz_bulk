import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import AggarwalHuang.TallBridgeMatytsinContinuum

/-!
# Continuum Matytsin Variational Duality and Exact Tricomi Identity

Completes the continuum variational analysis for Milestone 3 Target 1:
1. `SmoothCompactTest φ`, `divDiffSpatial`, `matytsinDualJ`, `benamouBrenierDual`, and basic
   closure/continuity properties.
2. Symmetric time-mollification `g_{ε, h}` of the regularized log-potential against a
   `TallBridgeRegularLimit`, yielding the exact variational lower bound (`matytsinDual_lower_bound`):
   `benamouBrenierDual ν ψ + (π² / 6) ∫₀¹ ∫ ρ³ + logEnergy ρ₁ - logEnergy ρ₀ ≤ sup_φ matytsinDualJ ν φ`,
   together with `L³` integrability of `regularLimitDensity ν`.
3. Exact Tricomi identity `(1 / 2) ∫ (H f)² f = (π² / 6) ∫ f³` for compactly supported `C^∞`
   functions and the exact identity `dysonFlowAction flow = (1/2) ∫₀¹ ∫ u² ρ + (π²/6) ∫₀¹ ∫ ρ³ +
   logEnergy (flow.ρ 1) - logEnergy (flow.ρ 0)` for every `SmoothHydroFlow M R₀`.
-/

namespace AggarwalHuang

open Set Filter MeasureTheory ProbabilityTheory
open SixVertexJams.Brownian SixVertexJams.Dyson SixVertexJams.LineEnsemble
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators

noncomputable section

private theorem contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact contDiffOn_univ.mp (ih.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))

private theorem iteratedDeriv_zero_fun (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) := funext ih
    rw [hEq, deriv_const]

private theorem iteratedDeriv_const_mul_fun (c : ℝ) (f : ℝ → ℝ) (k : ℕ)
    (hf : ContDiff ℝ k f) (x : ℝ) :
    iteratedDeriv k (fun y => c * f y) x = c * iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hEq : iteratedDeriv k (fun y => c * f y) = fun y => c * iteratedDeriv k f y :=
      funext fun y => ih hfk y
    rw [iteratedDeriv_succ, hEq, iteratedDeriv_succ]
    have hDiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)) x
    exact deriv_const_mul c hDiff

private theorem iteratedDeriv_add_fun {f g : ℝ → ℝ} (k : ℕ)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (x : ℝ) :
    iteratedDeriv k (fun y => f y + g y) x = iteratedDeriv k f x + iteratedDeriv k g x := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hfk : ContDiff ℝ k f := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hgk : ContDiff ℝ k g := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hEq : iteratedDeriv k (fun y => f y + g y) = fun y => iteratedDeriv k f y + iteratedDeriv k g y :=
      funext fun y => ih hfk hgk y
    rw [iteratedDeriv_succ, hEq, iteratedDeriv_succ, iteratedDeriv_succ]
    have hdf : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      (hf.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)) x
    have hdg : DifferentiableAt ℝ (iteratedDeriv k g) x :=
      (hg.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k)) x
    exact deriv_add hdf hdg

private theorem abs_integral_le_integral_abs' {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

private theorem setIntegral_Iio_zero_eq_Ioi_neg (F : ℝ → ℝ) :
    (∫ u in Iio (0 : ℝ), F u) = ∫ u in Ioi (0 : ℝ), F (-u) := by
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun y => F (-y)) (Ioi (0 : ℝ))
  have hPre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext u; simp
  rw [hPre] at h1
  simpa only [neg_neg] using h1

private theorem iteratedDeriv_4_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) (x : ℝ) :
    iteratedDeriv 4 (fun y => f y * g y) x =
      f x * iteratedDeriv 4 g x +
      4 * iteratedDeriv 1 f x * iteratedDeriv 3 g x +
      6 * iteratedDeriv 2 f x * iteratedDeriv 2 g x +
      4 * iteratedDeriv 3 f x * iteratedDeriv 1 g x +
      iteratedDeriv 4 f x * g x := by
  have hdf (k : ℕ) (hk : k < 4) : Differentiable ℝ (iteratedDeriv k f) :=
    hf.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hdg (k : ℕ) (hk : k < 4) : Differentiable ℝ (iteratedDeriv k g) :=
    hg.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hdf0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdg0 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hD1 : iteratedDeriv 1 (fun y => f y * g y) =
      fun y => iteratedDeriv 1 f y * g y + f y * iteratedDeriv 1 g y := by
    funext y
    rw [iteratedDeriv_one, ((hdf0 y).hasDerivAt.fun_mul (hdg0 y).hasDerivAt).deriv,
      iteratedDeriv_one, iteratedDeriv_one]
  have hD2 : iteratedDeriv 2 (fun y => f y * g y) =
      fun y => iteratedDeriv 2 f y * g y + 2 * (iteratedDeriv 1 f y * iteratedDeriv 1 g y) +
        f y * iteratedDeriv 2 g y := by
    funext y
    rw [iteratedDeriv_succ, hD1]
    have ha := ((hdf 1 (by omega) y).hasDerivAt.fun_mul (hdg0 y).hasDerivAt).fun_add
      ((hdf0 y).hasDerivAt.fun_mul (hdg 1 (by omega) y).hasDerivAt)
    have hEq := ha.deriv
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hEq ⊢
    linarith only [hEq]
  have hD3 : iteratedDeriv 3 (fun y => f y * g y) =
      fun y => iteratedDeriv 3 f y * g y + 3 * (iteratedDeriv 2 f y * iteratedDeriv 1 g y) +
        3 * (iteratedDeriv 1 f y * iteratedDeriv 2 g y) + f y * iteratedDeriv 3 g y := by
    funext y
    rw [iteratedDeriv_succ, hD2]
    have h1 := (hdf 2 (by omega) y).hasDerivAt.fun_mul (hdg0 y).hasDerivAt
    have h2 := ((hdf 1 (by omega) y).hasDerivAt.fun_mul (hdg 1 (by omega) y).hasDerivAt).const_mul (2 : ℝ)
    have h3 := (hdf0 y).hasDerivAt.fun_mul (hdg 2 (by omega) y).hasDerivAt
    have hEq := ((h1.fun_add h2).fun_add h3).deriv
    simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hEq ⊢
    linarith only [hEq]
  rw [iteratedDeriv_succ, hD3]
  have h1 := (hdf 3 (by omega) x).hasDerivAt.fun_mul (hdg0 x).hasDerivAt
  have h2 := ((hdf 2 (by omega) x).hasDerivAt.fun_mul (hdg 1 (by omega) x).hasDerivAt).const_mul (3 : ℝ)
  have h3 := ((hdf 1 (by omega) x).hasDerivAt.fun_mul (hdg 2 (by omega) x).hasDerivAt).const_mul (3 : ℝ)
  have h4 := (hdf0 x).hasDerivAt.fun_mul (hdg 3 (by omega) x).hasDerivAt
  have hEq := (((h1.fun_add h2).fun_add h3).fun_add h4).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at hEq ⊢
  linarith only [hEq]

/-! ### Part 1: Test Functions, Divided Differences, and Dual Functionals -/

/-- Spatial divided difference `(φ_x(t, x) - φ_x(t, y)) / (x - y)`, continuously extended
to `φ_{xx}(t, x)` on the diagonal `x = y`. -/
def divDiffSpatial (φ : ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  if x = y then deriv (deriv (φ t)) x else (deriv (φ t) x - deriv (φ t) y) / (x - y)

/-- Integral representation `divDiffSpatial φ t x y = ∫₀¹ φ_{xx}(t, y + θ (x - y)) dθ`
for any `C²` spatial slice `φ t`. -/
theorem divDiffSpatial_eq_integral {φ : ℝ → ℝ → ℝ} {t : ℝ}
    (hCD : ContDiff ℝ 2 (φ t)) (x y : ℝ) :
    divDiffSpatial φ t x y = ∫ θ in (0 : ℝ)..1, deriv (deriv (φ t)) (y + θ * (x - y)) := by
  unfold divDiffSpatial
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have hDiff1 : Differentiable ℝ (deriv (φ t)) := by
      simpa only [iteratedDeriv_one] using hCD.differentiable_iteratedDeriv 1 (by norm_num)
    have hCont2 : Continuous (deriv (deriv (φ t))) := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hCD.continuous_iteratedDeriv 2 le_rfl
    have hDeriv (θ : ℝ) : HasDerivAt (fun s => deriv (φ t) (y + s * (x - y)))
        (deriv (deriv (φ t)) (y + θ * (x - y)) * (x - y)) θ := by
      have hIn : HasDerivAt (fun s => y + s * (x - y)) (1 * (x - y)) θ :=
        ((hasDerivAt_id θ).mul_const (x - y)).const_add y
      simpa only [Function.comp_def, one_mul] using! (hDiff1 (y + θ * (x - y))).hasDerivAt.comp θ hIn
    have hInt : IntervalIntegrable (fun θ => deriv (deriv (φ t)) (y + θ * (x - y)) * (x - y)) volume 0 1 :=
      ((hCont2.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const).intervalIntegrable 0 1
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun θ _ => hDeriv θ) hInt
    simp only [one_mul, zero_mul, add_zero, add_sub_cancel] at hFTC
    rw [intervalIntegral.integral_mul_const] at hFTC
    have hNe : x - y ≠ 0 := sub_ne_zero.mpr hxy
    exact ((eq_div_iff hNe).mpr hFTC).symm

/-- Admissible smooth compactly-supported test functions on `[0, 1] × ℝ` for the continuum
Matytsin and Benamou–Brenier dual functionals. -/
structure SmoothCompactTest (φ : ℝ → ℝ → ℝ) : Prop where
  hSupp : ∃ R > (0 : ℝ), ∀ t x, R < |x| → φ t x = 0
  hSpaceCD : ∀ t, ContDiff ℝ 4 (φ t)
  hCont0 : Continuous (Function.uncurry φ)
  hCont1 : Continuous (Function.uncurry fun t => deriv (φ t))
  hCont2 : Continuous (Function.uncurry fun t => deriv (deriv (φ t)))
  hBnd4 : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |iteratedDeriv 4 (φ t) x| ≤ C
  hTimeCD : ∀ x, ContDiff ℝ 2 (fun t => φ t x)
  hContT : Continuous (Function.uncurry fun t x => deriv (fun s => φ s x) t)
  hContTT : Continuous (Function.uncurry fun t x => deriv (deriv (fun s => φ s x)) t)
  hTimeSpaceLip : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
    |deriv (fun s => φ s x) t - deriv (fun s => φ s y) t| ≤ C * |x - y|

def SmoothCompactTest.R {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) : ℝ :=
  Classical.choose hφ.hSupp

theorem SmoothCompactTest.hR {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) : 0 < hφ.R :=
  (Classical.choose_spec hφ.hSupp).1

theorem SmoothCompactTest.supp {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) :
    ∀ t x, hφ.R < |x| → φ t x = 0 :=
  (Classical.choose_spec hφ.hSupp).2

/-- Helper: `SmoothCompactTest` implies `deriv (φ t)`, `deriv (deriv (φ t))`, `deriv_t φ`,
and `deriv_tt φ` all vanish for `R < |x|`. -/
theorem SmoothCompactTest.deriv_supp {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) :
    (∀ t x, hφ.R < |x| → deriv (φ t) x = 0) ∧
    (∀ t x, hφ.R < |x| → deriv (deriv (φ t)) x = 0) ∧
    (∀ t x, hφ.R < |x| → deriv (fun s => φ s x) t = 0) ∧
    (∀ t x, hφ.R < |x| → deriv (deriv (fun s => φ s x)) t = 0) := by
  have h1 (t x : ℝ) (hx : hφ.R < |x|) : deriv (φ t) x = 0 :=
    deriv_eq_zero_of_supp (hφ.supp t) hx
  have h2 (t x : ℝ) (hx : hφ.R < |x|) : deriv (deriv (φ t)) x = 0 :=
    deriv_eq_zero_of_supp (h1 t) hx
  have h3 (t x : ℝ) (hx : hφ.R < |x|) : deriv (fun s => φ s x) t = 0 := by
    have hEq : (fun s => φ s x) = fun _ => (0 : ℝ) := funext fun s => hφ.supp s x hx
    rw [hEq, deriv_const]
  have h4 (t x : ℝ) (hx : hφ.R < |x|) : deriv (deriv (fun s => φ s x)) t = 0 := by
    have hEq : deriv (fun s => φ s x) = fun _ => (0 : ℝ) := funext fun s => h3 s x hx
    rw [hEq, deriv_const]
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: uniform bounds on `φ`, `φ_x`, `φ_{xx}`, `φ_t`, `φ_{tt}` on `[0, 1] × ℝ`
for any `SmoothCompactTest φ`. -/
theorem SmoothCompactTest.uniform_bounds {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      |φ t x| ≤ B ∧ |deriv (φ t) x| ≤ B ∧ |deriv (deriv (φ t)) x| ≤ B ∧
      |deriv (fun s => φ s x) t| ≤ B ∧ |deriv (deriv (fun s => φ s x)) t| ≤ B := by
  obtain ⟨hd1, hd2, hdT, hdTT⟩ := hφ.deriv_supp
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-hφ.R) hφ.R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hBnd (F : ℝ → ℝ → ℝ) (hC : Continuous (Function.uncurry F))
      (hS : ∀ t x, hφ.R < |x| → F t x = 0) :
      ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, |F t x| ≤ C := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hC.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
    by_cases hx : |x| ≤ hφ.R
    · have hMem : (t, x) ∈ K := ⟨ht, abs_le.mp hx⟩
      have h1 := hM (t, x) hMem
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ 0)
    · rw [hS t x (lt_of_not_ge hx), abs_zero]; exact le_max_right _ _
  obtain ⟨B0, hB0, h0⟩ := hBnd φ hφ.hCont0 hφ.supp
  obtain ⟨B1, hB1, h1⟩ := hBnd (fun t => deriv (φ t)) hφ.hCont1 hd1
  obtain ⟨B2, hB2, h2⟩ := hBnd (fun t => deriv (deriv (φ t))) hφ.hCont2 hd2
  obtain ⟨BT, hBT, hT⟩ := hBnd (fun t x => deriv (fun s => φ s x) t) hφ.hContT hdT
  obtain ⟨BTT, hBTT, hTT⟩ := hBnd (fun t x => deriv (deriv (fun s => φ s x)) t) hφ.hContTT hdTT
  let B := max (max B0 B1) (max B2 (max BT BTT))
  refine ⟨B, le_trans hB0 ((le_max_left _ _).trans (le_max_left _ _)), fun t ht x =>
    ⟨(h0 t ht x).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (h1 t ht x).trans ((le_max_right _ _).trans (le_max_left _ _)),
     (h2 t ht x).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (hT t ht x).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
     (hTT t ht x).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩⟩

/-- Every jointly `C^∞` function compactly supported in `x` satisfies `SmoothCompactTest`. -/
theorem smoothCompactTest_of_contDiffTop {φ : ℝ → ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hCD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry φ)) (hSupp : ∀ t x, R < |x| → φ t x = 0) :
    SmoothCompactTest φ := by
  have hDiffS (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t => deriv (F t)) := by
    have hEq : Function.uncurry (fun t => deriv (F t)) =
        fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p (0, 1) := by
      funext ⟨t, x⟩
      have hIn : HasDerivAt (fun y : ℝ => (t, y)) (0, 1) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      exact ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x hIn).deriv
    rw [hEq]
    exact (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hDiffT (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F)) :
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x => deriv (fun s => F s x) t) := by
    have hEq : Function.uncurry (fun t x => deriv (fun s => F s x) t) =
        fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry F) p (1, 0) := by
      funext ⟨t, x⟩
      have hIn : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((hF.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hIn).deriv
    rw [hEq]
    exact (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have h1 := hDiffS φ hCD
  have h2 := hDiffS _ h1
  have h3 := hDiffS _ h2
  have h4 := hDiffS _ h3
  have hT := hDiffT φ hCD
  have hTT := hDiffT _ hT
  have hTx := hDiffS _ hT
  have hSupp4 (t x : ℝ) (hx : R < |x|) : iteratedDeriv 4 (φ t) x = 0 := by
    have hEv : φ t =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact hSupp t y hy
    rw [hEv.iteratedDeriv_eq 4, iteratedDeriv_zero_fun]
  have h4Eq : Function.uncurry (fun t => iteratedDeriv 4 (φ t)) =
      Function.uncurry (fun t => deriv (deriv (deriv (deriv (φ t))))) := by
    funext ⟨t, x⟩
    change iteratedDeriv 4 (φ t) x = deriv (deriv (deriv (deriv (φ t)))) x
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M4, hM4⟩ := hK.exists_bound_of_continuousOn h4.continuous.continuousOn
  obtain ⟨MTx, hMTx⟩ := hK.exists_bound_of_continuousOn hTx.continuous.continuousOn
  have hTxSupp (t x : ℝ) (hx : R < |x|) : deriv (fun y => deriv (fun s => φ s y) t) x = 0 := by
    refine deriv_eq_zero_of_supp (fun y hy => ?_) hx
    have hEq : (fun s => φ s y) = fun _ => (0 : ℝ) := funext fun s => hSupp s y hy
    rw [hEq, deriv_const]
  refine ⟨⟨R, hR, hSupp⟩, ?_, hCD.continuous, h1.continuous, h2.continuous, ?_, ?_,
    hT.continuous, hTT.continuous, ?_⟩
  · intro t; exact (hCD.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
  · refine ⟨max M4 0, le_max_right _ _, fun t ht x => ?_⟩
    by_cases hx : |x| ≤ R
    · have h1 := hM4 (t, x) ⟨ht, abs_le.mp hx⟩
      rw [← h4Eq] at h1
      dsimp only [Function.uncurry] at h1
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ 0)
    · rw [hSupp4 t x (lt_of_not_ge hx), abs_zero]; exact le_max_right _ _
  · intro x; exact (hCD.comp (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  · refine ⟨max MTx 0, le_max_right _ _, fun t ht x y => ?_⟩
    have hDiffTx : Differentiable ℝ (fun z => deriv (fun s => φ s z) t) :=
      (hT.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    refine abs_sub_le_of_deriv_le hDiffTx (fun z => ?_) x y
    by_cases hz : |z| ≤ R
    · have h1 := hMTx (t, z) ⟨ht, abs_le.mp hz⟩
      dsimp only [Function.uncurry] at h1
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ 0)
    · rw [hTxSupp t z (lt_of_not_ge hz), abs_zero]; exact le_max_right _ _

/-- Closure of `SmoothCompactTest` under scalar multiplication. -/
theorem SmoothCompactTest.smul {φ : ℝ → ℝ → ℝ} (c : ℝ) (hφ : SmoothCompactTest φ) :
    SmoothCompactTest (fun t x => c * φ t x) := by
  have hd1 (t : ℝ) : deriv (fun x => c * φ t x) = fun x => c * deriv (φ t) x := by
    funext x; exact deriv_const_mul c ((hφ.hSpaceCD t).differentiable (by norm_num) x)
  have hd2 (t : ℝ) : deriv (deriv (fun x => c * φ t x)) = fun x => c * deriv (deriv (φ t)) x := by
    rw [hd1]; funext x
    have hD1 : Differentiable ℝ (deriv (φ t)) :=
      (contDiffOn_univ.mp ((hφ.hSpaceCD t).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))).differentiable (by norm_num)
    exact deriv_const_mul c (hD1 x)
  have hdT (x : ℝ) : deriv (fun s => c * φ s x) = fun t => c * deriv (fun s => φ s x) t := by
    funext t; exact deriv_const_mul c ((hφ.hTimeCD x).differentiable (by norm_num) t)
  have hdTT (x : ℝ) : deriv (deriv (fun s => c * φ s x)) = fun t => c * deriv (deriv (fun s => φ s x)) t := by
    rw [hdT]; funext t
    have hDT : Differentiable ℝ (deriv (fun s => φ s x)) :=
      (contDiffOn_univ.mp ((hφ.hTimeCD x).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable one_ne_zero
    exact deriv_const_mul c (hDT t)
  obtain ⟨C4, hC4, hB4⟩ := hφ.hBnd4
  obtain ⟨CL, hCL, hLip⟩ := hφ.hTimeSpaceLip
  refine ⟨⟨hφ.R, hφ.hR, fun t x hx => by rw [hφ.supp t x hx, mul_zero]⟩,
    fun t => contDiff_const.mul (hφ.hSpaceCD t),
    continuous_const.mul hφ.hCont0, ?_, ?_, ?_,
    fun x => contDiff_const.mul (hφ.hTimeCD x), ?_, ?_, ?_⟩
  · have hEq : Function.uncurry (fun t => deriv (fun x => c * φ t x)) =
        fun p => c * Function.uncurry (fun t => deriv (φ t)) p := by
      funext ⟨t, x⟩; change deriv (fun x => c * φ t x) x = c * deriv (φ t) x; rw [hd1]
    rw [hEq]; exact continuous_const.mul hφ.hCont1
  · have hEq : Function.uncurry (fun t => deriv (deriv (fun x => c * φ t x))) =
        fun p => c * Function.uncurry (fun t => deriv (deriv (φ t))) p := by
      funext ⟨t, x⟩; change deriv (deriv (fun x => c * φ t x)) x = c * deriv (deriv (φ t)) x; rw [hd2]
    rw [hEq]; exact continuous_const.mul hφ.hCont2
  · refine ⟨|c| * C4, by positivity, fun t ht x => ?_⟩
    rw [iteratedDeriv_const_mul_fun c (φ t) 4 (hφ.hSpaceCD t) x, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB4 t ht x) (abs_nonneg c)
  · have hEq : Function.uncurry (fun t x => deriv (fun s => c * φ s x) t) =
        fun p => c * Function.uncurry (fun t x => deriv (fun s => φ s x) t) p := by
      funext ⟨t, x⟩; change deriv (fun s => c * φ s x) t = c * deriv (fun s => φ s x) t; rw [hdT]
    rw [hEq]; exact continuous_const.mul hφ.hContT
  · have hEq : Function.uncurry (fun t x => deriv (deriv (fun s => c * φ s x)) t) =
        fun p => c * Function.uncurry (fun t x => deriv (deriv (fun s => φ s x)) t) p := by
      funext ⟨t, x⟩; change deriv (deriv (fun s => c * φ s x)) t = c * deriv (deriv (fun s => φ s x)) t; rw [hdTT]
    rw [hEq]; exact continuous_const.mul hφ.hContTT
  · refine ⟨|c| * CL, by positivity, fun t ht x y => ?_⟩
    rw [hdT x, hdT y, ← mul_sub, abs_mul]
    calc |c| * |deriv (fun s => φ s x) t - deriv (fun s => φ s y) t|
        ≤ |c| * (CL * |x - y|) := mul_le_mul_of_nonneg_left (hLip t ht x y) (abs_nonneg c)
      _ = (|c| * CL) * |x - y| := by ring

/-- Closure of `SmoothCompactTest` under addition. -/
theorem SmoothCompactTest.add {φ ψ : ℝ → ℝ → ℝ}
    (hφ : SmoothCompactTest φ) (hψ : SmoothCompactTest ψ) :
    SmoothCompactTest (fun t x => φ t x + ψ t x) := by
  have hd1 (t : ℝ) : deriv (fun x => φ t x + ψ t x) = fun x => deriv (φ t) x + deriv (ψ t) x := by
    funext x
    exact deriv_add ((hφ.hSpaceCD t).differentiable (by norm_num) x)
      ((hψ.hSpaceCD t).differentiable (by norm_num) x)
  have hd2 (t : ℝ) : deriv (deriv (fun x => φ t x + ψ t x)) =
      fun x => deriv (deriv (φ t)) x + deriv (deriv (ψ t)) x := by
    rw [hd1]; funext x
    have hD1 : Differentiable ℝ (deriv (φ t)) :=
      (contDiffOn_univ.mp ((hφ.hSpaceCD t).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))).differentiable (by norm_num)
    have hD2 : Differentiable ℝ (deriv (ψ t)) :=
      (contDiffOn_univ.mp ((hψ.hSpaceCD t).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))).differentiable (by norm_num)
    exact deriv_add (hD1 x) (hD2 x)
  have hdT (x : ℝ) : deriv (fun s => φ s x + ψ s x) =
      fun t => deriv (fun s => φ s x) t + deriv (fun s => ψ s x) t := by
    funext t
    exact deriv_add ((hφ.hTimeCD x).differentiable (by norm_num) t)
      ((hψ.hTimeCD x).differentiable (by norm_num) t)
  have hdTT (x : ℝ) : deriv (deriv (fun s => φ s x + ψ s x)) =
      fun t => deriv (deriv (fun s => φ s x)) t + deriv (deriv (fun s => ψ s x)) t := by
    rw [hdT]; funext t
    have hD1 : Differentiable ℝ (deriv (fun s => φ s x)) :=
      (contDiffOn_univ.mp ((hφ.hTimeCD x).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable one_ne_zero
    have hD2 : Differentiable ℝ (deriv (fun s => ψ s x)) :=
      (contDiffOn_univ.mp ((hψ.hTimeCD x).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).differentiable one_ne_zero
    exact deriv_add (hD1 t) (hD2 t)
  obtain ⟨C4a, hC4a, hB4a⟩ := hφ.hBnd4
  obtain ⟨C4b, hC4b, hB4b⟩ := hψ.hBnd4
  obtain ⟨CLa, hCLa, hLipa⟩ := hφ.hTimeSpaceLip
  obtain ⟨CLb, hCLb, hLipb⟩ := hψ.hTimeSpaceLip
  refine ⟨⟨max hφ.R hψ.R, lt_max_of_lt_left hφ.hR,
    fun t x hx => by
      rw [hφ.supp t x ((le_max_left _ _).trans_lt hx), hψ.supp t x ((le_max_right _ _).trans_lt hx), add_zero]⟩,
    fun t => (hφ.hSpaceCD t).add (hψ.hSpaceCD t),
    hφ.hCont0.add hψ.hCont0, ?_, ?_, ?_,
    fun x => (hφ.hTimeCD x).add (hψ.hTimeCD x), ?_, ?_, ?_⟩
  · have hEq : Function.uncurry (fun t => deriv (fun x => φ t x + ψ t x)) =
        fun p => Function.uncurry (fun t => deriv (φ t)) p + Function.uncurry (fun t => deriv (ψ t)) p := by
      funext ⟨t, x⟩; change deriv (fun x => φ t x + ψ t x) x = _; rw [hd1]; rfl
    rw [hEq]; exact hφ.hCont1.add hψ.hCont1
  · have hEq : Function.uncurry (fun t => deriv (deriv (fun x => φ t x + ψ t x))) =
        fun p => Function.uncurry (fun t => deriv (deriv (φ t))) p + Function.uncurry (fun t => deriv (deriv (ψ t))) p := by
      funext ⟨t, x⟩; change deriv (deriv (fun x => φ t x + ψ t x)) x = _; rw [hd2]; rfl
    rw [hEq]; exact hφ.hCont2.add hψ.hCont2
  · refine ⟨C4a + C4b, by linarith, fun t ht x => ?_⟩
    rw [iteratedDeriv_add_fun 4 (hφ.hSpaceCD t) (hψ.hSpaceCD t) x]
    exact (abs_add_le _ _).trans (add_le_add (hB4a t ht x) (hB4b t ht x))
  · have hEq : Function.uncurry (fun t x => deriv (fun s => φ s x + ψ s x) t) =
        fun p => Function.uncurry (fun t x => deriv (fun s => φ s x) t) p +
          Function.uncurry (fun t x => deriv (fun s => ψ s x) t) p := by
      funext ⟨t, x⟩; change deriv (fun s => φ s x + ψ s x) t = _; rw [hdT]; rfl
    rw [hEq]; exact hφ.hContT.add hψ.hContT
  · have hEq : Function.uncurry (fun t x => deriv (deriv (fun s => φ s x + ψ s x)) t) =
        fun p => Function.uncurry (fun t x => deriv (deriv (fun s => φ s x)) t) p +
          Function.uncurry (fun t x => deriv (deriv (fun s => ψ s x)) t) p := by
      funext ⟨t, x⟩; change deriv (deriv (fun s => φ s x + ψ s x)) t = _; rw [hdTT]; rfl
    rw [hEq]; exact hφ.hContTT.add hψ.hContTT
  · refine ⟨CLa + CLb, by linarith, fun t ht x y => ?_⟩
    rw [hdT x, hdT y]
    have hEq : deriv (fun s => φ s x) t + deriv (fun s => ψ s x) t -
        (deriv (fun s => φ s y) t + deriv (fun s => ψ s y) t) =
        (deriv (fun s => φ s x) t - deriv (fun s => φ s y) t) +
        (deriv (fun s => ψ s x) t - deriv (fun s => ψ s y) t) := by ring
    rw [hEq]
    calc _ ≤ |deriv (fun s => φ s x) t - deriv (fun s => φ s y) t| +
             |deriv (fun s => ψ s x) t - deriv (fun s => ψ s y) t| := abs_add_le _ _
      _ ≤ CLa * |x - y| + CLb * |x - y| := add_le_add (hLipa t ht x y) (hLipb t ht x y)
      _ = (CLa + CLb) * |x - y| := by ring

/-- Closure of `SmoothCompactTest` under subtraction. -/
theorem SmoothCompactTest.sub {φ ψ : ℝ → ℝ → ℝ}
    (hφ : SmoothCompactTest φ) (hψ : SmoothCompactTest ψ) :
    SmoothCompactTest (fun t x => φ t x - ψ t x) := by
  have hEq : (fun t x => φ t x - ψ t x) = fun t x => φ t x + (-1 : ℝ) * ψ t x := by
    funext t x; ring
  rw [hEq]; exact hφ.add (hψ.smul (-1))

/-- Joint continuity of `divDiffSpatial φ` for any `SmoothCompactTest φ`. -/
theorem SmoothCompactTest.continuous_divDiffSpatial {φ : ℝ → ℝ → ℝ} (hφ : SmoothCompactTest φ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => divDiffSpatial φ p.1 p.2.1 p.2.2) := by
  have hEq : (fun p : ℝ × (ℝ × ℝ) => divDiffSpatial φ p.1 p.2.1 p.2.2) =
      fun p => ∫ θ in Ioc (0 : ℝ) 1, deriv (deriv (φ p.1)) (p.2.2 + θ * (p.2.1 - p.2.2)) := by
    funext ⟨t, x, y⟩
    rw [divDiffSpatial_eq_integral ((hφ.hSpaceCD t).of_le (by norm_num)),
      intervalIntegral.integral_of_le zero_le_one]
  rw [hEq]
  rw [continuous_iff_continuousAt]
  intro p₀
  let r : ℝ := 1
  let K : Set (ℝ × ℝ) := Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (-hφ.R) hφ.R
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hφ.hCont2.continuousOn (s := K)
  refine (continuousAt_of_dominated (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun (p : ℝ × (ℝ × ℝ)) (θ : ℝ) => deriv (deriv (φ p.1)) (p.2.2 + θ * (p.2.1 - p.2.2)))
    (bound := fun _ => max M 0) ?_ ?_ (integrable_const _) ?_)
  · refine Eventually.of_forall fun p => ?_
    exact (hφ.hCont2.comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.mul continuous_const)))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
    refine ae_of_all _ fun θ => ?_
    have hDistT : |p.1 - p₀.1| < 1 := by
      have h1 : max |p.1 - p₀.1| (dist p.2 p₀.2) < 1 := by
        simpa only [Prod.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hp
      exact (le_max_left _ _).trans_lt h1
    have htK : p.1 ∈ Icc (p₀.1 - 1) (p₀.1 + 1) := by
      have := abs_lt.mp hDistT; exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs]
    let z := p.2.2 + θ * (p.2.1 - p.2.2)
    by_cases hz : |z| ≤ hφ.R
    · have h1 := hM (p.1, z) ⟨htK, abs_le.mp hz⟩
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ 0)
    · rw [hφ.deriv_supp.2.1 p.1 z (lt_of_not_ge hz), abs_zero]; exact le_max_right _ _
  · refine ae_of_all _ fun θ => ?_
    exact (hφ.hCont2.comp (continuous_fst.prodMk
      ((continuous_snd.comp continuous_snd).add
        (continuous_const.mul ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)))))).continuousAt

/-- The continuum Matytsin dual functional `J_M(ν, φ)`. -/
def matytsinDualJ (ν : UnitTime → Measure ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x, φ 1 x ∂ν unitTimeOne) - (∫ x, φ 0 x ∂ν unitTimeZero) -
  (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => φ s x) t ∂ν (clampUnitTime t)) -
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y,
    divDiffSpatial φ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, (deriv (φ t) x) ^ 2 ∂ν (clampUnitTime t))

/-- The Benamou–Brenier kinetic dual functional `J_BB(ν, ψ)`. -/
def benamouBrenierDual (ν : UnitTime → Measure ℝ) (ψ : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ x, ψ 0 x ∂ν unitTimeZero) -
  (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) -
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t))

/-- Helper: for any jointly continuous `F : ℝ × ℝ → ℝ` and `TallBridgeRegularLimit L G H ν`,
`t ↦ ∫ x, F (t, x) ∂ν (clampUnitTime t)` is continuous on `ℝ`. -/
theorem continuous_integral_of_regularLimit {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun t : ℝ => ∫ x, F t x ∂ν (clampUnitTime t)) := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : Set (ℝ × ℝ) := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-R_s) R_s
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hUC := hK.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := hUC (ε / (2 * (M + 1))) (by positivity)
  -- Build a bounded continuous function `f₀ : ℝ →ᵇ ℝ` agreeing with `F t₀` on `[-R_s, R_s]`
  let f₀ : ℝ →ᵇ ℝ :=
    ⟨⟨fun x => F t₀ (max (-R_s) (min x R_s)),
      (hF.comp (continuous_const.prodMk (continuous_const.max (continuous_id.min continuous_const))))⟩,
     by
       obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
         (hF.comp ((continuous_const (y := t₀)).prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
       refine ⟨2 * max C 0, fun x y => ?_⟩
       have hMem (z : ℝ) : max (-R_s) (min z R_s) ∈ Icc (-R_s) R_s :=
         ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
       have hx := (hC _ (hMem x)).trans (le_max_left _ 0)
       have hy := (hC _ (hMem y)).trans (le_max_left _ 0)
       dsimp only [Function.comp_apply, Function.uncurry, id_eq] at hx hy
       rw [Real.dist_eq]; exact (abs_sub _ _).trans (by rw [Real.norm_eq_abs] at hx hy; linarith)⟩
  have hWeakCont : Continuous (fun t : ℝ => ∫ x, f₀ x ∂ν (clampUnitTime t)) :=
    (hReg.continuous f₀).comp continuous_clampUnitTime
  obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hWeakCont.continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁Pos hδ₂Pos) zero_lt_one, fun t ht => ?_⟩
  have ht1 : |t - t₀| < 1 := by
    have := ht.trans_le (min_le_right _ _); rwa [Real.dist_eq] at this
  have htδ₁ : |t - t₀| < δ₁ := by
    have := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _)); rwa [Real.dist_eq] at this
  have htδ₂ : dist t t₀ < δ₂ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hI (u : ℝ) : IsFiniteMeasure (ν (clampUnitTime u)) :=
    ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
  have hAE_f₀ (u : ℝ) : (∫ x, F t₀ x ∂ν (clampUnitTime u)) = ∫ x, f₀ x ∂ν (clampUnitTime u) := by
    refine integral_congr_ae ?_
    have hMem : ∀ᵐ x ∂ν (clampUnitTime u), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp _
    filter_upwards [hMem] with x hx
    change F t₀ x = F t₀ (max (-R_s) (min x R_s))
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hStep2 : |(∫ x, F t₀ x ∂ν (clampUnitTime t)) - (∫ x, F t₀ x ∂ν (clampUnitTime t₀))| < ε / 2 := by
    rw [hAE_f₀ t, hAE_f₀ t₀]
    simpa [Real.dist_eq] using hδ₂ htδ₂
  have hStep1 : |(∫ x, F t x ∂ν (clampUnitTime t)) - (∫ x, F t₀ x ∂ν (clampUnitTime t))| ≤ ε / 2 := by
    haveI := hI t
    have hInt1 : Integrable (F t) (ν (clampUnitTime t)) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hF.comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
      refine (integrable_const (max C 0)).mono' (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
      have hMem : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp _
      filter_upwards [hMem] with x hx
      exact (hC x hx).trans (le_max_left _ 0)
    have hInt0 : Integrable (F t₀) (ν (clampUnitTime t)) := by
      have hEq : F t₀ =ᵐ[ν (clampUnitTime t)] f₀ := by
        have hMem : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp _
        filter_upwards [hMem] with x hx
        change F t₀ x = F t₀ (max (-R_s) (min x R_s))
        rw [min_eq_left hx.2, max_eq_right hx.1]
      exact (f₀.integrable _).congr hEq.symm
    rw [← integral_sub hInt1 hInt0]
    have hAE : ∀ᵐ x ∂ν (clampUnitTime t), ‖F t x - F t₀ x‖ ≤ ε / (2 * (M + 1)) := by
      have hMem : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp _
      filter_upwards [hMem] with x hx
      have htK : (t, x) ∈ K := ⟨⟨by linarith [(abs_lt.mp ht1).1], by linarith [(abs_lt.mp ht1).2]⟩, hx⟩
      have ht₀K : (t₀, x) ∈ K := ⟨⟨by linarith, by linarith⟩, hx⟩
      have hD : dist (t, x) (t₀, x) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
        rwa [Real.dist_eq]
      have hClose := hδ₁ (t, x) htK (t₀, x) ht₀K hD
      rw [Real.dist_eq] at hClose; rw [Real.norm_eq_abs]; exact hClose.le
    calc |∫ x, (F t x - F t₀ x) ∂ν (clampUnitTime t)|
        = ‖∫ x, (F t x - F t₀ x) ∂ν (clampUnitTime t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖F t x - F t₀ x‖ ∂ν (clampUnitTime t) := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / (2 * (M + 1))) ∂ν (clampUnitTime t) :=
          integral_mono_ae (hInt1.sub hInt0).norm (integrable_const _) hAE
      _ = M * (ε / (2 * (M + 1))) := by
          rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
      _ ≤ ε / 2 := by
          have hFrac : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          calc M * (ε / (2 * (M + 1))) = (M / (M + 1)) * (ε / 2) := by
                field_simp [(by linarith : M + 1 ≠ 0)]
            _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hFrac (by positivity)
            _ = ε / 2 := one_mul _
  rw [Real.dist_eq]
  have hTri := abs_sub_le (∫ x, F t x ∂ν (clampUnitTime t))
    (∫ x, F t₀ x ∂ν (clampUnitTime t)) (∫ x, F t₀ x ∂ν (clampUnitTime t₀))
  linarith only [hTri, hStep1, hStep2]

/-- Helper: jointly continuous `F : ℝ × ℝ × ℝ → ℝ` integrated against `ν_t × ν_t` is continuous in `t`. -/
theorem continuous_double_integral_of_regularLimit {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    {F : ℝ → ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
    Continuous (fun t : ℝ => ∫ x, ∫ y, F t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) := by
  -- First show `G (t, x) := ∫ y, F t x y ∂ν (clampUnitTime t)` is jointly continuous in `(t, x)`!
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  have hContG : Continuous (Function.uncurry fun t x => ∫ y, F t x y ∂ν (clampUnitTime t)) := by
    rw [continuous_iff_continuousAt]
    intro ⟨t₀, x₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K : Set (ℝ × (ℝ × ℝ)) := Icc (t₀ - 1) (t₀ + 1) ×ˢ (Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (-R_s) R_s)
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hUC := hK.uniformContinuousOn_of_continuous hF.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := hUC (ε / (2 * (M + 1))) (by positivity)
    have hSliceCont : Continuous (fun t : ℝ => ∫ y, F t₀ x₀ y ∂ν (clampUnitTime t)) :=
      continuous_integral_of_regularLimit hL hReg
        (hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))
    obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hSliceCont.continuousAt (x := t₀)) (ε / 2) (half_pos hε)
    refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁Pos hδ₂Pos) zero_lt_one, fun ⟨t, x⟩ htx => ?_⟩
    have hDt : |t - t₀| < min (min δ₁ δ₂) 1 := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using htx)
    have hDx : |x - x₀| < min (min δ₁ δ₂) 1 := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using htx)
    have hDt1 : |t - t₀| < 1 := hDt.trans_le (min_le_right _ _)
    have hDx1 : |x - x₀| < 1 := hDx.trans_le (min_le_right _ _)
    have hDtδ₁ : |t - t₀| < δ₁ := hDt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hDxδ₁ : |x - x₀| < δ₁ := hDx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hDtδ₂ : dist t t₀ < δ₂ := by rw [Real.dist_eq]; exact hDt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    haveI : IsFiniteMeasure (ν (clampUnitTime t)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    have hIntT (u v : ℝ) : Integrable (F u v) (ν (clampUnitTime t)) := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn (s := Icc (-R_s) R_s)
      refine (integrable_const (max C 0)).mono'
        (hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable ?_
      have hMem : ∀ᵐ y ∂ν (clampUnitTime t), y ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp _
      filter_upwards [hMem] with y hy
      exact (hC y hy).trans (le_max_left _ 0)
    have hStep1 : |(∫ y, F t x y ∂ν (clampUnitTime t)) - (∫ y, F t₀ x₀ y ∂ν (clampUnitTime t))| ≤ ε / 2 := by
      rw [← integral_sub (hIntT t x) (hIntT t₀ x₀)]
      have hAE : ∀ᵐ y ∂ν (clampUnitTime t), ‖F t x y - F t₀ x₀ y‖ ≤ ε / (2 * (M + 1)) := by
        have hMem : ∀ᵐ y ∂ν (clampUnitTime t), y ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp _
        filter_upwards [hMem] with y hy
        have hMem1 : (t, (x, y)) ∈ K :=
          ⟨⟨by linarith [(abs_lt.mp hDt1).1], by linarith [(abs_lt.mp hDt1).2]⟩,
           ⟨by linarith [(abs_lt.mp hDx1).1], by linarith [(abs_lt.mp hDx1).2]⟩, hy⟩
        have hMem0 : (t₀, (x₀, y)) ∈ K := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hy⟩
        have hD : dist (t, (x, y)) (t₀, (x₀, y)) < δ₁ := by
          rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])
        have hClose := hδ₁ _ hMem1 _ hMem0 hD
        rw [Real.dist_eq] at hClose; rw [Real.norm_eq_abs]; exact hClose.le
      calc |∫ y, (F t x y - F t₀ x₀ y) ∂ν (clampUnitTime t)|
          = ‖∫ y, (F t x y - F t₀ x₀ y) ∂ν (clampUnitTime t)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖F t x y - F t₀ x₀ y‖ ∂ν (clampUnitTime t) := norm_integral_le_integral_norm _
        _ ≤ ∫ _, (ε / (2 * (M + 1))) ∂ν (clampUnitTime t) :=
            integral_mono_ae ((hIntT t x).sub (hIntT t₀ x₀)).norm (integrable_const _) hAE
        _ = M * (ε / (2 * (M + 1))) := by
            rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
        _ ≤ ε / 2 := by
            have hFrac : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            calc M * (ε / (2 * (M + 1))) = (M / (M + 1)) * (ε / 2) := by
                  field_simp [(by linarith : M + 1 ≠ 0)]
              _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hFrac (by positivity)
              _ = ε / 2 := one_mul _
    have hStep2 : |(∫ y, F t₀ x₀ y ∂ν (clampUnitTime t)) - (∫ y, F t₀ x₀ y ∂ν (clampUnitTime t₀))| < ε / 2 := by
      simpa [Real.dist_eq] using hδ₂ hDtδ₂
    rw [Real.dist_eq]
    dsimp only [Function.uncurry]
    have hTri := abs_sub_le (∫ y, F t x y ∂ν (clampUnitTime t))
      (∫ y, F t₀ x₀ y ∂ν (clampUnitTime t)) (∫ y, F t₀ x₀ y ∂ν (clampUnitTime t₀))
    linarith only [hTri, hStep1, hStep2]
  exact continuous_integral_of_regularLimit hL hReg hContG

/-! ### Part 2: Smooth Spatial Cutoff, Symmetric Time Mollifier, and Regularized Log-Potential Duality -/

/-- Smooth radial cutoff equal to `1` on `[-(R + 2), R + 2]` and `0` outside `[-(R + 3), R + 3]`. -/
def spatialCutoffBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℝ) :=
  { rIn := R + 2
    rOut := R + 3
    rIn_pos := by linarith
    rIn_lt_rOut := by linarith }

def spatialCutoff (R : ℝ) (hR : 0 < R) (x : ℝ) : ℝ := spatialCutoffBump R hR x

theorem spatialCutoff_props {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (spatialCutoff R hR) ∧
    (∀ x, |x| ≤ R + 2 → spatialCutoff R hR x = 1) ∧
    (∀ x, R + 3 < |x| → spatialCutoff R hR x = 0) := by
  refine ⟨(spatialCutoffBump R hR).contDiff (n := (⊤ : ℕ∞)), fun x hx => ?_, fun x hx => ?_⟩
  · exact (spatialCutoffBump R hR).one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall, Real.dist_eq, spatialCutoffBump] using hx)
  · by_contra hne
    have hMem : x ∈ Function.support (spatialCutoffBump R hR) := hne
    rw [(spatialCutoffBump R hR).support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hMem
    dsimp only [spatialCutoffBump] at hMem
    linarith only [hx, hMem]

/-- Symmetric 1D `ContDiffBump` of radius `h > 0` centered at `0`. -/
def symmBump1D (h : ℝ) (hh : 0 < h) : ContDiffBump (0 : ℝ) :=
  { rIn := h / 2
    rOut := h
    rIn_pos := half_pos hh
    rIn_lt_rOut := half_lt_self hh }

/-- Normalized even 1D mollifier `η_h` supported in `(-h, h)` with `∫ η_h = 1`. -/
def symmMoll1D (h : ℝ) (hh : 0 < h) (s : ℝ) : ℝ := (symmBump1D h hh).normed volume s

theorem symmMoll1D_props {h : ℝ} (hh : 0 < h) :
    let η := symmMoll1D h hh
    ContDiff ℝ (⊤ : ℕ∞) η ∧
    (∀ s, 0 ≤ η s) ∧
    (∫ s : ℝ, η s) = 1 ∧
    (∀ s, h ≤ |s| → η s = 0) ∧
    (∀ s, η (-s) = η s) ∧
    (∀ s, deriv η (-s) = -deriv η s) ∧
    (∫ s in (0 : ℝ)..h, η s) = 1 / 2 := by
  intro η
  have hCD : ContDiff ℝ (⊤ : ℕ∞) η := (symmBump1D h hh).contDiff_normed (n := (⊤ : ℕ∞))
  have hNN : ∀ s, 0 ≤ η s := fun s => (symmBump1D h hh).nonneg_normed s
  have hInt1 : (∫ s : ℝ, η s) = 1 := (symmBump1D h hh).integral_normed
  have hSupp : ∀ s, h ≤ |s| → η s = 0 := fun s hs => by
    by_contra hne
    have hMem : s ∈ Function.support ((symmBump1D h hh).normed volume) := hne
    rw [(symmBump1D h hh).support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hMem
    dsimp only [symmBump1D] at hMem
    linarith only [hs, hMem]
  have hEven : ∀ s, η (-s) = η s := fun s => (symmBump1D h hh).normed_neg s
  have hOddD : ∀ s, deriv η (-s) = -deriv η s := fun s => by
    have hD1 : HasDerivAt (fun u => η (-u)) (deriv η (-s) * (-1)) s :=
      (hCD.differentiable (by simp) (-s)).hasDerivAt.comp s (hasDerivAt_neg s)
    have hEq : (fun u => η (-u)) = η := funext hEven
    rw [hEq] at hD1
    have hEqD := hD1.deriv
    linarith only [hEqD]
  have hHalf : (∫ s in (0 : ℝ)..h, η s) = 1 / 2 := by
    have hIntFull : (∫ s in (-h)..h, η s) = 1 := by
      rw [← hInt1, intervalIntegral.integral_of_le (by linarith : -h ≤ h),
        setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
      congr 1; funext s
      by_cases hs : s ∈ Icc (-h) h
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        symm; refine hSupp s ?_
        rw [mem_Icc, not_and_or, not_le, not_le] at hs
        rcases hs with h1 | h2
        · exact le_abs.mpr (Or.inr (by linarith))
        · exact le_abs.mpr (Or.inl h2.le)
    have hNegEq : (∫ s in (-h)..0, η s) = ∫ s in (0 : ℝ)..h, η s := by
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := h) (f := η)
      simp only [neg_zero] at h1
      rw [← h1]
      exact intervalIntegral.integral_congr fun s _ => hEven s
    have hSplit := intervalIntegral.integral_add_adjacent_intervals
      (hCD.continuous.intervalIntegrable (μ := volume) (-h) 0)
      (hCD.continuous.intervalIntegrable (μ := volume) 0 h)
    linarith only [hIntFull, hNegEq, hSplit]
  exact ⟨hCD, hNN, hInt1, hSupp, hEven, hOddD, hHalf⟩

/-- Regularized log-potential `g_ε(s, x) = (1/2) ∫ log((x - y)² + ε²) dν_s(y)` and its
time-mollification `g_{ε, h}(t, x) = ∫ η_h(t - s) g_ε(s, x) ds`. -/
def regLogPot (ν : UnitTime → Measure ℝ) (ε s x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) ∂ν (clampUnitTime s)

def mollRegLogPot (ν : UnitTime → Measure ℝ) (ε h : ℝ) (hh : 0 < h) (t x : ℝ) : ℝ :=
  ∫ s : ℝ, symmMoll1D h hh (t - s) * regLogPot ν ε s x

private theorem continuous_sq_add_eps_sq {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (ε : ℝ) :
    Continuous (fun x => (f x) ^ 2 + ε ^ 2) :=
  (hf.pow 2).add_const (ε ^ 2)

private theorem sq_add_eps_sq_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < x ^ 2 + ε ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hε)

private theorem continuous_log_sq_add_eps_sq {X : Type*} [TopologicalSpace X]
    {ε : ℝ} (hε : 0 < ε) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => Real.log ((f x) ^ 2 + ε ^ 2)) :=
  (continuous_sq_add_eps_sq hf ε).log (fun x => (sq_add_eps_sq_pos hε (f x)).ne')

private theorem continuous_uncurry_time_slice {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (x : ℝ) : Continuous (fun t => F t x) :=
  Continuous.comp (g := Function.uncurry F) (f := fun t : ℝ => (t, x)) hF
    (continuous_id.prodMk (continuous_const (y := x)))

private theorem continuous_uncurry_pow {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) (k : ℕ) :
    Continuous (Function.uncurry (fun t x => F t x ^ k)) := by
  simpa only [Function.uncurry, Pi.pow_def] using! hF.pow k

private theorem continuous_epsRatio_comp {X : Type*} [TopologicalSpace X]
    {ε : ℝ} (hε : 0 < ε) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => ε ^ 2 / ((f x) ^ 2 + ε ^ 2)) :=
  (continuous_const : Continuous (fun _ : X => ε ^ 2)).div
    (continuous_sq_add_eps_sq hf ε) (fun x => (sq_add_eps_sq_pos hε (f x)).ne')

private theorem continuous_regHilbert_comp {X : Type*} [TopologicalSpace X]
    {ε : ℝ} (hε : 0 < ε) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => regHilbertKernel ε (f x)) :=
  hf.div (continuous_sq_add_eps_sq hf ε) (fun x => (sq_add_eps_sq_pos hε (f x)).ne')

private theorem continuous_regHilbertDivDiff_comp {X : Type*} [TopologicalSpace X]
    {ε : ℝ} (hε : 0 < ε) {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => regHilbertDivDiff ε (f x) (g x) (h x)) := by
  have hNum : Continuous (fun x => ε ^ 2 - (f x - h x) * (g x - h x)) :=
    (continuous_const : Continuous (fun _ : X => ε ^ 2)).sub ((hf.sub hh).mul (hg.sub hh))
  exact hNum.div ((continuous_sq_add_eps_sq (hf.sub hh) ε).mul (continuous_sq_add_eps_sq (hg.sub hh) ε))
    (fun x => (mul_pos (sq_add_eps_sq_pos hε (f x - h x)) (sq_add_eps_sq_pos hε (g x - h x))).ne')

private theorem continuous_cyclic_left {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => F p.2.1 p.2.2 p.1) :=
  Continuous.comp (g := fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)
    (f := fun p : ℝ × (ℝ × ℝ) => (p.2.1, (p.2.2, p.1))) hF
    ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).prodMk continuous_fst))

private theorem continuous_cyclic_right {F : ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => F p.2.2 p.1 p.2.1) :=
  Continuous.comp (g := fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)
    (f := fun p : ℝ × (ℝ × ℝ) => (p.2.2, (p.1, p.2.1))) hF
    ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

private theorem continuous_regHilbertDifference {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : ℝ × (ℝ × ℝ) => regHilbertDivDiff ε p.1 p.2.1 p.2.2 -
      regHilbertKernel ε (p.1 - p.2.1) * regHilbertKernel ε (p.1 - p.2.2)) := by
  have hX : Continuous (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) := continuous_fst
  have hY : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.1) := continuous_fst.comp continuous_snd
  have hZ : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.2) := continuous_snd.comp continuous_snd
  exact (continuous_regHilbertDivDiff_comp hε hX hY hZ).sub
    ((continuous_regHilbert_comp hε (hX.sub hY)).mul (continuous_regHilbert_comp hε (hX.sub hZ)))

private theorem continuous_inv_triple_den {X : Type*} [TopologicalSpace X]
    {ε : ℝ} (hε : 0 < ε) {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => 1 / (((f x) ^ 2 + ε ^ 2) * ((g x) ^ 2 + ε ^ 2) * ((h x) ^ 2 + ε ^ 2))) :=
  (continuous_const : Continuous (fun _ : X => (1 : ℝ))).div
    (((continuous_sq_add_eps_sq hf ε).mul (continuous_sq_add_eps_sq hg ε)).mul
      (continuous_sq_add_eps_sq hh ε))
    (fun x => (mul_pos (mul_pos (sq_add_eps_sq_pos hε (f x)) (sq_add_eps_sq_pos hε (g x)))
      (sq_add_eps_sq_pos hε (h x))).ne')

/-- Spatial derivatives (orders `0..4`) of the regularized log kernel `K_ε(u) = (1/2) log(u² + ε²)`. -/
private def regLogKernel (ε u : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (u ^ 2 + ε ^ 2)

private theorem contDiff_regLogKernel {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (regLogKernel ε) :=
  contDiff_const.mul ((contDiff_id.pow 2 |>.add contDiff_const).log fun u => by positivity)

private theorem deriv_regLogKernel {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    deriv (regLogKernel ε) u = regHilbertKernel ε u := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (ε ^ 2)
  have h2 : HasDerivAt (regLogKernel ε) ((1 / 2 : ℝ) * ((2 * u) / (u ^ 2 + ε ^ 2))) u :=
    (h1.log (by positivity)).const_mul (1 / 2 : ℝ)
  rw [h2.deriv]; unfold regHilbertKernel; ring

private theorem deriv2_regLogKernel {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    deriv (deriv (regLogKernel ε)) u = (ε ^ 2 - u ^ 2) / (u ^ 2 + ε ^ 2) ^ 2 := by
  have hEq : deriv (regLogKernel ε) = fun t => t / (t ^ 2 + ε ^ 2) :=
    funext fun t => deriv_regLogKernel hε t
  rw [hEq]
  have hD : HasDerivAt (fun t : ℝ => t / (t ^ 2 + ε ^ 2))
      ((1 * (u ^ 2 + ε ^ 2) - u * (2 * u)) / (u ^ 2 + ε ^ 2) ^ 2) u :=
    (hasDerivAt_id u).div (by simpa using (hasDerivAt_pow 2 u).add_const (ε ^ 2)) (by positivity)
  rw [hD.deriv]; ring

/-- Helper: spatial `j`-th derivative (`j ≤ 4`) of `regLogPot ν ε s` equals the integral of
`iteratedDeriv j (regLogKernel ε) (x - y)` against `ν_s`, jointly continuous in `(s, x)`. -/
private theorem regLogPot_spatial_derivs {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν) {ε : ℝ} (hε : 0 < ε) :
    (∀ s : ℝ, ContDiff ℝ 4 (regLogPot ν ε s)) ∧
    (∀ j ≤ 4, ∀ s x : ℝ,
      iteratedDeriv j (regLogPot ν ε s) x =
        ∫ y : ℝ, iteratedDeriv j (regLogKernel ε) (x - y) ∂ν (clampUnitTime s)) ∧
    (∀ j ≤ 4, Continuous (Function.uncurry fun s x => iteratedDeriv j (regLogPot ν ε s) x)) := by
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨R_s, hRsPos, hSupp⟩ := hReg.compactSupport
  have hKCD : ContDiff ℝ (⊤ : ℕ∞) (regLogKernel ε) := contDiff_regLogKernel hε
  -- For every `j : ℕ` and every `s`, `F_j(x) := ∫ y, iteratedDeriv j (regLogKernel ε) (x - y) ∂ν_s`
  -- has derivative `F_{j+1}(x)`!
  let Fj (j : ℕ) (s x : ℝ) : ℝ :=
    ∫ y : ℝ, iteratedDeriv j (regLogKernel ε) (x - y) ∂ν (clampUnitTime s)
  have hF0 (s x : ℝ) : Fj 0 s x = regLogPot ν ε s x := by
    dsimp only [Fj, regLogPot]
    simp only [iteratedDeriv_zero]
    dsimp only [regLogKernel]
    rw [← integral_const_mul]
  have hFStep (j : ℕ) (s x₀ : ℝ) : HasDerivAt (Fj j s) (Fj (j + 1) s x₀) x₀ := by
    haveI : IsFiniteMeasure (ν (clampUnitTime s)) :=
      ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    have hK_j : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j (regLogKernel ε)) := contDiff_iteratedDeriv_top hKCD j
    have hK_j1 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv (j + 1) (regLogKernel ε)) := contDiff_iteratedDeriv_top hKCD (j + 1)
    let Kbox : Set ℝ := Icc (x₀ - 1 - R_s) (x₀ + 1 + R_s)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_j1.continuous.continuousOn (s := Kbox)
    have hMemAE : ∀ᵐ y ∂ν (clampUnitTime s), y ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp _
    have hInt0 : Integrable (fun y => iteratedDeriv j (regLogKernel ε) (x₀ - y)) (ν (clampUnitTime s)) := by
      obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_j.continuous.continuousOn (s := Kbox)
      refine (integrable_const (max B0 0)).mono'
        (hK_j.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
      filter_upwards [hMemAE] with y hy
      exact (hB0 (x₀ - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩).trans (le_max_left _ 0)
    have hDerivAt (y x : ℝ) : HasDerivAt (fun t => iteratedDeriv j (regLogKernel ε) (t - y))
        (iteratedDeriv (j + 1) (regLogKernel ε) (x - y)) x := by
      rw [iteratedDeriv_succ]
      have h1 := (hK_j.differentiable (by simp) (x - y)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const y)
      simpa only [Function.comp_def, id_eq, mul_one] using! h1
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x y => iteratedDeriv j (regLogKernel ε) (x - y))
      (F' := fun x y => iteratedDeriv (j + 1) (regLogKernel ε) (x - y))
      (bound := fun _ => max B 0) (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x => (hK_j.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      hInt0
      (hK_j1.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (hMemAE.mono fun y hy x hx => by
        have hx1 : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
        have hMem : x - y ∈ Kbox := ⟨by linarith [(abs_lt.mp hx1).1, hy.2], by linarith [(abs_lt.mp hx1).2, hy.1]⟩
        exact (hB (x - y) hMem).trans (le_max_left _ 0))
      (integrable_const _)
      (ae_of_all _ fun y x _ => hDerivAt y x)).2
  have hIterEq (j : ℕ) (s : ℝ) : iteratedDeriv j (regLogPot ν ε s) = Fj j s := by
    induction j with
    | zero => funext x; rw [iteratedDeriv_zero, hF0]
    | succ j ih =>
      funext x
      rw [iteratedDeriv_succ, ih]
      exact (hFStep j s x).deriv
  have hContFj (j : ℕ) : Continuous (Function.uncurry (Fj j)) := by
    have hK_j : Continuous (iteratedDeriv j (regLogKernel ε)) :=
      (contDiff_iteratedDeriv_top hKCD j).continuous
    -- `Fj j s x = ∫ y, K_j (x - y) ∂ν_s`, jointly continuous by `continuous_integral_of_regularLimit`
    -- Wait: let's prove joint continuity of `(s, x) ↦ ∫ y, K_j(x - y) ∂ν_s` directly via uniform continuity!
    rw [continuous_iff_continuousAt]
    intro ⟨s₀, x₀⟩
    rw [Metric.continuousAt_iff]
    intro η hη
    let Kbox : Set ℝ := Icc (x₀ - 1 - R_s) (x₀ + 1 + R_s)
    have hUC := isCompact_Icc.uniformContinuousOn_of_continuous hK_j.continuousOn (s := Kbox)
    rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := hUC (η / (2 * (M + 1))) (by positivity)
    have hSliceC : Continuous (fun s : ℝ => Fj j s x₀) :=
      continuous_integral_of_regularLimit hL hReg (hK_j.comp (continuous_const.sub continuous_snd))
    obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hSliceC.continuousAt (x := s₀)) (η / 2) (half_pos hη)
    refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁Pos hδ₂Pos) zero_lt_one, fun ⟨s, x⟩ hsx => ?_⟩
    have hDs : |s - s₀| < min (min δ₁ δ₂) 1 := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hsx)
    have hDx : |x - x₀| < min (min δ₁ δ₂) 1 := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hsx)
    have hDx1 : |x - x₀| < 1 := hDx.trans_le (min_le_right _ _)
    have hDxδ₁ : |x - x₀| < δ₁ := hDx.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hDsδ₂ : dist s s₀ < δ₂ := by rw [Real.dist_eq]; exact hDs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    haveI : IsFiniteMeasure (ν (clampUnitTime s)) := ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
    have hMemAE : ∀ᵐ y ∂ν (clampUnitTime s), y ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSupp _
    have hIntU (u : ℝ) (hu : |u - x₀| < 1) :
        Integrable (fun y => iteratedDeriv j (regLogKernel ε) (u - y)) (ν (clampUnitTime s)) := by
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hK_j.continuousOn (s := Kbox)
      refine (integrable_const (max B 0)).mono'
        (hK_j.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
      filter_upwards [hMemAE] with y hy
      exact (hB (u - y) ⟨by linarith [(abs_lt.mp hu).1, hy.2], by linarith [(abs_lt.mp hu).2, hy.1]⟩).trans (le_max_left _ 0)
    have hStep1 : |Fj j s x - Fj j s x₀| ≤ η / 2 := by
      dsimp only [Fj]
      rw [← integral_sub (hIntU x hDx1) (hIntU x₀ (by rw [sub_self, abs_zero]; exact zero_lt_one))]
      have hAE : ∀ᵐ y ∂ν (clampUnitTime s),
          ‖iteratedDeriv j (regLogKernel ε) (x - y) - iteratedDeriv j (regLogKernel ε) (x₀ - y)‖ ≤
            η / (2 * (M + 1)) := by
        filter_upwards [hMemAE] with y hy
        have h1 : x - y ∈ Kbox := ⟨by linarith [(abs_lt.mp hDx1).1, hy.2], by linarith [(abs_lt.mp hDx1).2, hy.1]⟩
        have h0 : x₀ - y ∈ Kbox := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hD : dist (x - y) (x₀ - y) < δ₁ := by
          rw [Real.dist_eq, show (x - y) - (x₀ - y) = x - x₀ by ring]; exact hDxδ₁
        have hCl := hδ₁ _ h1 _ h0 hD
        rw [Real.dist_eq] at hCl; rw [Real.norm_eq_abs]; exact hCl.le
      calc |∫ y, (iteratedDeriv j (regLogKernel ε) (x - y) - iteratedDeriv j (regLogKernel ε) (x₀ - y)) ∂ν (clampUnitTime s)|
          = ‖∫ y, (iteratedDeriv j (regLogKernel ε) (x - y) - iteratedDeriv j (regLogKernel ε) (x₀ - y)) ∂ν (clampUnitTime s)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖iteratedDeriv j (regLogKernel ε) (x - y) - iteratedDeriv j (regLogKernel ε) (x₀ - y)‖ ∂ν (clampUnitTime s) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, (η / (2 * (M + 1))) ∂ν (clampUnitTime s) :=
            integral_mono_ae ((hIntU x hDx1).sub (hIntU x₀ (by rw [sub_self, abs_zero]; exact zero_lt_one))).norm
              (integrable_const _) hAE
        _ = M * (η / (2 * (M + 1))) := by
            rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
        _ ≤ η / 2 := by
            have hFrac : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            calc M * (η / (2 * (M + 1))) = (M / (M + 1)) * (η / 2) := by
                  field_simp [(by linarith : M + 1 ≠ 0)]
              _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right hFrac (by positivity)
              _ = η / 2 := one_mul _
    have hStep2 : |Fj j s x₀ - Fj j s₀ x₀| < η / 2 := by simpa [Real.dist_eq] using hδ₂ hDsδ₂
    rw [Real.dist_eq]
    dsimp only [Function.uncurry]
    have hTri := abs_sub_le (Fj j s x) (Fj j s x₀) (Fj j s₀ x₀)
    linarith only [hTri, hStep1, hStep2]
  refine ⟨fun s => ?_, fun j _ s x => by rw [hIterEq], fun j _ => ?_⟩
  · exact (contDiff_of_differentiable_iteratedDeriv (n := (4 : ℕ∞)) fun m _ => by
      rw [hIterEq m s]; exact fun x => (hFStep m s x).differentiableAt)
  · have hEq : Function.uncurry (fun s x => iteratedDeriv j (regLogPot ν ε s) x) = Function.uncurry (Fj j) := by
      funext ⟨s, x⟩; change iteratedDeriv j (regLogPot ν ε s) x = Fj j s x; rw [hIterEq]
    rw [hEq]; exact hContFj j

set_option maxHeartbeats 8000000 in
/-- Properties of `gCut(t, x) := spatialCutoff R_s x * mollRegLogPot ν ε h t x`:
it satisfies `SmoothCompactTest gCut` and its derivatives on `[-R_s, R_s]` are the exact
time-mollifications of the regularized Hilbert/log potentials. -/
theorem mollRegLogPot_cut_props {L : ℝ} {G H : ℝ → ℝ} {ν : UnitTime → Measure ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    {ε h : ℝ} (hε : 0 < ε) (hh : 0 < h) :
    let R_s := Classical.choose hReg.compactSupport
    let hRs := (Classical.choose_spec hReg.compactSupport).1
    let gCut (t x : ℝ) : ℝ := spatialCutoff R_s hRs x * mollRegLogPot ν ε h hh t x
    SmoothCompactTest gCut ∧
    (∀ t x, |x| ≤ R_s → gCut t x = mollRegLogPot ν ε h hh t x) ∧
    (∀ t x, |x| ≤ R_s →
      deriv (gCut t) x = ∫ s : ℝ, symmMoll1D h hh (t - s) *
        ∫ y : ℝ, regHilbertKernel ε (x - y) ∂ν (clampUnitTime s)) ∧
    (∀ t x y, |x| ≤ R_s → |y| ≤ R_s →
      divDiffSpatial gCut t x y = ∫ s : ℝ, symmMoll1D h hh (t - s) *
        ∫ z : ℝ, regHilbertDivDiff ε x y z ∂ν (clampUnitTime s)) ∧
    (∀ t x, |x| ≤ R_s →
      deriv (fun r => gCut r x) t = ∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * regLogPot ν ε s x) := by
  intro R_s hRs gCut
  have hSuppν : ∀ t : UnitTime, ν t (Icc (-R_s) R_s)ᶜ = 0 :=
    (Classical.choose_spec hReg.compactSupport).2
  obtain ⟨hCutCD, hCutOne, hCutZero⟩ := spatialCutoff_props hRs
  obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props hh
  obtain ⟨hPotCD, hPotIter, hPotCont⟩ := regLogPot_spatial_derivs hL hReg hε
  let g (t x : ℝ) : ℝ := mollRegLogPot ν ε h hh t x
  -- 1. Spatial derivatives of `g` up to order 4
  let Gj (j : ℕ) (t x : ℝ) : ℝ :=
    ∫ s : ℝ, symmMoll1D h hh (t - s) * iteratedDeriv j (regLogPot ν ε s) x
  have hG0 (t x : ℝ) : Gj 0 t x = g t x := by
    dsimp only [Gj, g, mollRegLogPot]; simp only [iteratedDeriv_zero]
  have hGStep (j : ℕ) (hj : j < 4) (t x₀ : ℝ) : HasDerivAt (Gj j t) (Gj (j + 1) t x₀) x₀ := by
    let Sbox : Set ℝ := Icc (t - h) (t + h)
    let Xbox : Set ℝ := Icc (x₀ - 1) (x₀ + 1)
    obtain ⟨Bη, hBη⟩ := isCompact_Icc.exists_bound_of_continuousOn hηCD.continuous.continuousOn (s := Icc (-h) h)
    obtain ⟨Bp, hBp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hPotCont (j + 1) (by omega)).continuousOn (s := Sbox ×ˢ Xbox)
    let hDom (s : ℝ) : ℝ := Sbox.indicator (fun _ => max Bη 0 * max Bp 0) s
    have hDomInt : Integrable hDom volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hPotX (k : ℕ) (hk : k ≤ 4) (x : ℝ) :
        Continuous (fun s => iteratedDeriv k (regLogPot ν ε s) x) :=
      Continuous.comp (g := Function.uncurry fun s x => iteratedDeriv k (regLogPot ν ε s) x)
        (f := fun s : ℝ => (s, x)) (hPotCont k hk)
        (continuous_id.prodMk (continuous_const (y := x)))
    have hContX (x : ℝ) : Continuous (fun s => symmMoll1D h hh (t - s) * iteratedDeriv j (regLogPot ν ε s) x) :=
      (hηCD.continuous.comp (continuous_const.sub continuous_id)).mul (hPotX j (by omega) x)
    have hInt0 : Integrable (fun s => symmMoll1D h hh (t - s) * iteratedDeriv j (regLogPot ν ε s) x₀) volume := by
      have hS0 : ∀ s, t + h < s ∨ s < t - h → symmMoll1D h hh (t - s) * iteratedDeriv j (regLogPot ν ε s) x₀ = 0 := by
        intro s hs; rw [hηSupp (t - s) (by rw [le_abs]; rcases hs with h1 | h2; right; linarith; left; linarith), zero_mul]
      have hEq : (fun s => symmMoll1D h hh (t - s) * iteratedDeriv j (regLogPot ν ε s) x₀) =
          Sbox.indicator (fun s => symmMoll1D h hh (t - s) * iteratedDeriv j (regLogPot ν ε s) x₀) := by
        funext s; by_cases hs : s ∈ Sbox
        · rw [indicator_of_mem hs]
        · rw [indicator_of_notMem hs]; apply hS0; rw [mem_Icc, not_and_or, not_le, not_le] at hs; tauto
      rw [hEq]; exact (hContX x₀).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
    have hDerivS (s x : ℝ) : HasDerivAt (fun u => symmMoll1D h hh (t - s) * iteratedDeriv j (regLogPot ν ε s) u)
        (symmMoll1D h hh (t - s) * iteratedDeriv (j + 1) (regLogPot ν ε s) x) x := by
      rw [iteratedDeriv_succ]
      have hDiff : DifferentiableAt ℝ (iteratedDeriv j (regLogPot ν ε s)) x :=
        ((hPotCD s).differentiable_iteratedDeriv j (by exact_mod_cast hj)) x
      exact hDiff.hasDerivAt.const_mul _
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x s => symmMoll1D h hh (t - s) * iteratedDeriv j (regLogPot ν ε s) x)
      (F' := fun x s => symmMoll1D h hh (t - s) * iteratedDeriv (j + 1) (regLogPot ν ε s) x)
      (bound := hDom) (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x => (hContX x).aestronglyMeasurable)
      hInt0
      ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul
        (hPotX (j + 1) (by omega) x₀)).aestronglyMeasurable
      (ae_of_all _ fun s x hx => by
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hs : s ∈ Sbox
        · dsimp only [hDom]; rw [indicator_of_mem hs]
          have h1 := (hBη (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans (le_max_left _ 0)
          have hx1 : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
          have h2 := (hBp (s, x) ⟨hs, ⟨by linarith [(abs_lt.mp hx1).1], by linarith [(abs_lt.mp hx1).2]⟩⟩).trans (le_max_left _ 0)
          rw [Real.norm_eq_abs] at h1 h2
          exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
        · dsimp only [hDom]; rw [indicator_of_notMem hs]
          have hOut : h ≤ |t - s| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hs
            rw [le_abs]; rcases hs with h1 | h2; left; linarith; right; linarith
          rw [hηSupp (t - s) hOut, abs_zero, zero_mul])
      hDomInt
      (ae_of_all _ fun s x _ => hDerivS s x)).2
  have hGIter (j : ℕ) (hj : j ≤ 4) (t : ℝ) : iteratedDeriv j (g t) = Gj j t := by
    induction j with
    | zero => funext x; rw [iteratedDeriv_zero, hG0]
    | succ j ih =>
      funext x
      rw [iteratedDeriv_succ, ih (by omega)]
      exact (hGStep j (by omega) t x).deriv
  have hContGj (j : ℕ) (hj : j ≤ 4) : Continuous (Function.uncurry (Gj j)) := by
    rw [continuous_iff_continuousAt]
    intro ⟨t₀, x₀⟩
    let Sbox : Set ℝ := Icc (t₀ - 1 - h) (t₀ + 1 + h)
    let Xbox : Set ℝ := Icc (x₀ - 1) (x₀ + 1)
    obtain ⟨Bη, hBη⟩ := isCompact_Icc.exists_bound_of_continuousOn hηCD.continuous.continuousOn (s := Icc (-h) h)
    obtain ⟨Bp, hBp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hPotCont j hj).continuousOn (s := Sbox ×ˢ Xbox)
    refine continuousAt_of_dominated
      (F := fun (p : ℝ × ℝ) (s : ℝ) => symmMoll1D h hh (p.1 - s) * iteratedDeriv j (regLogPot ν ε s) p.2)
      (bound := Sbox.indicator fun _ => max Bη 0 * max Bp 0) ?_ ?_
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc) ?_
    · refine Eventually.of_forall fun p => ?_
      exact ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul
        ((hPotCont j hj).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (t₀, x₀) zero_lt_one] with ⟨t, x⟩ htx
      refine ae_of_all _ fun s => ?_
      have hDt : |t - t₀| < 1 := (le_max_left _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using htx)
      have hDx : |x - x₀| < 1 := (le_max_right _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using htx)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hs : |t - s| ≤ h
      · have hsS : s ∈ Sbox := ⟨by linarith [(abs_lt.mp hDt).1, (abs_le.mp hs).2],
          by linarith [(abs_lt.mp hDt).2, (abs_le.mp hs).1]⟩
        rw [indicator_of_mem hsS]
        have h1 := (hBη (t - s) (abs_le.mp hs)).trans (le_max_left _ 0)
        have h2 := (hBp (s, x) ⟨hsS, ⟨by linarith [(abs_lt.mp hDx).1], by linarith [(abs_lt.mp hDx).2]⟩⟩).trans (le_max_left _ 0)
        rw [Real.norm_eq_abs] at h1 h2
        exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
      · rw [hηSupp (t - s) (le_of_not_ge hs), abs_zero, zero_mul]
        exact indicator_nonneg (fun _ _ => by positivity) _
    · refine ae_of_all _ fun s => ?_
      exact ((hηCD.continuous.comp (continuous_fst.sub continuous_const)).mul
        ((hPotCont j hj).comp (continuous_const.prodMk continuous_snd))).continuousAt
  -- 2. Time derivatives of `g` (orders 1 and 2)
  let Gt (m : ℕ) (t x : ℝ) : ℝ :=
    ∫ s : ℝ, iteratedDeriv m (symmMoll1D h hh) (t - s) * regLogPot ν ε s x
  have hGtStep (m : ℕ) (x t₀ : ℝ) : HasDerivAt (fun t => Gt m t x) (Gt (m + 1) t₀ x) t₀ := by
    let Sbox : Set ℝ := Icc (t₀ - 1 - h) (t₀ + 1 + h)
    have hηm : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m (symmMoll1D h hh)) := contDiff_iteratedDeriv_top hηCD m
    have hηm1 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv (m + 1) (symmMoll1D h hh)) := contDiff_iteratedDeriv_top hηCD (m + 1)
    have hSuppM (k : ℕ) (u : ℝ) (hu : h < |u|) : iteratedDeriv k (symmMoll1D h hh) u = 0 := by
      have hEv : symmMoll1D h hh =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
        exact hηSupp v hv.le
      rw [hEv.iteratedDeriv_eq k, iteratedDeriv_zero_fun]
    obtain ⟨Bη, hBη⟩ := isCompact_Icc.exists_bound_of_continuousOn hηm1.continuous.continuousOn (s := Icc (-h) h)
    obtain ⟨Bp, hBp⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hPotCont 0 (by norm_num)).comp (continuous_id.prodMk continuous_const)).continuousOn (s := Sbox)
    have hContT (t : ℝ) : Continuous (fun s => iteratedDeriv m (symmMoll1D h hh) (t - s) * regLogPot ν ε s x) :=
      (hηm.continuous.comp (continuous_const.sub continuous_id)).mul
        ((hPotCont 0 (by norm_num)).comp (continuous_id.prodMk continuous_const))
    have hInt0 : Integrable (fun s => iteratedDeriv m (symmMoll1D h hh) (t₀ - s) * regLogPot ν ε s x) volume := by
      have hEq : (fun s => iteratedDeriv m (symmMoll1D h hh) (t₀ - s) * regLogPot ν ε s x) =
          Sbox.indicator (fun s => iteratedDeriv m (symmMoll1D h hh) (t₀ - s) * regLogPot ν ε s x) := by
        funext s; by_cases hs : s ∈ Sbox
        · rw [indicator_of_mem hs]
        · rw [indicator_of_notMem hs]
          have hOut : h < |t₀ - s| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hs
            rw [lt_abs]; rcases hs with h1 | h2; left; linarith; right; linarith
          rw [hSuppM m (t₀ - s) hOut, zero_mul]
      rw [hEq]; exact (hContT t₀).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t s => iteratedDeriv m (symmMoll1D h hh) (t - s) * regLogPot ν ε s x)
      (F' := fun t s => iteratedDeriv (m + 1) (symmMoll1D h hh) (t - s) * regLogPot ν ε s x)
      (bound := Sbox.indicator fun _ => max Bη 0 * max Bp 0) (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Eventually.of_forall fun t => (hContT t).aestronglyMeasurable)
      hInt0
      ((hηm1.continuous.comp (continuous_const.sub continuous_id)).mul
        ((hPotCont 0 (by norm_num)).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun s t ht => by
        have hDt : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hts : |t - s| ≤ h
        · have hsS : s ∈ Sbox := ⟨by linarith [(abs_lt.mp hDt).1, (abs_le.mp hts).2],
            by linarith [(abs_lt.mp hDt).2, (abs_le.mp hts).1]⟩
          rw [indicator_of_mem hsS]
          have h1 := (hBη (t - s) (abs_le.mp hts)).trans (le_max_left _ 0)
          have h2 := (hBp s hsS).trans (le_max_left _ 0)
          rw [Real.norm_eq_abs] at h1 h2
          exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
        · rw [hSuppM (m + 1) (t - s) (lt_of_not_ge hts), abs_zero, zero_mul]
          exact indicator_nonneg (fun _ _ => by positivity) _)
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
      (ae_of_all _ fun s t _ => by
        rw [iteratedDeriv_succ]
        have h1 := (hηm.differentiable (by simp) (t - s)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const s)
        simpa only [Function.comp_def, id_eq, mul_one] using! h1.mul_const (regLogPot ν ε s x))).2
  have hGtIter (m : ℕ) (x : ℝ) : iteratedDeriv m (fun t => g t x) = fun t => Gt m t x := by
    induction m with
    | zero => funext t; simp [Gt, g, mollRegLogPot]
    | succ m ih =>
      funext t; rw [iteratedDeriv_succ, ih]; exact (hGtStep m x t).deriv
  have hContGt (m : ℕ) : Continuous (Function.uncurry (Gt m)) := by
    rw [continuous_iff_continuousAt]
    intro ⟨t₀, x₀⟩
    let Sbox : Set ℝ := Icc (t₀ - 1 - h) (t₀ + 1 + h)
    let Xbox : Set ℝ := Icc (x₀ - 1) (x₀ + 1)
    have hηm : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m (symmMoll1D h hh)) := contDiff_iteratedDeriv_top hηCD m
    have hSuppM (u : ℝ) (hu : h < |u|) : iteratedDeriv m (symmMoll1D h hh) u = 0 := by
      have hEv : symmMoll1D h hh =ᶠ[𝓝 u] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
        exact hηSupp v hv.le
      rw [hEv.iteratedDeriv_eq m, iteratedDeriv_zero_fun]
    obtain ⟨Bη, hBη⟩ := isCompact_Icc.exists_bound_of_continuousOn hηm.continuous.continuousOn (s := Icc (-h) h)
    obtain ⟨Bp, hBp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (hPotCont 0 (by norm_num)).continuousOn (s := Sbox ×ˢ Xbox)
    refine continuousAt_of_dominated
      (F := fun (p : ℝ × ℝ) (s : ℝ) => iteratedDeriv m (symmMoll1D h hh) (p.1 - s) * regLogPot ν ε s p.2)
      (bound := Sbox.indicator fun _ => max Bη 0 * max Bp 0) ?_ ?_
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc) ?_
    · refine Eventually.of_forall fun p => ?_
      exact ((hηm.continuous.comp (continuous_const.sub continuous_id)).mul
        ((hPotCont 0 (by norm_num)).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (t₀, x₀) zero_lt_one] with ⟨t, x⟩ htx
      refine ae_of_all _ fun s => ?_
      have hDt : |t - t₀| < 1 := (le_max_left _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using htx)
      have hDx : |x - x₀| < 1 := (le_max_right _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using htx)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hts : |t - s| ≤ h
      · have hsS : s ∈ Sbox := ⟨by linarith [(abs_lt.mp hDt).1, (abs_le.mp hts).2],
          by linarith [(abs_lt.mp hDt).2, (abs_le.mp hts).1]⟩
        rw [indicator_of_mem hsS]
        have h1 := (hBη (t - s) (abs_le.mp hts)).trans (le_max_left _ 0)
        have h2 := (hBp (s, x) ⟨hsS, ⟨by linarith [(abs_lt.mp hDx).1], by linarith [(abs_lt.mp hDx).2]⟩⟩).trans (le_max_left _ 0)
        rw [Real.norm_eq_abs] at h1 h2
        exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
      · rw [hSuppM (t - s) (lt_of_not_ge hts), abs_zero, zero_mul]
        exact indicator_nonneg (fun _ _ => by positivity) _
    · refine ae_of_all _ fun s => ?_
      exact ((hηm.continuous.comp (continuous_fst.sub continuous_const)).mul
        ((hPotCont 0 (by norm_num)).comp (continuous_const.prodMk continuous_snd))).continuousAt
  -- 3. Assemble `SmoothCompactTest gCut`
  have hgSpaceCD (t : ℝ) : ContDiff ℝ 4 (g t) := by
    refine (contDiff_iff_iteratedDeriv (n := (4 : ℕ∞))).2 ⟨fun m hm => ?_, fun m hm => ?_⟩
    · have hm4 : m ≤ 4 := by exact_mod_cast hm
      rw [hGIter m hm4 t]
      exact Continuous.comp (g := Function.uncurry (Gj m)) (f := fun x : ℝ => (t, x))
        (hContGj m hm4) ((continuous_const (y := t)).prodMk continuous_id)
    · have hm4 : m < 4 := by exact_mod_cast hm
      rw [hGIter m (le_of_lt hm4) t]; exact fun x => (hGStep m hm4 t x).differentiableAt
  have hgTimeCD (x : ℝ) : ContDiff ℝ 2 (fun t => g t x) :=
    contDiff_of_differentiable_iteratedDeriv (n := (2 : ℕ∞)) fun m _ => by
      rw [hGtIter m x]; exact fun t => (hGtStep m x t).differentiableAt
  have hCutTest : SmoothCompactTest gCut := by
    have hSuppCut : ∀ t x, R_s + 3 < |x| → gCut t x = 0 := fun t x hx => by
      dsimp only [gCut]; rw [hCutZero x hx, zero_mul]
    have hCutCD4 : ContDiff ℝ 4 (spatialCutoff R_s hRs) := hCutCD.of_le (WithTop.coe_le_coe.mpr le_top)
    have hCutD1 : Continuous (deriv (spatialCutoff R_s hRs)) :=
      (contDiff_iteratedDeriv_top hCutCD 1).continuous.congr fun x => by simp only [iteratedDeriv_one]; rfl
    have hCutD2 : Continuous (deriv (deriv (spatialCutoff R_s hRs))) :=
      (contDiff_iteratedDeriv_top hCutCD 2).continuous.congr fun x => by simp only [iteratedDeriv_succ, iteratedDeriv_zero]; rfl
    have hd1Cut (t x : ℝ) : deriv (gCut t) x =
        deriv (spatialCutoff R_s hRs) x * g t x + spatialCutoff R_s hRs x * deriv (g t) x :=
      deriv_mul (hCutCD.differentiable (by simp) x) ((hgSpaceCD t).differentiable (by norm_num) x)
    have hd2Cut (t x : ℝ) : deriv (deriv (gCut t)) x =
        deriv (deriv (spatialCutoff R_s hRs)) x * g t x +
        2 * deriv (spatialCutoff R_s hRs) x * deriv (g t) x +
        spatialCutoff R_s hRs x * deriv (deriv (g t)) x := by
      have hEq : deriv (gCut t) = fun y => deriv (spatialCutoff R_s hRs) y * g t y +
          spatialCutoff R_s hRs y * deriv (g t) y := funext fun y => hd1Cut t y
      rw [hEq]
      have hD1g : DifferentiableAt ℝ (deriv (g t)) x := by
        simpa only [iteratedDeriv_one] using (hgSpaceCD t).differentiable_iteratedDeriv 1 (by norm_num) x
      have hD1c : DifferentiableAt ℝ (deriv (spatialCutoff R_s hRs)) x := by
        simpa only [iteratedDeriv_one] using (contDiff_iteratedDeriv_top hCutCD 1).differentiable (by simp) x
      have hA := (hD1c.hasDerivAt.fun_mul ((hgSpaceCD t).differentiable (by norm_num) x).hasDerivAt).fun_add
        ((hCutCD.differentiable (by simp) x).hasDerivAt.fun_mul hD1g.hasDerivAt)
      have hDer := hA.deriv
      linarith only [hDer]
    have hdTCut (t x : ℝ) : deriv (fun r => gCut r x) t = spatialCutoff R_s hRs x * deriv (fun r => g r x) t :=
      deriv_const_mul _ ((hgTimeCD x).differentiable (by norm_num) t)
    have hdTTCut (t x : ℝ) : deriv (deriv (fun r => gCut r x)) t =
        spatialCutoff R_s hRs x * deriv (deriv (fun r => g r x)) t := by
      have hEq : deriv (fun r => gCut r x) = fun r => spatialCutoff R_s hRs x * deriv (fun s => g s x) r :=
        funext fun r => hdTCut r x
      rw [hEq]
      have hDT : DifferentiableAt ℝ (deriv (fun s => g s x)) t := by
        simpa only [iteratedDeriv_one] using (hgTimeCD x).differentiable_iteratedDeriv 1 (by norm_num) t
      exact deriv_const_mul _ hDT
    -- Uniform bound on `|iteratedDeriv 4 (gCut t) x|` via Leibniz rule on `[0, 1] × [-(R_s+3), R_s+3]`
    have hBnd4 : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |iteratedDeriv 4 (gCut t) x| ≤ C := by
      let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(R_s + 3)) (R_s + 3)
      have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
      have hBndJ (j : ℕ) (hj : j ≤ 4) : ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-(R_s + 3)) (R_s + 3),
          |iteratedDeriv j (g t) x| ≤ B := by
        obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hContGj j hj).continuousOn
        refine ⟨max M 0, le_max_right _ _, fun t ht x hx => ?_⟩
        rw [hGIter j hj t]
        have h1 := hM (t, x) ⟨ht, hx⟩
        rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ 0)
      have hBndC (j : ℕ) : ∃ B ≥ (0 : ℝ), ∀ x ∈ Icc (-(R_s + 3)) (R_s + 3),
          |iteratedDeriv j (spatialCutoff R_s hRs) x| ≤ B := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (contDiff_iteratedDeriv_top hCutCD j).continuous.continuousOn (s := Icc (-(R_s + 3)) (R_s + 3))
        refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
        have h1 := hM x hx; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ 0)
      obtain ⟨Bg0, _, hBg0⟩ := hBndJ 0 (by norm_num)
      obtain ⟨Bg1, _, hBg1⟩ := hBndJ 1 (by norm_num)
      obtain ⟨Bg2, _, hBg2⟩ := hBndJ 2 (by norm_num)
      obtain ⟨Bg3, _, hBg3⟩ := hBndJ 3 (by norm_num)
      obtain ⟨Bg4, _, hBg4⟩ := hBndJ 4 (by norm_num)
      obtain ⟨Bc0, _, hBc0⟩ := hBndC 0
      obtain ⟨Bc1, _, hBc1⟩ := hBndC 1
      obtain ⟨Bc2, _, hBc2⟩ := hBndC 2
      obtain ⟨Bc3, _, hBc3⟩ := hBndC 3
      obtain ⟨Bc4, _, hBc4⟩ := hBndC 4
      let Bg := max Bg0 (max Bg1 (max Bg2 (max Bg3 Bg4)))
      let Bc := max Bc0 (max Bc1 (max Bc2 (max Bc3 Bc4)))
      have hBg0' : 0 ≤ Bg := by positivity
      have hBc0' : 0 ≤ Bc := by positivity
      refine ⟨16 * Bc * Bg, by positivity, fun t ht x => ?_⟩
      by_cases hx : |x| ≤ R_s + 3
      · have hxIcc : x ∈ Icc (-(R_s + 3)) (R_s + 3) := abs_le.mp hx
        change |iteratedDeriv 4 (fun y => spatialCutoff R_s hRs y * g t y) x| ≤ _
        rw [iteratedDeriv_4_mul hCutCD4 (hgSpaceCD t) x]
        have hc0 : |spatialCutoff R_s hRs x| ≤ Bc := by
          simpa only [iteratedDeriv_zero] using (hBc0 x hxIcc).trans (le_max_left _ _)
        have hc1 : |iteratedDeriv 1 (spatialCutoff R_s hRs) x| ≤ Bc :=
          (hBc1 x hxIcc).trans ((le_max_left _ _).trans (le_max_right _ _))
        have hc2 : |iteratedDeriv 2 (spatialCutoff R_s hRs) x| ≤ Bc :=
          (hBc2 x hxIcc).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        have hc3 : |iteratedDeriv 3 (spatialCutoff R_s hRs) x| ≤ Bc :=
          (hBc3 x hxIcc).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
        have hc4 : |iteratedDeriv 4 (spatialCutoff R_s hRs) x| ≤ Bc :=
          (hBc4 x hxIcc).trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
        have hg0 : |g t x| ≤ Bg := by
          simpa only [iteratedDeriv_zero] using (hBg0 t ht x hxIcc).trans (le_max_left _ _)
        have hg1 : |iteratedDeriv 1 (g t) x| ≤ Bg :=
          (hBg1 t ht x hxIcc).trans ((le_max_left _ _).trans (le_max_right _ _))
        have hg2 : |iteratedDeriv 2 (g t) x| ≤ Bg :=
          (hBg2 t ht x hxIcc).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        have hg3 : |iteratedDeriv 3 (g t) x| ≤ Bg :=
          (hBg3 t ht x hxIcc).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
        have hg4 : |iteratedDeriv 4 (g t) x| ≤ Bg :=
          (hBg4 t ht x hxIcc).trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
        have h0 : |spatialCutoff R_s hRs x * iteratedDeriv 4 (g t) x| ≤ Bc * Bg := by
          rw [abs_mul]; exact mul_le_mul hc0 hg4 (abs_nonneg _) hBc0'
        have h1 : |4 * iteratedDeriv 1 (spatialCutoff R_s hRs) x * iteratedDeriv 3 (g t) x| ≤ 4 * Bc * Bg := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have := mul_le_mul hc1 hg3 (abs_nonneg _) hBc0'; linarith only [this]
        have h2 : |6 * iteratedDeriv 2 (spatialCutoff R_s hRs) x * iteratedDeriv 2 (g t) x| ≤ 6 * Bc * Bg := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          have := mul_le_mul hc2 hg2 (abs_nonneg _) hBc0'; linarith only [this]
        have h3 : |4 * iteratedDeriv 3 (spatialCutoff R_s hRs) x * iteratedDeriv 1 (g t) x| ≤ 4 * Bc * Bg := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have := mul_le_mul hc3 hg1 (abs_nonneg _) hBc0'; linarith only [this]
        have h4 : |iteratedDeriv 4 (spatialCutoff R_s hRs) x * g t x| ≤ Bc * Bg := by
          rw [abs_mul]; exact mul_le_mul hc4 hg0 (abs_nonneg _) hBc0'
        have ht1 := abs_add_le
          (spatialCutoff R_s hRs x * iteratedDeriv 4 (g t) x +
            4 * iteratedDeriv 1 (spatialCutoff R_s hRs) x * iteratedDeriv 3 (g t) x +
            6 * iteratedDeriv 2 (spatialCutoff R_s hRs) x * iteratedDeriv 2 (g t) x +
            4 * iteratedDeriv 3 (spatialCutoff R_s hRs) x * iteratedDeriv 1 (g t) x)
          (iteratedDeriv 4 (spatialCutoff R_s hRs) x * g t x)
        have ht2 := abs_add_le
          (spatialCutoff R_s hRs x * iteratedDeriv 4 (g t) x +
            4 * iteratedDeriv 1 (spatialCutoff R_s hRs) x * iteratedDeriv 3 (g t) x +
            6 * iteratedDeriv 2 (spatialCutoff R_s hRs) x * iteratedDeriv 2 (g t) x)
          (4 * iteratedDeriv 3 (spatialCutoff R_s hRs) x * iteratedDeriv 1 (g t) x)
        have ht3 := abs_add_le
          (spatialCutoff R_s hRs x * iteratedDeriv 4 (g t) x +
            4 * iteratedDeriv 1 (spatialCutoff R_s hRs) x * iteratedDeriv 3 (g t) x)
          (6 * iteratedDeriv 2 (spatialCutoff R_s hRs) x * iteratedDeriv 2 (g t) x)
        have ht4 := abs_add_le
          (spatialCutoff R_s hRs x * iteratedDeriv 4 (g t) x)
          (4 * iteratedDeriv 1 (spatialCutoff R_s hRs) x * iteratedDeriv 3 (g t) x)
        linarith only [ht1, ht2, ht3, ht4, h0, h1, h2, h3, h4]
      · have hEv : gCut t =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (lt_of_not_ge hx)] with y hy
          exact hSuppCut t y hy
        rw [hEv.iteratedDeriv_eq 4, iteratedDeriv_zero_fun, abs_zero]; positivity
    -- Lipschitz in `x` of `∂_t gCut` uniformly on `[0, 1]`
    have hTimeLip : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y,
        |deriv (fun s => gCut s x) t - deriv (fun s => gCut s y) t| ≤ C * |x - y| := by
      have hη1C : Continuous (deriv (symmMoll1D h hh)) :=
        (contDiff_iteratedDeriv_top hηCD 1).continuous.congr fun v => by simp only [iteratedDeriv_one]
      have hPot0C : Continuous (Function.uncurry (regLogPot ν ε)) :=
        (hPotCont 0 (by norm_num)).congr fun p => by simp only [Function.uncurry, iteratedDeriv_zero]
      have hPot1C : Continuous (Function.uncurry fun s => deriv (regLogPot ν ε s)) :=
        (hPotCont 1 (by norm_num)).congr fun p => by simp only [Function.uncurry, iteratedDeriv_one]
      let Sbox : Set ℝ := Icc (-h) (1 + h)
      obtain ⟨Bη', hBη'⟩ := isCompact_Icc.exists_bound_of_continuousOn
        hη1C.continuousOn (s := Icc (-h) h)
      obtain ⟨Bc0, hBc0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        hCutCD.continuous.continuousOn (s := Icc (-(R_s + 3)) (R_s + 3))
      obtain ⟨Bc1, hBc1⟩ := isCompact_Icc.exists_bound_of_continuousOn
        hCutD1.continuousOn (s := Icc (-(R_s + 3)) (R_s + 3))
      obtain ⟨Bp0, hBp0⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        hPot0C.continuousOn (s := Sbox ×ˢ Icc (-(R_s + 3)) (R_s + 3))
      obtain ⟨Bp1, hBp1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        hPot1C.continuousOn (s := Sbox ×ˢ Icc (-(R_s + 3)) (R_s + 3))
      let C := (2 * h) * max Bη' 0 * (max Bc1 0 * max Bp0 0 + max Bc0 0 * max Bp1 0)
      refine ⟨C, by positivity, fun t ht x y => ?_⟩
      -- Note `deriv (fun r => gCut r x) t = spatialCutoff x * Gt 1 t x`, which is `C¹` in `x`!
      have hGt1Deriv (u : ℝ) : HasDerivAt (fun z => Gt 1 t z)
          (∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * deriv (regLogPot ν ε s) u) u := by
        let Xbox : Set ℝ := Icc (u - 1) (u + 1)
        obtain ⟨Bp1u, hBp1u⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          hPot1C.continuousOn (s := Sbox ×ˢ Xbox)
        have hContD (z : ℝ) : Continuous (fun s => deriv (symmMoll1D h hh) (t - s) * regLogPot ν ε s z) :=
          (hη1C.comp (continuous_const.sub continuous_id)).mul
            (hPot0C.comp (continuous_id.prodMk continuous_const))
        have hSuppD (w : ℝ) (hw : h < |w|) : deriv (symmMoll1D h hh) w = 0 := by
          have hEv : symmMoll1D h hh =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hw] with v hv
            exact hηSupp v hv.le
          rw [hEv.deriv_eq, deriv_const]
        have hInt0 : Integrable (fun s => deriv (symmMoll1D h hh) (t - s) * regLogPot ν ε s u) volume := by
          have hEq : (fun s => deriv (symmMoll1D h hh) (t - s) * regLogPot ν ε s u) =
              Sbox.indicator (fun s => deriv (symmMoll1D h hh) (t - s) * regLogPot ν ε s u) := by
            funext s; by_cases hs : s ∈ Sbox
            · rw [indicator_of_mem hs]
            · rw [indicator_of_notMem hs]
              have hOut : h < |t - s| := by
                rw [mem_Icc, not_and_or, not_le, not_le] at hs
                rw [lt_abs]; rcases hs with h1 | h2; left; linarith [ht.1]; right; linarith [ht.2]
              rw [hSuppD (t - s) hOut, zero_mul]
          rw [hEq]; exact (hContD u).continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
        have hEqGt1 : (fun z => Gt 1 t z) = fun z => ∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * regLogPot ν ε s z := by
          funext z; dsimp only [Gt]; simp only [iteratedDeriv_one]
        rw [hEqGt1]
        exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun z s => deriv (symmMoll1D h hh) (t - s) * regLogPot ν ε s z)
          (F' := fun z s => deriv (symmMoll1D h hh) (t - s) * deriv (regLogPot ν ε s) z)
          (bound := Sbox.indicator fun _ => max Bη' 0 * max Bp1u 0) (Metric.ball_mem_nhds u zero_lt_one)
          (Eventually.of_forall fun z => (hContD z).aestronglyMeasurable)
          hInt0
          ((hη1C.comp (continuous_const.sub continuous_id)).mul
            (hPot1C.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
          (ae_of_all _ fun s z hz => by
            have hz1 : |z - u| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
            rw [Real.norm_eq_abs, abs_mul]
            by_cases hts : |t - s| ≤ h
            · have hsS : s ∈ Sbox := ⟨by linarith [ht.1, (abs_le.mp hts).2], by linarith [ht.2, (abs_le.mp hts).1]⟩
              rw [indicator_of_mem hsS]
              have h1 : |deriv (symmMoll1D h hh) (t - s)| ≤ max Bη' 0 := by
                have hTmp := (hBη' (t - s) (abs_le.mp hts)).trans (le_max_left _ 0)
                rwa [Real.norm_eq_abs] at hTmp
              have h2 : |deriv (regLogPot ν ε s) z| ≤ max Bp1u 0 := by
                have hTmp := (hBp1u (s, z) ⟨hsS, ⟨by linarith [(abs_lt.mp hz1).1], by linarith [(abs_lt.mp hz1).2]⟩⟩).trans (le_max_left _ 0)
                rwa [Real.norm_eq_abs] at hTmp
              exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
            · rw [hSuppD (t - s) (lt_of_not_ge hts), abs_zero, zero_mul]
              exact indicator_nonneg (fun _ _ => by positivity) _)
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
          (ae_of_all _ fun s z _ => ((hPotCD s).differentiable (by norm_num) z).hasDerivAt.const_mul _)).2
      have hFnEq : (fun z => deriv (fun r => gCut r z) t) = fun z => spatialCutoff R_s hRs z * Gt 1 t z := by
        funext z; rw [hdTCut t z, ← iteratedDeriv_one (f := fun r => g r z), hGtIter 1 z]
      rw [show deriv (fun r => gCut r x) t - deriv (fun r => gCut r y) t =
          (fun z => spatialCutoff R_s hRs z * Gt 1 t z) x - (fun z => spatialCutoff R_s hRs z * Gt 1 t z) y by
        rw [← hFnEq]]
      refine abs_sub_le_of_deriv_le (fun z => (hCutCD.differentiable (by simp) z).mul (hGt1Deriv z).differentiableAt)
        (fun z => ?_) x y
      by_cases hz : |z| ≤ R_s + 3
      · have hzIcc : z ∈ Icc (-(R_s + 3)) (R_s + 3) := abs_le.mp hz
        have hDZ := ((hCutCD.differentiable (by simp) z).hasDerivAt.mul (hGt1Deriv z)).deriv
        rw [hDZ]
        have hSuppD (w : ℝ) (hw : h < |w|) : deriv (symmMoll1D h hh) w = 0 := by
          have hEv : symmMoll1D h hh =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hw] with v hv
            exact hηSupp v hv.le
          rw [hEv.deriv_eq, deriv_const]
        have hIntBnd (F : ℝ → ℝ) (hFC : Continuous F) (B : ℝ) (hB0 : 0 ≤ B)
            (hFB : ∀ s ∈ Icc (t - h) (t + h), |F s| ≤ B) :
            |∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * F s| ≤ (2 * h) * max Bη' 0 * B := by
          have hEqI : (∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * F s) =
              ∫ s in Icc (t - h) (t + h), deriv (symmMoll1D h hh) (t - s) * F s := by
            rw [← integral_indicator measurableSet_Icc]
            congr 1; funext s; by_cases hs : s ∈ Icc (t - h) (t + h)
            · rw [indicator_of_mem hs]
            · rw [indicator_of_notMem hs]
              have hOut : h < |t - s| := by
                rw [mem_Icc, not_and_or, not_le, not_le] at hs
                rw [lt_abs]; rcases hs with h1 | h2; left; linarith; right; linarith
              rw [hSuppD (t - s) hOut, zero_mul]
          rw [hEqI]
          have hContI : Continuous (fun s => deriv (symmMoll1D h hh) (t - s) * F s) :=
            (hη1C.comp (continuous_const.sub continuous_id)).mul hFC
          calc |∫ s in Icc (t - h) (t + h), deriv (symmMoll1D h hh) (t - s) * F s|
              = ‖∫ s in Icc (t - h) (t + h), deriv (symmMoll1D h hh) (t - s) * F s‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ s in Icc (t - h) (t + h), ‖deriv (symmMoll1D h hh) (t - s) * F s‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Icc (t - h) (t + h), (max Bη' 0 * B) := by
                refine setIntegral_mono_on hContI.norm.continuousOn.integrableOn_Icc
                  (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun s hs => ?_
                rw [Real.norm_eq_abs, abs_mul]
                have h1 : |deriv (symmMoll1D h hh) (t - s)| ≤ max Bη' 0 := by
                  have hTmp := (hBη' (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans (le_max_left _ 0)
                  rwa [Real.norm_eq_abs] at hTmp
                exact mul_le_mul h1 (hFB s hs) (abs_nonneg _) (le_max_right _ _)
            _ = (2 * h) * max Bη' 0 * B := by
                rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
                ring
        have hB1 : |Gt 1 t z| ≤ (2 * h) * max Bη' 0 * max Bp0 0 := by
          have hEq : Gt 1 t z = ∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * regLogPot ν ε s z := by
            dsimp only [Gt]; simp only [iteratedDeriv_one]
          rw [hEq]
          exact hIntBnd (fun s => regLogPot ν ε s z)
            (continuous_uncurry_time_slice hPot0C z) (max Bp0 0)
            (le_max_right _ _) fun s hs => by
              have hsS : s ∈ Sbox := ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
              have hTmp := (hBp0 (s, z) ⟨hsS, hzIcc⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
        have hB2 : |∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * deriv (regLogPot ν ε s) z| ≤
            (2 * h) * max Bη' 0 * max Bp1 0 :=
          hIntBnd (fun s => deriv (regLogPot ν ε s) z)
            (continuous_uncurry_time_slice hPot1C z)
            (max Bp1 0) (le_max_right _ _) fun s hs => by
              have hsS : s ∈ Sbox := ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
              have hTmp := (hBp1 (s, z) ⟨hsS, hzIcc⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
        have hc0 : |spatialCutoff R_s hRs z| ≤ max Bc0 0 := by
          have hTmp := (hBc0 z hzIcc).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
        have hc1 : |deriv (spatialCutoff R_s hRs) z| ≤ max Bc1 0 := by
          have hTmp := (hBc1 z hzIcc).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
        calc |deriv (spatialCutoff R_s hRs) z * Gt 1 t z +
              spatialCutoff R_s hRs z * ∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * deriv (regLogPot ν ε s) z|
            ≤ |deriv (spatialCutoff R_s hRs) z| * |Gt 1 t z| +
              |spatialCutoff R_s hRs z| * |∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * deriv (regLogPot ν ε s) z| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ max Bc1 0 * ((2 * h) * max Bη' 0 * max Bp0 0) +
              max Bc0 0 * ((2 * h) * max Bη' 0 * max Bp1 0) :=
              add_le_add (mul_le_mul hc1 hB1 (abs_nonneg _) (le_max_right _ _))
                (mul_le_mul hc0 hB2 (abs_nonneg _) (le_max_right _ _))
          _ = C := by dsimp only [C]; ring
      · have hEv : (fun w => spatialCutoff R_s hRs w * Gt 1 t w) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (lt_of_not_ge hz)] with w hw
          rw [hCutZero w hw, zero_mul]
        change |deriv (fun w => spatialCutoff R_s hRs w * Gt 1 t w) z| ≤ C
        rw [hEv.deriv_eq, deriv_const, abs_zero]; positivity
    refine ⟨⟨R_s + 3, by linarith, hSuppCut⟩, fun t => hCutCD4.mul (hgSpaceCD t),
      (hCutCD.continuous.comp continuous_snd).mul ((hContGj 0 (by norm_num)).congr fun p => by
        dsimp only [Function.uncurry, Gj, g, mollRegLogPot]; simp only [iteratedDeriv_zero]),
      ?_, ?_, hBnd4, fun x => contDiff_const.mul (hgTimeCD x), ?_, ?_, hTimeLip⟩
    · have hEq : Function.uncurry (fun t => deriv (gCut t)) =
          fun p => deriv (spatialCutoff R_s hRs) p.2 * Gj 0 p.1 p.2 +
            spatialCutoff R_s hRs p.2 * Gj 1 p.1 p.2 := by
        funext ⟨t, x⟩; change deriv (gCut t) x = _
        rw [hd1Cut t x, hG0 t x, ← iteratedDeriv_one (f := g t), hGIter 1 (by norm_num) t]
      rw [hEq]
      exact ((hCutD1.comp continuous_snd).mul (hContGj 0 (by norm_num))).add
        ((hCutCD.continuous.comp continuous_snd).mul (hContGj 1 (by norm_num)))
    · have hEq : Function.uncurry (fun t => deriv (deriv (gCut t))) =
          fun p => deriv (deriv (spatialCutoff R_s hRs)) p.2 * Gj 0 p.1 p.2 +
            2 * deriv (spatialCutoff R_s hRs) p.2 * Gj 1 p.1 p.2 +
            spatialCutoff R_s hRs p.2 * Gj 2 p.1 p.2 := by
        funext ⟨t, x⟩; change deriv (deriv (gCut t)) x = _
        rw [hd2Cut t x, hG0 t x, ← iteratedDeriv_one (f := g t), ← iteratedDeriv_succ (n := 1) (f := g t),
          hGIter 1 (by norm_num) t, hGIter 2 (by norm_num) t]
      rw [hEq]
      exact (((hCutD2.comp continuous_snd).mul (hContGj 0 (by norm_num))).add
        ((continuous_const.mul (hCutD1.comp continuous_snd)).mul (hContGj 1 (by norm_num)))).add
        ((hCutCD.continuous.comp continuous_snd).mul (hContGj 2 (by norm_num)))
    · have hEq : Function.uncurry (fun t x => deriv (fun r => gCut r x) t) =
          fun p => spatialCutoff R_s hRs p.2 * Gt 1 p.1 p.2 := by
        funext ⟨t, x⟩; change deriv (fun r => gCut r x) t = _
        rw [hdTCut t x, ← iteratedDeriv_one (f := fun r => g r x), hGtIter 1 x]
      rw [hEq]; exact (hCutCD.continuous.comp continuous_snd).mul (hContGt 1)
    · have hEq : Function.uncurry (fun t x => deriv (deriv (fun r => gCut r x)) t) =
          fun p => spatialCutoff R_s hRs p.2 * Gt 2 p.1 p.2 := by
        funext ⟨t, x⟩; change deriv (deriv (fun r => gCut r x)) t = _
        rw [hdTTCut t x, ← iteratedDeriv_one (f := fun r => g r x),
          ← iteratedDeriv_succ (n := 1) (f := fun r => g r x), hGtIter 2 x]
      rw [hEq]; exact (hCutCD.continuous.comp continuous_snd).mul (hContGt 2)
  -- 4. Agreement on `|x| ≤ R_s`
  have hAgreeOn (t x : ℝ) (hx : |x| ≤ R_s) : gCut t x = g t x := by
    dsimp only [gCut]; rw [hCutOne x (by linarith), one_mul]
  have hAgreeEv (t x : ℝ) (hx : |x| ≤ R_s) : gCut t =ᶠ[𝓝 x] g t := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds (by linarith : |x| < R_s + 2)] with y hy
    dsimp only [gCut]; rw [hCutOne y hy.le, one_mul]
  have hD1Eq (t x : ℝ) (hx : |x| ≤ R_s) :
      deriv (gCut t) x = ∫ s : ℝ, symmMoll1D h hh (t - s) *
        ∫ y : ℝ, regHilbertKernel ε (x - y) ∂ν (clampUnitTime s) := by
    rw [(hAgreeEv t x hx).deriv_eq, ← iteratedDeriv_one, hGIter 1 (by norm_num) t]
    dsimp only [Gj]
    congr 1; funext s; congr 1
    rw [hPotIter 1 (by norm_num) s x]
    congr 1; funext y; rw [iteratedDeriv_one, deriv_regLogKernel hε]
  have hD2Eq (t x : ℝ) (hx : |x| ≤ R_s) :
      deriv (deriv (gCut t)) x = ∫ s : ℝ, symmMoll1D h hh (t - s) *
        ∫ z : ℝ, regHilbertDivDiff ε x x z ∂ν (clampUnitTime s) := by
    have hEv1 : deriv (gCut t) =ᶠ[𝓝 x] deriv (g t) := (hAgreeEv t x hx).deriv
    rw [hEv1.deriv_eq, ← iteratedDeriv_one (f := g t), ← iteratedDeriv_succ, hGIter 2 (by norm_num) t]
    dsimp only [Gj]
    congr 1; funext s; congr 1
    rw [hPotIter 2 (by norm_num) s x]
    congr 1; funext z
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv2_regLogKernel hε, regHilbertDivDiff_diag]
  have hDivEq (t x y : ℝ) (hx : |x| ≤ R_s) (hy : |y| ≤ R_s) :
      divDiffSpatial gCut t x y = ∫ s : ℝ, symmMoll1D h hh (t - s) *
        ∫ z : ℝ, regHilbertDivDiff ε x y z ∂ν (clampUnitTime s) := by
    unfold divDiffSpatial
    by_cases hxy : x = y
    · subst hxy; rw [if_pos rfl]; exact hD2Eq t x hx
    · rw [if_neg hxy, hD1Eq t x hx, hD1Eq t y hy]
      have hIntS (u : ℝ) : Integrable (fun s => symmMoll1D h hh (t - s) *
          ∫ z : ℝ, regHilbertKernel ε (u - z) ∂ν (clampUnitTime s)) volume := by
        have hEq : (fun s => symmMoll1D h hh (t - s) *
            ∫ z : ℝ, regHilbertKernel ε (u - z) ∂ν (clampUnitTime s)) =
            (Icc (t - h) (t + h)).indicator (fun s => symmMoll1D h hh (t - s) *
              ∫ z : ℝ, regHilbertKernel ε (u - z) ∂ν (clampUnitTime s)) := by
          funext s; by_cases hs : s ∈ Icc (t - h) (t + h)
          · rw [indicator_of_mem hs]
          · rw [indicator_of_notMem hs]
            have hOut : h ≤ |t - s| := by
              rw [mem_Icc, not_and_or, not_le, not_le] at hs
              rw [le_abs]; rcases hs with h1 | h2; left; linarith; right; linarith
            rw [hηSupp (t - s) hOut, zero_mul]
        rw [hEq]
        refine ContinuousOn.integrableOn_Icc ?_ |>.integrable_indicator measurableSet_Icc
        refine ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul ?_).continuousOn
        have hKernel : Continuous (fun p : ℝ × ℝ => regHilbertKernel ε (u - p.2)) :=
          continuous_regHilbert_comp hε (continuous_const.sub continuous_snd)
        exact continuous_integral_of_regularLimit hL hReg hKernel
      rw [← integral_sub (hIntS x) (hIntS y), ← integral_div]
      congr 1; funext s
      haveI : IsFiniteMeasure (ν (clampUnitTime s)) :=
        ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
      have hKInt (u : ℝ) : Integrable (fun z => regHilbertKernel ε (u - z)) (ν (clampUnitTime s)) := by
        refine (integrable_const (1 / (2 * ε))).mono'
          (continuous_regHilbert_comp hε (continuous_const.sub continuous_id)).aestronglyMeasurable
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs]; unfold regHilbertKernel
            rw [abs_div, abs_of_pos (by positivity : 0 < (u - z) ^ 2 + ε ^ 2),
              div_le_div_iff₀ (by positivity) (by positivity)]
            have hSq := sq_nonneg (|u - z| - ε)
            rw [sub_sq, sq_abs] at hSq; linarith only [hSq])
      rw [← mul_sub, mul_div_assoc, ← integral_sub (hKInt x) (hKInt y), ← integral_div]
      congr 2; funext z
      exact regHilbertDivDiff_eq_slope hε hxy
  have hDTEq (t x : ℝ) (hx : |x| ≤ R_s) :
      deriv (fun r => gCut r x) t = ∫ s : ℝ, deriv (symmMoll1D h hh) (t - s) * regLogPot ν ε s x := by
    have hEq : (fun r => gCut r x) = fun r => g r x := funext fun r => hAgreeOn r x hx
    rw [hEq, ← iteratedDeriv_one, hGtIter 1 x]
    dsimp only [Gt]; simp only [iteratedDeriv_one]
  exact ⟨hCutTest, hAgreeOn, hD1Eq, hDivEq, hDTEq⟩

set_option maxHeartbeats 16000000 in
/-- Key Step 1 for `matytsinDual_lower_bound`: testing `φ = ψ - gCut_{ε, h}` and letting `h → 0⁺`
yields the exact `ε`-regularized Matytsin variational inequality. -/
private theorem matytsinDual_epsStep {L A B_end R_end : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ} {ρ₀ ρ₁ : ℝ → ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    (hρ₀M : Measurable ρ₀) (hρ₁M : Measurable ρ₁)
    (hρ₀WD : ν unitTimeZero = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)))
    (hρ₁WD : ν unitTimeOne = volume.withDensity (fun x => ENNReal.ofReal (ρ₁ x)))
    (hρ₀Bnd : ∀ x, 0 ≤ ρ₀ x ∧ ρ₀ x ≤ B_end) (hρ₁Bnd : ∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ B_end)
    (hUpper : ∀ φ : ℝ → ℝ → ℝ, SmoothCompactTest φ → matytsinDualJ ν φ ≤ A)
    (ψ : ℝ → ℝ → ℝ) (hψ : SmoothCompactTest ψ)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    let ρ := regularLimitDensity ν
    benamouBrenierDual ν ψ +
      (∫ t in δ..(1 - δ), regTripleKernelInt ε (ρ t)) +
      regLogEnergy ε ρ₁ - regLogEnergy ε ρ₀ -
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y,
        divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))
          ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) ≤ A := by
  intro ρ
  let M : ℝ := L ^ (3 / 2 : ℝ)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  let R_s : ℝ := Classical.choose hReg.compactSupport
  have hRsPos : 0 < R_s := (Classical.choose_spec hReg.compactSupport).1
  have hSuppν : ∀ t : UnitTime, ν t (Icc (-R_s) R_s)ᶜ = 0 :=
    (Classical.choose_spec hReg.compactSupport).2
  obtain ⟨hρMeas, hρNN, ⟨R_ρ, hRρPos, hρSupp⟩, hρUnifBnd, hρWD⟩ := regularLimitDensity_props hL hReg
  have hFin (s : ℝ) : IsFiniteMeasure (ν (clampUnitTime s)) :=
    ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
  · -- Symmetric interaction bilinear form `B_ε(t, s) := ∫ x, regLogPot ν ε s x ∂ν_t`
    let Bε (t s : ℝ) : ℝ := ∫ x : ℝ, regLogPot ν ε s x ∂ν (clampUnitTime t)
    obtain ⟨_, _, hPotCont⟩ := regLogPot_spatial_derivs hL hReg hε
    have hPot0C : Continuous (Function.uncurry (regLogPot ν ε)) :=
      (hPotCont 0 (by norm_num)).congr fun p => by simp only [Function.uncurry, iteratedDeriv_zero]
    have hBεCont : Continuous (Function.uncurry Bε) := by
      -- `Bε t s = (1/2) ∬ log((x-y)²+ε²) dν_s(y) dν_t(x)`
      rw [continuous_iff_continuousAt]
      intro ⟨t₀, s₀⟩
      rw [Metric.continuousAt_iff]
      intro η hη
      let K : Set (ℝ × ℝ) := Icc (s₀ - 1) (s₀ + 1) ×ˢ Icc (-R_s) R_s
      have hUC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
        (hPotCont 0 (by norm_num)).continuousOn (s := K)
      rw [Metric.uniformContinuousOn_iff] at hUC
      obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := hUC (η / (2 * (M + 1))) (by positivity)
      have hSliceT : Continuous (fun t : ℝ => Bε t s₀) :=
        continuous_integral_of_regularLimit hL hReg
          ((hPotCont 0 (by norm_num)).comp (continuous_const.prodMk continuous_snd))
      obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hSliceT.continuousAt (x := t₀)) (η / 2) (half_pos hη)
      refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁Pos hδ₂Pos) zero_lt_one, fun ⟨t, s⟩ hts => ?_⟩
      have hDt : |t - t₀| < min (min δ₁ δ₂) 1 := (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hts)
      have hDs : |s - s₀| < min (min δ₁ δ₂) 1 := (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hts)
      have hDs1 : |s - s₀| < 1 := hDs.trans_le (min_le_right _ _)
      have hDsδ₁ : |s - s₀| < δ₁ := hDs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hDtδ₂ : dist t t₀ < δ₂ := by rw [Real.dist_eq]; exact hDt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      haveI := hFin t
      have hMemAE : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
      have hIntP (u : ℝ) : Integrable (regLogPot ν ε u) (ν (clampUnitTime t)) := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((hPotCont 0 (by norm_num)).comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
        refine (integrable_const (max C 0)).mono'
          ((hPotCont 0 (by norm_num)).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
        filter_upwards [hMemAE] with x hx; exact (hC x hx).trans (le_max_left _ 0)
      have hStep1 : |Bε t s - Bε t s₀| ≤ η / 2 := by
        dsimp only [Bε]
        rw [← integral_sub (hIntP s) (hIntP s₀)]
        have hAE : ∀ᵐ x ∂ν (clampUnitTime t), ‖regLogPot ν ε s x - regLogPot ν ε s₀ x‖ ≤ η / (2 * (M + 1)) := by
          filter_upwards [hMemAE] with x hx
          have h1 : (s, x) ∈ K := ⟨⟨by linarith [(abs_lt.mp hDs1).1], by linarith [(abs_lt.mp hDs1).2]⟩, hx⟩
          have h0 : (s₀, x) ∈ K := ⟨⟨by linarith, by linarith⟩, hx⟩
          have hD : dist (s, x) (s₀, x) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; rwa [Real.dist_eq]
          have hCl := hδ₁ _ h1 _ h0 hD
          rw [Real.dist_eq] at hCl; rw [Real.norm_eq_abs]; exact hCl.le
        calc |∫ x, (regLogPot ν ε s x - regLogPot ν ε s₀ x) ∂ν (clampUnitTime t)|
            = ‖∫ x, (regLogPot ν ε s x - regLogPot ν ε s₀ x) ∂ν (clampUnitTime t)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ x, ‖regLogPot ν ε s x - regLogPot ν ε s₀ x‖ ∂ν (clampUnitTime t) := norm_integral_le_integral_norm _
          _ ≤ ∫ _, (η / (2 * (M + 1))) ∂ν (clampUnitTime t) :=
              integral_mono_ae ((hIntP s).sub (hIntP s₀)).norm (integrable_const _) hAE
          _ = M * (η / (2 * (M + 1))) := by
              rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
          _ ≤ η / 2 := by
              have hFrac : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
              calc M * (η / (2 * (M + 1))) = (M / (M + 1)) * (η / 2) := by field_simp [(by linarith : M + 1 ≠ 0)]
                _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right hFrac (by positivity)
                _ = η / 2 := one_mul _
      have hStep2 : |Bε t s₀ - Bε t₀ s₀| < η / 2 := by simpa [Real.dist_eq] using hδ₂ hDtδ₂
      rw [Real.dist_eq]; dsimp only [Function.uncurry]; linarith only [abs_sub_le (Bε t s) (Bε t s₀) (Bε t₀ s₀), hStep1, hStep2]
    have hBεSymm (t s : ℝ) : Bε t s = Bε s t := by
      haveI := hFin t; haveI := hFin s
      have hIntProd : Integrable (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2))
          ((ν (clampUnitTime t)).prod (ν (clampUnitTime s))) := by
        have hContLog : Continuous (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2)) :=
          continuous_log_sq_add_eps_sq hε (continuous_fst.sub continuous_snd)
        obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          hContLog.continuousOn (s := Icc (-R_s) R_s ×ˢ Icc (-R_s) R_s)
        refine (integrable_const (max C 0)).mono' hContLog.aestronglyMeasurable ?_
        have hAE1 : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
        have hAE2 : ∀ᵐ y ∂ν (clampUnitTime s), y ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
        filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
          (hAE1.mono fun x hx => hAE2.mono fun y hy => ⟨hx, hy⟩)] with p hp
        exact (hC p hp).trans (le_max_left _ 0)
      dsimp only [Bε, regLogPot]
      rw [integral_const_mul, integral_const_mul, integral_integral_swap hIntProd]
      congr 1; congr 1; funext y; congr 1; funext x; congr 1; ring
    have hBεEnd0 : -(1 / 2 : ℝ) * Bε 0 0 = regLogEnergy ε ρ₀ := by
      have h0 : clampUnitTime 0 = unitTimeZero := clampUnitTime_of_le_zero le_rfl
      dsimp only [Bε, regLogPot, regLogEnergy]
      rw [h0, hρ₀WD, integral_const_mul]
      have hInner (x : ℝ) : (∫ y, Real.log ((x - y) ^ 2 + ε ^ 2) ∂volume.withDensity fun u => ENNReal.ofReal (ρ₀ u)) =
          ∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * ρ₀ y := by
        rw [integral_withDensity_eq_integral_toReal_smul hρ₀M.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        congr 1; funext y; rw [ENNReal.toReal_ofReal (hρ₀Bnd y).1, smul_eq_mul, mul_comm]
      simp_rw [hInner]
      rw [integral_withDensity_eq_integral_toReal_smul hρ₀M.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hPull : ∀ x : ℝ, (ENNReal.ofReal (ρ₀ x)).toReal • (∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * ρ₀ y) =
          ∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * ρ₀ x * ρ₀ y := fun x => by
        rw [ENNReal.toReal_ofReal (hρ₀Bnd x).1, smul_eq_mul, ← integral_const_mul]
        congr 1; funext y; ring
      simp_rw [hPull]; ring
    have hBεEnd1 : -(1 / 2 : ℝ) * Bε 1 1 = regLogEnergy ε ρ₁ := by
      have h1 : clampUnitTime 1 = unitTimeOne := clampUnitTime_of_one_le le_rfl
      dsimp only [Bε, regLogPot, regLogEnergy]
      rw [h1, hρ₁WD, integral_const_mul]
      have hInner (x : ℝ) : (∫ y, Real.log ((x - y) ^ 2 + ε ^ 2) ∂volume.withDensity fun u => ENNReal.ofReal (ρ₁ u)) =
          ∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * ρ₁ y := by
        rw [integral_withDensity_eq_integral_toReal_smul hρ₁M.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        congr 1; funext y; rw [ENNReal.toReal_ofReal (hρ₁Bnd y).1, smul_eq_mul, mul_comm]
      simp_rw [hInner]
      rw [integral_withDensity_eq_integral_toReal_smul hρ₁M.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hPull : ∀ x : ℝ, (ENNReal.ofReal (ρ₁ x)).toReal • (∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * ρ₁ y) =
          ∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * ρ₁ x * ρ₁ y := fun x => by
        rw [ENNReal.toReal_ofReal (hρ₁Bnd x).1, smul_eq_mul, ← integral_const_mul]
        congr 1; funext y; ring
      simp_rw [hPull]; ring
    -- Limit as `h = 1 / (m + 4) → 0⁺` of `matytsinDualJ ν (ψ - gCut_{ε, h})`!
    let hSeq (m : ℕ) : ℝ := 1 / ((m : ℝ) + 4)
    have hhSeqPos (m : ℕ) : 0 < hSeq m := by dsimp only [hSeq]; positivity
    have hhSeqLt (m : ℕ) : hSeq m < 1 / 2 := by
      dsimp only [hSeq]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) m]
    let gCutM (m : ℕ) (t x : ℝ) : ℝ :=
      spatialCutoff R_s hRsPos x * mollRegLogPot ν ε (hSeq m) (hhSeqPos m) t x
    have hBoundM (m : ℕ) : matytsinDualJ ν (fun t x => ψ t x - gCutM m t x) ≤ A :=
      hUpper _ (hψ.sub (mollRegLogPot_cut_props hL hReg hε (hhSeqPos m)).1)
    -- Compute the limit of `matytsinDualJ ν (ψ - gCutM m)` as `m → ∞`!
    -- Exact limiting expression:
    let Hε (t x : ℝ) : ℝ := ∫ y : ℝ, regHilbertKernel ε (x - y) ∂ν (clampUnitTime t)
    let Dε (t x y : ℝ) : ℝ := ∫ z : ℝ, regHilbertDivDiff ε x y z ∂ν (clampUnitTime t)
    let L_lim : ℝ :=
      benamouBrenierDual ν ψ +
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
        ((∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
         (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t)))) +
      regLogEnergy ε ρ₁ - regLogEnergy ε ρ₀ -
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y,
        divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))
          ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))
    -- Show `Tendsto (fun m => matytsinDualJ ν (ψ - gCutM m)) atTop (𝓝 L_lim)`!
    -- Continuity of `Hε` and `Dε` (needed both inside `hTendLim` and in `hDrop`)
    have hHεCont : Continuous (Function.uncurry Hε) := by
      have hEq : Function.uncurry Hε = Function.uncurry (fun s x => iteratedDeriv 1 (regLogPot ν ε s) x) := by
        funext ⟨s, x⟩; change Hε s x = iteratedDeriv 1 (regLogPot ν ε s) x
        rw [(regLogPot_spatial_derivs hL hReg hε).2.1 1 (by norm_num) s x]
        dsimp only [Hε]; congr 1; funext y; rw [iteratedDeriv_one, deriv_regLogKernel hε]
      rw [hEq]; exact hPotCont 1 (by norm_num)
    have hDεCont : Continuous (fun p : ℝ × (ℝ × ℝ) => Dε p.1 p.2.1 p.2.2) := by
      rw [continuous_iff_continuousAt]
      intro ⟨t₀, x₀, y₀⟩
      rw [Metric.continuousAt_iff]
      intro η hη
      let Kbox : Set ((ℝ × ℝ) × ℝ) := (Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (y₀ - 1) (y₀ + 1)) ×ˢ Icc (-R_s) R_s
      have hKddC2 : Continuous (fun q : (ℝ × ℝ) × ℝ => regHilbertDivDiff ε q.1.1 q.1.2 q.2) :=
        continuous_regHilbertDivDiff_comp hε (continuous_fst.comp continuous_fst)
          (continuous_snd.comp continuous_fst) continuous_snd
      have hUC := (isCompact_Icc.prod isCompact_Icc |>.prod isCompact_Icc).uniformContinuousOn_of_continuous
        hKddC2.continuousOn (s := Kbox)
      rw [Metric.uniformContinuousOn_iff] at hUC
      obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := hUC (η / (2 * (M + 1))) (by positivity)
      have hSl : Continuous (fun t => Dε t x₀ y₀) :=
        continuous_integral_of_regularLimit hL hReg
          (hKddC2.comp ((continuous_const (y := (x₀, y₀))).prodMk continuous_snd))
      obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hSl.continuousAt (x := t₀)) (η / 2) (half_pos hη)
      refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁Pos hδ₂Pos) zero_lt_one, fun ⟨t, x, y⟩ htxy => ?_⟩
      have hD : max |t - t₀| (max |x - x₀| |y - y₀|) < min (min δ₁ δ₂) 1 := by
        simpa only [Prod.dist_eq, Real.dist_eq] using htxy
      have hDt : |t - t₀| < min (min δ₁ δ₂) 1 := (le_max_left _ _).trans_lt hD
      have hDxy : max |x - x₀| |y - y₀| < min (min δ₁ δ₂) 1 := (le_max_right _ _).trans_lt hD
      have hDx1 : |x - x₀| < 1 := ((le_max_left _ _).trans_lt hDxy).trans_le (min_le_right _ _)
      have hDy1 : |y - y₀| < 1 := ((le_max_right _ _).trans_lt hDxy).trans_le (min_le_right _ _)
      have hDxyδ₁ : max |x - x₀| |y - y₀| < δ₁ := hDxy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hDtδ₂ : dist t t₀ < δ₂ := by rw [Real.dist_eq]; exact hDt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      haveI := hFin t
      have hMemAE : ∀ᵐ z ∂ν (clampUnitTime t), z ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
      have hIntDD (u v : ℝ) : Integrable (fun z => regHilbertDivDiff ε u v z) (ν (clampUnitTime t)) := by
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hKddC2.comp ((continuous_const (y := (u, v))).prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
        refine (integrable_const (max B 0)).mono'
          (hKddC2.comp ((continuous_const (y := (u, v))).prodMk continuous_id)).aestronglyMeasurable ?_
        filter_upwards [hMemAE] with z hz; exact (hB z hz).trans (le_max_left _ 0)
      have hStep1 : |Dε t x y - Dε t x₀ y₀| ≤ η / 2 := by
        dsimp only [Dε]; rw [← integral_sub (hIntDD x y) (hIntDD x₀ y₀)]
        have hAE : ∀ᵐ z ∂ν (clampUnitTime t), ‖regHilbertDivDiff ε x y z - regHilbertDivDiff ε x₀ y₀ z‖ ≤ η / (2 * (M + 1)) := by
          filter_upwards [hMemAE] with z hz
          have h1 : ((x, y), z) ∈ Kbox :=
            ⟨⟨⟨by linarith [(abs_lt.mp hDx1).1], by linarith [(abs_lt.mp hDx1).2]⟩,
              ⟨by linarith [(abs_lt.mp hDy1).1], by linarith [(abs_lt.mp hDy1).2]⟩⟩, hz⟩
          have h0 : ((x₀, y₀), z) ∈ Kbox := ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hz⟩
          have hD : dist ((x, y), z) ((x₀, y₀), z) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            exact hDxyδ₁
          have hCl := hδ₁ _ h1 _ h0 hD; rw [Real.dist_eq] at hCl; rw [Real.norm_eq_abs]; exact hCl.le
        calc |∫ z, (regHilbertDivDiff ε x y z - regHilbertDivDiff ε x₀ y₀ z) ∂ν (clampUnitTime t)|
            = ‖∫ z, (regHilbertDivDiff ε x y z - regHilbertDivDiff ε x₀ y₀ z) ∂ν (clampUnitTime t)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ z, ‖regHilbertDivDiff ε x y z - regHilbertDivDiff ε x₀ y₀ z‖ ∂ν (clampUnitTime t) := norm_integral_le_integral_norm _
          _ ≤ ∫ _, (η / (2 * (M + 1))) ∂ν (clampUnitTime t) :=
              integral_mono_ae ((hIntDD x y).sub (hIntDD x₀ y₀)).norm (integrable_const _) hAE
          _ = M * (η / (2 * (M + 1))) := by
              rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
          _ ≤ η / 2 := by
              have hFrac : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
              calc M * (η / (2 * (M + 1))) = (M / (M + 1)) * (η / 2) := by field_simp [(by linarith : M + 1 ≠ 0)]
                _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right hFrac (by positivity)
                _ = η / 2 := one_mul _
      have hStep2 : |Dε t x₀ y₀ - Dε t₀ x₀ y₀| < η / 2 := by simpa [Real.dist_eq] using hδ₂ hDtδ₂
      rw [Real.dist_eq]; linarith only [abs_sub_le (Dε t x y) (Dε t x₀ y₀) (Dε t₀ x₀ y₀), hStep1, hStep2]
    have hTendLim : Tendsto (fun m => matytsinDualJ ν (fun t x => ψ t x - gCutM m t x)) atTop (𝓝 L_lim) := by
      -- For each `m`, simplify `matytsinDualJ ν (ψ - gCutM m)` into 6 pieces
      have hSplitM (m : ℕ) :
          matytsinDualJ ν (fun t x => ψ t x - gCutM m t x) =
            benamouBrenierDual ν ψ -
            (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (1 - s) * Bε 1 s) +
            (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (0 - s) * Bε 0 s) +
            (∫ t in (0 : ℝ)..1, ∫ s : ℝ, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) +
            (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
              (∫ x, ∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
              (∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t))) +
            (∫ t in (0 : ℝ)..1,
              (∫ x, deriv (ψ t) x * deriv (gCutM m t) x ∂ν (clampUnitTime t)) -
              (1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))) := by
        obtain ⟨hgTest, hgOn, hgD1, hgDiv, hgDT⟩ := mollRegLogPot_cut_props hL hReg hε (hhSeqPos m)
        obtain ⟨hηCD, _, _, hηSupp, _, _, _⟩ := symmMoll1D_props (hhSeqPos m)
        -- Fubini helper for boundary & time-deriv terms: `∫ x, gCutM m t x ∂ν_t = ∫ s, η(t-s) Bε t s`
        have hFubG (t : ℝ) : (∫ x, gCutM m t x ∂ν (clampUnitTime t)) =
            ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Bε t s := by
          haveI := hFin t
          have hMemAE : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
          have hEq1 : (∫ x, gCutM m t x ∂ν (clampUnitTime t)) =
              ∫ x, (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * regLogPot ν ε s x) ∂ν (clampUnitTime t) :=
            integral_congr_ae (hMemAE.mono fun x hx => by
              dsimp only [gCutM]; exact hgOn t x (abs_le.mpr hx))
          rw [hEq1]
          have hIntP : Integrable (fun p : ℝ × ℝ => symmMoll1D (hSeq m) (hhSeqPos m) (t - p.2) * regLogPot ν ε p.2 p.1)
              ((ν (clampUnitTime t)).prod volume) := by
            let Sbox : Set ℝ := Icc (t - hSeq m) (t + hSeq m)
            obtain ⟨Bη, hBη⟩ := isCompact_Icc.exists_bound_of_continuousOn hηCD.continuous.continuousOn (s := Icc (-hSeq m) (hSeq m))
            obtain ⟨Bp, hBp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
              hPot0C.continuousOn (s := Sbox ×ˢ Icc (-R_s) R_s)
            have hDom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * Sbox.indicator (fun _ => max Bη 0 * max Bp 0) p.2)
                ((ν (clampUnitTime t)).prod volume) :=
              (integrable_const (1 : ℝ)).mul_prod
                ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
            refine hDom.mono'
              (((hηCD.continuous.comp (continuous_const.sub continuous_snd)).mul
                (hPot0C.comp (continuous_snd.prodMk continuous_fst)))).aestronglyMeasurable ?_
            have hProdAE : ∀ᵐ p : ℝ × ℝ ∂(ν (clampUnitTime t)).prod volume, p.1 ∈ Icc (-R_s) R_s :=
              (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
                (hMemAE.mono fun _ hx => ae_of_all _ fun _ => hx)
            filter_upwards [hProdAE] with ⟨x, s⟩ hx
            rw [one_mul, Real.norm_eq_abs, abs_mul]
            by_cases hs : s ∈ Sbox
            · rw [indicator_of_mem hs]
              have h1 := (hBη (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans (le_max_left _ 0)
              have h2 := (hBp (s, x) ⟨hs, hx⟩).trans (le_max_left _ 0)
              rw [Real.norm_eq_abs] at h1 h2
              exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
            · rw [indicator_of_notMem hs]
              have hOut : hSeq m ≤ |t - s| := by
                rw [mem_Icc, not_and_or, not_le, not_le] at hs
                rw [le_abs]; rcases hs with h1 | h2; left; linarith; right; linarith
              rw [hηSupp (t - s) hOut, abs_zero, zero_mul]
          rw [integral_integral_swap hIntP]
          congr 1; funext s; rw [integral_const_mul]
        have hFubDT (t : ℝ) : (∫ x, deriv (fun r => gCutM m r x) t ∂ν (clampUnitTime t)) =
            ∫ s : ℝ, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s := by
          haveI := hFin t
          have hMemAE : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
          have hEq1 : (∫ x, deriv (fun r => gCutM m r x) t ∂ν (clampUnitTime t)) =
              ∫ x, (∫ s : ℝ, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * regLogPot ν ε s x) ∂ν (clampUnitTime t) :=
            integral_congr_ae (hMemAE.mono fun x hx => by
              dsimp only [gCutM]; exact hgDT t x (abs_le.mpr hx))
          rw [hEq1]
          have hη'C : Continuous (deriv (symmMoll1D (hSeq m) (hhSeqPos m))) :=
            (contDiff_iteratedDeriv_top hηCD 1).continuous.congr fun v => by simp only [iteratedDeriv_one]
          have hSuppD (w : ℝ) (hw : hSeq m < |w|) : deriv (symmMoll1D (hSeq m) (hhSeqPos m)) w = 0 := by
            have hEv : symmMoll1D (hSeq m) (hhSeqPos m) =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
              filter_upwards [(isOpen_lt (continuous_const (y := hSeq m)) continuous_abs).mem_nhds hw] with v hv
              exact hηSupp v hv.le
            rw [hEv.deriv_eq, deriv_const]
          have hIntP : Integrable (fun p : ℝ × ℝ =>
              deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - p.2) * regLogPot ν ε p.2 p.1)
              ((ν (clampUnitTime t)).prod volume) := by
            let Sbox : Set ℝ := Icc (t - hSeq m) (t + hSeq m)
            obtain ⟨Bη, hBη⟩ := isCompact_Icc.exists_bound_of_continuousOn hη'C.continuousOn (s := Icc (-hSeq m) (hSeq m))
            obtain ⟨Bp, hBp⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
              hPot0C.continuousOn (s := Sbox ×ˢ Icc (-R_s) R_s)
            have hDom : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * Sbox.indicator (fun _ => max Bη 0 * max Bp 0) p.2)
                ((ν (clampUnitTime t)).prod volume) :=
              (integrable_const (1 : ℝ)).mul_prod
                ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
            refine hDom.mono'
              ((hη'C.comp (continuous_const.sub continuous_snd)).mul
                (hPot0C.comp (continuous_snd.prodMk continuous_fst))).aestronglyMeasurable ?_
            have hProdAE : ∀ᵐ p : ℝ × ℝ ∂(ν (clampUnitTime t)).prod volume, p.1 ∈ Icc (-R_s) R_s :=
              (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)).mpr
                (hMemAE.mono fun _ hx => ae_of_all _ fun _ => hx)
            filter_upwards [hProdAE] with ⟨x, s⟩ hx
            rw [one_mul, Real.norm_eq_abs, abs_mul]
            by_cases hs : s ∈ Sbox
            · rw [indicator_of_mem hs]
              have h1 := (hBη (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans (le_max_left _ 0)
              have h2 := (hBp (s, x) ⟨hs, hx⟩).trans (le_max_left _ 0)
              rw [Real.norm_eq_abs] at h1 h2
              exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
            · rw [indicator_of_notMem hs]
              have hOut : hSeq m < |t - s| := by
                rw [mem_Icc, not_and_or, not_le, not_le] at hs
                rw [lt_abs]; rcases hs with h1 | h2; left; linarith; right; linarith
              rw [hSuppD (t - s) hOut, abs_zero, zero_mul]
          rw [integral_integral_swap hIntP]
          congr 1; funext s; rw [integral_const_mul]
        -- Expand `matytsinDualJ ν (ψ - gCutM m)` cleanly using linearity of integrals!
        have hIntCont (F : ℝ → ℝ → ℝ) (hFC : Continuous (Function.uncurry F)) (t : ℝ) :
            Integrable (F t) (ν (clampUnitTime t)) := by
          haveI := hFin t
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (hFC.comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
          refine (integrable_const (max C 0)).mono' (hFC.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
          have hMem : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
          filter_upwards [hMem] with x hx; exact (hC x hx).trans (le_max_left _ 0)
        have hIntCont2 (F : ℝ → ℝ → ℝ → ℝ) (hFC : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) (t x : ℝ) :
            Integrable (F t x) (ν (clampUnitTime t)) := by
          haveI := hFin t
          obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (hFC.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn (s := Icc (-R_s) R_s)
          refine (integrable_const (max C 0)).mono'
            (hFC.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable ?_
          have hMem : ∀ᵐ y ∂ν (clampUnitTime t), y ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
          filter_upwards [hMem] with y hy; exact (hC y hy).trans (le_max_left _ 0)
        have hD1Sub (t x : ℝ) : deriv (fun y => ψ t y - gCutM m t y) x = deriv (ψ t) x - deriv (gCutM m t) x :=
          deriv_sub ((hψ.hSpaceCD t).differentiable (by norm_num) x) ((hgTest.hSpaceCD t).differentiable (by norm_num) x)
        have hD2Sub (t x : ℝ) : deriv (deriv (fun y => ψ t y - gCutM m t y)) x =
            deriv (deriv (ψ t)) x - deriv (deriv (gCutM m t)) x := by
          have hEq : deriv (fun y => ψ t y - gCutM m t y) = fun y => deriv (ψ t) y - deriv (gCutM m t) y :=
            funext fun y => hD1Sub t y
          rw [hEq]
          exact deriv_sub
            ((contDiffOn_univ.mp ((hψ.hSpaceCD t).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))).differentiable (by norm_num) x)
            ((contDiffOn_univ.mp ((hgTest.hSpaceCD t).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4))).differentiable (by norm_num) x)
        have hDivSub (t x y : ℝ) : divDiffSpatial (fun s z => ψ s z - gCutM m s z) t x y =
            divDiffSpatial ψ t x y - divDiffSpatial (gCutM m) t x y := by
          unfold divDiffSpatial
          by_cases hxy : x = y
          · rw [if_pos hxy, if_pos hxy, if_pos hxy, hD2Sub]
          · rw [if_neg hxy, if_neg hxy, if_neg hxy, hD1Sub, hD1Sub]; ring
        have hDTSub (t x : ℝ) : deriv (fun s => ψ s x - gCutM m s x) t =
            deriv (fun s => ψ s x) t - deriv (fun s => gCutM m s x) t :=
          deriv_sub ((hψ.hTimeCD x).differentiable (by norm_num) t) ((hgTest.hTimeCD x).differentiable (by norm_num) t)
        have hEnd1 : (∫ x, (ψ 1 x - gCutM m 1 x) ∂ν unitTimeOne) =
            (∫ x, ψ 1 x ∂ν unitTimeOne) - (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (1 - s) * Bε 1 s) := by
          have hC1 : clampUnitTime 1 = unitTimeOne := clampUnitTime_of_one_le le_rfl
          rw [← hC1, integral_sub (hIntCont ψ hψ.hCont0 1) (hIntCont (gCutM m) hgTest.hCont0 1), hFubG 1]
        have hEnd0 : (∫ x, (ψ 0 x - gCutM m 0 x) ∂ν unitTimeZero) =
            (∫ x, ψ 0 x ∂ν unitTimeZero) - (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (0 - s) * Bε 0 s) := by
          have hC0 : clampUnitTime 0 = unitTimeZero := clampUnitTime_of_le_zero le_rfl
          rw [← hC0, integral_sub (hIntCont ψ hψ.hCont0 0) (hIntCont (gCutM m) hgTest.hCont0 0), hFubG 0]
        have hTInt : (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x - gCutM m s x) t ∂ν (clampUnitTime t)) =
            (∫ t in (0 : ℝ)..1, ∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) -
            (∫ t in (0 : ℝ)..1, ∫ s : ℝ, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) := by
          have hEqT : ∀ t, (∫ x, deriv (fun s => ψ s x - gCutM m s x) t ∂ν (clampUnitTime t)) =
              (∫ x, deriv (fun s => ψ s x) t ∂ν (clampUnitTime t)) -
              (∫ x, deriv (fun s => gCutM m s x) t ∂ν (clampUnitTime t)) := fun t => by
            simp_rw [hDTSub t]
            exact integral_sub (hIntCont _ hψ.hContT t) (hIntCont _ hgTest.hContT t)
          simp_rw [hEqT]
          rw [intervalIntegral.integral_sub
            ((continuous_integral_of_regularLimit hL hReg hψ.hContT).intervalIntegrable 0 1)
            ((continuous_integral_of_regularLimit hL hReg hgTest.hContT).intervalIntegrable 0 1)]
          congr 1; exact intervalIntegral.integral_congr fun t _ => hFubDT t
        have hDInt : (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial (fun s z => ψ s z - gCutM m s z) t x y
              ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) =
            (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
            (∫ t in (0 : ℝ)..1, ∫ x, ∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) := by
          have hEqD : ∀ t, (∫ x, ∫ y, divDiffSpatial (fun s z => ψ s z - gCutM m s z) t x y
              ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) =
              (∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
              (∫ x, ∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) := fun t => by
            have hIn (x : ℝ) : (∫ y, divDiffSpatial (fun s z => ψ s z - gCutM m s z) t x y ∂ν (clampUnitTime t)) =
                (∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t)) -
                (∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t)) := by
              simp_rw [hDivSub t x]
              exact integral_sub (hIntCont2 (divDiffSpatial ψ) hψ.continuous_divDiffSpatial t x)
                (hIntCont2 (divDiffSpatial (gCutM m)) hgTest.continuous_divDiffSpatial t x)
            simp_rw [hIn]
            -- Outer integrability by boundedness on `[-R_s, R_s]`
            have hOutInt (F : ℝ → ℝ → ℝ → ℝ) (hFC : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
                Integrable (fun x => ∫ y, F t x y ∂ν (clampUnitTime t)) (ν (clampUnitTime t)) := by
              haveI := hFin t
              have hMemAE : ∀ᵐ y ∂ν (clampUnitTime t), y ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
              have hContX : Continuous (fun x => ∫ y, F t x y ∂ν (clampUnitTime t)) := by
                rw [continuous_iff_continuousAt]
                intro x₀
                obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
                  (hFC.comp (continuous_const.prodMk continuous_id)).continuousOn
                  (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (-R_s) R_s)
                refine continuousAt_of_dominated (F := fun x y => F t x y) (bound := fun _ => max C 0)
                  (Eventually.of_forall fun x => (hFC.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
                  ?_ (integrable_const _) (ae_of_all _ fun y =>
                    (hFC.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousAt)
                filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
                have hDx : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
                filter_upwards [hMemAE] with y hy
                exact (hC (x, y) ⟨⟨by linarith [(abs_lt.mp hDx).1], by linarith [(abs_lt.mp hDx).2]⟩, hy⟩).trans (le_max_left _ 0)
              obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hContX.continuousOn (s := Icc (-R_s) R_s)
              refine (integrable_const (max C 0)).mono' hContX.aestronglyMeasurable ?_
              filter_upwards [hMemAE] with x hx; exact (hC x hx).trans (le_max_left _ 0)
            exact integral_sub (hOutInt _ hψ.continuous_divDiffSpatial) (hOutInt _ hgTest.continuous_divDiffSpatial)
          simp_rw [hEqD]
          exact intervalIntegral.integral_sub
            ((continuous_double_integral_of_regularLimit hL hReg hψ.continuous_divDiffSpatial).intervalIntegrable 0 1)
            ((continuous_double_integral_of_regularLimit hL hReg hgTest.continuous_divDiffSpatial).intervalIntegrable 0 1)
        have hψSqC := continuous_uncurry_pow hψ.hCont1 2
        have hgSqC := continuous_uncurry_pow hgTest.hCont1 2
        have hSqInt : (∫ t in (0 : ℝ)..1, ∫ x, (deriv (fun y => ψ t y - gCutM m t y) x) ^ 2 ∂ν (clampUnitTime t)) =
            (∫ t in (0 : ℝ)..1, ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t)) -
            2 * (∫ t in (0 : ℝ)..1, ∫ x, deriv (ψ t) x * deriv (gCutM m t) x ∂ν (clampUnitTime t)) +
            (∫ t in (0 : ℝ)..1, ∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t)) := by
          have hEqSq (t : ℝ) : (∫ x, (deriv (fun y => ψ t y - gCutM m t y) x) ^ 2 ∂ν (clampUnitTime t)) =
              (∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t)) -
              2 * (∫ x, deriv (ψ t) x * deriv (gCutM m t) x ∂ν (clampUnitTime t)) +
              (∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t)) := by
            have hPt : ∀ x, (deriv (fun y => ψ t y - gCutM m t y) x) ^ 2 =
                ((deriv (ψ t) x) ^ 2 - 2 * (deriv (ψ t) x * deriv (gCutM m t) x)) + (deriv (gCutM m t) x) ^ 2 :=
              fun x => by rw [hD1Sub t x]; ring
            simp_rw [hPt]
            have hI1 := hIntCont (fun s x => (deriv (ψ s) x) ^ 2) hψSqC t
            have hI2 := hIntCont (fun s x => deriv (ψ s) x * deriv (gCutM m s) x) (hψ.hCont1.mul hgTest.hCont1) t
            have hI3 := hIntCont (fun s x => (deriv (gCutM m s) x) ^ 2) hgSqC t
            have hI12 : Integrable (fun x => (deriv (ψ t) x) ^ 2 - 2 * (deriv (ψ t) x * deriv (gCutM m t) x))
                (ν (clampUnitTime t)) := hI1.sub (hI2.const_mul 2)
            rw [integral_add hI12 hI3, integral_sub hI1 (hI2.const_mul 2), integral_const_mul]
          simp_rw [hEqSq]
          have hC1 : Continuous (fun t => ∫ x, (deriv (ψ t) x) ^ 2 ∂ν (clampUnitTime t)) :=
            continuous_integral_of_regularLimit hL hReg (F := fun t x => (deriv (ψ t) x) ^ 2) hψSqC
          have hC2 : Continuous (fun t => ∫ x, deriv (ψ t) x * deriv (gCutM m t) x ∂ν (clampUnitTime t)) :=
            continuous_integral_of_regularLimit hL hReg (F := fun t x => deriv (ψ t) x * deriv (gCutM m t) x) (hψ.hCont1.mul hgTest.hCont1)
          have hC3 : Continuous (fun t => ∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t)) :=
            continuous_integral_of_regularLimit hL hReg (F := fun t x => (deriv (gCutM m t) x) ^ 2) hgSqC
          erw [intervalIntegral.integral_add ((hC1.sub (hC2.const_mul (2 : ℝ))).intervalIntegrable (μ := volume) 0 1)
                (hC3.intervalIntegrable (μ := volume) 0 1),
            intervalIntegral.integral_sub (hC1.intervalIntegrable 0 1) ((hC2.const_mul (2 : ℝ)).intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul]
        unfold matytsinDualJ benamouBrenierDual
        rw [hEnd1, hEnd0, hTInt, hDInt, hSqInt]
        have hC_D2 := continuous_double_integral_of_regularLimit hL hReg hgTest.continuous_divDiffSpatial
        have hC_g2 := continuous_integral_of_regularLimit hL hReg (F := fun t x => (deriv (gCutM m t) x) ^ 2) hgSqC
        have hC_pg := continuous_integral_of_regularLimit hL hReg (F := fun t x => deriv (ψ t) x * deriv (gCutM m t) x) (hψ.hCont1.mul hgTest.hCont1)
        have hC_Dp := continuous_double_integral_of_regularLimit hL hReg hψ.continuous_divDiffSpatial
        rw [intervalIntegral.integral_sub (hC_D2.intervalIntegrable 0 1) (hC_g2.intervalIntegrable 0 1),
          intervalIntegral.integral_sub (hC_pg.intervalIntegrable 0 1) ((hC_Dp.const_mul (1 / 2 : ℝ)).intervalIntegrable 0 1),
          intervalIntegral.integral_const_mul]
        ring
      -- Helper: 1D mollification convergence `∫ s, η_{h_m}(t₀ - s) F s → F t₀` for continuous `F`
      have hMoll1DLim (F : ℝ → ℝ) (hFC : Continuous F) (t₀ : ℝ) :
          Tendsto (fun m => ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * F s) atTop (𝓝 (F t₀)) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        obtain ⟨r, hrPos, hr⟩ := Metric.continuousAt_iff.mp (hFC.continuousAt (x := t₀)) (η / 2) (half_pos hη)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
        filter_upwards [eventually_ge_atTop N] with m hm
        have hhLt : hSeq m < r := by
          dsimp only [hSeq]
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 4)]
          have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have h1 := (div_lt_iff₀ hrPos).mp (hN.trans_le hmN)
          linarith
        obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props (hhSeqPos m)
        have hShift1 : (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s)) = 1 := by
          have h1 := integral_sub_left_eq_self (symmMoll1D (hSeq m) (hhSeqPos m)) volume t₀
          rwa [hηInt1] at h1
        have hIntEta : Integrable (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s)) volume :=
          (integrable_of_continuous_supp (hhSeqPos m).le hηCD.continuous
            (fun u hu => hηSupp u hu.le)).comp_sub_left t₀
        have hIntProd : Integrable (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * F s) volume := by
          have hEq : (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * F s) =
              (Icc (t₀ - hSeq m) (t₀ + hSeq m)).indicator (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * F s) := by
            funext s; by_cases hs : s ∈ Icc (t₀ - hSeq m) (t₀ + hSeq m)
            · rw [indicator_of_mem hs]
            · rw [indicator_of_notMem hs]
              have hOut : hSeq m ≤ |t₀ - s| := by
                rw [mem_Icc, not_and_or, not_le, not_le] at hs
                rw [le_abs]; rcases hs with h1 | h2; left; linarith; right; linarith
              rw [hηSupp (t₀ - s) hOut, zero_mul]
          rw [hEq]
          exact ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul hFC).continuousOn.integrableOn_Icc.integrable_indicator
            measurableSet_Icc
        have hDiff : (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * F s) - F t₀ =
            ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * (F s - F t₀) := by
          have hConst : F t₀ = ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * F t₀ := by
            rw [integral_mul_const, hShift1, one_mul]
          conv_lhs => rw [hConst]
          rw [← integral_sub hIntProd (hIntEta.mul_const (F t₀))]
          congr 1; funext s; ring
        have hIntSub : Integrable (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * (F s - F t₀)) volume := by
          have hEq : (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * (F s - F t₀)) =
              fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * F s -
                symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * F t₀ := funext fun s => by ring
          rw [hEq]; exact hIntProd.sub (hIntEta.mul_const _)
        rw [Real.dist_eq, hDiff]
        calc |∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * (F s - F t₀)|
            ≤ ∫ s : ℝ, |symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * (F s - F t₀)| := by
              exact abs_integral_le_integral_abs' _
          _ ≤ ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t₀ - s) * (η / 2) := by
              refine integral_mono hIntSub.abs (hIntEta.mul_const (η / 2)) fun s => ?_
              rw [abs_mul, abs_of_nonneg (hηNN (t₀ - s))]
              by_cases hs : |t₀ - s| < hSeq m
              · have hDist : dist s t₀ < r := by
                  rw [Real.dist_eq, abs_sub_comm]; exact hs.trans hhLt
                have hCl := hr hDist
                rw [Real.dist_eq] at hCl
                exact mul_le_mul_of_nonneg_left hCl.le (hηNN _)
              · rw [hηSupp (t₀ - s) (le_of_not_gt hs), zero_mul, zero_mul]
          _ = η / 2 := by rw [integral_mul_const, hShift1, one_mul]
          _ < η := half_lt_self hη
      -- Limit 1: boundary terms `Bε 1` and `Bε 0`
      have hLimEnd1 : Tendsto (fun m => ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (1 - s) * Bε 1 s)
          atTop (𝓝 (Bε 1 1)) :=
        hMoll1DLim (fun s => Bε 1 s) (hBεCont.comp (continuous_const.prodMk continuous_id)) 1
      have hLimEnd0 : Tendsto (fun m => ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (0 - s) * Bε 0 s)
          atTop (𝓝 (Bε 0 0)) :=
        hMoll1DLim (fun s => Bε 0 s) (hBεCont.comp (continuous_const.prodMk continuous_id)) 0
      -- Limit 2: time-derivative term `∫₀¹ ∫_ℝ η'_{h_m}(t - s) Bε t s → (1/2) Bε 1 1 - (1/2) Bε 0 0`!
      have hLimTimeD : Tendsto (fun m => ∫ t in (0 : ℝ)..1, ∫ s : ℝ,
            deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s)
          atTop (𝓝 ((1 / 2 : ℝ) * Bε 1 1 - (1 / 2 : ℝ) * Bε 0 0)) := by
        -- For every `m`, split `∫_ℝ ds` into `[-h_m, 0]`, `[0, 1]`, and `[1, 1 + h_m]`!
        have hExactM (m : ℕ) :
            (∫ t in (0 : ℝ)..1, ∫ s : ℝ, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) =
              (∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * Bε (1 - t) 1) -
              (∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * Bε t 0) := by
          obtain ⟨hηCD, hηNN, _, hηSupp, hηEven, hηOddD, _⟩ := symmMoll1D_props (hhSeqPos m)
          have hη'C : Continuous (deriv (symmMoll1D (hSeq m) (hhSeqPos m))) :=
            (contDiff_iteratedDeriv_top hηCD 1).continuous.congr fun v => by simp
          have hSuppD (w : ℝ) (hw : hSeq m < |w|) : deriv (symmMoll1D (hSeq m) (hhSeqPos m)) w = 0 := by
            have hEv : symmMoll1D (hSeq m) (hhSeqPos m) =ᶠ[𝓝 w] (fun _ => (0 : ℝ)) := by
              filter_upwards [(isOpen_lt (continuous_const (y := hSeq m)) continuous_abs).mem_nhds hw] with v hv
              exact hηSupp v hv.le
            rw [hEv.deriv_eq, deriv_const]
          have hSplitS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
              (∫ s : ℝ, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) =
                (∫ s in (0 : ℝ)..1, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) +
                symmMoll1D (hSeq m) (hhSeqPos m) (t - 1) * Bε t 1 -
                symmMoll1D (hSeq m) (hhSeqPos m) t * Bε t 0 := by
            have hEqBox : (∫ s : ℝ, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) =
                ∫ s in (-hSeq m)..(1 + hSeq m), deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s := by
              rw [intervalIntegral.integral_of_le (by linarith [hhSeqPos m]),
                setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
              congr 1; funext s; by_cases hs : s ∈ Icc (-hSeq m) (1 + hSeq m)
              · rw [indicator_of_mem hs]
              · rw [indicator_of_notMem hs]
                have hOut : hSeq m < |t - s| := by
                  rw [mem_Icc, not_and_or, not_le, not_le] at hs
                  rw [lt_abs]; rcases hs with h1 | h2; left; linarith [ht.1]; right; linarith [ht.2]
                rw [hSuppD (t - s) hOut, zero_mul]
            rw [hEqBox]
            have hContS : Continuous (fun s => deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) :=
              (hη'C.comp (continuous_const.sub continuous_id)).mul (hBεCont.comp (continuous_const.prodMk continuous_id))
            have hS1 := intervalIntegral.integral_add_adjacent_intervals
              (hContS.intervalIntegrable (μ := volume) (-hSeq m) 0)
              (hContS.intervalIntegrable (μ := volume) 0 (1 + hSeq m))
            have hS2 := intervalIntegral.integral_add_adjacent_intervals
              (hContS.intervalIntegrable (μ := volume) 0 1)
              (hContS.intervalIntegrable (μ := volume) 1 (1 + hSeq m))
            -- Left tail `s ∈ [-hSeq m, 0]`: `Bε t s = Bε t 0`
            have hLeft : (∫ s in (-hSeq m)..0, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) =
                -symmMoll1D (hSeq m) (hhSeqPos m) t * Bε t 0 := by
              have hCon : (∫ s in (-hSeq m)..0, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) =
                  ∫ s in (-hSeq m)..0, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t 0 := by
                refine intervalIntegral.integral_congr fun s hs => ?_
                rw [uIcc_of_le (by linarith [hhSeqPos m])] at hs
                congr 1; dsimp only [Bε, regLogPot]
                rw [clampUnitTime_of_le_zero hs.2, clampUnitTime_of_le_zero le_rfl]
              rw [hCon, intervalIntegral.integral_mul_const]
              have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -hSeq m) (b := 0)
                (f := fun s => -symmMoll1D (hSeq m) (hhSeqPos m) (t - s))
                (f' := fun s => deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s))
                (fun s _ => by
                  have h1 := ((hηCD.differentiable (by simp) (t - s)).hasDerivAt.comp s
                    ((hasDerivAt_id s).const_sub t)).neg
                  simpa only [Function.comp_def, Pi.neg_def, id_eq, mul_neg_one, neg_neg] using! h1)
                ((hη'C.comp (continuous_const.sub continuous_id)).intervalIntegrable (-hSeq m) 0)
              rw [hFTC, sub_zero, sub_neg_eq_add, sub_neg_eq_add,
                hηSupp (t + hSeq m) (le_abs.mpr (Or.inl (by linarith [ht.1]))), add_zero]
            -- Right tail `s ∈ [1, 1 + hSeq m]`: `Bε t s = Bε t 1`
            have hRight : (∫ s in (1 : ℝ)..(1 + hSeq m), deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) =
                symmMoll1D (hSeq m) (hhSeqPos m) (t - 1) * Bε t 1 := by
              have hCon : (∫ s in (1 : ℝ)..(1 + hSeq m), deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) =
                  ∫ s in (1 : ℝ)..(1 + hSeq m), deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t 1 := by
                refine intervalIntegral.integral_congr fun s hs => ?_
                rw [uIcc_of_le (by linarith [hhSeqPos m])] at hs
                congr 1; dsimp only [Bε, regLogPot]
                rw [clampUnitTime_of_one_le hs.1, clampUnitTime_of_one_le le_rfl]
              rw [hCon, intervalIntegral.integral_mul_const]
              have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := 1 + hSeq m)
                (f := fun s => -symmMoll1D (hSeq m) (hhSeqPos m) (t - s))
                (f' := fun s => deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s))
                (fun s _ => by
                  have h1 := ((hηCD.differentiable (by simp) (t - s)).hasDerivAt.comp s
                    ((hasDerivAt_id s).const_sub t)).neg
                  simpa only [Function.comp_def, Pi.neg_def, id_eq, mul_neg_one, neg_neg] using! h1)
                ((hη'C.comp (continuous_const.sub continuous_id)).intervalIntegrable 1 (1 + hSeq m))
              rw [hFTC, hηSupp (t - (1 + hSeq m)) (le_abs.mpr (Or.inr (by linarith [ht.2]))),
                neg_zero, zero_sub, neg_neg]
            linarith only [hS1, hS2, hLeft, hRight]
          -- Antisymmetry on `[0, 1] × [0, 1]` kills the middle double integral!
          have hMidZero : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
              deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) = 0 := by
            let F (p : ℝ × ℝ) : ℝ := deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (p.1 - p.2) * Bε p.1 p.2
            have hFC : Continuous F :=
              (hη'C.comp (continuous_fst.sub continuous_snd)).mul hBεCont
            have hIntProd : Integrable F ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
              rw [Measure.prod_restrict]
              exact (hFC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
                (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
            have hSwap := integral_integral_swap (f := fun t s => F (t, s)) hIntProd
            have hEq1 : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F (t, s)) =
                ∫ t in Ioc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) 1, F (t, s) := by
              rw [intervalIntegral.integral_of_le zero_le_one]
              congr 1; funext t; rw [intervalIntegral.integral_of_le zero_le_one]
            rw [hEq1]
            have hNeg : (∫ t in Ioc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) 1, F (t, s)) =
                -(∫ t in Ioc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) 1, F (t, s)) := by
              conv_lhs => rw [hSwap]
              rw [← integral_neg]
              congr 1; funext s; rw [← integral_neg]; congr 1; funext t
              dsimp only [F]
              rw [show s - t = -(t - s) by ring, hηOddD, hBεSymm s t]; ring
            linarith only [hNeg]
          have hCongr : (∫ t in (0 : ℝ)..1, ∫ s : ℝ, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) =
              ∫ t in (0 : ℝ)..1, ((∫ s in (0 : ℝ)..1, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) +
                symmMoll1D (hSeq m) (hhSeqPos m) (t - 1) * Bε t 1 -
                symmMoll1D (hSeq m) (hhSeqPos m) t * Bε t 0) :=
            intervalIntegral.integral_congr fun t ht => by rw [uIcc_of_le zero_le_one] at ht; exact hSplitS t ht
          rw [hCongr]
          have hC1 : Continuous (fun t => ∫ s in (0 : ℝ)..1, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) := by
            have hEqI : (fun t => ∫ s in (0 : ℝ)..1, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s) =
                fun t => ∫ s in Ioc (0 : ℝ) 1, deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s :=
              funext fun t => intervalIntegral.integral_of_le zero_le_one
            rw [hEqI, continuous_iff_continuousAt]
            intro t₀
            obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
              ((hη'C.comp (continuous_fst.sub continuous_snd)).mul hBεCont).continuousOn
              (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) 1)
            refine continuousAt_of_dominated (μ := volume.restrict (Ioc (0 : ℝ) 1))
              (F := fun t s => deriv (symmMoll1D (hSeq m) (hhSeqPos m)) (t - s) * Bε t s)
              (bound := fun _ => max C 0)
              (Eventually.of_forall fun t => ((hη'C.comp (continuous_const.sub continuous_id)).mul
                (hBεCont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
              ?_ (integrable_const _) (ae_of_all _ fun s =>
                ((hη'C.comp (continuous_id.sub continuous_const)).mul
                  (hBεCont.comp (continuous_id.prodMk continuous_const))).continuousAt)
            filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
            have hDt : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
            refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs => ?_
            exact (hC (t, s) ⟨⟨by linarith [(abs_lt.mp hDt).1], by linarith [(abs_lt.mp hDt).2]⟩,
              Ioc_subset_Icc_self hs⟩).trans (le_max_left _ 0)
          have hBεSlice (v : ℝ) : Continuous (fun t => Bε t v) :=
            Continuous.comp (g := Function.uncurry Bε) (f := fun t : ℝ => (t, v))
              hBεCont (continuous_id.prodMk (continuous_const (y := v)))
          have hC2 : Continuous (fun t => symmMoll1D (hSeq m) (hhSeqPos m) (t - 1) * Bε t 1) :=
            (hηCD.continuous.comp (continuous_id.sub (continuous_const (y := (1 : ℝ))))).mul (hBεSlice 1)
          have hC3 : Continuous (fun t => symmMoll1D (hSeq m) (hhSeqPos m) t * Bε t 0) :=
            hηCD.continuous.mul (hBεSlice 0)
          erw [intervalIntegral.integral_sub ((hC1.add hC2).intervalIntegrable (μ := volume) 0 1)
              (hC3.intervalIntegrable (μ := volume) 0 1),
            intervalIntegral.integral_add (hC1.intervalIntegrable 0 1) (hC2.intervalIntegrable 0 1)]
          rw [hMidZero, zero_add]
          -- Restrict `[0, 1]` to `[0, h_m]` and `[1 - h_m, 1]`
          have hTerm0 : (∫ t in (0 : ℝ)..1, symmMoll1D (hSeq m) (hhSeqPos m) t * Bε t 0) =
              ∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * Bε t 0 := by
            have hSp := intervalIntegral.integral_add_adjacent_intervals
              (hC3.intervalIntegrable (μ := volume) 0 (hSeq m))
              (hC3.intervalIntegrable (μ := volume) (hSeq m) 1)
            have hZ : (∫ t in (hSeq m)..1, symmMoll1D (hSeq m) (hhSeqPos m) t * Bε t 0) = 0 := by
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
                rw [uIcc_of_le (by linarith [hhSeqLt m])] at ht
                rw [hηSupp t (le_abs.mpr (Or.inl ht.1)), zero_mul]]
              exact intervalIntegral.integral_zero
            linarith only [hSp, hZ]
          have hTerm1 : (∫ t in (0 : ℝ)..1, symmMoll1D (hSeq m) (hhSeqPos m) (t - 1) * Bε t 1) =
              ∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * Bε (1 - t) 1 := by
            have hCh := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
              (f := fun u => symmMoll1D (hSeq m) (hhSeqPos m) (-u) * Bε (1 - u) 1) 1
            simp only [sub_zero, sub_self, sub_sub_cancel] at hCh
            have hEq1 : (∫ t in (0 : ℝ)..1, symmMoll1D (hSeq m) (hhSeqPos m) (t - 1) * Bε t 1) =
                ∫ u in (0 : ℝ)..1, symmMoll1D (hSeq m) (hhSeqPos m) u * Bε (1 - u) 1 := by
              have hCon : (∫ t in (0 : ℝ)..1, symmMoll1D (hSeq m) (hhSeqPos m) (t - 1) * Bε t 1) =
                  ∫ t in (0 : ℝ)..1, symmMoll1D (hSeq m) (hhSeqPos m) (-(1 - t)) * Bε t 1 := by
                refine intervalIntegral.integral_congr fun t _ => by rw [show -(1 - t) = t - 1 by ring]
              rw [hCon, hCh]
              refine intervalIntegral.integral_congr fun u _ => by rw [hηEven]
            rw [hEq1]
            have hC2' : Continuous (fun u => symmMoll1D (hSeq m) (hhSeqPos m) u * Bε (1 - u) 1) :=
              hηCD.continuous.mul (hBεCont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
            have hSp := intervalIntegral.integral_add_adjacent_intervals
              (hC2'.intervalIntegrable (μ := volume) 0 (hSeq m))
              (hC2'.intervalIntegrable (μ := volume) (hSeq m) 1)
            have hZ : (∫ u in (hSeq m)..1, symmMoll1D (hSeq m) (hhSeqPos m) u * Bε (1 - u) 1) = 0 := by
              rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
                rw [uIcc_of_le (by linarith [hhSeqLt m])] at hu
                rw [hηSupp u (le_abs.mpr (Or.inl hu.1)), zero_mul]]
              exact intervalIntegral.integral_zero
            linarith only [hSp, hZ]
          rw [hTerm0, hTerm1]
        simp_rw [hExactM]
        -- Half-mollifier limit `∫₀^{h_m} η_{h_m}(t) F(t) → (1/2) F(0)`
        have hHalfLim (F : ℝ → ℝ) (hFC : Continuous F) :
            Tendsto (fun m => ∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * F t)
              atTop (𝓝 ((1 / 2 : ℝ) * F 0)) := by
          rw [Metric.tendsto_nhds]
          intro η hη
          obtain ⟨r, hrPos, hr⟩ := Metric.continuousAt_iff.mp (hFC.continuousAt (x := 0)) η hη
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
          filter_upwards [eventually_ge_atTop N] with m hm
          have hhLt : hSeq m < r := by
            dsimp only [hSeq]
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 4)]
            have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            have h1 := (div_lt_iff₀ hrPos).mp (hN.trans_le hmN)
            linarith
          obtain ⟨hηCD, hηNN, _, _, _, _, hηHalf⟩ := symmMoll1D_props (hhSeqPos m)
          have hDiff : (∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * F t) - (1 / 2 : ℝ) * F 0 =
              ∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * (F t - F 0) := by
            have hC : (1 / 2 : ℝ) * F 0 = ∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * F 0 := by
              rw [intervalIntegral.integral_mul_const, hηHalf]
            conv_lhs => rw [hC]
            have hIntMix : IntervalIntegrable (fun t => symmMoll1D (hSeq m) (hhSeqPos m) t * F t)
                volume 0 (hSeq m) := (hηCD.continuous.mul hFC).intervalIntegrable _ _
            have hIntConst : IntervalIntegrable (fun t => symmMoll1D (hSeq m) (hhSeqPos m) t * F 0)
                volume 0 (hSeq m) := (hηCD.continuous.mul (continuous_const (y := F 0))).intervalIntegrable _ _
            rw [← intervalIntegral.integral_sub hIntMix hIntConst]
            exact intervalIntegral.integral_congr fun t _ => by ring
          rw [Real.dist_eq, hDiff]
          calc |∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * (F t - F 0)|
              ≤ ∫ t in (0 : ℝ)..(hSeq m), |symmMoll1D (hSeq m) (hhSeqPos m) t * (F t - F 0)| :=
                intervalIntegral.abs_integral_le_integral_abs (hhSeqPos m).le
            _ ≤ ∫ t in (0 : ℝ)..(hSeq m), symmMoll1D (hSeq m) (hhSeqPos m) t * η := by
                refine intervalIntegral.integral_mono_on (hhSeqPos m).le
                  ((hηCD.continuous.mul (hFC.sub continuous_const)).abs.intervalIntegrable 0 (hSeq m))
                  ((hηCD.continuous.mul continuous_const).intervalIntegrable 0 (hSeq m)) fun t ht => ?_
                rw [abs_mul, abs_of_nonneg (hηNN t)]
                have hDist : dist t 0 < r := by
                  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hhLt
                have hCl := hr hDist; rw [Real.dist_eq] at hCl
                exact mul_le_mul_of_nonneg_left hCl.le (hηNN t)
            _ = (1 / 2 : ℝ) * η := by rw [intervalIntegral.integral_mul_const, hηHalf]
            _ < η := by linarith only [hη]
        have hLim1 := hHalfLim (fun t => Bε (1 - t) 1)
          (hBεCont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
        simp only [sub_zero] at hLim1
        exact hLim1.sub
          (hHalfLim (fun t => Bε t 0) (hBεCont.comp (continuous_id.prodMk continuous_const)))
      -- Limit 3: spatial terms (`deriv gCutM → Hε`, `divDiffSpatial gCutM → Dε` uniformly on `[0, 1] × [-R_s, R_s]²`)
      -- Uniform convergence of `deriv (gCutM m t) x → Hε t x` and `divDiffSpatial (gCutM m) t x y → Dε t x y`
      -- on `[0, 1] × [-R_s, R_s]²` yields Limits 3a, 3b!
      have hUnifH : ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-R_s) R_s,
          |deriv (gCutM m t) x - Hε t x| ≤ η := by
        intro η hη
        have hUC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hHεCont.continuousOn
          (s := Icc (-1 : ℝ) 2 ×ˢ Icc (-R_s) R_s)
        rw [Metric.uniformContinuousOn_iff] at hUC
        obtain ⟨r, hrPos, hr⟩ := hUC η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / min r 1)
        refine ⟨N, fun m hm t ht x hx => ?_⟩
        have hhLt : hSeq m < min r 1 := by
          dsimp only [hSeq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 4)]
          have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hMinPos : 0 < min r 1 := lt_min hrPos zero_lt_one
          have h1 := (div_lt_iff₀ hMinPos).mp (hN.trans_le hmN)
          nlinarith
        obtain ⟨_, _, hD1Eq, _, _⟩ := mollRegLogPot_cut_props hL hReg hε (hhSeqPos m)
        obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props (hhSeqPos m)
        rw [hD1Eq t x (abs_le.mpr hx)]
        have hShift1 : (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s)) = 1 := by
          have h1 := integral_sub_left_eq_self (symmMoll1D (hSeq m) (hhSeqPos m)) volume t
          rwa [hηInt1] at h1
        have hIntEta : Integrable (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s)) volume :=
          (integrable_of_continuous_supp (hhSeqPos m).le hηCD.continuous
            (fun u hu => hηSupp u hu.le)).comp_sub_left t
        have hIntProd : Integrable (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Hε s x) volume := by
          have hEq : (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Hε s x) =
              (Icc (t - hSeq m) (t + hSeq m)).indicator (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Hε s x) := by
            funext s; by_cases hs : s ∈ Icc (t - hSeq m) (t + hSeq m)
            · rw [indicator_of_mem hs]
            · rw [indicator_of_notMem hs, hηSupp (t - s) (by
                rw [mem_Icc, not_and_or, not_le, not_le] at hs; rw [le_abs]; rcases hs with h1 | h2; left; linarith; right; linarith), zero_mul]
          rw [hEq]
          exact ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul
            (hHεCont.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_Icc.integrable_indicator
            measurableSet_Icc
        have hDiff : (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Hε s x) - Hε t x =
            ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Hε s x - Hε t x) := by
          have hC : Hε t x = ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Hε t x := by
            rw [integral_mul_const, hShift1, one_mul]
          conv_lhs => rw [hC]
          rw [← integral_sub hIntProd (hIntEta.mul_const _)]; congr 1; funext s; ring
        have hIntSub : Integrable (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Hε s x - Hε t x)) volume := by
          have hEq : (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Hε s x - Hε t x)) =
              fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Hε s x -
                symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Hε t x := funext fun s => by ring
          rw [hEq]; exact hIntProd.sub (hIntEta.mul_const _)
        rw [hDiff]
        calc |∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Hε s x - Hε t x)|
            ≤ ∫ s : ℝ, |symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Hε s x - Hε t x)| := by
              exact abs_integral_le_integral_abs' _
          _ ≤ ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * η := by
              refine integral_mono hIntSub.abs (hIntEta.mul_const η) fun s => ?_
              rw [abs_mul, abs_of_nonneg (hηNN _)]
              by_cases hs : |t - s| < hSeq m
              · have hs1 : |t - s| < 1 := hs.trans (hhLt.trans_le (min_le_right _ _))
                have hsr : |t - s| < r := hs.trans (hhLt.trans_le (min_le_left _ _))
                have hsI : s ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1, (abs_lt.mp hs1).2], by linarith [ht.2, (abs_lt.mp hs1).1]⟩
                have htI : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
                have hD : dist (s, x) (t, x) < r := by
                  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm]; exact hsr
                have hCl := hr (s, x) ⟨hsI, hx⟩ (t, x) ⟨htI, hx⟩ hD
                rw [Real.dist_eq] at hCl; exact mul_le_mul_of_nonneg_left hCl.le (hηNN _)
              · rw [hηSupp (t - s) (le_of_not_gt hs), zero_mul, zero_mul]
          _ = η := by rw [integral_mul_const, hShift1, one_mul]
      have hUnifD : ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ m ≥ N, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-R_s) R_s, ∀ y ∈ Icc (-R_s) R_s,
          |divDiffSpatial (gCutM m) t x y - Dε t x y| ≤ η := by
        intro η hη
        have hUC := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
          hDεCont.continuousOn (s := Icc (-1 : ℝ) 2 ×ˢ (Icc (-R_s) R_s ×ˢ Icc (-R_s) R_s))
        rw [Metric.uniformContinuousOn_iff] at hUC
        obtain ⟨r, hrPos, hr⟩ := hUC η hη
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / min r 1)
        refine ⟨N, fun m hm t ht x hx y hy => ?_⟩
        have hhLt : hSeq m < min r 1 := by
          dsimp only [hSeq]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 4)]
          have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          have hMinPos : 0 < min r 1 := lt_min hrPos zero_lt_one
          have h1 := (div_lt_iff₀ hMinPos).mp (hN.trans_le hmN)
          nlinarith
        obtain ⟨_, _, _, hDivEq, _⟩ := mollRegLogPot_cut_props hL hReg hε (hhSeqPos m)
        obtain ⟨hηCD, hηNN, hηInt1, hηSupp, _, _, _⟩ := symmMoll1D_props (hhSeqPos m)
        rw [hDivEq t x y (abs_le.mpr hx) (abs_le.mpr hy)]
        have hShift1 : (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s)) = 1 := by
          have h1 := integral_sub_left_eq_self (symmMoll1D (hSeq m) (hhSeqPos m)) volume t
          rwa [hηInt1] at h1
        have hIntEta : Integrable (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s)) volume :=
          (integrable_of_continuous_supp (hhSeqPos m).le hηCD.continuous
            (fun u hu => hηSupp u hu.le)).comp_sub_left t
        have hIntProd : Integrable (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Dε s x y) volume := by
          have hEq : (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Dε s x y) =
              (Icc (t - hSeq m) (t + hSeq m)).indicator (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Dε s x y) := by
            funext s; by_cases hs : s ∈ Icc (t - hSeq m) (t + hSeq m)
            · rw [indicator_of_mem hs]
            · rw [indicator_of_notMem hs, hηSupp (t - s) (by
                rw [mem_Icc, not_and_or, not_le, not_le] at hs; rw [le_abs]; rcases hs with h1 | h2; left; linarith; right; linarith), zero_mul]
          rw [hEq]
          have hDεSlice : Continuous (fun s => Dε s x y) :=
            Continuous.comp (g := fun p : ℝ × (ℝ × ℝ) => Dε p.1 p.2.1 p.2.2)
              (f := fun s : ℝ => (s, (x, y))) hDεCont
              (continuous_id.prodMk (continuous_const (y := (x, y))))
          exact ((hηCD.continuous.comp (continuous_const.sub continuous_id)).mul
            hDεSlice).continuousOn.integrableOn_Icc.integrable_indicator
            measurableSet_Icc
        have hDiff : (∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Dε s x y) - Dε t x y =
            ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Dε s x y - Dε t x y) := by
          have hC : Dε t x y = ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Dε t x y := by
            rw [integral_mul_const, hShift1, one_mul]
          conv_lhs => rw [hC]
          rw [← integral_sub hIntProd (hIntEta.mul_const _)]; congr 1; funext s; ring
        have hIntSub : Integrable (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Dε s x y - Dε t x y)) volume := by
          have hEq : (fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Dε s x y - Dε t x y)) =
              fun s => symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Dε s x y -
                symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * Dε t x y := funext fun s => by ring
          rw [hEq]; exact hIntProd.sub (hIntEta.mul_const _)
        rw [hDiff]
        calc |∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Dε s x y - Dε t x y)|
            ≤ ∫ s : ℝ, |symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * (Dε s x y - Dε t x y)| := by
              exact abs_integral_le_integral_abs' _
          _ ≤ ∫ s : ℝ, symmMoll1D (hSeq m) (hhSeqPos m) (t - s) * η := by
              refine integral_mono hIntSub.abs (hIntEta.mul_const η) fun s => ?_
              rw [abs_mul, abs_of_nonneg (hηNN _)]
              by_cases hs : |t - s| < hSeq m
              · have hs1 : |t - s| < 1 := hs.trans (hhLt.trans_le (min_le_right _ _))
                have hsr : |t - s| < r := hs.trans (hhLt.trans_le (min_le_left _ _))
                have hsI : s ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1, (abs_lt.mp hs1).2], by linarith [ht.2, (abs_lt.mp hs1).1]⟩
                have htI : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
                have hD : dist (s, (x, y)) (t, (x, y)) < r := by
                  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm]; exact hsr
                have hCl := hr (s, (x, y)) ⟨hsI, hx, hy⟩ (t, (x, y)) ⟨htI, hx, hy⟩ hD
                rw [Real.dist_eq] at hCl; exact mul_le_mul_of_nonneg_left hCl.le (hηNN _)
              · rw [hηSupp (t - s) (le_of_not_gt hs), zero_mul, zero_mul]
          _ = η := by rw [integral_mul_const, hShift1, one_mul]
      -- Pass to the limit in the two spatial integrals!
      obtain ⟨BH, hBH⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        hHεCont.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc (-R_s) R_s)
      obtain ⟨Bψ, hBψ0, hBψ⟩ := hψ.uniform_bounds
      have hLim3a : Tendsto (fun m => ∫ t in (0 : ℝ)..1,
            ((∫ x, ∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
             (∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t)))) atTop
          (𝓝 (∫ t in (0 : ℝ)..1,
            ((∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
             (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t))))) := by
        rw [Metric.tendsto_nhds]
        intro η hη
        let C_lip : ℝ := M ^ 2 + M * (2 * max BH 0 + 1)
        have hClipPos : 0 < C_lip := by dsimp only [C_lip]; positivity
        let δ_u : ℝ := min 1 (η / (2 * C_lip))
        have hδuPos : 0 < δ_u := lt_min zero_lt_one (by positivity)
        obtain ⟨N1, hN1⟩ := hUnifH δ_u hδuPos
        obtain ⟨N2, hN2⟩ := hUnifD δ_u hδuPos
        filter_upwards [eventually_ge_atTop (max N1 N2)] with m hm
        have hm1 : N1 ≤ m := (le_max_left _ _).trans hm
        have hm2 : N2 ≤ m := (le_max_right _ _).trans hm
        obtain ⟨hgTest, _, _, _, _⟩ := mollRegLogPot_cut_props hL hReg hε (hhSeqPos m)
        have hC_lhs : Continuous (fun t =>
            (∫ x, ∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
            (∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t))) :=
          (continuous_double_integral_of_regularLimit hL hReg hgTest.continuous_divDiffSpatial).sub
            (continuous_integral_of_regularLimit hL hReg (F := fun t x => (deriv (gCutM m t) x) ^ 2)
              (continuous_uncurry_pow hgTest.hCont1 2))
        have hC_rhs : Continuous (fun t =>
            (∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
            (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t))) :=
          (continuous_double_integral_of_regularLimit hL hReg hDεCont).sub
            (continuous_integral_of_regularLimit hL hReg (continuous_uncurry_pow hHεCont 2))
        rw [Real.dist_eq]
        erw [← intervalIntegral.integral_sub (μ := volume)
          (hC_lhs.intervalIntegrable 0 1) (hC_rhs.intervalIntegrable 0 1)]
        calc |∫ t in (0 : ℝ)..1, _|
            ≤ ∫ t in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, (C_lip * δ_u) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((hC_lhs.sub hC_rhs).abs.intervalIntegrable 0 1) intervalIntegrable_const fun t ht => ?_
              haveI := hFin t
              have hMemAE : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
              -- Bound difference of double integrals by `M² * δ_u`
              have hDiffD : |(∫ x, ∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
                  (∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))| ≤ M ^ 2 * δ_u := by
                have hIntOut (F : ℝ → ℝ → ℝ → ℝ) (hFC : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
                    Integrable (fun x => ∫ y, F t x y ∂ν (clampUnitTime t)) (ν (clampUnitTime t)) := by
                  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
                    (hFC.comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s ×ˢ Icc (-R_s) R_s)
                  have hContX : Continuous (fun x => ∫ y, F t x y ∂ν (clampUnitTime t)) := by
                    rw [continuous_iff_continuousAt]; intro x₀
                    obtain ⟨Cx, hCx⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
                      (hFC.comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (-R_s) R_s)
                    refine continuousAt_of_dominated (F := fun x y => F t x y) (bound := fun _ => max Cx 0)
                      (Eventually.of_forall fun x => (hFC.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
                      ?_ (integrable_const _) (ae_of_all _ fun y =>
                        (hFC.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousAt)
                    filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
                    have hDx : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
                    filter_upwards [hMemAE] with y hy
                    exact (hCx (x, y) ⟨⟨by linarith [(abs_lt.mp hDx).1], by linarith [(abs_lt.mp hDx).2]⟩, hy⟩).trans (le_max_left _ 0)
                  refine (integrable_const (M * max C 0)).mono' hContX.aestronglyMeasurable ?_
                  filter_upwards [hMemAE] with x hx
                  have hIn : Integrable (F t x) (ν (clampUnitTime t)) := by
                    refine (integrable_const (max C 0)).mono'
                      (hFC.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable ?_
                    filter_upwards [hMemAE] with y hy; exact (hC (x, y) ⟨hx, hy⟩).trans (le_max_left _ 0)
                  calc ‖∫ y, F t x y ∂ν (clampUnitTime t)‖
                      ≤ ∫ y, ‖F t x y‖ ∂ν (clampUnitTime t) := norm_integral_le_integral_norm _
                    _ ≤ ∫ _, max C 0 ∂ν (clampUnitTime t) :=
                        integral_mono_ae hIn.norm (integrable_const _)
                          (hMemAE.mono fun y hy => (hC (x, y) ⟨hx, hy⟩).trans (le_max_left _ 0))
                    _ = M * max C 0 := by
                        rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
                have hInF (F : ℝ → ℝ → ℝ → ℝ) (hFC : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) (x : ℝ) :
                    Integrable (F t x) (ν (clampUnitTime t)) := by
                  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
                    (hFC.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn (s := Icc (-R_s) R_s)
                  refine (integrable_const (max C 0)).mono'
                    (hFC.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable ?_
                  filter_upwards [hMemAE] with y hy; exact (hC y hy).trans (le_max_left _ 0)
                rw [← integral_sub (hIntOut _ hgTest.continuous_divDiffSpatial) (hIntOut _ hDεCont)]
                calc |∫ x, ((∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t)) -
                        (∫ y, Dε t x y ∂ν (clampUnitTime t))) ∂ν (clampUnitTime t)|
                    ≤ ∫ x, ‖(∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t)) -
                        (∫ y, Dε t x y ∂ν (clampUnitTime t))‖ ∂ν (clampUnitTime t) := by
                      exact abs_integral_le_integral_abs' _
                  _ ≤ ∫ _, (M * δ_u) ∂ν (clampUnitTime t) := by
                      refine integral_mono_ae ((hIntOut _ hgTest.continuous_divDiffSpatial).sub (hIntOut _ hDεCont)).norm
                        (integrable_const _) (hMemAE.mono fun x hx => ?_)
                      dsimp only
                      rw [← integral_sub (hInF _ hgTest.continuous_divDiffSpatial x) (hInF _ hDεCont x)]
                      calc ‖∫ y, (divDiffSpatial (gCutM m) t x y - Dε t x y) ∂ν (clampUnitTime t)‖
                          ≤ ∫ y, ‖divDiffSpatial (gCutM m) t x y - Dε t x y‖ ∂ν (clampUnitTime t) := norm_integral_le_integral_norm _
                        _ ≤ ∫ _, δ_u ∂ν (clampUnitTime t) :=
                            integral_mono_ae ((hInF _ hgTest.continuous_divDiffSpatial x).sub (hInF _ hDεCont x)).norm
                              (integrable_const _) (hMemAE.mono fun y hy => by dsimp only; rw [Real.norm_eq_abs]; exact hN2 m hm2 t ht x hx y hy)
                        _ = M * δ_u := by
                            rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
                  _ = M ^ 2 * δ_u := by
                      rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]; ring
              -- Bound difference of squared Hilbert integrals by `M * (2 * max BH 0 + 1) * δ_u`
              have hDiffH : |(∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t)) -
                  (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t))| ≤ M * (2 * max BH 0 + 1) * δ_u := by
                have hInt1 : Integrable (fun x => (deriv (gCutM m t) x) ^ 2) (ν (clampUnitTime t)) := by
                  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
                    ((continuous_uncurry_pow hgTest.hCont1 2).comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
                  refine (integrable_const (max C 0)).mono'
                    ((continuous_uncurry_pow hgTest.hCont1 2).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
                  filter_upwards [hMemAE] with x hx; exact (hC x hx).trans (le_max_left _ 0)
                have hInt2 : Integrable (fun x => (Hε t x) ^ 2) (ν (clampUnitTime t)) := by
                  refine (integrable_const ((max BH 0) ^ 2)).mono'
                    ((hHεCont.pow 2).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
                  filter_upwards [hMemAE] with x hx
                  have h1 := (hBH (t, x) ⟨ht, hx⟩).trans (le_max_left _ 0)
                  rw [Real.norm_eq_abs] at h1 ⊢; rw [abs_pow]
                  exact pow_le_pow_left₀ (abs_nonneg _) h1 2
                rw [← integral_sub hInt1 hInt2]
                calc |∫ x, ((deriv (gCutM m t) x) ^ 2 - (Hε t x) ^ 2) ∂ν (clampUnitTime t)|
                    ≤ ∫ x, ‖(deriv (gCutM m t) x) ^ 2 - (Hε t x) ^ 2‖ ∂ν (clampUnitTime t) := by
                      exact abs_integral_le_integral_abs' _
                  _ ≤ ∫ _, ((2 * max BH 0 + 1) * δ_u) ∂ν (clampUnitTime t) := by
                      refine integral_mono_ae (hInt1.sub hInt2).norm (integrable_const _) (hMemAE.mono fun x hx => ?_)
                      dsimp only
                      rw [Real.norm_eq_abs, show (deriv (gCutM m t) x) ^ 2 - (Hε t x) ^ 2 =
                        (deriv (gCutM m t) x - Hε t x) * (deriv (gCutM m t) x + Hε t x) by ring, abs_mul]
                      have h1 := hN1 m hm1 t ht x hx
                      have h2 : |Hε t x| ≤ max BH 0 := by have hTmp := (hBH (t, x) ⟨ht, hx⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
                      have h3 : |deriv (gCutM m t) x + Hε t x| ≤ 2 * max BH 0 + 1 := by
                        have hEq : deriv (gCutM m t) x + Hε t x = (deriv (gCutM m t) x - Hε t x) + 2 * Hε t x := by ring
                        rw [hEq]
                        have h4 := abs_add_le (deriv (gCutM m t) x - Hε t x) (2 * Hε t x)
                        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4
                        linarith only [h4, h1, h2, show δ_u ≤ 1 from min_le_left _ _]
                      calc |deriv (gCutM m t) x - Hε t x| * |deriv (gCutM m t) x + Hε t x|
                          ≤ δ_u * (2 * max BH 0 + 1) := mul_le_mul h1 h3 (abs_nonneg _) hδuPos.le
                        _ = (2 * max BH 0 + 1) * δ_u := mul_comm _ _
                  _ = M * (2 * max BH 0 + 1) * δ_u := by
                      rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]; ring
              have hEqSub : ((∫ x, ∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
                    (∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t))) -
                  ((∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
                    (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t))) =
                  ((∫ x, ∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
                    (∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))) -
                  ((∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t)) -
                    (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t))) := by ring
              rw [hEqSub]
              have hTri := abs_sub
                ((∫ x, ∫ y, divDiffSpatial (gCutM m) t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
                  (∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)))
                ((∫ x, (deriv (gCutM m t) x) ^ 2 ∂ν (clampUnitTime t)) -
                  (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t)))
              dsimp only [C_lip]; linarith only [hTri, hDiffD, hDiffH]
          _ = C_lip * δ_u := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ η / 2 := by
              have h1 : δ_u ≤ η / (2 * C_lip) := min_le_right _ _
              calc C_lip * δ_u ≤ C_lip * (η / (2 * C_lip)) := mul_le_mul_of_nonneg_left h1 hClipPos.le
                _ = η / 2 := by field_simp [hClipPos.ne']
          _ < η := half_lt_self hη
      have hLim3b : Tendsto (fun m => ∫ t in (0 : ℝ)..1,
            ((∫ x, deriv (ψ t) x * deriv (gCutM m t) x ∂ν (clampUnitTime t)) -
             (1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)))) atTop
          (𝓝 (-(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y,
            divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))
              ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)))) := by
        -- First show the exact antisymmetry identity at fixed `t`:
        -- `∫ ψ_x * Hε dν_t - (1/2) ∬ D_ψ dν_t² = -(1/2) ∬ D_ψ * (ε² / ((x-y)² + ε²)) dν_t²`!
        have hAntiId (t : ℝ) :
            (∫ x, deriv (ψ t) x * Hε t x ∂ν (clampUnitTime t)) -
            (1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) =
            -(1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))
              ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) := by
          haveI := hFin t
          have hMemAE : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
          have hIntProd1 : Integrable (fun p : ℝ × ℝ => deriv (ψ t) p.1 * regHilbertKernel ε (p.1 - p.2))
              ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) := by
            have hCont : Continuous (fun p : ℝ × ℝ => deriv (ψ t) p.1 * regHilbertKernel ε (p.1 - p.2)) :=
              (hψ.hCont1.comp (continuous_const.prodMk continuous_fst)).mul
                (continuous_regHilbert_comp hε (continuous_fst.sub continuous_snd))
            obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hCont.continuousOn
              (s := Icc (-R_s) R_s ×ˢ Icc (-R_s) R_s)
            refine (integrable_const (max C 0)).mono' hCont.aestronglyMeasurable ?_
            filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr (hMemAE.mono fun x hx => hMemAE.mono fun y hy => ⟨hx, hy⟩)] with p hp
            exact (hC p hp).trans (le_max_left _ 0)
          have hSymm : (∫ x, deriv (ψ t) x * Hε t x ∂ν (clampUnitTime t)) =
              (1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y * ((x - y) ^ 2 / ((x - y) ^ 2 + ε ^ 2))
                ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) := by
            have hPull : (∫ x, deriv (ψ t) x * Hε t x ∂ν (clampUnitTime t)) =
                ∫ x, ∫ y, deriv (ψ t) x * regHilbertKernel ε (x - y) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t) := by
              congr 1; funext x; dsimp only [Hε]; rw [← integral_const_mul]
            have hSwapEq : (∫ x, ∫ y, deriv (ψ t) x * regHilbertKernel ε (x - y) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) =
                ∫ x, ∫ y, (-deriv (ψ t) y * regHilbertKernel ε (x - y)) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t) := by
              rw [integral_integral_swap hIntProd1]
              congr 1; funext x; congr 1; funext y
              unfold regHilbertKernel
              have h1 : (y - x) ^ 2 = (x - y) ^ 2 := by ring
              rw [h1]; ring
            have hIntProd2 : Integrable (fun p : ℝ × ℝ => -deriv (ψ t) p.2 * regHilbertKernel ε (p.1 - p.2))
                ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) := by
              have hEq : (fun p : ℝ × ℝ => -deriv (ψ t) p.2 * regHilbertKernel ε (p.1 - p.2)) =
                  fun p => deriv (ψ t) p.2 * regHilbertKernel ε (p.2 - p.1) := funext fun p => by
                unfold regHilbertKernel; rw [show (p.2 - p.1) ^ 2 = (p.1 - p.2) ^ 2 by ring]; ring
              rw [hEq]; exact hIntProd1.swap
            have hSum : 2 * (∫ x, ∫ y, deriv (ψ t) x * regHilbertKernel ε (x - y) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) =
                ∫ x, ∫ y, (deriv (ψ t) x - deriv (ψ t) y) * regHilbertKernel ε (x - y) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t) := by
              have hA : (∫ p : ℝ × ℝ, (deriv (ψ t) p.1 * regHilbertKernel ε (p.1 - p.2) +
                  (-deriv (ψ t) p.2 * regHilbertKernel ε (p.1 - p.2))) ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t))) =
                  (∫ p, deriv (ψ t) p.1 * regHilbertKernel ε (p.1 - p.2) ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t))) +
                  (∫ p, -deriv (ψ t) p.2 * regHilbertKernel ε (p.1 - p.2) ∂(ν (clampUnitTime t)).prod (ν (clampUnitTime t))) :=
                integral_add hIntProd1 hIntProd2
              have hIntAdd : Integrable (fun p : ℝ × ℝ =>
                  deriv (ψ t) p.1 * regHilbertKernel ε (p.1 - p.2) +
                  (-deriv (ψ t) p.2 * regHilbertKernel ε (p.1 - p.2)))
                  ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) := hIntProd1.add hIntProd2
              rw [integral_prod _ hIntAdd, integral_prod _ hIntProd1, integral_prod _ hIntProd2] at hA
              rw [← hSwapEq] at hA
              have hEqL : (∫ x, ∫ y, (deriv (ψ t) x * regHilbertKernel ε (x - y) +
                    (-deriv (ψ t) y * regHilbertKernel ε (x - y))) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) =
                  ∫ x, ∫ y, (deriv (ψ t) x - deriv (ψ t) y) * regHilbertKernel ε (x - y) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t) := by
                congr 1; funext x; congr 1; funext y; ring
              linarith only [hA, hEqL]
            have hPt : ∀ x y : ℝ, (deriv (ψ t) x - deriv (ψ t) y) * regHilbertKernel ε (x - y) =
                divDiffSpatial ψ t x y * ((x - y) ^ 2 / ((x - y) ^ 2 + ε ^ 2)) := fun x y => by
              unfold divDiffSpatial regHilbertKernel
              by_cases hxy : x = y
              · subst hxy; simp
              · rw [if_neg hxy]; have hNe : x - y ≠ 0 := sub_ne_zero.mpr hxy; field_simp [hNe]
            rw [hPull]; simp_rw [← hPt]; linarith only [hSum]
          rw [hSymm]
          have hIntDD : Integrable (fun p : ℝ × ℝ => divDiffSpatial ψ t p.1 p.2)
              ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) := by
            have hCont : Continuous (fun p : ℝ × ℝ => divDiffSpatial ψ t p.1 p.2) :=
              hψ.continuous_divDiffSpatial.comp ((continuous_const (y := t)).prodMk continuous_id)
            obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hCont.continuousOn
              (s := Icc (-R_s) R_s ×ˢ Icc (-R_s) R_s)
            refine (integrable_const (max C 0)).mono' hCont.aestronglyMeasurable ?_
            filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr (hMemAE.mono fun x hx => hMemAE.mono fun y hy => ⟨hx, hy⟩)] with p hp
            exact (hC p hp).trans (le_max_left _ 0)
          have hIntFrac : Integrable (fun p : ℝ × ℝ => divDiffSpatial ψ t p.1 p.2 * ((p.1 - p.2) ^ 2 / ((p.1 - p.2) ^ 2 + ε ^ 2)))
              ((ν (clampUnitTime t)).prod (ν (clampUnitTime t))) := by
            have hSub : Continuous (fun p : ℝ × ℝ => p.1 - p.2) :=
              continuous_fst.sub continuous_snd
            have hCont : Continuous (fun p : ℝ × ℝ => divDiffSpatial ψ t p.1 p.2 * ((p.1 - p.2) ^ 2 / ((p.1 - p.2) ^ 2 + ε ^ 2))) :=
              (hψ.continuous_divDiffSpatial.comp ((continuous_const (y := t)).prodMk continuous_id)).mul
                ((hSub.pow 2).div (continuous_sq_add_eps_sq hSub ε)
                  (fun p => (sq_add_eps_sq_pos hε (p.1 - p.2)).ne'))
            obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hCont.continuousOn
              (s := Icc (-R_s) R_s ×ˢ Icc (-R_s) R_s)
            refine (integrable_const (max C 0)).mono' hCont.aestronglyMeasurable ?_
            filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr (hMemAE.mono fun x hx => hMemAE.mono fun y hy => ⟨hx, hy⟩)] with p hp
            exact (hC p hp).trans (le_max_left _ 0)
          rw [← integral_prod _ hIntFrac, ← integral_prod _ hIntDD, ← mul_sub, ← integral_sub hIntFrac hIntDD]
          have hEq : (fun p : ℝ × ℝ => divDiffSpatial ψ t p.1 p.2 * ((p.1 - p.2) ^ 2 / ((p.1 - p.2) ^ 2 + ε ^ 2)) -
                divDiffSpatial ψ t p.1 p.2) =
              fun p => -(divDiffSpatial ψ t p.1 p.2 * (ε ^ 2 / ((p.1 - p.2) ^ 2 + ε ^ 2))) := funext fun p => by
            have hNe : (p.1 - p.2) ^ 2 + ε ^ 2 ≠ 0 := by positivity
            field_simp [hNe]; ring
          rw [hEq, integral_neg, integral_prod _ (hIntDD.sub hIntFrac |>.congr (ae_of_all _ fun p => by
            dsimp only [Pi.sub_apply]
            have hNe : (p.1 - p.2) ^ 2 + ε ^ 2 ≠ 0 := by positivity
            field_simp [hNe]; ring))]
          ring
        have hEqTarget : -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y,
              divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) =
            ∫ t in (0 : ℝ)..1, ((∫ x, deriv (ψ t) x * Hε t x ∂ν (clampUnitTime t)) -
              (1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))) := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun t _ => (hAntiId t).symm
        rw [hEqTarget, Metric.tendsto_nhds]
        intro η hη
        let C_b : ℝ := M * (Bψ + 1)
        have hCbPos : 0 < C_b := by dsimp only [C_b]; positivity
        obtain ⟨N, hN⟩ := hUnifH (η / (2 * C_b)) (by positivity)
        filter_upwards [eventually_ge_atTop N] with m hm
        obtain ⟨hgTest, _, _, _, _⟩ := mollRegLogPot_cut_props hL hReg hε (hhSeqPos m)
        have hC_l : Continuous (fun t => (∫ x, deriv (ψ t) x * deriv (gCutM m t) x ∂ν (clampUnitTime t)) -
            (1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))) :=
          (continuous_integral_of_regularLimit hL hReg
            (F := fun t x => deriv (ψ t) x * deriv (gCutM m t) x) (hψ.hCont1.mul hgTest.hCont1)).sub
          (continuous_const.mul (continuous_double_integral_of_regularLimit hL hReg hψ.continuous_divDiffSpatial))
        have hC_r : Continuous (fun t => (∫ x, deriv (ψ t) x * Hε t x ∂ν (clampUnitTime t)) -
            (1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))) :=
          (continuous_integral_of_regularLimit hL hReg
            (F := fun t x => deriv (ψ t) x * Hε t x) (hψ.hCont1.mul hHεCont)).sub
          (continuous_const.mul (continuous_double_integral_of_regularLimit hL hReg hψ.continuous_divDiffSpatial))
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hC_l.intervalIntegrable 0 1) (hC_r.intervalIntegrable 0 1)]
        calc |∫ t in (0 : ℝ)..1, _|
            ≤ ∫ t in (0 : ℝ)..1, |_| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, (η / 2) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((hC_l.sub hC_r).abs.intervalIntegrable 0 1) intervalIntegrable_const fun t ht => ?_
              haveI := hFin t
              have hMemAE : ∀ᵐ x ∂ν (clampUnitTime t), x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
              have hCanc : ((∫ x, deriv (ψ t) x * deriv (gCutM m t) x ∂ν (clampUnitTime t)) -
                    (1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))) -
                  ((∫ x, deriv (ψ t) x * Hε t x ∂ν (clampUnitTime t)) -
                    (1 / 2 : ℝ) * (∫ x, ∫ y, divDiffSpatial ψ t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t))) =
                  (∫ x, deriv (ψ t) x * deriv (gCutM m t) x ∂ν (clampUnitTime t)) -
                  (∫ x, deriv (ψ t) x * Hε t x ∂ν (clampUnitTime t)) := by ring
              rw [hCanc]
              have hInt1 : Integrable (fun x => deriv (ψ t) x * deriv (gCutM m t) x) (ν (clampUnitTime t)) := by
                obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
                  ((hψ.hCont1.mul hgTest.hCont1).comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
                refine (integrable_const (max C 0)).mono'
                  ((hψ.hCont1.mul hgTest.hCont1).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
                filter_upwards [hMemAE] with x hx; exact (hC x hx).trans (le_max_left _ 0)
              have hInt2 : Integrable (fun x => deriv (ψ t) x * Hε t x) (ν (clampUnitTime t)) := by
                obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
                  ((hψ.hCont1.mul hHεCont).comp (continuous_const.prodMk continuous_id)).continuousOn (s := Icc (-R_s) R_s)
                refine (integrable_const (max C 0)).mono'
                  ((hψ.hCont1.mul hHεCont).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
                filter_upwards [hMemAE] with x hx; exact (hC x hx).trans (le_max_left _ 0)
              rw [← integral_sub hInt1 hInt2]
              calc |∫ x, (deriv (ψ t) x * deriv (gCutM m t) x - deriv (ψ t) x * Hε t x) ∂ν (clampUnitTime t)|
                  ≤ ∫ x, ‖deriv (ψ t) x * deriv (gCutM m t) x - deriv (ψ t) x * Hε t x‖ ∂ν (clampUnitTime t) := by
                    exact abs_integral_le_integral_abs' _
                _ ≤ ∫ _, ((Bψ + 1) * (η / (2 * C_b))) ∂ν (clampUnitTime t) := by
                    refine integral_mono_ae (hInt1.sub hInt2).norm (integrable_const _) (hMemAE.mono fun x hx => ?_)
                    dsimp only
                    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
                    have h1 : |deriv (ψ t) x| ≤ Bψ + 1 := (hBψ t ht x).2.1.trans (by linarith)
                    exact mul_le_mul h1 (hN m hm t ht x hx) (abs_nonneg _) (by linarith)
                _ = M * ((Bψ + 1) * (η / (2 * C_b))) := by
                    rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
                _ = η / 2 := by dsimp only [C_b]; field_simp [hM0.ne', (by linarith : Bψ + 1 ≠ 0)]
          _ = η / 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ < η := half_lt_self hη
      -- Combine all limits using `hSplitM`, `hBεEnd0`, `hBεEnd1`!
      have hCombine := ((((tendsto_const_nhds (x := benamouBrenierDual ν ψ)).sub hLimEnd1).add hLimEnd0).add hLimTimeD).add
        (hLim3a.const_mul (1 / 2 : ℝ)) |>.add hLim3b
      have hLimEq : benamouBrenierDual ν ψ - Bε 1 1 + Bε 0 0 +
            ((1 / 2 : ℝ) * Bε 1 1 - (1 / 2 : ℝ) * Bε 0 0) +
            (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
              ((∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
               (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t)))) +
            -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y,
              divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))
                ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) = L_lim := by
        dsimp only [L_lim]; linarith only [hBεEnd0, hBεEnd1]
      rw [hLimEq] at hCombine
      exact hCombine.congr fun m => (hSplitM m).symm
    have hLlimLe : L_lim ≤ A := le_of_tendsto hTendLim (Eventually.of_forall hBoundM)
    -- Apply `regHilbert_cyclic_identity` at every `t ∈ [0, 1]` to rewrite `(1/2)(∬ Dε - ∫ Hε²) = (ε⁴/2) ∭ dν_t³ / (A B C) ≥ 0`!
    have hCyclic (t : ℝ) :
        (1 / 2 : ℝ) * ((∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
          (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t))) =
        (ε ^ 4 / 2) * ∫ x, ∫ y, ∫ z,
          1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))
            ∂ν (clampUnitTime t) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t) := by
      haveI := hFin t
      let μ := ν (clampUnitTime t)
      have hInt3 (F : ℝ → ℝ → ℝ → ℝ) (hFC : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
          Integrable (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2) (μ.prod (μ.prod μ)) := by
        obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
          hFC.continuousOn (s := Icc (-R_s) R_s ×ˢ (Icc (-R_s) R_s ×ˢ Icc (-R_s) R_s))
        refine (integrable_const (max C 0)).mono' hFC.aestronglyMeasurable ?_
        have hMemAE : ∀ᵐ x ∂μ, x ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
        have hAE3 : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂μ.prod (μ.prod μ),
            p ∈ Icc (-R_s) R_s ×ˢ (Icc (-R_s) R_s ×ˢ Icc (-R_s) R_s) :=
          (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).mpr
            (hMemAE.mono fun x hx =>
              ((Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
                (hMemAE.mono fun y hy => hMemAE.mono fun z hz => ⟨hy, hz⟩)).mono fun q hq => ⟨hx, hq⟩)
        filter_upwards [hAE3] with p hp; exact (hC p hp).trans (le_max_left _ 0)
      let g (x y z : ℝ) : ℝ := regHilbertDivDiff ε x y z - regHilbertKernel ε (x - y) * regHilbertKernel ε (x - z)
      have hgC : Continuous (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2.1 p.2.2) :=
        continuous_regHilbertDifference hε
      have hg1 := hInt3 g hgC
      have hg2 := hInt3 (fun x y z => g y z x) (continuous_cyclic_left hgC)
      have hg3 := hInt3 (fun x y z => g z x y) (continuous_cyclic_right hgC)
      have hRot {F : ℝ → ℝ → ℝ → ℝ} (hFC : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
          (∫ p : ℝ × (ℝ × ℝ), F p.1 p.2.1 p.2.2 ∂μ.prod (μ.prod μ)) =
            ∫ p : ℝ × (ℝ × ℝ), F p.2.2 p.1 p.2.1 ∂μ.prod (μ.prod μ) := by
        have hI1 := hInt3 F hFC
        have hI1' : Integrable (Function.uncurry fun (x : ℝ) (q : ℝ × ℝ) => F x q.1 q.2) (μ.prod (μ.prod μ)) := hI1
        have hI2 := hInt3 (fun x y z => F z x y) (continuous_cyclic_right hFC)
        have hSwap : Integrable (fun q : ℝ × ℝ => ∫ x : ℝ, F x q.1 q.2 ∂μ) (μ.prod μ) :=
          hI1.swap.integral_prod_left
        rw [integral_prod _ hI1, integral_integral_swap hI1', integral_prod _ hSwap, integral_prod _ hI2]
        refine integral_congr_ae ?_
        filter_upwards [hI2.prod_right_ae] with y hy
        exact (integral_prod _ hy).symm
      have hCycSum : 3 * (∫ p : ℝ × (ℝ × ℝ), g p.1 p.2.1 p.2.2 ∂μ.prod (μ.prod μ)) =
          ∫ p : ℝ × (ℝ × ℝ), 3 * ε ^ 4 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) * ((p.2.2 - p.1) ^ 2 + ε ^ 2) *
            ((p.1 - p.2.1) ^ 2 + ε ^ 2)) ∂μ.prod (μ.prod μ) := by
        have h1 := hRot hgC
        have h2 := hRot (F := fun x y z => g z x y) (continuous_cyclic_right hgC)
        have hg12 : Integrable (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2.1 p.2.2 + g p.2.1 p.2.2 p.1) (μ.prod (μ.prod μ)) :=
          hg1.add hg2
        have hSumInt := (integral_add hg12 hg3).trans (by rw [integral_add hg1 hg2])
        have hEqPt : (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2.1 p.2.2 + g p.2.1 p.2.2 p.1 + g p.2.2 p.1 p.2.1) =
            fun p => 3 * ε ^ 4 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) * ((p.2.2 - p.1) ^ 2 + ε ^ 2) *
              ((p.1 - p.2.1) ^ 2 + ε ^ 2)) :=
          funext fun ⟨x, y, z⟩ => regHilbert_cyclic_identity hε x y z
        rw [← hEqPt]; linarith only [h1, h2, hSumInt]
      -- Expand LHS `∫ p, g p.1 p.2.1 p.2.2 = ∬ Dε - ∫ Hε²`
      have hX : Continuous (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) := continuous_fst
      have hY : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.1) := continuous_fst.comp continuous_snd
      have hZ : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.2) := continuous_snd.comp continuous_snd
      have hDDInt := hInt3 (fun x y z => regHilbertDivDiff ε x y z)
        (continuous_regHilbertDivDiff_comp hε hX hY hZ)
      have hKKInt := hInt3 (fun x y z => regHilbertKernel ε (x - y) * regHilbertKernel ε (x - z))
        ((continuous_regHilbert_comp hε (hX.sub hY)).mul
          (continuous_regHilbert_comp hε (hX.sub hZ)))
      have hTripKInt := hInt3
        (fun x y z => 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)))
        (continuous_inv_triple_den hε (hY.sub hZ) (hZ.sub hX) (hX.sub hY))
      have hGExpand : (∫ p : ℝ × (ℝ × ℝ), g p.1 p.2.1 p.2.2 ∂μ.prod (μ.prod μ)) =
          (∫ x, ∫ y, Dε t x y ∂μ ∂μ) - (∫ x, (Hε t x) ^ 2 ∂μ) := by
        rw [show (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2.1 p.2.2) =
          fun p => regHilbertDivDiff ε p.1 p.2.1 p.2.2 - regHilbertKernel ε (p.1 - p.2.1) * regHilbertKernel ε (p.1 - p.2.2) from rfl,
          integral_sub hDDInt hKKInt, integral_prod _ hDDInt, integral_prod _ hKKInt]
        congr 1
        · refine integral_congr_ae ?_
          filter_upwards [hDDInt.prod_right_ae] with x hx
          exact integral_prod _ hx
        · refine integral_congr_ae ?_
          filter_upwards [hKKInt.prod_right_ae] with x hx
          rw [integral_prod _ hx]
          have hFac : ∀ y, (∫ z, regHilbertKernel ε (x - y) * regHilbertKernel ε (x - z) ∂μ) =
              regHilbertKernel ε (x - y) * Hε t x := fun y => integral_const_mul _ _
          simp_rw [hFac, integral_mul_const]; dsimp only [Hε]; ring
      have hRHSExpand : (∫ p : ℝ × (ℝ × ℝ), 3 * ε ^ 4 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) * ((p.2.2 - p.1) ^ 2 + ε ^ 2) *
            ((p.1 - p.2.1) ^ 2 + ε ^ 2)) ∂μ.prod (μ.prod μ)) =
          (3 * ε ^ 4) * ∫ x, ∫ y, ∫ z, 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) ∂μ ∂μ ∂μ := by
        have hEq : (fun p : ℝ × (ℝ × ℝ) => 3 * ε ^ 4 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) * ((p.2.2 - p.1) ^ 2 + ε ^ 2) *
            ((p.1 - p.2.1) ^ 2 + ε ^ 2))) =
            fun p => (3 * ε ^ 4) * (1 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) * ((p.2.2 - p.1) ^ 2 + ε ^ 2) *
              ((p.1 - p.2.1) ^ 2 + ε ^ 2))) := funext fun p => by ring
        rw [hEq, integral_const_mul, integral_prod _ hTripKInt]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hTripKInt.prod_right_ae] with x hx
        exact integral_prod _ hx
      rw [hGExpand, hRHSExpand] at hCycSum
      linarith only [hCycSum]
    -- Drop `[0, δ)` and `(1 - δ, 1]` from the nonnegative triple integral, and rewrite on `[δ, 1 - δ]` via `hρWD`!
    have hDrop : (∫ t in δ..(1 - δ), regTripleKernelInt ε (ρ t)) ≤
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1,
          ((∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
           (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t)))) := by
      let f3 (t : ℝ) : ℝ := (1 / 2 : ℝ) * ((∫ x, ∫ y, Dε t x y ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) -
        (∫ x, (Hε t x) ^ 2 ∂ν (clampUnitTime t)))
      have hf3C : Continuous f3 := continuous_const.mul
        ((continuous_double_integral_of_regularLimit hL hReg hDεCont).sub
          (continuous_integral_of_regularLimit hL hReg (F := fun t x => (Hε t x) ^ 2) (hHεCont.pow 2)))
      have hf3NN (t : ℝ) : 0 ≤ f3 t := by
        dsimp only [f3]; rw [hCyclic t]
        exact mul_nonneg (by positivity) (integral_nonneg fun _ => integral_nonneg fun _ =>
          integral_nonneg fun _ => by positivity)
      have hf3Eq (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : f3 t = regTripleKernelInt ε (ρ t) := by
        dsimp only [f3]; rw [hCyclic t]
        have hWDt : ν (clampUnitTime t) = volume.withDensity fun u => ENNReal.ofReal (ρ t u) := (hρWD t ht).2
        have hMeasT : Measurable (ρ t) := hρMeas.comp (measurable_const.prodMk measurable_id)
        have hNNt (x : ℝ) : 0 ≤ ρ t x := hρNN t x
        rw [hWDt]
        unfold regTripleKernelInt
        congr 1
        have hIn1 (x y : ℝ) : (∫ z, 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))
            ∂volume.withDensity fun u => ENNReal.ofReal (ρ t u)) =
            ∫ z : ℝ, ρ t z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) := by
          rw [integral_withDensity_eq_integral_toReal_smul hMeasT.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          congr 1; funext z; rw [ENNReal.toReal_ofReal (hNNt z), smul_eq_mul]; ring
        simp_rw [hIn1]
        have hIn2 (x : ℝ) : (∫ y, (∫ z : ℝ, ρ t z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)))
            ∂volume.withDensity fun u => ENNReal.ofReal (ρ t u)) =
            ∫ y : ℝ, ∫ z : ℝ, ρ t y * ρ t z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) := by
          rw [integral_withDensity_eq_integral_toReal_smul hMeasT.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          congr 1; funext y
          rw [ENNReal.toReal_ofReal (hNNt y), smul_eq_mul, ← integral_const_mul]
          congr 1; funext z; ring
        simp_rw [hIn2]
        rw [integral_withDensity_eq_integral_toReal_smul hMeasT.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        congr 1; funext x
        rw [ENNReal.toReal_ofReal (hNNt x), smul_eq_mul, ← integral_const_mul]
        congr 1; funext y; rw [← integral_const_mul]; congr 1; funext z; ring
      have hCongrD : (∫ t in δ..(1 - δ), regTripleKernelInt ε (ρ t)) = ∫ t in δ..(1 - δ), f3 t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le (by linarith)] at ht
        exact (hf3Eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm
      rw [hCongrD, ← intervalIntegral.integral_const_mul]
      have hS1 := intervalIntegral.integral_add_adjacent_intervals
        (hf3C.intervalIntegrable (μ := volume) 0 δ) (hf3C.intervalIntegrable (μ := volume) δ 1)
      have hS2 := intervalIntegral.integral_add_adjacent_intervals
        (hf3C.intervalIntegrable (μ := volume) δ (1 - δ)) (hf3C.intervalIntegrable (μ := volume) (1 - δ) 1)
      have hNN1 : 0 ≤ ∫ t in (0 : ℝ)..δ, f3 t :=
        intervalIntegral.integral_nonneg hδ0.le fun t _ => hf3NN t
      have hNN2 : 0 ≤ ∫ t in (1 - δ)..1, f3 t :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => hf3NN t
      change (∫ t in δ..(1 - δ), f3 t) ≤ ∫ t in (0 : ℝ)..1, f3 t
      linarith only [hS1, hS2, hNN1, hNN2]
    dsimp only [L_lim] at hLlimLe
    linarith only [hLlimLe, hDrop]

set_option maxHeartbeats 8000000 in
/-- Key Step 2 for `matytsinDual_lower_bound`: sending `ε → 0⁺` for fixed `ψ` and `δ ∈ (0, 1/4)`. -/
private theorem matytsinDual_deltaStep {L A B_end R_end : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ} {ρ₀ ρ₁ : ℝ → ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    (hBend : 0 ≤ B_end) (hRend : 0 ≤ R_end)
    (hρ₀M : Measurable ρ₀) (hρ₁M : Measurable ρ₁)
    (hρ₀WD : ν unitTimeZero = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)))
    (hρ₁WD : ν unitTimeOne = volume.withDensity (fun x => ENNReal.ofReal (ρ₁ x)))
    (hρ₀Bnd : ∀ x, 0 ≤ ρ₀ x ∧ ρ₀ x ≤ B_end) (hρ₁Bnd : ∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ B_end)
    (hρ₀Supp : ∀ x, R_end < |x| → ρ₀ x = 0) (hρ₁Supp : ∀ x, R_end < |x| → ρ₁ x = 0)
    (hUpper : ∀ φ : ℝ → ℝ → ℝ, SmoothCompactTest φ → matytsinDualJ ν φ ≤ A)
    (ψ : ℝ → ℝ → ℝ) (hψ : SmoothCompactTest ψ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    let ρ := regularLimitDensity ν
    let M : ℝ := L ^ (3 / 2 : ℝ)
    let Bψ := Classical.choose hψ.uniform_bounds
    benamouBrenierDual ν ψ +
      (Real.pi ^ 2 / 6) * (∫ t in δ..(1 - δ), ∫ x : ℝ, (ρ t x) ^ 3) +
      logEnergy ρ₁ - logEnergy ρ₀ ≤
    A + δ * Bψ * M ^ 2 := by
  intro ρ M Bψ
  have hM0 : 0 < M := Real.rpow_pos_of_pos (by linarith) _
  let R_s : ℝ := Classical.choose hReg.compactSupport
  have hRsPos : 0 < R_s := (Classical.choose_spec hReg.compactSupport).1
  have hSuppν : ∀ t : UnitTime, ν t (Icc (-R_s) R_s)ᶜ = 0 :=
    (Classical.choose_spec hReg.compactSupport).2
  obtain ⟨hρMeas, hρNN, ⟨R_ρ, hRρPos, hρSupp⟩, hρUnifBnd, hρWD⟩ := regularLimitDensity_props hL hReg
  have hFin (s : ℝ) : IsFiniteMeasure (ν (clampUnitTime s)) :=
    ⟨by rw [hReg.total]; exact ENNReal.ofReal_lt_top⟩
  have hEpsStep (ψ' : ℝ → ℝ → ℝ) (hψ' : SmoothCompactTest ψ')
      {ε : ℝ} (hε : 0 < ε) {δ' : ℝ} (hδ0' : 0 < δ') (hδ1' : δ' < 1 / 4) :=
    matytsinDual_epsStep (R_end := R_end) hL hReg hρ₀M hρ₁M hρ₀WD hρ₁WD hρ₀Bnd hρ₁Bnd hUpper ψ' hψ' hε hδ0' hδ1'
  · have hBψ0 : 0 ≤ Bψ := (Classical.choose_spec hψ.uniform_bounds).1
    have hBψ := (Classical.choose_spec hψ.uniform_bounds).2
    obtain ⟨C_δ, hCδPos, hCδBnd⟩ := hρUnifBnd δ ⟨hδ0, by linarith⟩
    -- Limit 1: `∫_δ^{1-δ} regTripleKernelInt ε (ρ t) dt → (π²/6) ∫_δ^{1-δ} ∫ (ρ t x)³ dx dt` by DCT
    have hLimCube : Tendsto (fun ε : ℝ => ∫ t in δ..(1 - δ), regTripleKernelInt ε (ρ t)) (𝓝[>] 0)
        (𝓝 ((Real.pi ^ 2 / 6) * ∫ t in δ..(1 - δ), ∫ x : ℝ, (ρ t x) ^ 3)) := by
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le (by linarith : δ ≤ 1 - δ)]
      have hEqLHS : (fun ε : ℝ => ∫ t in δ..(1 - δ), regTripleKernelInt ε (ρ t)) =
          fun ε => ∫ t in Ioc δ (1 - δ), regTripleKernelInt ε (ρ t) :=
        funext fun ε => intervalIntegral.integral_of_le (by linarith)
      rw [hEqLHS]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (Real.pi ^ 2 / 6) * C_δ ^ 2 * M)
        ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := hε
        -- Measurability of `t ↦ regTripleKernelInt ε (ρ t)` on `Ioc δ (1 - δ)`
        have hEqOn : EqOn (fun t => regTripleKernelInt ε (ρ t))
            (fun t => (ε ^ 4 / 2) * ∫ x, ∫ y, ∫ z,
              1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))
                ∂ν (clampUnitTime t) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) (Ioc δ (1 - δ)) := by
          intro t ht
          dsimp only
          have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hδ0.trans ht.1, ht.2.trans_lt (by linarith)⟩
          have hWDt : ν (clampUnitTime t) = volume.withDensity fun u => ENNReal.ofReal (ρ t u) := (hρWD t htIoo).2
          have hMeasT : Measurable (ρ t) := hρMeas.comp (measurable_const.prodMk measurable_id)
          rw [hWDt]; unfold regTripleKernelInt; congr 1
          have hIn1 (x y : ℝ) : (∫ z, 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))
              ∂volume.withDensity fun u => ENNReal.ofReal (ρ t u)) =
              ∫ z : ℝ, ρ t z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) := by
            rw [integral_withDensity_eq_integral_toReal_smul hMeasT.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
            congr 1; funext z; rw [ENNReal.toReal_ofReal (hρNN t z), smul_eq_mul]; ring
          simp_rw [hIn1]
          have hIn2 (x : ℝ) : (∫ y, (∫ z : ℝ, ρ t z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)))
              ∂volume.withDensity fun u => ENNReal.ofReal (ρ t u)) =
              ∫ y : ℝ, ∫ z : ℝ, ρ t y * ρ t z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) := by
            rw [integral_withDensity_eq_integral_toReal_smul hMeasT.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
            congr 1; funext y; rw [ENNReal.toReal_ofReal (hρNN t y), smul_eq_mul, ← integral_const_mul]; congr 1; funext z; ring
          simp_rw [hIn2]
          rw [integral_withDensity_eq_integral_toReal_smul hMeasT.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          congr 1; funext x; rw [ENNReal.toReal_ofReal (hρNN t x), smul_eq_mul, ← integral_const_mul]
          congr 1; funext y; rw [← integral_const_mul]; congr 1; funext z; ring
        have hCont3 : Continuous (fun t => (ε ^ 4 / 2) * ∫ x, ∫ y, ∫ z,
            1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))
              ∂ν (clampUnitTime t) ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) := by
          -- Continuity via `continuous_double_integral_of_regularLimit` on `t ↦ ∫ z, ... ∂ν_t`
          have hKCont : Continuous (fun p : ℝ × (ℝ × ℝ) => ∫ z,
              1 / (((p.2.2 - z) ^ 2 + ε ^ 2) * ((z - p.2.1) ^ 2 + ε ^ 2) * ((p.2.1 - p.2.2) ^ 2 + ε ^ 2))
                ∂ν (clampUnitTime p.1)) := by
            rw [continuous_iff_continuousAt]; intro ⟨t₀, x₀, y₀⟩; rw [Metric.continuousAt_iff]; intro η hη
            let K3 (q : (ℝ × ℝ) × ℝ) : ℝ :=
              1 / (((q.1.2 - q.2) ^ 2 + ε ^ 2) * ((q.2 - q.1.1) ^ 2 + ε ^ 2) * ((q.1.1 - q.1.2) ^ 2 + ε ^ 2))
            have hK3C : Continuous K3 :=
              continuous_inv_triple_den hε0 ((continuous_snd.comp continuous_fst).sub continuous_snd)
                (continuous_snd.sub (continuous_fst.comp continuous_fst))
                ((continuous_fst.comp continuous_fst).sub (continuous_snd.comp continuous_fst))
            let Kbox : Set ((ℝ × ℝ) × ℝ) := (Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (y₀ - 1) (y₀ + 1)) ×ˢ Icc (-R_s) R_s
            have hUC := (isCompact_Icc.prod isCompact_Icc |>.prod isCompact_Icc).uniformContinuousOn_of_continuous
              hK3C.continuousOn (s := Kbox)
            rw [Metric.uniformContinuousOn_iff] at hUC
            obtain ⟨δ₁, hδ₁Pos, hδ₁⟩ := hUC (η / (2 * (M + 1))) (by positivity)
            have hSl := continuous_integral_of_regularLimit hL hReg (F := fun _ z => K3 ((x₀, y₀), z))
              (hK3C.comp ((continuous_const (y := (x₀, y₀))).prodMk continuous_snd))
            obtain ⟨δ₂, hδ₂Pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hSl.continuousAt (x := t₀)) (η / 2) (half_pos hη)
            refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁Pos hδ₂Pos) zero_lt_one, fun ⟨t, x, y⟩ htxy => ?_⟩
            have hD : max |t - t₀| (max |x - x₀| |y - y₀|) < min (min δ₁ δ₂) 1 := by
              simpa only [Prod.dist_eq, Real.dist_eq] using htxy
            have hDt : |t - t₀| < min (min δ₁ δ₂) 1 := (le_max_left _ _).trans_lt hD
            have hDxy : max |x - x₀| |y - y₀| < min (min δ₁ δ₂) 1 := (le_max_right _ _).trans_lt hD
            have hDx1 : |x - x₀| < 1 := ((le_max_left _ _).trans_lt hDxy).trans_le (min_le_right _ _)
            have hDy1 : |y - y₀| < 1 := ((le_max_right _ _).trans_lt hDxy).trans_le (min_le_right _ _)
            have hDxyδ₁ : max |x - x₀| |y - y₀| < δ₁ := hDxy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
            have hDtδ₂ : dist t t₀ < δ₂ := by rw [Real.dist_eq]; exact hDt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
            haveI := hFin t
            have hMemAE : ∀ᵐ z ∂ν (clampUnitTime t), z ∈ Icc (-R_s) R_s := by rw [ae_iff]; exact hSuppν _
            have hIntK (u v : ℝ) : Integrable (fun z => K3 ((u, v), z)) (ν (clampUnitTime t)) :=
              (integrable_const (1 / ε ^ 6)).mono' (hK3C.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                (ae_of_all _ fun z => by
                  rw [Real.norm_eq_abs]; dsimp only [K3]
                  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
                  have h1 : ε ^ 2 ≤ (v - z) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
                  have h2 : ε ^ 2 ≤ (z - u) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
                  have h3 : ε ^ 2 ≤ (u - v) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
                  have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
                  have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
                  linarith only [h123, show ε ^ 2 * ε ^ 2 * ε ^ 2 = ε ^ 6 by ring])
            have hStep1 : |(∫ z, K3 ((x, y), z) ∂ν (clampUnitTime t)) - (∫ z, K3 ((x₀, y₀), z) ∂ν (clampUnitTime t))| ≤ η / 2 := by
              rw [← integral_sub (hIntK x y) (hIntK x₀ y₀)]
              calc |∫ z, (K3 ((x, y), z) - K3 ((x₀, y₀), z)) ∂ν (clampUnitTime t)|
                  ≤ ∫ z, ‖K3 ((x, y), z) - K3 ((x₀, y₀), z)‖ ∂ν (clampUnitTime t) := by
                    exact abs_integral_le_integral_abs' _
                _ ≤ ∫ _, (η / (2 * (M + 1))) ∂ν (clampUnitTime t) := by
                    refine integral_mono_ae ((hIntK x y).sub (hIntK x₀ y₀)).norm (integrable_const _) (hMemAE.mono fun z hz => ?_)
                    have h1 : ((x, y), z) ∈ Kbox := ⟨⟨⟨by linarith [(abs_lt.mp hDx1).1], by linarith [(abs_lt.mp hDx1).2]⟩,
                      ⟨by linarith [(abs_lt.mp hDy1).1], by linarith [(abs_lt.mp hDy1).2]⟩⟩, hz⟩
                    have h0 : ((x₀, y₀), z) ∈ Kbox := ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hz⟩
                    have hD : dist ((x, y), z) ((x₀, y₀), z) < δ₁ := by
                      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
                      exact hDxyδ₁
                    have hCl := hδ₁ _ h1 _ h0 hD; rw [Real.dist_eq] at hCl; dsimp only; rw [Real.norm_eq_abs]; exact hCl.le
                _ = M * (η / (2 * (M + 1))) := by
                    rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]
                _ ≤ η / 2 := by
                    have hFrac : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                    calc M * (η / (2 * (M + 1))) = (M / (M + 1)) * (η / 2) := by field_simp [(by linarith : M + 1 ≠ 0)]
                      _ ≤ 1 * (η / 2) := mul_le_mul_of_nonneg_right hFrac (by positivity)
                      _ = η / 2 := one_mul _
            have hStep2 : |(∫ z, K3 ((x₀, y₀), z) ∂ν (clampUnitTime t)) - (∫ z, K3 ((x₀, y₀), z) ∂ν (clampUnitTime t₀))| < η / 2 := by
              simpa [Real.dist_eq, K3] using hδ₂ hDtδ₂
            rw [Real.dist_eq]
            exact lt_of_le_of_lt (abs_sub_le _ _ _) (by linarith only [hStep1, hStep2])
          exact continuous_const.mul (continuous_double_integral_of_regularLimit hL hReg hKCont)
        exact (hCont3.aestronglyMeasurable.restrict).congr ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => (hEqOn ht).symm)
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε0 : 0 < ε := hε
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        have htIcc : t ∈ Icc δ (1 - δ) := Ioc_subset_Icc_self ht
        have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hδ0.trans ht.1, ht.2.trans_lt (by linarith)⟩
        have hIntT := (hρWD t htIoo).1
        have hBndT (x : ℝ) : |ρ t x| ≤ C_δ := by rw [abs_of_nonneg (hρNN t x)]; exact hCδBnd t htIcc x
        have hMassT : (∫ x : ℝ, |ρ t x|) = M := by
          have hEq : (∫ x : ℝ, |ρ t x|) = ∫ x : ℝ, ρ t x := integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (hρNN t x))
          rw [hEq]
          have hTot := hReg.total (clampUnitTime t)
          rw [(hρWD t htIoo).2, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal hIntT (ae_of_all _ fun x => hρNN t x)] at hTot
          exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hρNN t)) hM0.le).mp hTot
        rw [Real.norm_eq_abs, abs_of_nonneg (by
          unfold regTripleKernelInt
          exact mul_nonneg (by positivity) (integral_nonneg fun x => integral_nonneg fun y =>
            integral_nonneg fun z => div_nonneg (mul_nonneg (mul_nonneg (hρNN t x) (hρNN t y)) (hρNN t z)) (by positivity)))]
        -- Bound `ρ y * ρ z ≤ C_δ²` inside `regTripleKernelInt ε (ρ t)`!
        unfold regTripleKernelInt
        rw [← integral_const_mul]
        have hPtBnd (x : ℝ) : (ε ^ 4 / 2) * ∫ y : ℝ, ∫ z : ℝ,
            ρ t x * ρ t y * ρ t z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) ≤
            (Real.pi ^ 2 / 6) * C_δ ^ 2 * ρ t x := by
          have hInv (c : ℝ) : Integrable (fun u : ℝ => ((u - c) ^ 2 + ε ^ 2)⁻¹) volume := by
            have h1 := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hε0.ne')).comp_sub_right c
            refine (h1.const_mul (ε ^ 2)⁻¹).congr (ae_of_all _ fun u => ?_)
            have hNe : (u - c) ^ 2 + ε ^ 2 ≠ 0 := by positivity
            field_simp [hε0.ne', hNe]; ring
          have hKIntY : Integrable (fun y : ℝ => ∫ z : ℝ,
              1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) volume := by
            have hInvFlip : Integrable (fun y : ℝ => ((x - y) ^ 2 + ε ^ 2)⁻¹) volume :=
              (hInv x).congr (ae_of_all _ fun y => by dsimp only; rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring])
            have hDom : Integrable (fun p : ℝ × ℝ => ((ε ^ 2)⁻¹ * ((x - p.1) ^ 2 + ε ^ 2)⁻¹) * ((p.2 - x) ^ 2 + ε ^ 2)⁻¹)
                (volume.prod volume) :=
              (hInvFlip.const_mul (ε ^ 2)⁻¹).mul_prod (hInv x)
            have hP : Integrable (fun p : ℝ × ℝ => 1 / (((p.1 - p.2) ^ 2 + ε ^ 2) * ((p.2 - x) ^ 2 + ε ^ 2) * ((x - p.1) ^ 2 + ε ^ 2)))
                (volume.prod volume) := by
              have hQuot : Continuous (fun p : ℝ × ℝ => 1 / (((p.1 - p.2) ^ 2 + ε ^ 2) *
                  ((p.2 - x) ^ 2 + ε ^ 2) * ((x - p.1) ^ 2 + ε ^ 2))) :=
                continuous_inv_triple_den hε0 (continuous_fst.sub continuous_snd)
                  (continuous_snd.sub (continuous_const (y := x)))
                  ((continuous_const (y := x)).sub continuous_fst)
              refine hDom.mono' hQuot.aestronglyMeasurable (ae_of_all _ fun p => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have h1 : ε ^ 2 ≤ (p.1 - p.2) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
              have hPos2 : 0 < (p.2 - x) ^ 2 + ε ^ 2 := by positivity
              have hPos3 : 0 < (x - p.1) ^ 2 + ε ^ 2 := by positivity
              rw [show ((ε ^ 2)⁻¹ * ((x - p.1) ^ 2 + ε ^ 2)⁻¹) * ((p.2 - x) ^ 2 + ε ^ 2)⁻¹ =
                1 / (ε ^ 2 * ((p.2 - x) ^ 2 + ε ^ 2) * ((x - p.1) ^ 2 + ε ^ 2)) by field_simp [hε0.ne', hPos2.ne', hPos3.ne'],
                div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [mul_pos hPos2 hPos3]
            exact hP.integral_prod_left
          have hStepY (y : ℝ) : (∫ z : ℝ, ρ t x * ρ t y * ρ t z /
              (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) ≤
              (C_δ ^ 2 * ρ t x) * ∫ z : ℝ, 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) := by
            rw [← integral_const_mul]
            have hQuot : Continuous (fun z : ℝ => 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) *
                ((x - y) ^ 2 + ε ^ 2))) :=
              continuous_inv_triple_den hε0 ((continuous_const (y := y)).sub continuous_id)
                (continuous_id.sub (continuous_const (y := x))) (continuous_const (y := x - y))
            have hKZ : Integrable (fun z : ℝ => 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) volume := by
              refine ((hInv x).const_mul (1 / ε ^ 4)).mono' hQuot.aestronglyMeasurable (ae_of_all _ fun z => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have h1 : ε ^ 2 ≤ (y - z) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
              have h3 : ε ^ 2 ≤ (x - y) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
              have h2 : 0 < (z - x) ^ 2 + ε ^ 2 := by positivity
              rw [show 1 / ε ^ 4 * ((z - x) ^ 2 + ε ^ 2)⁻¹ = 1 / (ε ^ 4 * ((z - x) ^ 2 + ε ^ 2)) by field_simp [hε0.ne', h2.ne'],
                div_le_div_iff₀ (by positivity) (by positivity)]
              have h13 := mul_le_mul h1 h3 (by positivity) (by positivity)
              nlinarith [h13, h2]
            have hDensity : Measurable (ρ t) :=
              hρMeas.comp ((measurable_const (a := t)).prodMk measurable_id)
            have hIntZ : Integrable (fun z : ℝ => ρ t x * ρ t y * ρ t z /
                (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) volume :=
              (hKZ.const_mul (C_δ ^ 2 * ρ t x)).mono'
                (show AEStronglyMeasurable (fun z => ρ t x * ρ t y * ρ t z /
                    (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) volume from by
                  simpa only [div_eq_mul_inv, one_mul, Pi.mul_def] using! ((hDensity.const_mul (ρ t x * ρ t y)).mul
                    hQuot.measurable).aestronglyMeasurable)
                (ae_of_all _ fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hρNN t x) (hρNN t y)) (hρNN t z)) (by positivity)), mul_one_div]
                  have hYZ : ρ t y * ρ t z ≤ C_δ ^ 2 := by rw [sq]; exact mul_le_mul (hCδBnd t htIcc y) (hCδBnd t htIcc z) (hρNN t z) hCδPos.le
                  exact div_le_div_of_nonneg_right (by nlinarith [hYZ, hρNN t x]) (by positivity))
            refine integral_mono hIntZ (hKZ.const_mul _) fun z => ?_
            have hYZ : ρ t y * ρ t z ≤ C_δ ^ 2 := by rw [sq]; exact mul_le_mul (hCδBnd t htIcc y) (hCδBnd t htIcc z) (hρNN t z) hCδPos.le
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith [hYZ, hρNN t x]) (by positivity)
          have hIntY' : Integrable (fun y : ℝ => ∫ z : ℝ, ρ t x * ρ t y * ρ t z /
              (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) volume :=
            (hKIntY.const_mul (C_δ ^ 2 * ρ t x)).mono'
              (((measurable_const.mul (hρMeas.comp (measurable_const.prodMk measurable_fst))).mul
                (hρMeas.comp (measurable_const.prodMk measurable_snd))).div
                (((((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const).mul
                  (((measurable_snd.sub measurable_const).pow_const 2).add measurable_const)).mul
                  (((measurable_const.sub measurable_fst).pow_const 2).add measurable_const))).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
              (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z =>
                  div_nonneg (mul_nonneg (mul_nonneg (hρNN t x) (hρNN t y)) (hρNN t z)) (by positivity))]
                exact hStepY y)
          calc (ε ^ 4 / 2) * ∫ y : ℝ, ∫ z : ℝ, ρ t x * ρ t y * ρ t z /
                  (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))
              ≤ (ε ^ 4 / 2) * ∫ y : ℝ, (C_δ ^ 2 * ρ t x) * ∫ z : ℝ,
                  1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) :=
                mul_le_mul_of_nonneg_left (integral_mono hIntY' (hKIntY.const_mul _) hStepY) (by positivity)
            _ = (C_δ ^ 2 * ρ t x) * ((ε ^ 4 / 2) * ∫ y : ℝ, ∫ z : ℝ,
                  1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) := by
                rw [integral_const_mul]; ring
            _ = (Real.pi ^ 2 / 6) * C_δ ^ 2 * ρ t x := by rw [regTripleKernel_inner_exact hε0 x]; ring
        calc (∫ x : ℝ, (ε ^ 4 / 2) * ∫ y : ℝ, ∫ z : ℝ,
                ρ t x * ρ t y * ρ t z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)))
            ≤ ∫ x : ℝ, (Real.pi ^ 2 / 6) * C_δ ^ 2 * ρ t x := by
              have hIntLHS : Integrable (fun x : ℝ => (ε ^ 4 / 2) * ∫ y : ℝ, ∫ z : ℝ,
                  ρ t x * ρ t y * ρ t z / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2))) volume := by
                refine (hIntT.const_mul ((Real.pi ^ 2 / 6) * C_δ ^ 2)).mono' ?_ (ae_of_all _ fun x => ?_)
                · have hMeas3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
                      ρ t p.1.1 * ρ t p.1.2 * ρ t p.2 /
                        (((p.1.2 - p.2) ^ 2 + ε ^ 2) * ((p.2 - p.1.1) ^ 2 + ε ^ 2) * ((p.1.1 - p.1.2) ^ 2 + ε ^ 2))) :=
                    ((((hρMeas.comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))).mul
                      (hρMeas.comp (measurable_const.prodMk (measurable_snd.comp measurable_fst)))).mul
                      (hρMeas.comp (measurable_const.prodMk measurable_snd))).div
                      ((((((measurable_snd.comp measurable_fst).sub measurable_snd).pow_const 2).add measurable_const).mul
                        (((measurable_snd.sub (measurable_fst.comp measurable_fst)).pow_const 2).add measurable_const)).mul
                        ((((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).pow_const 2).add measurable_const)))
                  exact (hMeas3.stronglyMeasurable.integral_prod_right.integral_prod_right.const_mul _).aestronglyMeasurable
                · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
                    (integral_nonneg fun _ => integral_nonneg fun _ => div_nonneg (mul_nonneg (mul_nonneg (hρNN t _) (hρNN t _)) (hρNN t _)) (by positivity)))]
                  exact hPtBnd x
              exact integral_mono hIntLHS (hIntT.const_mul _) hPtBnd
          _ = (Real.pi ^ 2 / 6) * C_δ ^ 2 * ∫ x : ℝ, ρ t x := integral_const_mul _ _
          _ = (Real.pi ^ 2 / 6) * C_δ ^ 2 * M := by
              have hEq : (∫ x : ℝ, ρ t x) = M := by
                have h1 := hMassT; rw [← h1]; exact integral_congr_ae (ae_of_all _ fun x => (abs_of_nonneg (hρNN t x)).symm)
              rw [hEq]
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        have htIcc : t ∈ Icc δ (1 - δ) := Ioc_subset_Icc_self ht
        have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hδ0.trans ht.1, ht.2.trans_lt (by linarith)⟩
        exact tendsto_triple_kernel_cube_of_bounded hCδPos.le (hρWD t htIoo).1 fun x => ⟨hρNN t x, hCδBnd t htIcc x⟩
    -- Limit 2: `regLogEnergy ε ρ₁ → logEnergy ρ₁` and `regLogEnergy ε ρ₀ → logEnergy ρ₀`
    have hLimE1 : Tendsto (fun ε : ℝ => regLogEnergy ε ρ₁) (𝓝[>] 0) (𝓝 (logEnergy ρ₁)) :=
      tendsto_regLogEnergy hRend hBend hρ₁M hρ₁Supp fun x => by rw [abs_of_nonneg (hρ₁Bnd x).1]; exact (hρ₁Bnd x).2
    have hLimE0 : Tendsto (fun ε : ℝ => regLogEnergy ε ρ₀) (𝓝[>] 0) (𝓝 (logEnergy ρ₀)) :=
      tendsto_regLogEnergy hRend hBend hρ₀M hρ₀Supp fun x => by rw [abs_of_nonneg (hρ₀Bnd x).1]; exact (hρ₀Bnd x).2
    -- Error bound: `(1/2) ∫₀¹ ∬ |D_ψ| * (ε² / ((x-y)² + ε²)) dν_t² ≤ δ * Bψ * M² + (π/2) * Bψ * C_δ * M * ε`!
    have hErrBnd {ε : ℝ} (hε : 0 < ε) :
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x, ∫ y,
          divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))
            ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)) ≤
          δ * Bψ * M ^ 2 + (Real.pi / 2) * Bψ * C_δ * M * ε := by
      let gErr (t : ℝ) : ℝ := ∫ x, ∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))
        ∂ν (clampUnitTime t) ∂ν (clampUnitTime t)
      have hgErrC : Continuous gErr := continuous_double_integral_of_regularLimit hL hReg
        (hψ.continuous_divDiffSpatial.mul (continuous_epsRatio_comp hε
          ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd))))
      have hDDbnd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x y : ℝ) : |divDiffSpatial ψ t x y| ≤ Bψ := by
        rw [divDiffSpatial_eq_integral ((hψ.hSpaceCD t).of_le (by norm_num))]
        calc |∫ θ in (0 : ℝ)..1, deriv (deriv (ψ t)) (y + θ * (x - y))|
            ≤ ∫ θ in (0 : ℝ)..1, |deriv (deriv (ψ t)) (y + θ * (x - y))| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, Bψ :=
              intervalIntegral.integral_mono_on zero_le_one
                ((hψ.hCont2.comp (continuous_const.prodMk (continuous_const.add (continuous_id.mul continuous_const)))).abs.intervalIntegrable 0 1)
                intervalIntegrable_const fun θ _ => (hBψ t ht _).2.2.1
          _ = Bψ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hBndAll (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : gErr t ≤ Bψ * M ^ 2 := by
        haveI := hFin t
        have hIn (x : ℝ) : (∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t)) ≤ Bψ * M := by
          have hIntY : Integrable (fun y => divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))) (ν (clampUnitTime t)) :=
            (integrable_const Bψ).mono'
              ((hψ.continuous_divDiffSpatial.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
                (continuous_epsRatio_comp hε (continuous_const.sub continuous_id))).aestronglyMeasurable
              (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]
                have hF1 : ε ^ 2 / ((x - y) ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
                calc |divDiffSpatial ψ t x y| * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ≤ Bψ * 1 := mul_le_mul (hDDbnd t ht x y) hF1 (by positivity) hBψ0
                  _ = Bψ := mul_one _)
          calc (∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t))
              ≤ ∫ _, Bψ ∂ν (clampUnitTime t) := integral_mono hIntY (integrable_const Bψ) fun y => by
                have hF1 : ε ^ 2 / ((x - y) ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
                exact (le_abs_self _).trans (by rw [abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]; exact (mul_le_mul (hDDbnd t ht x y) hF1 (by positivity) hBψ0).trans_eq (mul_one _))
            _ = Bψ * M := by rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]; ring
        have hIntX : Integrable (fun x => ∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t))
            (ν (clampUnitTime t)) := by
          have hContX : Continuous (fun x => ∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t)) := by
            refine continuous_of_dominated (F := fun x y => divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)))
              (bound := fun _ => Bψ)
              (fun x => ((hψ.continuous_divDiffSpatial.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
                (continuous_epsRatio_comp hε (continuous_const.sub continuous_id))).aestronglyMeasurable)
              (fun x => ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]
                have hF1 : ε ^ 2 / ((x - y) ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
                exact (mul_le_mul (hDDbnd t ht x y) hF1 (by positivity) hBψ0).trans_eq (mul_one _))
              (integrable_const Bψ)
              (ae_of_all _ fun y => (hψ.continuous_divDiffSpatial.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).mul
                (continuous_epsRatio_comp hε (continuous_id.sub continuous_const)))
          refine (integrable_const (Bψ * M)).mono' hContX.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          have hIntY : Integrable (fun y => divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))) (ν (clampUnitTime t)) :=
            (integrable_const Bψ).mono'
              ((hψ.continuous_divDiffSpatial.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
                (continuous_epsRatio_comp hε (continuous_const.sub continuous_id))).aestronglyMeasurable
              (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]
                have hF1 : ε ^ 2 / ((x - y) ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
                exact (mul_le_mul (hDDbnd t ht x y) hF1 (by positivity) hBψ0).trans_eq (mul_one _))
          calc ‖∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t)‖
              ≤ ∫ y, ‖divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))‖ ∂ν (clampUnitTime t) := norm_integral_le_integral_norm _
            _ ≤ ∫ _, Bψ ∂ν (clampUnitTime t) := integral_mono hIntY.norm (integrable_const Bψ) fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]
                have hF1 : ε ^ 2 / ((x - y) ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
                exact (mul_le_mul (hDDbnd t ht x y) hF1 (by positivity) hBψ0).trans_eq (mul_one _)
            _ = Bψ * M := by rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]; ring
        calc gErr t ≤ ∫ _, (Bψ * M) ∂ν (clampUnitTime t) := integral_mono hIntX (integrable_const _) hIn
          _ = Bψ * M ^ 2 := by rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]; ring
      have hBndInt (t : ℝ) (ht : t ∈ Icc δ (1 - δ)) : gErr t ≤ Real.pi * Bψ * C_δ * M * ε := by
        have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hδ0.trans_le ht.1, ht.2.trans_lt (by linarith)⟩
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨htIoo.1.le, htIoo.2.le⟩
        haveI := hFin t
        have hMeasT : Measurable (ρ t) := hρMeas.comp (measurable_const.prodMk measurable_id)
        have hLorentz (x : ℝ) : (∫ y : ℝ, ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) = Real.pi * ε := by
          have h1 := integral_sub_left_eq_self (fun u : ℝ => ε ^ 2 / (u ^ 2 + ε ^ 2)) volume x
          rw [h1]
          have hSc := Measure.integral_comp_mul_left (g := fun u : ℝ => ε ^ 2 / (u ^ 2 + ε ^ 2)) ε
          rw [abs_inv, abs_of_pos hε, smul_eq_mul] at hSc
          have hEq : (∫ u : ℝ, ε ^ 2 / ((ε * u) ^ 2 + ε ^ 2)) = ∫ u : ℝ, (1 + u ^ 2)⁻¹ := by
            congr 1; funext u
            have h1 : 1 + u ^ 2 ≠ 0 := by positivity
            have h2 : (ε * u) ^ 2 + ε ^ 2 ≠ 0 := by positivity
            field_simp [hε.ne', h1, h2]; ring
          rw [hEq, integral_univ_inv_one_add_sq] at hSc
          have := congrArg (ε * ·) hSc
          rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at this
          linarith only [this]
        have hIn (x : ℝ) : (∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t)) ≤
            Real.pi * Bψ * C_δ * ε := by
          rw [(hρWD t htIoo).2, integral_withDensity_eq_integral_toReal_smul hMeasT.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          have hIntLor : Integrable (fun y : ℝ => ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) volume := by
            have h1 := (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hε.ne')).comp_sub_right x
            refine (h1.congr (ae_of_all _ fun y => ?_))
            have hNe : (x - y) ^ 2 + ε ^ 2 ≠ 0 := by positivity
            field_simp [hε.ne', hNe]; ring
          have hIntY : Integrable (fun y : ℝ => (ENNReal.ofReal (ρ t y)).toReal •
              (divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)))) volume :=
            (hIntLor.const_mul (Bψ * C_δ)).mono'
              ((hMeasT.ennreal_ofReal.ennreal_toReal).smul
                ((hψ.continuous_divDiffSpatial.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
                  (continuous_epsRatio_comp hε (continuous_const.sub continuous_id))).measurable).aestronglyMeasurable
              (ae_of_all _ fun y => by
                rw [ENNReal.toReal_ofReal (hρNN t y), smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (hρNN t y), abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]
                calc ρ t y * (|divDiffSpatial ψ t x y| * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)))
                    ≤ C_δ * (Bψ * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))) :=
                      mul_le_mul (hCδBnd t ht y) (mul_le_mul_of_nonneg_right (hDDbnd t ht01 x y) (by positivity))
                        (by positivity) hCδPos.le
                  _ = Bψ * C_δ * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) := by ring)
          calc (∫ y : ℝ, (ENNReal.ofReal (ρ t y)).toReal • (divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))))
              ≤ ∫ y : ℝ, (Bψ * C_δ) * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) :=
                integral_mono hIntY (hIntLor.const_mul _) fun y => by
                  rw [ENNReal.toReal_ofReal (hρNN t y), smul_eq_mul]
                  exact (le_abs_self _).trans (by
                    rw [abs_mul, abs_mul, abs_of_nonneg (hρNN t y), abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]
                    calc ρ t y * (|divDiffSpatial ψ t x y| * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)))
                        ≤ C_δ * (Bψ * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))) :=
                          mul_le_mul (hCδBnd t ht y) (mul_le_mul_of_nonneg_right (hDDbnd t ht01 x y) (by positivity))
                            (by positivity) hCδPos.le
                      _ = Bψ * C_δ * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) := by ring)
            _ = (Bψ * C_δ) * (Real.pi * ε) := by rw [integral_const_mul, hLorentz x]
            _ = Real.pi * Bψ * C_δ * ε := by ring
        have hIntX : Integrable (fun x => ∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t))
            (ν (clampUnitTime t)) := by
          have hContX : Continuous (fun x => ∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t)) := by
            refine continuous_of_dominated (F := fun x y => divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)))
              (bound := fun _ => Bψ)
              (fun x => ((hψ.continuous_divDiffSpatial.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
                (continuous_epsRatio_comp hε (continuous_const.sub continuous_id))).aestronglyMeasurable)
              (fun x => ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]
                have hF1 : ε ^ 2 / ((x - y) ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
                exact (mul_le_mul (hDDbnd t ht01 x y) hF1 (by positivity) hBψ0).trans_eq (mul_one _))
              (integrable_const Bψ)
              (ae_of_all _ fun y => (hψ.continuous_divDiffSpatial.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).mul
                (continuous_epsRatio_comp hε (continuous_id.sub continuous_const)))
          refine (integrable_const (Bψ * M)).mono' hContX.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          have hIntY : Integrable (fun y => divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))) (ν (clampUnitTime t)) :=
            (integrable_const Bψ).mono'
              ((hψ.continuous_divDiffSpatial.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
                (continuous_epsRatio_comp hε (continuous_const.sub continuous_id))).aestronglyMeasurable
              (ae_of_all _ fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]
                have hF1 : ε ^ 2 / ((x - y) ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
                exact (mul_le_mul (hDDbnd t ht01 x y) hF1 (by positivity) hBψ0).trans_eq (mul_one _))
          calc ‖∫ y, divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2)) ∂ν (clampUnitTime t)‖
              ≤ ∫ y, ‖divDiffSpatial ψ t x y * (ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))‖ ∂ν (clampUnitTime t) := norm_integral_le_integral_norm _
            _ ≤ ∫ _, Bψ ∂ν (clampUnitTime t) := integral_mono hIntY.norm (integrable_const Bψ) fun y => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / ((x - y) ^ 2 + ε ^ 2))]
                have hF1 : ε ^ 2 / ((x - y) ^ 2 + ε ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
                exact (mul_le_mul (hDDbnd t ht01 x y) hF1 (by positivity) hBψ0).trans_eq (mul_one _)
            _ = Bψ * M := by rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]; ring
        calc gErr t ≤ ∫ _, (Real.pi * Bψ * C_δ * ε) ∂ν (clampUnitTime t) := integral_mono hIntX (integrable_const _) hIn
          _ = Real.pi * Bψ * C_δ * M * ε := by rw [integral_const, smul_eq_mul, measureReal_def, hReg.total, ENNReal.toReal_ofReal hM0.le]; ring
      have hS1 := intervalIntegral.integral_add_adjacent_intervals
        (hgErrC.intervalIntegrable (μ := volume) 0 δ) (hgErrC.intervalIntegrable (μ := volume) δ 1)
      have hS2 := intervalIntegral.integral_add_adjacent_intervals
        (hgErrC.intervalIntegrable (μ := volume) δ (1 - δ)) (hgErrC.intervalIntegrable (μ := volume) (1 - δ) 1)
      have hP1 : (∫ t in (0 : ℝ)..δ, gErr t) ≤ δ * (Bψ * M ^ 2) := by
        calc _ ≤ ∫ _ in (0 : ℝ)..δ, (Bψ * M ^ 2) :=
              intervalIntegral.integral_mono_on hδ0.le (hgErrC.intervalIntegrable 0 δ) intervalIntegrable_const
                fun t ht => hBndAll t ⟨ht.1, ht.2.trans (by linarith)⟩
          _ = δ * (Bψ * M ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hP3 : (∫ t in (1 - δ)..1, gErr t) ≤ δ * (Bψ * M ^ 2) := by
        calc _ ≤ ∫ _ in (1 - δ)..1, (Bψ * M ^ 2) :=
              intervalIntegral.integral_mono_on (by linarith) (hgErrC.intervalIntegrable (1 - δ) 1) intervalIntegrable_const
                fun t ht => hBndAll t ⟨by linarith [ht.1], ht.2⟩
          _ = δ * (Bψ * M ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hP2 : (∫ t in δ..(1 - δ), gErr t) ≤ Real.pi * Bψ * C_δ * M * ε := by
        calc _ ≤ ∫ _ in δ..(1 - δ), (Real.pi * Bψ * C_δ * M * ε) :=
              intervalIntegral.integral_mono_on (by linarith) (hgErrC.intervalIntegrable δ (1 - δ)) intervalIntegrable_const
                fun t ht => hBndInt t ht
          _ = (1 - 2 * δ) * (Real.pi * Bψ * C_δ * M * ε) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ 1 * (Real.pi * Bψ * C_δ * M * ε) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Real.pi * Bψ * C_δ * M * ε := one_mul _
      change (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, gErr t) ≤ _
      linarith only [hS1, hS2, hP1, hP2, hP3]
    have hBoundEps : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        benamouBrenierDual ν ψ + (∫ t in δ..(1 - δ), regTripleKernelInt ε (ρ t)) +
          regLogEnergy ε ρ₁ - regLogEnergy ε ρ₀ - (Real.pi / 2) * Bψ * C_δ * M * ε ≤
        A + δ * Bψ * M ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have h1 := hEpsStep ψ hψ hε hδ0 hδ1
      have h2 := hErrBnd hε
      linarith only [h1, h2]
    have hLimAll : Tendsto (fun ε : ℝ => benamouBrenierDual ν ψ +
          (∫ t in δ..(1 - δ), regTripleKernelInt ε (ρ t)) +
          regLogEnergy ε ρ₁ - regLogEnergy ε ρ₀ - (Real.pi / 2) * Bψ * C_δ * M * ε)
        (𝓝[>] 0) (𝓝 (benamouBrenierDual ν ψ +
          (Real.pi ^ 2 / 6) * (∫ t in δ..(1 - δ), ∫ x : ℝ, (ρ t x) ^ 3) +
          logEnergy ρ₁ - logEnergy ρ₀)) := by
      have hZero : Tendsto (fun ε : ℝ => (Real.pi / 2) * Bψ * C_δ * M * ε) (𝓝[>] 0) (𝓝 0) := by
        simpa only [id_eq, mul_zero] using! (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul _
      simpa only [sub_zero] using (((tendsto_const_nhds.add hLimCube).add hLimE1).sub hLimE0).sub hZero
    exact le_of_tendsto hLimAll hBoundEps

/-- **Regularized Log-Potential Variational Lower Bound (`matytsinDual_lower_bound`)**:
for any `TallBridgeRegularLimit L G H ν` whose endpoints have bounded compactly supported
densities `ρ₀, ρ₁`, if `matytsinDualJ ν φ ≤ A` for every `SmoothCompactTest φ`, then:
1. `(regularLimitDensity ν) ^ 3` is integrable on `(0, 1) × ℝ`, and
2. for every `SmoothCompactTest ψ`,
   `benamouBrenierDual ν ψ + (π² / 6) ∫₀¹ ∫ ρ³ + logEnergy ρ₁ - logEnergy ρ₀ ≤ A`. -/
theorem matytsinDual_lower_bound {L A B_end R_end : ℝ} {G H : ℝ → ℝ}
    {ν : UnitTime → Measure ℝ} {ρ₀ ρ₁ : ℝ → ℝ}
    (hL : 1 ≤ L) (hReg : TallBridgeRegularLimit L G H ν)
    (hBend : 0 ≤ B_end) (hRend : 0 ≤ R_end)
    (hρ₀M : Measurable ρ₀) (hρ₁M : Measurable ρ₁)
    (hρ₀WD : ν unitTimeZero = volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x)))
    (hρ₁WD : ν unitTimeOne = volume.withDensity (fun x => ENNReal.ofReal (ρ₁ x)))
    (hρ₀Bnd : ∀ x, 0 ≤ ρ₀ x ∧ ρ₀ x ≤ B_end) (hρ₁Bnd : ∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ B_end)
    (hρ₀Supp : ∀ x, R_end < |x| → ρ₀ x = 0) (hρ₁Supp : ∀ x, R_end < |x| → ρ₁ x = 0)
    (hUpper : ∀ φ : ℝ → ℝ → ℝ, SmoothCompactTest φ → matytsinDualJ ν φ ≤ A) :
    let ρ := regularLimitDensity ν
    Integrable (fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3) (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ∧
    ∀ ψ : ℝ → ℝ → ℝ, SmoothCompactTest ψ →
      benamouBrenierDual ν ψ +
        (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3) +
        logEnergy ρ₁ - logEnergy ρ₀ ≤ A := by
  intro ρ
  let M : ℝ := L ^ (3 / 2 : ℝ)
  obtain ⟨hρMeas, hρNN, ⟨R_ρ, hRρPos, hρSupp⟩, hρUnifBnd, hρWD⟩ := regularLimitDensity_props hL hReg
  have hDeltaStep (ψ : ℝ → ℝ → ℝ) (hψ : SmoothCompactTest ψ)
      {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :=
    matytsinDual_deltaStep hL hReg hBend hRend hρ₀M hρ₁M hρ₀WD hρ₁WD hρ₀Bnd hρ₁Bnd hρ₀Supp hρ₁Supp hUpper ψ hψ hδ0 hδ1
  -- Key Step 3: Take `ψ = 0` to prove `ρ³ ∈ L¹((0, 1) × ℝ)` via monotone convergence (`δ_n = 1 / (n + 5) → 0⁺`)!
  have hZeroTest : SmoothCompactTest (fun _ _ => (0 : ℝ)) :=
    smoothCompactTest_of_contDiffTop zero_lt_one contDiff_const fun _ _ _ => rfl
  have hZeroBB : benamouBrenierDual ν (fun _ _ => (0 : ℝ)) = 0 := by
    unfold benamouBrenierDual; simp
  let δSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 5)
  have hδSeq0 (n : ℕ) : 0 < δSeq n := by dsimp only [δSeq]; positivity
  have hδSeq1 (n : ℕ) : δSeq n < 1 / 4 := by
    dsimp only [δSeq]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hLIntFinite : (∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ENNReal.ofReal ((ρ p.1 p.2) ^ 3)) < ∞ := by
    let S (n : ℕ) : Set (ℝ × ℝ) := Ioc (δSeq n) (1 - δSeq n) ×ˢ (univ : Set ℝ)
    have hMonoS : Monotone S := fun m n hmn p hp => by
      have hle : δSeq n ≤ δSeq m := by
        dsimp only [δSeq]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact ⟨⟨hle.trans_lt hp.1.1, hp.1.2.trans (by linarith)⟩, mem_univ _⟩
    have hUnion : (⋃ n : ℕ, S n) = Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
      ext ⟨t, x⟩; simp only [mem_iUnion, mem_prod, mem_Ioc, mem_Ioo, mem_univ, and_true, S]
      constructor
      · rintro ⟨n, h1, h2⟩; exact ⟨(hδSeq0 n).trans h1, h2.trans_lt (by linarith [hδSeq0 n])⟩
      · rintro ⟨ht0, ht1⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / min t (1 - t))
        refine ⟨n, ?_, ?_⟩
        · dsimp only [δSeq]
          have hPos : 0 < min t (1 - t) := lt_min ht0 (sub_pos.mpr ht1)
          have h1 := (div_lt_iff₀ hPos).mp (hn.trans_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 5))
          have h2 : 1 / ((n : ℝ) + 5) < min t (1 - t) := (div_lt_iff₀ (by positivity)).mpr (by linarith)
          exact h2.trans_le (min_le_left _ _)
        · dsimp only [δSeq]
          have hPos : 0 < min t (1 - t) := lt_min ht0 (sub_pos.mpr ht1)
          have h1 := (div_lt_iff₀ hPos).mp (hn.trans_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 5))
          have h2 : 1 / ((n : ℝ) + 5) < min t (1 - t) := (div_lt_iff₀ (by positivity)).mpr (by linarith)
          have h3 := h2.trans_le (min_le_right _ _); linarith
    have hMeasS (n : ℕ) : MeasurableSet (S n) := measurableSet_Ioc.prod MeasurableSet.univ
    have hBndN (n : ℕ) : (∫⁻ p in S n, ENNReal.ofReal ((ρ p.1 p.2) ^ 3)) ≤
        ENNReal.ofReal ((6 / Real.pi ^ 2) * (max (A - logEnergy ρ₁ + logEnergy ρ₀ +
          Classical.choose hZeroTest.uniform_bounds * M ^ 2) 0)) := by
      have hD := hDeltaStep _ hZeroTest (hδSeq0 n) (hδSeq1 n)
      dsimp only at hD
      rw [hZeroBB, zero_add] at hD
      obtain ⟨C_δ, hCδPos, hCδBnd⟩ := hρUnifBnd (δSeq n) ⟨hδSeq0 n, by linarith [hδSeq1 n]⟩
      have hIntSn : IntegrableOn (fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3) (S n) volume := by
        have hDom : IntegrableOn (fun p : ℝ × ℝ => (Icc (-R_ρ) R_ρ).indicator (fun _ => C_δ ^ 3) p.2) (S n) volume := by
          have hEq : (S n) = Ioc (δSeq n) (1 - δSeq n) ×ˢ (univ : Set ℝ) := rfl
          rw [IntegrableOn, hEq, Measure.volume_eq_prod, ← Measure.prod_restrict]
          have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (δSeq n) (1 - δSeq n))) :=
            integrableOn_const (hs := measure_Ioc_lt_top.ne)
          have h2 : Integrable (fun x : ℝ => (Icc (-R_ρ) R_ρ).indicator (fun _ => C_δ ^ 3) x) (volume.restrict univ) := by
            rw [Measure.restrict_univ]
            exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
          simpa only [one_mul] using h1.mul_prod h2
        refine hDom.mono' ((hρMeas.pow_const 3).aestronglyMeasurable.restrict) ?_
        refine (ae_restrict_mem (hMeasS n)).mono fun ⟨t, x⟩ htx => ?_
        have htIcc : t ∈ Icc (δSeq n) (1 - δSeq n) := Ioc_subset_Icc_self htx.1
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hρNN t x)]
        by_cases hx : x ∈ Icc (-R_ρ) R_ρ
        · rw [indicator_of_mem hx]; exact pow_le_pow_left₀ (hρNN t x) (hCδBnd t htIcc x) 3
        · rw [indicator_of_notMem hx]
          have hOut : R_ρ < |x| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
          rw [hρSupp t x (Or.inr hOut)]; norm_num
      have hEqReal : (∫⁻ p in S n, ENNReal.ofReal ((ρ p.1 p.2) ^ 3)) =
          ENNReal.ofReal (∫ t in δSeq n..(1 - δSeq n), ∫ x : ℝ, (ρ t x) ^ 3) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hIntSn (ae_of_all _ fun p => pow_nonneg (hρNN p.1 p.2) 3)]
        congr 1
        dsimp only [S]
        have hIntSn' : Integrable (fun x : ℝ × ℝ => (ρ x.1 x.2) ^ 3)
            ((volume.restrict (Ioc (δSeq n) (1 - δSeq n))).prod volume) := by
          have h1 : Integrable (fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3)
              ((volume.prod volume).restrict (Ioc (δSeq n) (1 - δSeq n) ×ˢ (univ : Set ℝ))) := hIntSn
          rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
          integral_prod _ hIntSn', intervalIntegral.integral_of_le (by linarith [hδSeq1 n])]
      rw [hEqReal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hB0 : 0 ≤ Classical.choose hZeroTest.uniform_bounds := (Classical.choose_spec hZeroTest.uniform_bounds).1
      have hDelLe : δSeq n * Classical.choose hZeroTest.uniform_bounds * M ^ 2 ≤
          Classical.choose hZeroTest.uniform_bounds * M ^ 2 := by
        have h1 : δSeq n ≤ 1 := by linarith [hδSeq1 n]
        have hBM2 : 0 ≤ Classical.choose hZeroTest.uniform_bounds * M ^ 2 := mul_nonneg hB0 (sq_nonneg M)
        nlinarith only [h1, hBM2]
      have hPiPos : 0 < Real.pi ^ 2 / 6 := by positivity
      have hLe1 : (Real.pi ^ 2 / 6) * (∫ t in δSeq n..(1 - δSeq n), ∫ x : ℝ, (ρ t x) ^ 3) ≤
          max (A - logEnergy ρ₁ + logEnergy ρ₀ + Classical.choose hZeroTest.uniform_bounds * M ^ 2) 0 := by
        have hRaw : (Real.pi ^ 2 / 6) * (∫ t in δSeq n..(1 - δSeq n), ∫ x : ℝ, (ρ t x) ^ 3) ≤
            A - logEnergy ρ₁ + logEnergy ρ₀ + Classical.choose hZeroTest.uniform_bounds * M ^ 2 := by
          dsimp only [ρ, M] at hDelLe ⊢
          linarith only [hD, hDelLe]
        exact hRaw.trans (le_max_left _ 0)
      have hMul := mul_le_mul_of_nonneg_left hLe1 (show 0 ≤ 6 / Real.pi ^ 2 by positivity)
      have hCanc : (6 / Real.pi ^ 2) * (Real.pi ^ 2 / 6) = 1 := by field_simp [Real.pi_pos.ne']
      linarith only [hMul, show (6 / Real.pi ^ 2) * ((Real.pi ^ 2 / 6) * ∫ t in δSeq n..(1 - δSeq n), ∫ x : ℝ, (ρ t x) ^ 3) =
        ∫ t in δSeq n..(1 - δSeq n), ∫ x : ℝ, (ρ t x) ^ 3 by rw [← mul_assoc, hCanc, one_mul]]
    rw [← hUnion, ← lintegral_indicator (MeasurableSet.iUnion hMeasS)]
    -- Use `lintegral_iSup` on indicators `(S n).indicator`!
    have hIndEq : ∀ p, (⋃ n, S n).indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((ρ p.1 p.2) ^ 3)) p =
        ⨆ n : ℕ, (S n).indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((ρ p.1 p.2) ^ 3)) p := fun p => by
      by_cases hp : p ∈ ⋃ n, S n
      · rw [indicator_of_mem hp]
        obtain ⟨n0, hn0⟩ := mem_iUnion.mp hp
        refine le_antisymm (le_iSup_of_le n0 (by rw [indicator_of_mem hn0])) (iSup_le fun n => ?_)
        by_cases h : p ∈ S n
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h]; exact bot_le
      · rw [indicator_of_notMem hp]
        symm
        exact le_antisymm (iSup_le fun n => by rw [indicator_of_notMem fun h => hp (mem_iUnion.mpr ⟨n, h⟩)]) bot_le
    simp_rw [hIndEq]
    have hMeasInd (n : ℕ) : Measurable (fun p : ℝ × ℝ => (S n).indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((ρ p.1 p.2) ^ 3)) p) :=
      ((hρMeas.pow_const 3).ennreal_ofReal).indicator (hMeasS n)
    rw [lintegral_iSup hMeasInd
      (fun m n hmn p => by
        by_cases h : p ∈ S m
        · rw [indicator_of_mem h, indicator_of_mem (hMonoS hmn h)]
        · rw [indicator_of_notMem h]; exact bot_le)]
    have hSupLe : (⨆ n : ℕ, ∫⁻ p, (S n).indicator (fun p : ℝ × ℝ => ENNReal.ofReal ((ρ p.1 p.2) ^ 3)) p) ≤
        ENNReal.ofReal ((6 / Real.pi ^ 2) * (max (A - logEnergy ρ₁ + logEnergy ρ₀ +
          Classical.choose hZeroTest.uniform_bounds * M ^ 2) 0)) := by
      refine iSup_le fun n => ?_
      rw [lintegral_indicator (hMeasS n)]; exact hBndN n
    exact hSupLe.trans_lt ENNReal.ofReal_lt_top
  have hIntCube : Integrable (fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3) (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
    refine ⟨(hρMeas.pow_const 3).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3) (ae_of_all _ fun p => pow_nonneg (hρNN p.1 p.2) 3)]
    exact hLIntFinite
  refine ⟨hIntCube, fun ψ hψ => ?_⟩
  -- Key Step 4: Send `δ_n → 0⁺` in `hDeltaStep` for ANY `SmoothCompactTest ψ`!
  have hLimDelta : Tendsto (fun n => ∫ t in δSeq n..(1 - δSeq n), ∫ x : ℝ, (ρ t x) ^ 3) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3)) := by
    have hIntProd : Integrable (fun p : ℝ × ℝ => (ρ p.1 p.2) ^ 3) ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
      rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hIntCube
    have hOuterInt : Integrable (fun t : ℝ => ∫ x : ℝ, (ρ t x) ^ 3) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hIntProd.integral_prod_left
    have hEqFull : (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (ρ t x) ^ 3) =
        ∫ t in Ioo (0 : ℝ) 1, ∫ x : ℝ, (ρ t x) ^ 3 := by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    rw [hEqFull]
    have hEqN (n : ℕ) : (∫ t in δSeq n..(1 - δSeq n), ∫ x : ℝ, (ρ t x) ^ 3) =
        ∫ t in Ioo (0 : ℝ) 1, (Ioc (δSeq n) (1 - δSeq n)).indicator (fun t => ∫ x : ℝ, (ρ t x) ^ 3) t := by
      have hSub : Ioc (δSeq n) (1 - δSeq n) ⊆ Ioo (0 : ℝ) 1 :=
        fun t ht => ⟨(hδSeq0 n).trans ht.1, ht.2.trans_lt (by linarith [hδSeq0 n])⟩
      rw [intervalIntegral.integral_of_le (by linarith [hδSeq1 n]), setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr hSub]
    simp_rw [hEqN]
    refine tendsto_integral_of_dominated_convergence (fun t => ∫ x : ℝ, (ρ t x) ^ 3)
      (fun n => hOuterInt.aestronglyMeasurable.indicator measurableSet_Ioc) hOuterInt
      (fun n => ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]
        by_cases ht : t ∈ Ioc (δSeq n) (1 - δSeq n)
        · rw [indicator_of_mem ht, abs_of_nonneg (integral_nonneg fun x => pow_nonneg (hρNN t x) 3)]
        · rw [indicator_of_notMem ht, abs_zero]; exact integral_nonneg fun x => pow_nonneg (hρNN t x) 3)
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min t (1 - t))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hPos : 0 < min t (1 - t) := lt_min ht.1 (sub_pos.mpr ht.2)
    have h1 : 1 / ((n : ℝ) + 5) < min t (1 - t) := by
      have hnm : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 := (div_lt_iff₀ hPos).mp (hN.trans_le hnm)
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    have hMem : t ∈ Ioc (δSeq n) (1 - δSeq n) :=
      ⟨h1.trans_le (min_le_left _ _), by linarith [h1.trans_le (min_le_right _ _)]⟩
    exact (indicator_of_mem hMem (fun t => ∫ x : ℝ, (ρ t x) ^ 3)).symm
  have hLimRHS : Tendsto (fun n => A + δSeq n * Classical.choose hψ.uniform_bounds * M ^ 2) atTop (𝓝 A) := by
    have h0 : Tendsto δSeq atTop (𝓝 0) := by
      simpa only [δSeq, one_div, Function.comp_def] using! tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (5 : ℝ))))
    simpa only [zero_mul, add_zero] using tendsto_const_nhds.add ((h0.mul_const _).mul_const _)
  have hLimLHS := (((tendsto_const_nhds (x := benamouBrenierDual ν ψ)).add
    (hLimDelta.const_mul (Real.pi ^ 2 / 6))).add (tendsto_const_nhds (x := logEnergy ρ₁))).sub
    (tendsto_const_nhds (x := logEnergy ρ₀))
  exact le_of_tendsto_of_tendsto hLimLHS hLimRHS (Eventually.of_forall fun n => by
    have hD := hDeltaStep ψ hψ (hδSeq0 n) (hδSeq1 n)
    dsimp only [ρ, M] at hD ⊢
    exact hD)

/-! ### Part 3: Exact Tricomi + Log-Energy Identity for `SmoothHydroFlow` -/

set_option maxHeartbeats 4000000 in
/-- Helper: regularized Hilbert transform `H_ε f (x) = ∫ f(y) (x - y) / ((x - y)² + ε²) dy`
converges uniformly and boundedly to `hilbertTransform f x` as `ε → 0⁺` for `C^∞_c` `f`. -/
private theorem regHilbert_smooth_props {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hCD : ContDiff ℝ (⊤ : ℕ∞) f) (hSupp : ∀ x, R < |x| → f x = 0) :
    let Hε (ε x : ℝ) : ℝ := ∫ y : ℝ, f y * regHilbertKernel ε (x - y)
    (∃ C_H ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ x : ℝ, |Hε ε x| ≤ C_H) ∧
    (∃ C_D ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ x y : ℝ,
      |∫ z : ℝ, f z * regHilbertDivDiff ε x y z| ≤ C_D) ∧
    (∀ x : ℝ, Tendsto (fun ε : ℝ => Hε ε x) (𝓝[>] 0) (𝓝 (hilbertTransform f x))) ∧
    (∀ x y : ℝ, x ≠ y → Tendsto (fun ε : ℝ => ∫ z : ℝ, f z * regHilbertDivDiff ε x y z)
      (𝓝[>] 0) (𝓝 ((hilbertTransform f x - hilbertTransform f y) / (x - y)))) := by
  intro Hε
  have hD1CD : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := contDiffOn_univ.mp (hCD.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hD2CD : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) := contDiffOn_univ.mp (hD1CD.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
  have hSupp1 : ∀ x, R < |x| → deriv f x = 0 := fun x hx => deriv_eq_zero_of_supp hSupp hx
  have hSupp2 : ∀ x, R < |x| → deriv (deriv f) x = 0 := fun x hx => deriv_eq_zero_of_supp hSupp1 hx
  have hBoundCompact (g : ℝ → ℝ) (hgC : Continuous g) (hgS : ∀ x, R < |x| → g x = 0) :
      ∃ B ≥ (0 : ℝ), ∀ x, |g x| ≤ B := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hgC.continuousOn (s := Icc (-R) R)
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : |x| ≤ R
    · have hTmp := (hM x (abs_le.mp hx)).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
    · rw [hgS x (lt_of_not_ge hx), abs_zero]; exact le_max_right _ _
  obtain ⟨B0, hB0, hfB0⟩ := hBoundCompact f hCD.continuous hSupp
  obtain ⟨B1, hB1, hfB1⟩ := hBoundCompact (deriv f) hD1CD.continuous hSupp1
  obtain ⟨B2, hB2, hfB2⟩ := hBoundCompact (deriv (deriv f)) hD2CD.continuous hSupp2
  -- Key representation: `H_ε g (x) = ∫_{u > 0} (g(x - u) - g(x + u)) * (u / (u² + ε²)) du` for any `C¹_c` `g`!
  have hFoldRep {g : ℝ → ℝ} (hgC : Continuous g) (hgS : ∀ x, R < |x| → g x = 0)
      {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
      (∫ y : ℝ, g y * regHilbertKernel ε (x - y)) =
        ∫ u in Ioi (0 : ℝ), (g (x - u) - g (x + u)) * regHilbertKernel ε u := by
    have hIntFull : Integrable (fun u : ℝ => g (x - u) * regHilbertKernel ε u) volume := by
      have hSuppU : ∀ u, |x| + R < |u| → g (x - u) * regHilbertKernel ε u = 0 := fun u hu => by
        rw [hgS (x - u) (by have := abs_sub_abs_le_abs_sub u x; rw [abs_sub_comm] at this; linarith), zero_mul]
      refine integrable_of_continuous_supp (by positivity : 0 ≤ |x| + R) ?_ hSuppU
      exact (hgC.comp (continuous_const.sub continuous_id)).mul
        (continuous_regHilbert_comp hε (continuous_id : Continuous (id : ℝ → ℝ)))
    have hCh : (∫ y : ℝ, g y * regHilbertKernel ε (x - y)) = ∫ u : ℝ, g (x - u) * regHilbertKernel ε u := by
      have h1 := integral_sub_left_eq_self (fun y => g y * regHilbertKernel ε (x - y)) volume x
      simp only [sub_sub_cancel] at h1; exact h1.symm
    rw [hCh, ← integral_add_compl measurableSet_Ioi hIntFull]
    have hComp : (∫ u in (Ioi (0 : ℝ))ᶜ, g (x - u) * regHilbertKernel ε u) =
        ∫ u in Ioi (0 : ℝ), (-g (x + u) * regHilbertKernel ε u) := by
      rw [compl_Ioi, setIntegral_congr_set Iio_ae_eq_Iic.symm,
        setIntegral_Iio_zero_eq_Ioi_neg (fun u => g (x - u) * regHilbertKernel ε u)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [regHilbertKernel, sub_neg_eq_add, neg_sq]; ring
    rw [hComp, ← integral_add hIntFull.integrableOn
      (hIntFull.comp_neg.integrableOn.congr_fun (fun u _ => by
        simp only [regHilbertKernel, sub_neg_eq_add, neg_sq]; ring) measurableSet_Ioi)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  -- Uniform bound `|H_ε g x| ≤ 2 * B1_g + 4 * R * B0_g` for any `C¹_c` `g`!
  have hUnifG {g : ℝ → ℝ} (hgCD : ContDiff ℝ (⊤ : ℕ∞) g) (hgS : ∀ x, R < |x| → g x = 0)
      {Bg0 Bg1 : ℝ} (hBg0 : 0 ≤ Bg0) (hBg1 : 0 ≤ Bg1)
      (hgB0 : ∀ x, |g x| ≤ Bg0) (hgB1 : ∀ x, |deriv g x| ≤ Bg1)
      {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
      |∫ y : ℝ, g y * regHilbertKernel ε (x - y)| ≤ 2 * Bg1 + 4 * R * Bg0 := by
    rw [hFoldRep hgCD.continuous hgS hε x]
    have hIntIoi : IntegrableOn (fun u : ℝ => (g (x - u) - g (x + u)) * regHilbertKernel ε u) (Ioi 0) volume := by
      have h1 := integrableOn_hilbert_integrand hR hBg0 hBg1 (hgCD.differentiable (by simp))
        (contDiffOn_univ.mp (hgCD.contDiffOn.deriv_of_isOpen (m := (⊤ : ℕ∞)) isOpen_univ (by simp))).continuous hgS hgB0 hgB1 x
      refine h1.abs.mono' (((hgCD.continuous.comp (continuous_const.sub continuous_id)).sub
        (hgCD.continuous.comp (continuous_const.add continuous_id))).mul
        (continuous_regHilbert_comp hε (continuous_id : Continuous (id : ℝ → ℝ)))).aestronglyMeasurable.restrict ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have hu0 : 0 < u := hu
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hu0]
      unfold regHilbertKernel
      rw [abs_div, abs_of_pos hu0, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2), div_eq_mul_inv, div_eq_mul_inv]
      have hLe : u * (u ^ 2 + ε ^ 2)⁻¹ ≤ u⁻¹ := by
        rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hu0]; nlinarith [sq_nonneg ε]
      exact mul_le_mul_of_nonneg_left hLe (abs_nonneg _)
    have hSplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hSplit, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hIntIoi.mono_set Ioc_subset_Ioi_self) (hIntIoi.mono_set (Ioi_subset_Ioi zero_le_one))]
    have hPart1 : |∫ u in Ioc (0 : ℝ) 1, (g (x - u) - g (x + u)) * regHilbertKernel ε u| ≤ 2 * Bg1 := by
      calc _ ≤ ∫ u in Ioc (0 : ℝ) 1, |(g (x - u) - g (x + u)) * regHilbertKernel ε u| := by
            exact abs_integral_le_integral_abs' _
        _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (2 * Bg1) := by
            refine setIntegral_mono_on (hIntIoi.mono_set Ioc_subset_Ioi_self).abs
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu => ?_
            have hu0 : 0 < u := hu.1
            rw [abs_mul]; unfold regHilbertKernel
            rw [abs_div, abs_of_pos hu0, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2)]
            have hMV := abs_sub_le_of_deriv_le (hgCD.differentiable (by simp)) hgB1 (x - u) (x + u)
            rw [show (x - u) - (x + u) = -(2 * u) by ring, abs_neg, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu0] at hMV
            have hLe : u / (u ^ 2 + ε ^ 2) ≤ 1 / u := by
              rw [div_le_div_iff₀ (by positivity) hu0]; linarith [sq_nonneg ε]
            calc |g (x - u) - g (x + u)| * (u / (u ^ 2 + ε ^ 2))
                ≤ (Bg1 * (2 * u)) * (1 / u) := mul_le_mul hMV hLe (by positivity) (by positivity)
              _ = 2 * Bg1 := by field_simp [hu0.ne']
        _ = 2 * Bg1 := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]; ring
    have hPart2 : |∫ u in Ioi (1 : ℝ), (g (x - u) - g (x + u)) * regHilbertKernel ε u| ≤ 4 * R * Bg0 := by
      have hIntA : Integrable (fun y : ℝ => |g y|) volume := (integrable_of_continuous_supp hR hgCD.continuous hgS).abs
      have hB1' := integral_abs_le_of_supp hR hBg0 hgCD.continuous hgS hgB0
      have hDom2 : IntegrableOn (fun u : ℝ => |g (x - u)| + |g (x + u)|) (Ioi 1) volume :=
        ((hIntA.comp_sub_left x).add (hIntA.comp_add_left x)).integrableOn
      calc _ ≤ ∫ u in Ioi (1 : ℝ), |(g (x - u) - g (x + u)) * regHilbertKernel ε u| := by
            exact abs_integral_le_integral_abs' _
        _ ≤ ∫ u in Ioi (1 : ℝ), (|g (x - u)| + |g (x + u)|) := by
            refine setIntegral_mono_on (hIntIoi.mono_set (Ioi_subset_Ioi zero_le_one)).abs hDom2 measurableSet_Ioi fun u hu => ?_
            have hu0 : 0 < u := by linarith [hu.out]
            rw [abs_mul]; unfold regHilbertKernel
            rw [abs_div, abs_of_pos hu0, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2)]
            have hF1 : u / (u ^ 2 + ε ^ 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; nlinarith [hu.out, sq_nonneg ε]
            calc |g (x - u) - g (x + u)| * (u / (u ^ 2 + ε ^ 2))
                ≤ (|g (x - u)| + |g (x + u)|) * 1 := mul_le_mul (abs_sub _ _) hF1 (by positivity) (by positivity)
              _ = |g (x - u)| + |g (x + u)| := mul_one _
        _ ≤ ∫ u : ℝ, (|g (x - u)| + |g (x + u)|) :=
            setIntegral_le_integral ((hIntA.comp_sub_left x).add (hIntA.comp_add_left x)) (ae_of_all _ fun _ => by positivity)
        _ = (∫ u : ℝ, |g (x - u)|) + (∫ u : ℝ, |g (x + u)|) :=
            integral_add (hIntA.comp_sub_left x) (hIntA.comp_add_left x)
        _ = 2 * ∫ y : ℝ, |g y| := by
            rw [integral_sub_left_eq_self (fun y => |g y|) volume x, integral_add_left_eq_self (μ := volume) (fun y => |g y|) x]; ring
        _ ≤ 4 * R * Bg0 := by linarith only [hB1']
    exact (abs_add_le _ _).trans (add_le_add hPart1 hPart2)
  -- Derivative commutation `(H_ε f)' = H_ε (f')` (by change of variables `u = x - y` + differentiating under integral)!
  have hDerivComm {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
      HasDerivAt (Hε ε) (∫ y : ℝ, deriv f y * regHilbertKernel ε (x - y)) x := by
    have hCh : Hε ε = fun t => ∫ u : ℝ, f (t - u) * regHilbertKernel ε u :=
      funext fun t => by
        dsimp only [Hε]
        have h1 := integral_sub_left_eq_self (fun y => f y * regHilbertKernel ε (t - y)) volume t
        simp only [sub_sub_cancel] at h1; exact h1.symm
    rw [hCh]
    have hCh' : (∫ y : ℝ, deriv f y * regHilbertKernel ε (x - y)) = ∫ u : ℝ, deriv f (x - u) * regHilbertKernel ε u := by
      have h1 := integral_sub_left_eq_self (fun y => deriv f y * regHilbertKernel ε (x - y)) volume x
      simp only [sub_sub_cancel] at h1; exact h1.symm
    rw [hCh']
    let Ubox : Set ℝ := Icc (x - 1 - R) (x + 1 + R)
    have hDomInt : Integrable (Ubox.indicator fun _ => B1 * (1 / (2 * ε))) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hContU (t : ℝ) : Continuous (fun u => f (t - u) * regHilbertKernel ε u) :=
      (hCD.continuous.comp (continuous_const.sub continuous_id)).mul
        (continuous_regHilbert_comp hε (continuous_id : Continuous (id : ℝ → ℝ)))
    have hInt0 : Integrable (fun u => f (x - u) * regHilbertKernel ε u) volume := by
      refine integrable_of_continuous_supp (by positivity : 0 ≤ |x| + R) (hContU x) fun u hu => ?_
      rw [hSupp (x - u) (by have := abs_sub_abs_le_abs_sub u x; rw [abs_sub_comm] at this; linarith), zero_mul]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t u => f (t - u) * regHilbertKernel ε u)
      (F' := fun t u => deriv f (t - u) * regHilbertKernel ε u)
      (bound := Ubox.indicator fun _ => B1 * (1 / (2 * ε))) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun t => (hContU t).aestronglyMeasurable) hInt0
      ((hD1CD.continuous.comp (continuous_const.sub continuous_id)).mul
        (continuous_regHilbert_comp hε (continuous_id : Continuous (id : ℝ → ℝ)))).aestronglyMeasurable
      (ae_of_all _ fun u t ht => by
        have hDt : |t - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        rw [Real.norm_eq_abs, abs_mul]
        have hKB : |regHilbertKernel ε u| ≤ 1 / (2 * ε) := by
          unfold regHilbertKernel; rw [abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
          have hSq := sq_nonneg (|u| - ε); rw [sub_sq, sq_abs] at hSq; linarith only [hSq]
        by_cases hu : u ∈ Ubox
        · rw [indicator_of_mem hu]; exact mul_le_mul (hfB1 (t - u)) hKB (abs_nonneg _) hB1
        · rw [indicator_of_notMem hu]
          have hOut : R < |t - u| := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hu
            rw [lt_abs]; rcases hu with h1 | h2; left; linarith [(abs_lt.mp hDt).1]; right; linarith [(abs_lt.mp hDt).2]
          rw [hSupp1 (t - u) hOut, abs_zero, zero_mul])
      hDomInt
      (ae_of_all _ fun u t _ => by
        have h1 := (hCD.differentiable (by simp) (t - u)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const u)
        simpa only [Function.comp_def, id_eq, mul_one] using! h1.mul_const (regHilbertKernel ε u))).2
  -- Pointwise convergence `H_ε f x → hilbertTransform f x` by DCT on `Ioi 0`!
  have hLimH (x : ℝ) : Tendsto (fun ε : ℝ => Hε ε x) (𝓝[>] 0) (𝓝 (hilbertTransform f x)) := by
    have hEq : ∀ᶠ ε : ℝ in 𝓝[>] 0, Hε ε x = ∫ u in Ioi (0 : ℝ), (f (x - u) - f (x + u)) * regHilbertKernel ε u := by
      filter_upwards [self_mem_nhdsWithin] with ε hε; exact hFoldRep hCD.continuous hSupp hε x
    refine Tendsto.congr' (EventuallyEq.symm hEq) ?_
    unfold hilbertTransform
    have hDom := (integrableOn_hilbert_integrand hR hB0 hB1 (hCD.differentiable (by simp)) hD1CD.continuous hSupp hfB0 hfB1 x).abs
    refine tendsto_integral_filter_of_dominated_convergence (fun u => |(f (x - u) - f (x + u)) / u|) ?_ ?_ hDom ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      exact (((hCD.continuous.comp (continuous_const.sub continuous_id)).sub
        (hCD.continuous.comp (continuous_const.add continuous_id))).mul
        (continuous_regHilbert_comp hε (continuous_id : Continuous (id : ℝ → ℝ)))).aestronglyMeasurable.restrict
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have hu0 : 0 < u := hu
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hu0]
      unfold regHilbertKernel; rw [abs_div, abs_of_pos hu0, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2)]
      have hLe : u / (u ^ 2 + ε ^ 2) ≤ 1 / u := by rw [div_le_div_iff₀ (by positivity) hu0]; linarith [sq_nonneg ε]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div, div_eq_mul_inv, one_mul] using! hLe) (abs_nonneg _)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have hu0 : 0 < u := hu
      have hEps2 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa only [id_eq, zero_pow (by norm_num : 2 ≠ 0)] using!
          (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).pow 2
      have hArg : Tendsto (fun ε : ℝ => u ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (u ^ 2)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := u ^ 2)).add hEps2
      have hDiv : Tendsto (fun ε : ℝ => u / (u ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 (u / u ^ 2)) :=
        tendsto_const_nhds.div hArg (sq_pos_of_pos hu0).ne'
      have hEqU : (f (x - u) - f (x + u)) * (u / u ^ 2) = (f (x - u) - f (x + u)) / u := by
        field_simp [hu0.ne']
      simpa only [regHilbertKernel, hEqU] using! hDiv.const_mul (f (x - u) - f (x + u))
  -- Divided difference bound & convergence
  have hDivSlope {ε : ℝ} (hε : 0 < ε) {x y : ℝ} (hxy : x ≠ y) :
      (∫ z : ℝ, f z * regHilbertDivDiff ε x y z) = (Hε ε x - Hε ε y) / (x - y) := by
    have hIntK (u : ℝ) : Integrable (fun z => f z * regHilbertKernel ε (u - z)) volume :=
      integrable_of_continuous_supp hR (hCD.continuous.mul
        (continuous_regHilbert_comp hε (continuous_const.sub continuous_id))) (fun z hz => by rw [hSupp z hz, zero_mul])
    dsimp only [Hε]
    rw [← integral_sub (hIntK x) (hIntK y), ← integral_div]
    congr 1; funext z
    rw [← mul_sub, mul_div_assoc, regHilbertDivDiff_eq_slope hε hxy]
  refine ⟨⟨2 * B1 + 4 * R * B0, by positivity, fun ε hε x => hUnifG hCD hSupp hB0 hB1 hfB0 hfB1 hε x⟩,
    ⟨2 * B2 + 4 * R * B1, by positivity, fun ε hε x y => ?_⟩, hLimH, fun x y hxy => ?_⟩
  · have hε0 : 0 < ε := hε
    by_cases hxy : x = y
    · subst hxy
      -- On the diagonal `x = y`, `∫ f z regHilbertDivDiff ε x x z = (H_ε f)'(x) = H_ε (f')(x)`!
      have hDiagEq : (∫ z : ℝ, f z * regHilbertDivDiff ε x x z) = (∫ z : ℝ, deriv f z * regHilbertKernel ε (x - z)) := by
        -- Compare with `(H_ε f)'(x)` by differentiating `y ↦ H_ε f y` directly in `y`!
        have hD2 : HasDerivAt (Hε ε) (∫ z : ℝ, f z * regHilbertDivDiff ε x x z) x := by
          have hInt0 : Integrable (fun z => f z * regHilbertKernel ε (x - z)) volume :=
            integrable_of_continuous_supp hR (hCD.continuous.mul
              (continuous_regHilbert_comp hε (continuous_const.sub continuous_id))) (fun z hz => by rw [hSupp z hz, zero_mul])
          have hDivDiffC : Continuous (fun z : ℝ => regHilbertDivDiff ε x x z) :=
            continuous_regHilbertDivDiff_comp hε (continuous_const (y := x))
              (continuous_const (y := x)) continuous_id
          have hF'Meas : AEStronglyMeasurable (fun z => f z * regHilbertDivDiff ε x x z) volume :=
            (hCD.continuous.mul hDivDiffC).aestronglyMeasurable
          exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t z => f z * regHilbertKernel ε (t - z))
            (F' := fun t z => f z * regHilbertDivDiff ε t t z)
            (bound := (Icc (-R) R).indicator fun _ => B0 * (1 / ε ^ 2)) (Metric.ball_mem_nhds x zero_lt_one)
            (Eventually.of_forall fun t => (hCD.continuous.mul (continuous_regHilbert_comp hε (continuous_const.sub continuous_id))).aestronglyMeasurable)
            hInt0
            hF'Meas
            (ae_of_all _ fun z t _ => by
              rw [Real.norm_eq_abs, abs_mul]
              by_cases hz : z ∈ Icc (-R) R
              · rw [indicator_of_mem hz, regHilbertDivDiff_diag, abs_div,
                  abs_of_pos (by positivity : 0 < ((t - z) ^ 2 + ε ^ 2) ^ 2)]
                have hNum : |ε ^ 2 - (t - z) ^ 2| ≤ (t - z) ^ 2 + ε ^ 2 := by
                  rw [abs_le]; constructor <;> linarith [sq_nonneg (t - z), sq_nonneg ε]
                have hFrac : |ε ^ 2 - (t - z) ^ 2| / ((t - z) ^ 2 + ε ^ 2) ^ 2 ≤ 1 / ε ^ 2 := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  have h1 : ε ^ 2 ≤ (t - z) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
                  nlinarith [hNum, h1]
                exact mul_le_mul (hfB0 z) hFrac (by positivity) hB0
              · rw [indicator_of_notMem hz]
                have hOut : R < |z| := by rw [mem_Icc, not_and_or, not_le, not_le] at hz; rw [lt_abs]; rcases hz with h | h; exact Or.inr (by linarith); exact Or.inl h
                rw [hSupp z hOut, abs_zero, zero_mul])
            ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
            (ae_of_all _ fun z t _ => by
              have h1 : HasDerivAt (fun s => regHilbertKernel ε (s - z)) (regHilbertDivDiff ε t t z) t := by
                have hD := (hasDerivAt_id t).sub_const z
                have h2 := hD.div ((hD.pow 2).add_const (ε ^ 2)) (sq_add_eps_sq_pos hε (t - z)).ne'
                have hValue : regHilbertDivDiff ε t t z =
                    (((t - z) ^ 2 + ε ^ 2) - (t - z) * (2 * (t - z))) / ((t - z) ^ 2 + ε ^ 2) ^ 2 := by
                  rw [regHilbertDivDiff_diag]
                  apply congrArg (fun a : ℝ => a / ((t - z) ^ 2 + ε ^ 2) ^ 2)
                  ring
                rw [hValue]
                simpa only [regHilbertKernel, id_eq, mul_one, one_mul, pow_one, Nat.reduceSub] using! h2
              exact h1.const_mul (f z))).2
        exact hD2.unique (hDerivComm hε0 x)
      rw [hDiagEq]
      exact hUnifG hD1CD hSupp1 hB1 hB2 hfB1 hfB2 hε0 x
    · rw [hDivSlope hε0 hxy, abs_div]
      have hMV := abs_sub_le_of_deriv_le (fun t => (hDerivComm hε0 t).differentiableAt)
        (fun t => by rw [(hDerivComm hε0 t).deriv]; exact hUnifG hD1CD hSupp1 hB1 hB2 hfB1 hfB2 hε0 t) x y
      exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))).mpr hMV
  · refine Tendsto.congr' ?_ (((hLimH x).sub (hLimH y)).div_const (x - y))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hDivSlope hε hxy).symm

set_option maxHeartbeats 8000000 in
/-- **Exact Tricomi Identity (`tricomi_identity_smooth`)**:
for any compactly supported `C^∞` function `f : ℝ → ℝ`,
`(1 / 2) ∫ (H f(x))² f(x) dx = (π² / 6) ∫ f(x)³ dx`. -/
theorem tricomi_identity_smooth {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hCD : ContDiff ℝ (⊤ : ℕ∞) f) (hSupp : ∀ x, R < |x| → f x = 0) :
    (1 / 2 : ℝ) * ∫ x : ℝ, (hilbertTransform f x) ^ 2 * f x =
      (Real.pi ^ 2 / 6) * ∫ x : ℝ, (f x) ^ 3 := by
  obtain ⟨⟨C_H, hCH0, hHBnd⟩, ⟨C_D, hCD0, hDBnd⟩, hLimH, hLimD⟩ := regHilbert_smooth_props hR hCD hSupp
  obtain ⟨B0, hB0⟩ : ∃ B0 ≥ (0 : ℝ), ∀ x, |f x| ≤ B0 := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hCD.continuous.continuousOn (s := Icc (-R) R)
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : |x| ≤ R
    · have hTmp := (hM x (abs_le.mp hx)).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
    · rw [hSupp x (lt_of_not_ge hx), abs_zero]; exact le_max_right _ _
  have hComp : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc
    fun x hx => abs_le.mp (le_of_not_gt fun h => hx (hSupp x h))
  -- Step 1: For every `ε > 0`, `regHilbert_cyclic_identity` gives
  -- `(1/2) ∬ (∫ f z D_ε x y z) f x f y - (1/2) ∫ (H_ε f x)² f x = regTripleKernelInt ε f`!
  let Hε (ε x : ℝ) : ℝ := ∫ y : ℝ, f y * regHilbertKernel ε (x - y)
  let Dε (ε x y : ℝ) : ℝ := ∫ z : ℝ, f z * regHilbertDivDiff ε x y z
  have hIdEps {ε : ℝ} (hε : 0 < ε) :
      (1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ, Dε ε x y * f x * f y) -
      (1 / 2 : ℝ) * (∫ x : ℝ, (Hε ε x) ^ 2 * f x) =
      regTripleKernelInt ε f := by
    let μBox := volume.restrict (Icc (-R) R)
    have hInt3 (F : ℝ → ℝ → ℝ → ℝ) (hFC : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
        Integrable (fun p : ℝ × (ℝ × ℝ) => f p.1 * f p.2.1 * f p.2.2 * F p.1 p.2.1 p.2.2)
          (volume.prod (volume.prod volume)) := by
      have hEq : (fun p : ℝ × (ℝ × ℝ) => f p.1 * f p.2.1 * f p.2.2 * F p.1 p.2.1 p.2.2) =
          (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)).indicator
            (fun p => f p.1 * f p.2.1 * f p.2.2 * F p.1 p.2.1 p.2.2) := by
        funext ⟨x, y, z⟩
        by_cases h : (x, y, z) ∈ Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)
        · rw [indicator_of_mem h]
        · rw [indicator_of_notMem h]
          have hOut : R < |x| ∨ R < |y| ∨ R < |z| := by
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at h
            rcases h with (h1 | h1) | (h2 | h2) | (h3 | h3)
            · exact Or.inl (lt_abs.mpr (Or.inr (by linarith)))
            · exact Or.inl (lt_abs.mpr (Or.inl h1))
            · exact Or.inr (Or.inl (lt_abs.mpr (Or.inr (by linarith))))
            · exact Or.inr (Or.inl (lt_abs.mpr (Or.inl h2)))
            · exact Or.inr (Or.inr (lt_abs.mpr (Or.inr (by linarith))))
            · exact Or.inr (Or.inr (lt_abs.mpr (Or.inl h3)))
          rcases hOut with hx | hy | hz
          · rw [hSupp x hx, zero_mul, zero_mul, zero_mul]
          · rw [hSupp y hy, mul_zero, zero_mul, zero_mul]
          · rw [hSupp z hz, mul_zero, zero_mul]
      rw [hEq]
      have hCont : Continuous (fun p : ℝ × (ℝ × ℝ) => f p.1 * f p.2.1 * f p.2.2 * F p.1 p.2.1 p.2.2) :=
        (((hCD.continuous.comp continuous_fst).mul (hCD.continuous.comp (continuous_fst.comp continuous_snd))).mul
          (hCD.continuous.comp (continuous_snd.comp continuous_snd))).mul hFC
      exact (hCont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).integrable_indicator
        (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
    let g (x y z : ℝ) : ℝ := regHilbertDivDiff ε x y z - regHilbertKernel ε (x - y) * regHilbertKernel ε (x - z)
    have hgC : Continuous (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2.1 p.2.2) :=
      continuous_regHilbertDifference hε
    have hRot {F : ℝ → ℝ → ℝ → ℝ} (hFC : Continuous (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2.1 p.2.2)) :
        (∫ p : ℝ × (ℝ × ℝ), f p.1 * f p.2.1 * f p.2.2 * F p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) =
          ∫ p : ℝ × (ℝ × ℝ), f p.1 * f p.2.1 * f p.2.2 * F p.2.2 p.1 p.2.1 ∂volume.prod (volume.prod volume) := by
      have hI1 := hInt3 F hFC
      have hI1' : Integrable (Function.uncurry fun (x : ℝ) (q : ℝ × ℝ) => f x * f q.1 * f q.2 * F x q.1 q.2)
          (volume.prod (volume.prod volume)) := hI1
      have hI2 := hInt3 (fun x y z => F z x y) (continuous_cyclic_right hFC)
      have hIntSwap : Integrable (fun q : ℝ × ℝ => ∫ x : ℝ, f x * f q.1 * f q.2 * F x q.1 q.2) (volume.prod volume) :=
        hI1.swap.integral_prod_left
      rw [integral_prod _ hI1, integral_integral_swap hI1', integral_prod _ hIntSwap, integral_prod _ hI2]
      refine integral_congr_ae ?_
      filter_upwards [hI2.prod_right_ae] with y hy
      rw [integral_prod _ hy]
      refine integral_congr_ae ?_
      filter_upwards [hy.prod_right_ae] with z _
      congr 1; funext x; ring
    have hg1 := hInt3 g hgC
    have hg2 := hInt3 (fun x y z => g y z x) (continuous_cyclic_left hgC)
    have hg3 := hInt3 (fun x y z => g z x y) (continuous_cyclic_right hgC)
    have hCyc : 3 * (∫ p : ℝ × (ℝ × ℝ), f p.1 * f p.2.1 * f p.2.2 * g p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) =
        ∫ p : ℝ × (ℝ × ℝ), f p.1 * f p.2.1 * f p.2.2 * (3 * ε ^ 4 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) *
          ((p.2.2 - p.1) ^ 2 + ε ^ 2) * ((p.1 - p.2.1) ^ 2 + ε ^ 2))) ∂volume.prod (volume.prod volume) := by
      have h1 := hRot hgC
      have h2 := hRot (F := fun x y z => g z x y) (continuous_cyclic_right hgC)
      have hg12 : Integrable (fun p : ℝ × (ℝ × ℝ) =>
          f p.1 * f p.2.1 * f p.2.2 * g p.1 p.2.1 p.2.2 + f p.1 * f p.2.1 * f p.2.2 * g p.2.1 p.2.2 p.1)
          (volume.prod (volume.prod volume)) := hg1.add hg2
      have hS := (integral_add hg12 hg3).trans (by rw [integral_add hg1 hg2])
      have hEq : (fun p : ℝ × (ℝ × ℝ) => f p.1 * f p.2.1 * f p.2.2 * g p.1 p.2.1 p.2.2 +
            f p.1 * f p.2.1 * f p.2.2 * g p.2.1 p.2.2 p.1 + f p.1 * f p.2.1 * f p.2.2 * g p.2.2 p.1 p.2.1) =
          fun p => f p.1 * f p.2.1 * f p.2.2 * (3 * ε ^ 4 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) *
            ((p.2.2 - p.1) ^ 2 + ε ^ 2) * ((p.1 - p.2.1) ^ 2 + ε ^ 2))) := funext fun ⟨x, y, z⟩ => by
        rw [← mul_add, ← mul_add, regHilbert_cyclic_identity hε x y z]
      rw [← hEq]; linarith only [h1, h2, hS]
    have hX : Continuous (Prod.fst : ℝ × (ℝ × ℝ) → ℝ) := continuous_fst
    have hY : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.1) := continuous_fst.comp continuous_snd
    have hZ : Continuous (fun p : ℝ × (ℝ × ℝ) => p.2.2) := continuous_snd.comp continuous_snd
    have hDD := hInt3 (fun x y z => regHilbertDivDiff ε x y z)
      (continuous_regHilbertDivDiff_comp hε hX hY hZ)
    have hKK := hInt3 (fun x y z => regHilbertKernel ε (x - y) * regHilbertKernel ε (x - z))
      ((continuous_regHilbert_comp hε (hX.sub hY)).mul (continuous_regHilbert_comp hε (hX.sub hZ)))
    have hTK := hInt3 (fun x y z => 1 / (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)))
      (continuous_inv_triple_den hε (hY.sub hZ) (hZ.sub hX) (hX.sub hY))
    have hLHS : (∫ p : ℝ × (ℝ × ℝ), f p.1 * f p.2.1 * f p.2.2 * g p.1 p.2.1 p.2.2 ∂volume.prod (volume.prod volume)) =
        (∫ x : ℝ, ∫ y : ℝ, Dε ε x y * f x * f y) - (∫ x : ℝ, (Hε ε x) ^ 2 * f x) := by
      have hEq : (fun p : ℝ × (ℝ × ℝ) => f p.1 * f p.2.1 * f p.2.2 * g p.1 p.2.1 p.2.2) =
          fun p => f p.1 * f p.2.1 * f p.2.2 * regHilbertDivDiff ε p.1 p.2.1 p.2.2 -
            f p.1 * f p.2.1 * f p.2.2 * (regHilbertKernel ε (p.1 - p.2.1) * regHilbertKernel ε (p.1 - p.2.2)) :=
        funext fun p => by dsimp only [g]; ring
      rw [hEq, integral_sub hDD hKK, integral_prod _ hDD, integral_prod _ hKK]
      congr 1
      · refine integral_congr_ae ?_
        filter_upwards [hDD.prod_right_ae] with x hx
        rw [integral_prod _ hx]; congr 1; funext y
        dsimp only [Dε]; rw [← integral_mul_const, ← integral_mul_const]; congr 1; funext z; ring
      · refine integral_congr_ae ?_
        filter_upwards [hKK.prod_right_ae] with x hx
        rw [integral_prod _ hx]
        have hIn (y : ℝ) : (∫ z : ℝ, f x * f y * f z * (regHilbertKernel ε (x - y) * regHilbertKernel ε (x - z))) =
            (f x * f y * regHilbertKernel ε (x - y)) * Hε ε x := by
          dsimp only [Hε]; rw [← integral_const_mul]; congr 1; funext z; ring
        simp_rw [hIn, integral_mul_const]
        have hOut : (∫ y : ℝ, f x * f y * regHilbertKernel ε (x - y)) = f x * Hε ε x := by
          dsimp only [Hε]; rw [← integral_const_mul]; congr 1; funext y; ring
        rw [hOut]; ring
    have hRHS : (∫ p : ℝ × (ℝ × ℝ), f p.1 * f p.2.1 * f p.2.2 * (3 * ε ^ 4 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) *
          ((p.2.2 - p.1) ^ 2 + ε ^ 2) * ((p.1 - p.2.1) ^ 2 + ε ^ 2))) ∂volume.prod (volume.prod volume)) =
        6 * regTripleKernelInt ε f := by
      unfold regTripleKernelInt
      have hEq : (fun p : ℝ × (ℝ × ℝ) => f p.1 * f p.2.1 * f p.2.2 * (3 * ε ^ 4 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) *
          ((p.2.2 - p.1) ^ 2 + ε ^ 2) * ((p.1 - p.2.1) ^ 2 + ε ^ 2)))) =
          fun p => (3 * ε ^ 4) * (f p.1 * f p.2.1 * f p.2.2 * (1 / (((p.2.1 - p.2.2) ^ 2 + ε ^ 2) *
            ((p.2.2 - p.1) ^ 2 + ε ^ 2) * ((p.1 - p.2.1) ^ 2 + ε ^ 2)))) := funext fun p => by ring
      rw [hEq, integral_const_mul, integral_prod _ hTK]
      have hCon : (∫ x : ℝ, ∫ q : ℝ × ℝ, f x * f q.1 * f q.2 *
            (1 / (((q.1 - q.2) ^ 2 + ε ^ 2) * ((q.2 - x) ^ 2 + ε ^ 2) * ((x - q.1) ^ 2 + ε ^ 2))) ∂volume.prod volume) =
          ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, f x * f y * f z /
            (((y - z) ^ 2 + ε ^ 2) * ((z - x) ^ 2 + ε ^ 2) * ((x - y) ^ 2 + ε ^ 2)) := by
        refine integral_congr_ae ?_
        filter_upwards [hTK.prod_right_ae] with x hx
        rw [integral_prod _ hx]; congr 1; funext y; congr 1; funext z; ring
      rw [hCon]; ring
    rw [hLHS, hRHS] at hCyc; linarith only [hCyc]
  -- Step 2: Send `ε → 0⁺`!
  have hDiagNull : (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have hZero : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x => by
      have hPre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
      rw [hPre, Real.volume_singleton]
    simp_rw [hZero, lintegral_zero]
  have hLimH2 : Tendsto (fun ε : ℝ => ∫ x : ℝ, (Hε ε x) ^ 2 * f x) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (hilbertTransform f x) ^ 2 * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (Icc (-R) R).indicator (fun _ => C_H ^ 2 * B0) x) ?_ ?_
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
      (ae_of_all _ fun x => ((hLimH x).pow 2).mul_const (f x))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      have hHCont : Continuous (Hε ε) := by
        have hInt0 : Integrable (fun y => f y) volume := integrable_of_continuous_supp hR hCD.continuous hSupp
        refine continuous_of_dominated (F := fun x y => f y * regHilbertKernel ε (x - y))
          (bound := fun y => |f y| * (1 / (2 * ε)))
          (fun x => (hCD.continuous.mul (continuous_regHilbert_comp hε (continuous_const.sub continuous_id))).aestronglyMeasurable)
          (fun x => ae_of_all _ fun y => by
            rw [Real.norm_eq_abs, abs_mul]
            have hKB : |regHilbertKernel ε (x - y)| ≤ 1 / (2 * ε) := by
              unfold regHilbertKernel; rw [abs_div, abs_of_pos (by positivity : 0 < (x - y) ^ 2 + ε ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
              have hSq := sq_nonneg (|x - y| - ε); rw [sub_sq, sq_abs] at hSq; linarith only [hSq]
            exact mul_le_mul_of_nonneg_left hKB (abs_nonneg _))
          (hInt0.abs.mul_const _)
          (ae_of_all _ fun y => continuous_const.mul (continuous_regHilbert_comp hε (continuous_id.sub (continuous_const (y := y)))))
      exact ((hHCont.pow 2).mul hCD.continuous).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      by_cases hx : x ∈ Icc (-R) R
      · rw [indicator_of_mem hx]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hHBnd ε hε x) 2) (hB0.2 x) (abs_nonneg _) (sq_nonneg C_H)
      · rw [indicator_of_notMem hx]
        have hOut : R < |x| := by rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
        rw [hSupp x hOut, abs_zero, mul_zero]
  have hLimD2 : Tendsto (fun ε : ℝ => ∫ x : ℝ, ∫ y : ℝ, Dε ε x y * f x * f y) (𝓝[>] 0)
      (𝓝 (∫ p : ℝ × ℝ, ((hilbertTransform f p.1 - hilbertTransform f p.2) / (p.1 - p.2)) * f p.1 * f p.2 ∂volume.prod volume)) := by
    have hEqProd : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ x : ℝ, ∫ y : ℝ, Dε ε x y * f x * f y) =
        ∫ p : ℝ × ℝ, Dε ε p.1 p.2 * f p.1 * f p.2 ∂volume.prod volume := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      have hDC : Continuous (fun p : ℝ × ℝ => Dε ε p.1 p.2) := by
        have hInt0 : Integrable (fun z => |f z|) volume := (integrable_of_continuous_supp hR hCD.continuous hSupp).abs
        refine continuous_of_dominated (F := fun (p : ℝ × ℝ) z => f z * regHilbertDivDiff ε p.1 p.2 z)
          (bound := fun z => |f z| * (2 / ε ^ 2))
          (fun p => (hCD.continuous.mul (continuous_regHilbertDivDiff_comp hε0
            (continuous_const (y := p.1)) (continuous_const (y := p.2)) continuous_id)).aestronglyMeasurable)
          (fun p => ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            have hKB : |regHilbertDivDiff ε p.1 p.2 z| ≤ 2 / ε ^ 2 := by
              unfold regHilbertDivDiff
              rw [abs_div, abs_of_pos (by positivity : 0 < ((p.1 - z) ^ 2 + ε ^ 2) * ((p.2 - z) ^ 2 + ε ^ 2))]
              have h1 : |ε ^ 2 - (p.1 - z) * (p.2 - z)| ≤ ε ^ 2 + |(p.1 - z) * (p.2 - z)| := by
                have h := abs_sub (ε ^ 2) ((p.1 - z) * (p.2 - z))
                rwa [abs_of_nonneg (sq_nonneg ε)] at h
              have hAM : |(p.1 - z) * (p.2 - z)| ≤ ((p.1 - z) ^ 2 + (p.2 - z) ^ 2) / 2 := by
                rw [abs_mul]; have := sq_nonneg (|p.1 - z| - |p.2 - z|); rw [sub_sq, sq_abs, sq_abs] at this; linarith
              have hNum : |ε ^ 2 - (p.1 - z) * (p.2 - z)| ≤ ((p.1 - z) ^ 2 + ε ^ 2) + ((p.2 - z) ^ 2 + ε ^ 2) := by
                linarith [h1, hAM, sq_nonneg (p.1 - z), sq_nonneg (p.2 - z), sq_nonneg ε]
              have hDen : ε ^ 2 * (((p.1 - z) ^ 2 + ε ^ 2) + ((p.2 - z) ^ 2 + ε ^ 2)) ≤
                  2 * (((p.1 - z) ^ 2 + ε ^ 2) * ((p.2 - z) ^ 2 + ε ^ 2)) := by
                have hA : ε ^ 2 ≤ (p.1 - z) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
                have hB : ε ^ 2 ≤ (p.2 - z) ^ 2 + ε ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
                nlinarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [sq_pos_of_pos hε0]
            exact mul_le_mul_of_nonneg_left hKB (abs_nonneg _))
          (hInt0.mul_const _)
          (ae_of_all _ fun z => (continuous_const (y := f z)).mul
            (continuous_regHilbertDivDiff_comp hε0 continuous_fst continuous_snd (continuous_const (y := z))))
      have hIntP : Integrable (fun p : ℝ × ℝ => Dε ε p.1 p.2 * f p.1 * f p.2) (volume.prod volume) := by
        have hEq : (fun p : ℝ × ℝ => Dε ε p.1 p.2 * f p.1 * f p.2) =
            (Icc (-R) R ×ˢ Icc (-R) R).indicator (fun p => Dε ε p.1 p.2 * f p.1 * f p.2) := by
          funext ⟨x, y⟩; by_cases h : (x, y) ∈ Icc (-R) R ×ˢ Icc (-R) R
          · rw [indicator_of_mem h]
          · rw [indicator_of_notMem h]
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at h
            rcases h with (h1 | h1) | (h2 | h2)
            · rw [hSupp x (lt_abs.mpr (Or.inr (by linarith))), mul_zero, zero_mul]
            · rw [hSupp x (lt_abs.mpr (Or.inl h1)), mul_zero, zero_mul]
            · rw [hSupp y (lt_abs.mpr (Or.inr (by linarith))), mul_zero]
            · rw [hSupp y (lt_abs.mpr (Or.inl h2)), mul_zero]
        rw [hEq]
        exact (((hDC.mul (hCD.continuous.comp continuous_fst)).mul (hCD.continuous.comp continuous_snd)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
      exact (integral_prod _ hIntP).symm
    refine Tendsto.congr' (EventuallyEq.symm hEqProd) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ => (Icc (-R) R ×ˢ Icc (-R) R).indicator (fun _ => C_D * B0 ^ 2) p) ?_ ?_
      ((integrableOn_const (hs := (measure_Icc_lt_top.trans_le le_rfl |> fun h => by
        rw [Measure.prod_prod]; exact ENNReal.mul_ne_top h.ne h.ne))).integrable_indicator
        (measurableSet_Icc.prod measurableSet_Icc)) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hM : Measurable (fun p : ℝ × ℝ => Dε ε p.1 p.2 * f p.1 * f p.2) := by
        have hM3 : Measurable (fun q : (ℝ × ℝ) × ℝ => f q.2 * regHilbertDivDiff ε q.1.1 q.1.2 q.2) :=
          (hCD.continuous.measurable.comp measurable_snd).mul
            ((measurable_const.sub (((measurable_fst.comp measurable_fst).sub measurable_snd).mul
              ((measurable_snd.comp measurable_fst).sub measurable_snd))).div
              (((((measurable_fst.comp measurable_fst).sub measurable_snd).pow_const 2).add measurable_const).mul
                ((((measurable_snd.comp measurable_fst).sub measurable_snd).pow_const 2).add measurable_const)))
        exact ((hM3.stronglyMeasurable.integral_prod_right.measurable).mul
          (hCD.continuous.measurable.comp measurable_fst)).mul (hCD.continuous.measurable.comp measurable_snd)
      exact hM.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine ae_of_all _ fun ⟨x, y⟩ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      by_cases h : (x, y) ∈ Icc (-R) R ×ˢ Icc (-R) R
      · rw [indicator_of_mem h]
        have hFF : |f x| * |f y| ≤ B0 ^ 2 := by rw [sq]; exact mul_le_mul (hB0.2 x) (hB0.2 y) (abs_nonneg _) hB0.1
        calc |Dε ε x y| * |f x| * |f y| = |Dε ε x y| * (|f x| * |f y|) := mul_assoc _ _ _
          _ ≤ C_D * B0 ^ 2 := mul_le_mul (hDBnd ε hε x y) hFF (by positivity) hCD0
      · rw [indicator_of_notMem h]
        simp only [mem_prod, mem_Icc, not_and_or, not_le] at h
        rcases h with (h1 | h1) | (h2 | h2)
        · rw [hSupp x (lt_abs.mpr (Or.inr (by linarith))), abs_zero, mul_zero, zero_mul]
        · rw [hSupp x (lt_abs.mpr (Or.inl h1)), abs_zero, mul_zero, zero_mul]
        · rw [hSupp y (lt_abs.mpr (Or.inr (by linarith))), abs_zero, mul_zero]
        · rw [hSupp y (lt_abs.mpr (Or.inl h2)), abs_zero, mul_zero]
    · have hAE : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p.1 ≠ p.2 := by
        rw [ae_iff]; simpa only [Classical.not_not] using hDiagNull
      filter_upwards [hAE] with p hp
      exact ((hLimD p.1 p.2 hp).mul_const (f p.1)).mul_const (f p.2)
  -- Step 3: Evaluate `∬ ((H f x - H f y) / (x - y)) f x f y = 2 ∫ (H f x)² f x` via truncation `|x - y| > δ`!
  have hEvalD2 : (∫ p : ℝ × ℝ, ((hilbertTransform f p.1 - hilbertTransform f p.2) / (p.1 - p.2)) * f p.1 * f p.2 ∂volume.prod volume) =
      2 * ∫ x : ℝ, (hilbertTransform f x) ^ 2 * f x := by
    have hD1CD : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := contDiffOn_univ.mp (hCD.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
    have hD2CD : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) := contDiffOn_univ.mp (hD1CD.contDiffOn.deriv_of_isOpen isOpen_univ (by simp))
    have hSupp1 : ∀ x, R < |x| → deriv f x = 0 := fun x hx => deriv_eq_zero_of_supp hSupp hx
    have hSupp2 : ∀ x, R < |x| → deriv (deriv f) x = 0 := fun x hx => deriv_eq_zero_of_supp hSupp1 hx
    obtain ⟨B1, hB1, hfB1⟩ : ∃ B1 ≥ (0 : ℝ), ∀ x, |deriv f x| ≤ B1 := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD1CD.continuous.continuousOn (s := Icc (-R) R)
      refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
      by_cases hx : |x| ≤ R
      · have hTmp := (hM x (abs_le.mp hx)).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
      · rw [hSupp1 x (lt_of_not_ge hx), abs_zero]; exact le_max_right _ _
    obtain ⟨B2, hB2, hfB2⟩ : ∃ B2 ≥ (0 : ℝ), ∀ x, |deriv (deriv f) x| ≤ B2 := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD2CD.continuous.continuousOn (s := Icc (-R) R)
      refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
      by_cases hx : |x| ≤ R
      · have hTmp := (hM x (abs_le.mp hx)).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
      · rw [hSupp2 x (lt_of_not_ge hx), abs_zero]; exact le_max_right _ _
    have hHCont : Continuous (hilbertTransform f) :=
      continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_hilbertTransform hR hB0.1 hB1 hB2 (hCD.of_le (WithTop.coe_le_coe.mpr le_top)) hSupp hB0.2 hfB1 hfB2 x).continuousAt
    have hHBnd_H (x : ℝ) : |hilbertTransform f x| ≤ C_H := by
      have hLimAbs : Tendsto (fun ε : ℝ => |Hε ε x|) (𝓝[>] 0) (𝓝 |hilbertTransform f x|) :=
        continuous_abs.continuousAt.tendsto.comp (hLimH x)
      exact le_of_tendsto hLimAbs (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hHBnd ε hε x)
    have hDBnd_H (x y : ℝ) (hxy : x ≠ y) : |(hilbertTransform f x - hilbertTransform f y) / (x - y)| ≤ C_D := by
      have hLimAbs := continuous_abs.continuousAt.tendsto.comp (hLimD x y hxy)
      exact le_of_tendsto hLimAbs (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hDBnd ε hε x y)
    let Iδ (δ : ℝ) : ℝ := ∫ p : ℝ × ℝ, {p : ℝ × ℝ | δ < |p.1 - p.2|}.indicator
      (fun p => ((hilbertTransform f p.1 - hilbertTransform f p.2) / (p.1 - p.2)) * f p.1 * f p.2) p
      ∂volume.prod volume
    -- Limit A: `Iδ δ → ∬ ((H f x - H f y) / (x - y)) f x f y` as `δ → 0⁺` by DCT!
    have hLimA : Tendsto Iδ (𝓝[>] 0)
        (𝓝 (∫ p : ℝ × ℝ, ((hilbertTransform f p.1 - hilbertTransform f p.2) / (p.1 - p.2)) * f p.1 * f p.2 ∂volume.prod volume)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p : ℝ × ℝ => (Icc (-R) R ×ˢ Icc (-R) R).indicator (fun _ => C_D * B0 ^ 2) p) ?_ ?_
        ((integrableOn_const (hs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)).integrable_indicator
          (measurableSet_Icc.prod measurableSet_Icc)) ?_
      · refine Eventually.of_forall fun δ => ?_
        have hM : Measurable (fun p : ℝ × ℝ => ((hilbertTransform f p.1 - hilbertTransform f p.2) / (p.1 - p.2)) * f p.1 * f p.2) :=
          ((((hHCont.measurable.comp measurable_fst).sub (hHCont.measurable.comp measurable_snd)).div
            (measurable_fst.sub measurable_snd)).mul (hCD.continuous.measurable.comp measurable_fst)).mul
            (hCD.continuous.measurable.comp measurable_snd)
        exact (hM.indicator (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.sub continuous_snd))).measurableSet).aestronglyMeasurable
      · refine Eventually.of_forall fun δ => ae_of_all _ fun ⟨x, y⟩ => ?_
        by_cases hIn : (x, y) ∈ Icc (-R) R ×ˢ Icc (-R) R
        · rw [indicator_of_mem hIn]
          by_cases hδ : δ < |x - y|
          · rw [indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | δ < |p.1 - p.2|} from hδ), Real.norm_eq_abs, abs_mul, abs_mul]
            by_cases hxy : x = y
            · subst hxy; simp; exact mul_nonneg hCD0 (sq_nonneg B0)
            · have hFF : |f x| * |f y| ≤ B0 ^ 2 := by rw [sq]; exact mul_le_mul (hB0.2 x) (hB0.2 y) (abs_nonneg _) hB0.1
              calc _ = |(hilbertTransform f x - hilbertTransform f y) / (x - y)| * (|f x| * |f y|) := mul_assoc _ _ _
                _ ≤ C_D * B0 ^ 2 := mul_le_mul (hDBnd_H x y hxy) hFF (by positivity) hCD0
          · rw [indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | δ < |p.1 - p.2|} from hδ), norm_zero]; positivity
        · rw [indicator_of_notMem hIn]
          by_cases hδ : δ < |x - y|
          · rw [indicator_of_mem (show (x, y) ∈ {p : ℝ × ℝ | δ < |p.1 - p.2|} from hδ), Real.norm_eq_abs, abs_mul, abs_mul]
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at hIn
            rcases hIn with (h1 | h1) | (h2 | h2)
            · rw [hSupp x (lt_abs.mpr (Or.inr (by linarith))), abs_zero, mul_zero, zero_mul]
            · rw [hSupp x (lt_abs.mpr (Or.inl h1)), abs_zero, mul_zero, zero_mul]
            · rw [hSupp y (lt_abs.mpr (Or.inr (by linarith))), abs_zero, mul_zero]
            · rw [hSupp y (lt_abs.mpr (Or.inl h2)), abs_zero, mul_zero]
          · rw [indicator_of_notMem (show (x, y) ∉ {p : ℝ × ℝ | δ < |p.1 - p.2|} from hδ), norm_zero]
      · have hAE : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, p.1 ≠ p.2 := by
          rw [ae_iff]; simpa only [Classical.not_not] using hDiagNull
        filter_upwards [hAE] with p hp
        have hPos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hp)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hPos] with δ hδ
        exact (indicator_of_mem (show p ∈ {p : ℝ × ℝ | δ < |p.1 - p.2|} from hδ.2)
          (fun p : ℝ × ℝ => ((hilbertTransform f p.1 - hilbertTransform f p.2) / (p.1 - p.2)) * f p.1 * f p.2)).symm
    -- Limit B: For every `δ > 0`, split `Iδ δ = 2 ∫ x, H f x * f x * ∫_{u > δ} (f(x-u) - f(x+u)) / u du`,
    -- which converges to `2 ∫ (H f x)² f x` as `δ → 0⁺`!
    have hSplitδ {δ : ℝ} (hδ : 0 < δ) :
        Iδ δ = 2 * ∫ x : ℝ, hilbertTransform f x * f x *
          (∫ u in Ioi δ, (f (x - u) - f (x + u)) / u) := by
      let Sδ : Set (ℝ × ℝ) := {p : ℝ × ℝ | δ < |p.1 - p.2|}
      have hSδM : MeasurableSet Sδ :=
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_fst.sub continuous_snd))).measurableSet
      have hIntPart (g1 g2 : ℝ → ℝ) (hg1 : Continuous g1) (hg2 : Continuous g2)
          (hs1 : ∀ x, R < |x| → g1 x = 0) (hs2 : ∀ x, R < |x| → g2 x = 0) :
          Integrable (Sδ.indicator fun p : ℝ × ℝ => (g1 p.1 * g2 p.2) / (p.1 - p.2)) (volume.prod volume) := by
        obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hg1.continuousOn (s := Icc (-R) R)
        obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hg2.continuousOn (s := Icc (-R) R)
        have hDom : Integrable ((Icc (-R) R ×ˢ Icc (-R) R).indicator fun _ => max M1 0 * max M2 0 / δ) (volume.prod volume) :=
          (integrableOn_const (hs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)).integrable_indicator
            (measurableSet_Icc.prod measurableSet_Icc)
        refine hDom.mono' ((((hg1.measurable.comp measurable_fst).mul (hg2.measurable.comp measurable_snd)).div
          (measurable_fst.sub measurable_snd)).indicator hSδM).aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ => ?_)
        by_cases hIn : (x, y) ∈ Icc (-R) R ×ˢ Icc (-R) R
        · rw [indicator_of_mem hIn]
          by_cases hD : δ < |x - y|
          · rw [indicator_of_mem (show (x, y) ∈ Sδ from hD), Real.norm_eq_abs, abs_div, abs_mul]
            have h1 : |g1 x| ≤ max M1 0 := by have hTmp := (hM1 x hIn.1).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
            have h2 : |g2 y| ≤ max M2 0 := by have hTmp := (hM2 y hIn.2).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
            exact div_le_div₀ (by positivity) (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)) hδ hD.le
          · rw [indicator_of_notMem (show (x, y) ∉ Sδ from hD), norm_zero]; positivity
        · rw [indicator_of_notMem hIn]
          by_cases hD : δ < |x - y|
          · rw [indicator_of_mem (show (x, y) ∈ Sδ from hD), Real.norm_eq_abs, abs_div, abs_mul]
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at hIn
            rcases hIn with (h1 | h1) | (h2 | h2)
            · rw [hs1 x (lt_abs.mpr (Or.inr (by linarith))), abs_zero, zero_mul, zero_div]
            · rw [hs1 x (lt_abs.mpr (Or.inl h1)), abs_zero, zero_mul, zero_div]
            · rw [hs2 y (lt_abs.mpr (Or.inr (by linarith))), abs_zero, mul_zero, zero_div]
            · rw [hs2 y (lt_abs.mpr (Or.inl h2)), abs_zero, mul_zero, zero_div]
          · rw [indicator_of_notMem (show (x, y) ∉ Sδ from hD), norm_zero]
      have hI1 : Integrable (Sδ.indicator fun p : ℝ × ℝ => ((hilbertTransform f p.1 * f p.1) * f p.2) / (p.1 - p.2)) (volume.prod volume) :=
        hIntPart (fun x => hilbertTransform f x * f x) f (hHCont.mul hCD.continuous) hCD.continuous
          (fun x hx => by rw [hSupp x hx, mul_zero]) hSupp
      have hI2 : Integrable (Sδ.indicator fun p : ℝ × ℝ => (f p.1 * (hilbertTransform f p.2 * f p.2)) / (p.1 - p.2)) (volume.prod volume) :=
        hIntPart f (fun y => hilbertTransform f y * f y) hCD.continuous (hHCont.mul hCD.continuous)
          hSupp (fun y hy => by rw [hSupp y hy, mul_zero])
      have hEqSplit : (Sδ.indicator fun p : ℝ × ℝ => ((hilbertTransform f p.1 - hilbertTransform f p.2) / (p.1 - p.2)) * f p.1 * f p.2) =
          fun p => Sδ.indicator (fun p : ℝ × ℝ => ((hilbertTransform f p.1 * f p.1) * f p.2) / (p.1 - p.2)) p -
            Sδ.indicator (fun p : ℝ × ℝ => (f p.1 * (hilbertTransform f p.2 * f p.2)) / (p.1 - p.2)) p := by
        funext p; by_cases hp : p ∈ Sδ <;> simp [hp]; ring
      dsimp only [Iδ]; rw [hEqSplit, integral_sub hI1 hI2]
      have hSwapNeg : (∫ p : ℝ × ℝ, Sδ.indicator (fun p : ℝ × ℝ => (f p.1 * (hilbertTransform f p.2 * f p.2)) / (p.1 - p.2)) p
            ∂volume.prod volume) =
          -(∫ p : ℝ × ℝ, Sδ.indicator (fun p : ℝ × ℝ => ((hilbertTransform f p.1 * f p.1) * f p.2) / (p.1 - p.2)) p
            ∂volume.prod volume) := by
        rw [integral_prod _ hI2,
          integral_integral_swap (f := fun x y => Sδ.indicator (fun p : ℝ × ℝ => (f p.1 * (hilbertTransform f p.2 * f p.2)) / (p.1 - p.2)) (x, y)) hI2,
          integral_prod _ hI1, ← integral_neg]
        congr 1; funext x; rw [← integral_neg]; congr 1; funext y
        by_cases hD : δ < |x - y|
        · have hD' : δ < |y - x| := by rwa [abs_sub_comm]
          rw [indicator_of_mem (show (y, x) ∈ Sδ from hD'), indicator_of_mem (show (x, y) ∈ Sδ from hD)]
          have hNeg : y - x = -(x - y) := by ring
          rw [hNeg, div_neg]; ring
        · have hD' : ¬ δ < |y - x| := by rwa [abs_sub_comm]
          rw [indicator_of_notMem (show (y, x) ∉ Sδ from hD'), indicator_of_notMem (show (x, y) ∉ Sδ from hD), neg_zero]
      rw [hSwapNeg, sub_neg_eq_add, ← two_mul, integral_prod _ hI1]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x => ?_)
      -- Fold `∫_{|x - y| > δ} (H f x * f x * f y) / (x - y) dy = H f x * f x * ∫_{u > δ} (f(x-u) - f(x+u)) / u du`!
      have hCh : (∫ y : ℝ, Sδ.indicator (fun p : ℝ × ℝ => ((hilbertTransform f p.1 * f p.1) * f p.2) / (p.1 - p.2)) (x, y)) =
          hilbertTransform f x * f x * ∫ u : ℝ, {u : ℝ | δ < |u|}.indicator (fun u => f (x - u) / u) u := by
        rw [← integral_const_mul]
        have h1 := integral_sub_left_eq_self (fun y : ℝ => Sδ.indicator
          (fun p : ℝ × ℝ => ((hilbertTransform f p.1 * f p.1) * f p.2) / (p.1 - p.2)) (x, y)) volume x
        rw [← h1]; congr 1; funext u
        by_cases hu : δ < |u|
        · rw [indicator_of_mem (show (x, x - u) ∈ Sδ by dsimp only [Sδ]; simpa using hu),
            indicator_of_mem (show u ∈ {u : ℝ | δ < |u|} from hu), sub_sub_cancel]; ring
        · rw [indicator_of_notMem (show (x, x - u) ∉ Sδ by dsimp only [Sδ]; simpa using hu),
            indicator_of_notMem (show u ∉ {u : ℝ | δ < |u|} from hu), mul_zero]
      dsimp only; rw [hCh]; congr 1
      have hIntU : Integrable ({u : ℝ | δ < |u|}.indicator fun u => f (x - u) / u) volume := by
        have hDom : Integrable ((Icc (-(|x| + R)) (|x| + R)).indicator fun _ => B0 / δ) volume :=
          (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
        refine hDom.mono' (((hCD.continuous.comp (continuous_const.sub continuous_id)).measurable.div measurable_id).indicator
          (isOpen_lt continuous_const continuous_abs).measurableSet).aestronglyMeasurable (ae_of_all _ fun u => ?_)
        by_cases hu : |u| ≤ |x| + R
        · rw [indicator_of_mem (show u ∈ Icc (-(|x| + R)) (|x| + R) from abs_le.mp hu)]
          by_cases hD : δ < |u|
          · rw [indicator_of_mem (show u ∈ {u : ℝ | δ < |u|} from hD), Real.norm_eq_abs, abs_div]
            exact div_le_div₀ hB0.1 (hB0.2 _) hδ hD.le
          · rw [indicator_of_notMem (show u ∉ {u : ℝ | δ < |u|} from hD), norm_zero]; exact div_nonneg hB0.1 hδ.le
        · rw [indicator_of_notMem (show u ∉ Icc (-(|x| + R)) (|x| + R) from fun h => hu (abs_le.mpr h))]
          by_cases hD : δ < |u|
          · rw [indicator_of_mem (show u ∈ {u : ℝ | δ < |u|} from hD), Real.norm_eq_abs, abs_div]
            have hOut : R < |x - u| := by have := abs_sub_abs_le_abs_sub u x; rw [abs_sub_comm] at this; linarith
            rw [hSupp (x - u) hOut, abs_zero, zero_div]
          · rw [indicator_of_notMem (show u ∉ {u : ℝ | δ < |u|} from hD), norm_zero]
      rw [← integral_add_compl measurableSet_Ioi hIntU]
      have hInterEq : Ioi (0 : ℝ) ∩ {u : ℝ | δ < |u|} = Ioi δ := by
        ext u; simp only [mem_inter_iff, mem_Ioi, mem_setOf_eq]
        constructor
        · rintro ⟨hu, h1⟩; rwa [abs_of_pos hu] at h1
        · intro h1; exact ⟨hδ.trans h1, by rwa [abs_of_pos (hδ.trans h1)]⟩
      have hPosPart : (∫ u in Ioi (0 : ℝ), {u : ℝ | δ < |u|}.indicator (fun u => f (x - u) / u) u) =
          ∫ u in Ioi δ, f (x - u) / u := by
        rw [setIntegral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet, hInterEq]
      have hNegPart : (∫ u in (Ioi (0 : ℝ))ᶜ, {u : ℝ | δ < |u|}.indicator (fun u => f (x - u) / u) u) =
          ∫ u in Ioi δ, (-f (x + u) / u) := by
        rw [compl_Ioi, setIntegral_congr_set Iio_ae_eq_Iic.symm,
          setIntegral_Iio_zero_eq_Ioi_neg (fun u => {u : ℝ | δ < |u|}.indicator (fun u => f (x - u) / u) u)]
        have hEq1 : (∫ u in Ioi (0 : ℝ), {u : ℝ | δ < |u|}.indicator (fun u => f (x - u) / u) (-u)) =
            ∫ u in Ioi (0 : ℝ), {u : ℝ | δ < |u|}.indicator (fun u => -f (x + u) / u) u := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
          by_cases hu : δ < |u|
          · rw [indicator_of_mem (show -u ∈ {u : ℝ | δ < |u|} by rw [mem_setOf_eq, abs_neg]; exact hu),
              indicator_of_mem (show u ∈ {u : ℝ | δ < |u|} from hu),
              sub_neg_eq_add, div_neg, neg_div]
          · rw [indicator_of_notMem (show -u ∉ {u : ℝ | δ < |u|} by rw [mem_setOf_eq, abs_neg]; exact hu),
              indicator_of_notMem (show u ∉ {u : ℝ | δ < |u|} from hu)]
        rw [hEq1, setIntegral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet, hInterEq]
      rw [hPosPart, hNegPart]
      have hIoiSub : Ioi δ ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hδ.le
      have hIntPos : IntegrableOn (fun u => f (x - u) / u) (Ioi δ) volume := by
        have h1 := hIntU.integrableOn (s := Ioi δ)
        exact h1.congr_fun (fun u hu => indicator_of_mem (by rw [mem_setOf_eq, abs_of_pos (hδ.trans hu)]; exact hu) _) measurableSet_Ioi
      have hIntNeg : IntegrableOn (fun u => -f (x + u) / u) (Ioi δ) volume := by
        have h1 := hIntU.comp_neg.integrableOn (s := Ioi δ)
        exact h1.congr_fun (fun u hu => by
          change ({u : ℝ | δ < |u|}.indicator (fun u => f (x - u) / u)) (-u) = _
          rw [indicator_of_mem (show -u ∈ {u : ℝ | δ < |u|} by rw [mem_setOf_eq, abs_neg, abs_of_pos (hδ.trans hu)]; exact hu),
            sub_neg_eq_add, div_neg, neg_div]) measurableSet_Ioi
      rw [← integral_add hIntPos hIntNeg]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    have hLimB : Tendsto Iδ (𝓝[>] 0) (𝓝 (2 * ∫ x : ℝ, (hilbertTransform f x) ^ 2 * f x)) := by
      have hEv : ∀ᶠ δ : ℝ in 𝓝[>] 0, Iδ δ = 2 * ∫ x : ℝ, hilbertTransform f x * f x *
          (∫ u in Ioi δ, (f (x - u) - f (x + u)) / u) := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ; exact hSplitδ hδ
      refine Tendsto.congr' (EventuallyEq.symm hEv) (Tendsto.const_mul 2 ?_)
      have hTailBnd (x : ℝ) {δ : ℝ} (hδ : 0 < δ) : |∫ u in Ioi δ, (f (x - u) - f (x + u)) / u| ≤ 2 * B1 + 4 * R * B0 := by
        have hIntAll := integrableOn_hilbert_integrand hR hB0.1 hB1 (hCD.differentiable (by simp)) hD1CD.continuous hSupp hB0.2 hfB1 x
        have hSub : Ioi δ ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hδ.le
        calc |∫ u in Ioi δ, (f (x - u) - f (x + u)) / u|
            ≤ ∫ u in Ioi δ, |(f (x - u) - f (x + u)) / u| := by exact abs_integral_le_integral_abs' _
          _ ≤ ∫ u in Ioi (0 : ℝ), |(f (x - u) - f (x + u)) / u| :=
              setIntegral_mono_set hIntAll.abs (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hSub)
          _ ≤ 2 * B1 + 4 * R * B0 := by
              have hSp : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
              rw [hSp, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
                (hIntAll.mono_set Ioc_subset_Ioi_self).abs (hIntAll.mono_set (Ioi_subset_Ioi zero_le_one)).abs]
              have hP1 : (∫ u in Ioc (0 : ℝ) 1, |(f (x - u) - f (x + u)) / u|) ≤ 2 * B1 := by
                calc _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (2 * B1) := by
                      refine setIntegral_mono_on (hIntAll.mono_set Ioc_subset_Ioi_self).abs
                        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu => ?_
                      rw [abs_div, abs_of_pos hu.1, div_le_iff₀ hu.1]
                      have hMV := abs_sub_le_of_deriv_le (hCD.differentiable (by simp)) hfB1 (x - u) (x + u)
                      rw [show (x - u) - (x + u) = -(2 * u) by ring, abs_neg, abs_mul,
                        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu.1] at hMV; linarith
                  _ = 2 * B1 := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]; ring
              have hP2 : (∫ u in Ioi (1 : ℝ), |(f (x - u) - f (x + u)) / u|) ≤ 4 * R * B0 := by
                have hIntA : Integrable (fun y => |f y|) volume := (integrable_of_continuous_supp hR hCD.continuous hSupp).abs
                have hB1' := integral_abs_le_of_supp hR hB0.1 hCD.continuous hSupp hB0.2
                calc _ ≤ ∫ u in Ioi (1 : ℝ), (|f (x - u)| + |f (x + u)|) := by
                      refine setIntegral_mono_on (hIntAll.mono_set (Ioi_subset_Ioi zero_le_one)).abs
                        ((hIntA.comp_sub_left x).add (hIntA.comp_add_left x)).integrableOn measurableSet_Ioi fun u hu => ?_
                      rw [abs_div, abs_of_pos (by linarith [hu.out] : 0 < u)]
                      exact (div_le_self (abs_nonneg _) (by linarith [hu.out])).trans (abs_sub _ _)
                  _ ≤ ∫ u : ℝ, (|f (x - u)| + |f (x + u)|) :=
                      setIntegral_le_integral ((hIntA.comp_sub_left x).add (hIntA.comp_add_left x)) (ae_of_all _ fun _ => by positivity)
                  _ = 2 * ∫ y : ℝ, |f y| := by
                      rw [integral_add (hIntA.comp_sub_left x) (hIntA.comp_add_left x),
                        integral_sub_left_eq_self (fun y => |f y|) volume x,
                        integral_add_left_eq_self (μ := volume) (fun y => |f y|) x]; ring
                  _ ≤ 4 * R * B0 := by linarith only [hB1']
              exact add_le_add hP1 hP2
      have hPtLim (x : ℝ) : Tendsto (fun δ : ℝ => ∫ u in Ioi δ, (f (x - u) - f (x + u)) / u)
          (𝓝[>] 0) (𝓝 (hilbertTransform f x)) := by
        have hIntAll := integrableOn_hilbert_integrand hR hB0.1 hB1 (hCD.differentiable (by simp)) hD1CD.continuous hSupp hB0.2 hfB1 x
        have hEq : ∀ᶠ δ : ℝ in 𝓝[>] 0, (∫ u in Ioi δ, (f (x - u) - f (x + u)) / u) =
            ∫ u in Ioi (0 : ℝ), (Ioi δ).indicator (fun u => (f (x - u) - f (x + u)) / u) u := by
          filter_upwards [self_mem_nhdsWithin] with δ hδ
          rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hδ.le)]
        refine Tendsto.congr' (EventuallyEq.symm hEq) ?_
        unfold hilbertTransform
        refine tendsto_integral_filter_of_dominated_convergence (fun u => |(f (x - u) - f (x + u)) / u|)
          (Eventually.of_forall fun δ => hIntAll.aestronglyMeasurable.indicator measurableSet_Ioi)
          (Eventually.of_forall fun δ => ae_of_all _ fun u => by
            by_cases hu : δ < u
            · rw [indicator_of_mem (show u ∈ Ioi δ from hu), Real.norm_eq_abs]
            · rw [indicator_of_notMem (show u ∉ Ioi δ from hu), norm_zero]; exact abs_nonneg _)
          hIntAll.abs ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [Ioo_mem_nhdsGT hu] with δ hδ
            exact (indicator_of_mem (show u ∈ Ioi δ from hδ.2) _).symm)
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => (Icc (-R) R).indicator (fun _ => C_H * B0 * (2 * B1 + 4 * R * B0)) x) ?_ ?_
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc) ?_
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hMeasT : Measurable (fun x : ℝ => ∫ u in Ioi δ, (f (x - u) - f (x + u)) / u) := by
          have hM : Measurable (fun p : ℝ × ℝ => (f (p.1 - p.2) - f (p.1 + p.2)) / p.2) :=
            (((hCD.continuous.measurable.comp (measurable_fst.sub measurable_snd)).sub
              (hCD.continuous.measurable.comp (measurable_fst.add measurable_snd))).div measurable_snd)
          exact hM.stronglyMeasurable.integral_prod_right.measurable
        exact ((hHCont.measurable.mul hCD.continuous.measurable).mul hMeasT).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        refine ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        by_cases hx : x ∈ Icc (-R) R
        · rw [indicator_of_mem hx]
          exact mul_le_mul (mul_le_mul (hHBnd_H x) (hB0.2 x) (abs_nonneg _) hCH0)
            (hTailBnd x hδ) (abs_nonneg _) (mul_nonneg hCH0 hB0.1)
        · rw [indicator_of_notMem hx]
          have hOut : R < |x| := by rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
          rw [hSupp x hOut, abs_zero, mul_zero, zero_mul]
      · refine ae_of_all _ fun x => ?_
        have h1 := (hPtLim x).const_mul (hilbertTransform f x * f x)
        simpa only [show hilbertTransform f x * f x * hilbertTransform f x = (hilbertTransform f x) ^ 2 * f x by ring] using h1
    exact tendsto_nhds_unique hLimA hLimB
  -- Step 4: Combine Limits `hIdEps`, `hLimD2`, `hLimH2`, `hEvalD2`, and `tendsto_triple_kernel_cube_of_continuous`!
  have hLHS_lim : Tendsto (fun ε : ℝ =>
      (1 / 2 : ℝ) * (∫ x : ℝ, ∫ y : ℝ, Dε ε x y * f x * f y) - (1 / 2 : ℝ) * (∫ x : ℝ, (Hε ε x) ^ 2 * f x))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * ∫ x : ℝ, (hilbertTransform f x) ^ 2 * f x)) := by
    have h1 := (hLimD2.const_mul (1 / 2 : ℝ)).sub (hLimH2.const_mul (1 / 2 : ℝ))
    rw [hEvalD2] at h1
    simpa only [show (1 / 2 : ℝ) * (2 * ∫ x : ℝ, (hilbertTransform f x) ^ 2 * f x) -
      (1 / 2 : ℝ) * (∫ x : ℝ, (hilbertTransform f x) ^ 2 * f x) =
      (1 / 2 : ℝ) * ∫ x : ℝ, (hilbertTransform f x) ^ 2 * f x by ring] using h1
  have hRHS_lim : Tendsto (fun ε : ℝ => regTripleKernelInt ε f) (𝓝[>] 0)
      (𝓝 ((Real.pi ^ 2 / 6) * ∫ x : ℝ, (f x) ^ 3)) :=
    tendsto_triple_kernel_cube_of_continuous hCD.continuous hComp
  have hLHS_eq : Tendsto (fun ε : ℝ => regTripleKernelInt ε f) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * ∫ x : ℝ, (hilbertTransform f x) ^ 2 * f x)) :=
    hLHS_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hIdEps hε)
  exact tendsto_nhds_unique hLHS_eq hRHS_lim

set_option maxHeartbeats 8000000 in
/-- **Exact Matytsin Decomposition of `dysonFlowAction` (`dysonFlowAction_eq_matytsin`)**:
for any `SmoothHydroFlow M R₀`,
`dysonFlowAction flow = (1/2) ∫₀¹ ∫ u² ρ + (π²/6) ∫₀¹ ∫ ρ³ + logEnergy (flow.ρ 1) - logEnergy (flow.ρ 0)`. -/
theorem dysonFlowAction_eq_matytsin {M R₀ : ℝ} (flow : SmoothHydroFlow M R₀) :
    dysonFlowAction flow =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (flow.u t x) ^ 2 * flow.ρ t x) +
      (Real.pi ^ 2 / 6) * (∫ t in (0 : ℝ)..1, ∫ x : ℝ, (flow.ρ t x) ^ 3) +
      logEnergy (flow.ρ 1) - logEnergy (flow.ρ 0) := by
  have hR₀0 : 0 ≤ R₀ := zero_le_one.trans flow.hR₀
  have hρSl (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (flow.ρ t) := flow.hρ_smooth.comp (contDiff_const.prodMk contDiff_id)
  have huSl (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (flow.u t) := flow.hu_smooth.comp (contDiff_const.prodMk contDiff_id)
  have hρ_t_CD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x => deriv (fun s => flow.ρ s x) t) := by
    have hEq : Function.uncurry (fun t x => deriv (fun s => flow.ρ s x) t) =
        fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry flow.ρ) p (1, 0) := by
      funext ⟨t, x⟩
      have hIn : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact ((flow.hρ_smooth.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hIn).deriv
    rw [hEq]; exact (flow.hρ_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  -- Uniform bounds on `flow.ρ`, `flow.u`, `∂_t ρ`, `∂_x ρ`, `∂_xx ρ` on `[0, 1] × [-R₀, R₀]`
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-R₀) R₀
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Bρ, hBρ⟩ := hK.exists_bound_of_continuousOn flow.hρ_smooth.continuous.continuousOn
  obtain ⟨Bu, hBu⟩ := hK.exists_bound_of_continuousOn flow.hu_smooth.continuous.continuousOn
  obtain ⟨Bρt, hBρt⟩ := hK.exists_bound_of_continuousOn hρ_t_CD.continuous.continuousOn
  let Mρ := max Bρ 0
  let Mu := max Bu 0
  let Mρt := max Bρt 0
  have hMρB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |flow.ρ t x| ≤ Mρ := by
    by_cases hx : |x| ≤ R₀
    · have hTmp := (hBρ (t, x) ⟨ht, abs_le.mp hx⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
    · rw [flow.hρ_supp t x (lt_of_not_ge hx), abs_zero]; exact le_max_right _ _
  have hMuB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |flow.u t x| ≤ Mu := by
    by_cases hx : |x| ≤ R₀
    · have hTmp := (hBu (t, x) ⟨ht, abs_le.mp hx⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
    · rw [flow.hu_supp t x (lt_of_not_ge hx), abs_zero]; exact le_max_right _ _
  have hMρtB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |deriv (fun s => flow.ρ s x) t| ≤ Mρt := by
    by_cases hx : |x| ≤ R₀
    · have hTmp := (hBρt (t, x) ⟨ht, abs_le.mp hx⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
    · have hEq : (fun s => flow.ρ s x) = fun _ => (0 : ℝ) := funext fun s => flow.hρ_supp s x (lt_of_not_ge hx)
      rw [hEq, deriv_const, abs_zero]; exact le_max_right _ _
  -- Step 1: Cross-term identity via `regLogEnergy ε` + FTC + IBP + `ε → 0⁺`!
  -- `logEnergy (flow.ρ 1) - logEnergy (flow.ρ 0) = - ∫₀¹ ∫ u(t, x) * hilbertTransform (flow.ρ t) x * flow.ρ t x dx dt`!
  have hCrossId : logEnergy (flow.ρ 1) - logEnergy (flow.ρ 0) =
      -(∫ t in (0 : ℝ)..1, ∫ x : ℝ, flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x) := by
    -- For every `ε > 0`, `regLogEnergy ε (flow.ρ 1) - regLogEnergy ε (flow.ρ 0) = - ∫₀¹ ∫ u * H_ε ρ * ρ`!
    have hCrossEps {ε : ℝ} (hε : 0 < ε) :
        regLogEnergy ε (flow.ρ 1) - regLogEnergy ε (flow.ρ 0) =
          -(∫ t in (0 : ℝ)..1, ∫ x : ℝ, flow.u t x *
            (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x) := by
      -- Differentiate `E_ε(t) := regLogEnergy ε (flow.ρ t)` on `[0, 1]`!
      let Eε (t : ℝ) : ℝ := regLogEnergy ε (flow.ρ t)
      let Gε (t x : ℝ) : ℝ := ∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * flow.ρ t y
      have hDerivE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          HasDerivAt Eε (-(∫ x : ℝ, flow.u t x * (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x)) t := by
        -- Compute derivative of `I(t) := ∫ p : ℝ × ℝ, log((p.1 - p.2)² + ε²) * ρ t p.1 * ρ t p.2`
        have hEqE (s : ℝ) : Eε s = -(1 / 4 : ℝ) *
            ∫ p : ℝ × ℝ, Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * flow.ρ s p.1 * flow.ρ s p.2 ∂volume.prod volume := by
          dsimp only [Eε, regLogEnergy]
          congr 1
          have hIntP : Integrable (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * flow.ρ s p.1 * flow.ρ s p.2)
              (volume.prod volume) := by
            have hEq : (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * flow.ρ s p.1 * flow.ρ s p.2) =
                (Icc (-R₀) R₀ ×ˢ Icc (-R₀) R₀).indicator (fun p => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * flow.ρ s p.1 * flow.ρ s p.2) := by
              funext ⟨x, y⟩; by_cases h : (x, y) ∈ Icc (-R₀) R₀ ×ˢ Icc (-R₀) R₀
              · rw [indicator_of_mem h]
              · rw [indicator_of_notMem h]; simp only [mem_prod, mem_Icc, not_and_or, not_le] at h
                rcases h with (h1 | h1) | (h2 | h2)
                · rw [flow.hρ_supp s x (lt_abs.mpr (Or.inr (by linarith))), mul_zero, zero_mul]
                · rw [flow.hρ_supp s x (lt_abs.mpr (Or.inl h1)), mul_zero, zero_mul]
                · rw [flow.hρ_supp s y (lt_abs.mpr (Or.inr (by linarith))), mul_zero]
                · rw [flow.hρ_supp s y (lt_abs.mpr (Or.inl h2)), mul_zero]
            rw [hEq]
            have hCont : Continuous (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * flow.ρ s p.1 * flow.ρ s p.2) :=
              ((continuous_log_sq_add_eps_sq hε (continuous_fst.sub continuous_snd)).mul
                ((hρSl s).continuous.comp continuous_fst)).mul ((hρSl s).continuous.comp continuous_snd)
            exact (hCont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).integrable_indicator
              (measurableSet_Icc.prod measurableSet_Icc)
          exact (integral_prod _ hIntP).symm
        -- Differentiate under the product integral on `[-R₀, R₀]²`!
        let Bbox : Set (ℝ × ℝ) := Icc (-R₀) R₀ ×ˢ Icc (-R₀) R₀
        have hLogC : Continuous (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2)) :=
          continuous_log_sq_add_eps_sq hε (continuous_fst.sub continuous_snd)
        obtain ⟨Blog, hBlog⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hLogC.continuousOn (s := Bbox)
        obtain ⟨BρL, hBρL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          flow.hρ_smooth.continuous.continuousOn (s := Icc (t - 1) (t + 1) ×ˢ Icc (-R₀) R₀)
        obtain ⟨BρtL, hBρtL⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          hρ_t_CD.continuous.continuousOn (s := Icc (t - 1) (t + 1) ×ˢ Icc (-R₀) R₀)
        let F (s : ℝ) (p : ℝ × ℝ) : ℝ := Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * flow.ρ s p.1 * flow.ρ s p.2
        let F' (s : ℝ) (p : ℝ × ℝ) : ℝ :=
          Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * (deriv (fun r => flow.ρ r p.1) s * flow.ρ s p.2 +
            flow.ρ s p.1 * deriv (fun r => flow.ρ r p.2) s)
        have hIntF (s : ℝ) : Integrable (F s) (volume.prod volume) := by
          have hEq : F s = Bbox.indicator (F s) := by
            funext ⟨x, y⟩; by_cases h : (x, y) ∈ Bbox
            · rw [indicator_of_mem h]
            · rw [indicator_of_notMem h]; dsimp only [F, Bbox] at h ⊢; simp only [mem_prod, mem_Icc, not_and_or, not_le] at h
              rcases h with (h1 | h1) | (h2 | h2)
              · rw [flow.hρ_supp s x (lt_abs.mpr (Or.inr (by linarith))), mul_zero, zero_mul]
              · rw [flow.hρ_supp s x (lt_abs.mpr (Or.inl h1)), mul_zero, zero_mul]
              · rw [flow.hρ_supp s y (lt_abs.mpr (Or.inr (by linarith))), mul_zero]
              · rw [flow.hρ_supp s y (lt_abs.mpr (Or.inl h2)), mul_zero]
          rw [hEq]
          exact (((hLogC.mul ((hρSl s).continuous.comp continuous_fst)).mul ((hρSl s).continuous.comp continuous_snd)).continuousOn.integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc)).integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
        have hDerivI : HasDerivAt (fun s => ∫ p : ℝ × ℝ, F s p ∂volume.prod volume)
            (∫ p : ℝ × ℝ, F' t p ∂volume.prod volume) t := by
          refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
            (bound := Bbox.indicator fun _ => max Blog 0 * (2 * max BρtL 0 * max BρL 0)) (Metric.ball_mem_nhds t zero_lt_one)
            (Eventually.of_forall fun s => ((hLogC.mul ((hρSl s).continuous.comp continuous_fst)).mul
              ((hρSl s).continuous.comp continuous_snd)).aestronglyMeasurable)
            (hIntF t)
            ((hLogC.mul (((hρ_t_CD.continuous.comp (continuous_const.prodMk continuous_fst)).mul
              ((hρSl t).continuous.comp continuous_snd)).add
              (((hρSl t).continuous.comp continuous_fst).mul
                (hρ_t_CD.continuous.comp (continuous_const.prodMk continuous_snd)))))).aestronglyMeasurable
            (ae_of_all _ fun ⟨x, y⟩ s hs => by
              have hDs : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
              have hsI : s ∈ Icc (t - 1) (t + 1) := ⟨by linarith [(abs_lt.mp hDs).1], by linarith [(abs_lt.mp hDs).2]⟩
              rw [Real.norm_eq_abs]; dsimp only [F']
              by_cases h : (x, y) ∈ Bbox
              · rw [indicator_of_mem h, abs_mul]
                have h1 : |Real.log ((x - y) ^ 2 + ε ^ 2)| ≤ max Blog 0 := by have hTmp := (hBlog (x, y) h).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
                have h2x : |flow.ρ s x| ≤ max BρL 0 := by have hTmp := (hBρL (s, x) ⟨hsI, h.1⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
                have h2y : |flow.ρ s y| ≤ max BρL 0 := by have hTmp := (hBρL (s, y) ⟨hsI, h.2⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
                have h3x : |deriv (fun r => flow.ρ r x) s| ≤ max BρtL 0 := by have hTmp := (hBρtL (s, x) ⟨hsI, h.1⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
                have h3y : |deriv (fun r => flow.ρ r y) s| ≤ max BρtL 0 := by have hTmp := (hBρtL (s, y) ⟨hsI, h.2⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
                have hSum : |deriv (fun r => flow.ρ r x) s * flow.ρ s y + flow.ρ s x * deriv (fun r => flow.ρ r y) s| ≤
                    2 * max BρtL 0 * max BρL 0 := by
                  calc _ ≤ |deriv (fun r => flow.ρ r x) s| * |flow.ρ s y| + |flow.ρ s x| * |deriv (fun r => flow.ρ r y) s| := by
                        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
                    _ ≤ max BρtL 0 * max BρL 0 + max BρL 0 * max BρtL 0 :=
                        add_le_add (mul_le_mul h3x h2y (abs_nonneg _) (le_max_right _ _))
                          (mul_le_mul h2x h3y (abs_nonneg _) (le_max_right _ _))
                    _ = 2 * max BρtL 0 * max BρL 0 := by ring
                exact mul_le_mul h1 hSum (abs_nonneg _) (le_max_right _ _)
              · rw [indicator_of_notMem h]; dsimp only [Bbox] at h; simp only [mem_prod, mem_Icc, not_and_or, not_le] at h
                have hOut : R₀ < |x| ∨ R₀ < |y| := by
                  rcases h with (h1 | h1) | (h2 | h2)
                  · exact Or.inl (lt_abs.mpr (Or.inr (by linarith)))
                  · exact Or.inl (lt_abs.mpr (Or.inl h1))
                  · exact Or.inr (lt_abs.mpr (Or.inr (by linarith)))
                  · exact Or.inr (lt_abs.mpr (Or.inl h2))
                rcases hOut with hx | hy
                · have h0 : (fun r => flow.ρ r x) = fun _ => (0 : ℝ) := funext fun r => flow.hρ_supp r x hx
                  rw [flow.hρ_supp s x hx, h0, deriv_const, zero_mul, zero_mul, add_zero, mul_zero, abs_zero]
                · have h0 : (fun r => flow.ρ r y) = fun _ => (0 : ℝ) := funext fun r => flow.hρ_supp r y hy
                  rw [flow.hρ_supp s y hy, h0, deriv_const, mul_zero, mul_zero, add_zero, mul_zero, abs_zero])
            ((integrableOn_const (hs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne)).integrable_indicator
              (measurableSet_Icc.prod measurableSet_Icc))
            (ae_of_all _ fun ⟨x, y⟩ s _ => by
              have hDx : HasDerivAt (fun r => flow.ρ r x) (deriv (fun r => flow.ρ r x) s) s :=
                ((flow.hρ_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt
              have hDy : HasDerivAt (fun r => flow.ρ r y) (deriv (fun r => flow.ρ r y) s) s :=
                ((flow.hρ_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s).hasDerivAt
              have hP := (hDx.mul hDy).const_mul (Real.log ((x - y) ^ 2 + ε ^ 2))
              have hEqF : (fun r => F r (x, y)) = fun r => Real.log ((x - y) ^ 2 + ε ^ 2) * (flow.ρ r x * flow.ρ r y) :=
                funext fun r => by dsimp only [F]; ring
              rw [hEqF]; exact hP)).2
        -- Evaluate `-(1/4) * ∫ F' t` via symmetry + continuity equation + 1D integration by parts!
        have hSymmF' : -(1 / 4 : ℝ) * (∫ p : ℝ × ℝ, F' t p ∂volume.prod volume) =
            -(∫ x : ℝ, flow.u t x * (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x) := by
          have hIntT1 : Integrable (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) *
              deriv (fun r => flow.ρ r p.1) t * flow.ρ t p.2) (volume.prod volume) := by
            have hEq : (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * deriv (fun r => flow.ρ r p.1) t * flow.ρ t p.2) =
                Bbox.indicator (fun p => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * deriv (fun r => flow.ρ r p.1) t * flow.ρ t p.2) := by
              funext ⟨x, y⟩; by_cases h : (x, y) ∈ Bbox
              · rw [indicator_of_mem h]
              · rw [indicator_of_notMem h]; dsimp only [Bbox] at h; simp only [mem_prod, mem_Icc, not_and_or, not_le] at h
                rcases h with (h1 | h1) | (h2 | h2)
                · have h0 : (fun r => flow.ρ r x) = fun _ => (0 : ℝ) := funext fun r => flow.hρ_supp r x (lt_abs.mpr (Or.inr (by linarith)))
                  rw [h0, deriv_const, mul_zero, zero_mul]
                · have h0 : (fun r => flow.ρ r x) = fun _ => (0 : ℝ) := funext fun r => flow.hρ_supp r x (lt_abs.mpr (Or.inl h1))
                  rw [h0, deriv_const, mul_zero, zero_mul]
                · rw [flow.hρ_supp t y (lt_abs.mpr (Or.inr (by linarith))), mul_zero]
                · rw [flow.hρ_supp t y (lt_abs.mpr (Or.inl h2)), mul_zero]
            rw [hEq]
            exact (((hLogC.mul (hρ_t_CD.continuous.comp (continuous_const.prodMk continuous_fst))).mul
              ((hρSl t).continuous.comp continuous_snd)).continuousOn.integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
          have hIntT2 : Integrable (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) *
              flow.ρ t p.1 * deriv (fun r => flow.ρ r p.2) t) (volume.prod volume) := by
            have hEq : (fun p : ℝ × ℝ => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * flow.ρ t p.1 * deriv (fun r => flow.ρ r p.2) t) =
                fun p => Real.log ((p.2 - p.1) ^ 2 + ε ^ 2) * deriv (fun r => flow.ρ r p.2) t * flow.ρ t p.1 :=
              funext fun ⟨x, y⟩ => by rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]; ring
            rw [hEq]; exact hIntT1.swap
          have hEqF' : (∫ p : ℝ × ℝ, F' t p ∂volume.prod volume) =
              2 * ∫ y : ℝ, flow.ρ t y * ∫ x : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * deriv (fun r => flow.ρ r x) t := by
            have hSp : F' t = fun p => Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * deriv (fun r => flow.ρ r p.1) t * flow.ρ t p.2 +
                Real.log ((p.1 - p.2) ^ 2 + ε ^ 2) * flow.ρ t p.1 * deriv (fun r => flow.ρ r p.2) t :=
              funext fun p => by dsimp only [F']; ring
            rw [hSp, integral_add hIntT1 hIntT2, integral_prod _ hIntT1, integral_prod _ hIntT2]
            have hSw := integral_integral_swap
              (f := fun x y => Real.log ((x - y) ^ 2 + ε ^ 2) * deriv (fun r => flow.ρ r x) t * flow.ρ t y) hIntT1
            have hEq2 : (∫ x : ℝ, ∫ y : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * flow.ρ t x * deriv (fun r => flow.ρ r y) t) =
                ∫ y : ℝ, ∫ x : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * deriv (fun r => flow.ρ r x) t * flow.ρ t y := by
              congr 1; funext y; congr 1; funext x; rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]; ring
            rw [hSw, hEq2, ← two_mul]
            congr 1; congr 1; funext y; rw [← integral_const_mul]; congr 1; funext x; ring
          -- 1D Integration by parts in `x` on `[-(R₀ + 1), R₀ + 1]` using `∂_t ρ = -∂_x (ρ u)`!
          have hIBP (y : ℝ) : (∫ x : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * deriv (fun r => flow.ρ r x) t) =
              2 * ∫ x : ℝ, regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x) := by
            have hContEqX (x : ℝ) : deriv (fun r => flow.ρ r x) t = -deriv (fun z => flow.ρ t z * flow.u t z) x := by
              linarith only [flow.hContEq t ht x]
            simp_rw [hContEqX]
            let R1 : ℝ := R₀ + 1
            have hZeroL : flow.ρ t (-R1) * flow.u t (-R1) = 0 := by
              rw [flow.hρ_supp t (-R1) (by dsimp only [R1]; rw [abs_neg, abs_of_pos (by linarith)]; linarith), zero_mul]
            have hZeroR : flow.ρ t R1 * flow.u t R1 = 0 := by
              rw [flow.hρ_supp t R1 (by dsimp only [R1]; rw [abs_of_pos (by linarith)]; linarith), zero_mul]
            have hBox1 : (∫ x : ℝ, Real.log ((x - y) ^ 2 + ε ^ 2) * -deriv (fun z => flow.ρ t z * flow.u t z) x) =
                -(∫ x in (-R1)..R1, Real.log ((x - y) ^ 2 + ε ^ 2) * deriv (fun z => flow.ρ t z * flow.u t z) x) := by
              rw [intervalIntegral.integral_of_le (by dsimp only [R1]; linarith),
                setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc, ← integral_neg]
              congr 1; funext x; by_cases hx : x ∈ Icc (-R1) R1
              · rw [indicator_of_mem hx]; ring
              · rw [indicator_of_notMem hx]
                have hOut : R₀ < |x| := by
                  rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; dsimp only [R1] at hx
                  rcases hx with h1 | h2; exact Or.inr (by linarith); exact Or.inl (by linarith)
                have hDZ : deriv (fun z => flow.ρ t z * flow.u t z) x = 0 :=
                  deriv_eq_zero_of_supp (fun z hz => by rw [flow.hρ_supp t z hz, zero_mul]) hOut
                rw [hDZ]; ring
            have hBox2 : (∫ x : ℝ, regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x)) =
                ∫ x in (-R1)..R1, regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x) := by
              rw [intervalIntegral.integral_of_le (by dsimp only [R1]; linarith),
                setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
              congr 1; funext x; by_cases hx : x ∈ Icc (-R1) R1
              · rw [indicator_of_mem hx]
              · rw [indicator_of_notMem hx]
                have hOut : R₀ < |x| := by
                  rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; dsimp only [R1] at hx
                  rcases hx with h1 | h2; exact Or.inr (by linarith); exact Or.inl (by linarith)
                rw [flow.hρ_supp t x hOut, zero_mul, mul_zero]
            rw [hBox1, hBox2]
            have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R1) (b := R1)
              (u := fun x => Real.log ((x - y) ^ 2 + ε ^ 2))
              (u' := fun x => 2 * regHilbertKernel ε (x - y))
              (v := fun x => flow.ρ t x * flow.u t x)
              (v' := fun x => deriv (fun z => flow.ρ t z * flow.u t z) x)
              (fun x _ => by
                have hD1 : HasDerivAt (fun z => (z - y) ^ 2 + ε ^ 2) (2 * (x - y)) x := by
                  have := ((hasDerivAt_id x).sub_const y).pow 2 |>.add_const (ε ^ 2)
                  simpa using this
                have hD2 := hD1.log (by positivity)
                convert hD2 using 1; unfold regHilbertKernel; ring)
              (fun x _ => (((hρSl t).mul (huSl t)).differentiable (by simp) x).hasDerivAt)
              ((continuous_const.mul (continuous_regHilbert_comp hε (continuous_id.sub (continuous_const (y := y))))).intervalIntegrable (-R1) R1)
              ((contDiffOn_univ.mp (((hρSl t).mul (huSl t)).contDiffOn.deriv_of_isOpen (m := (⊤ : ℕ∞)) isOpen_univ (by simp))).continuous.intervalIntegrable (-R1) R1)
            rw [hZeroL, hZeroR, mul_zero, mul_zero, sub_self, zero_sub] at hParts
            rw [hParts, neg_neg]
            have hPull : (∫ x in (-R1)..R1, 2 * regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x)) =
                2 * ∫ x in (-R1)..R1, regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x) := by
              rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun x _ => by ring
            exact hPull
          rw [hEqF']
          simp_rw [hIBP]
          have hIntXY : Integrable (fun p : ℝ × ℝ => flow.ρ t p.2 * (regHilbertKernel ε (p.1 - p.2) * (flow.ρ t p.1 * flow.u t p.1)))
              (volume.prod volume) := by
            have hEq : (fun p : ℝ × ℝ => flow.ρ t p.2 * (regHilbertKernel ε (p.1 - p.2) * (flow.ρ t p.1 * flow.u t p.1))) =
                Bbox.indicator (fun p => flow.ρ t p.2 * (regHilbertKernel ε (p.1 - p.2) * (flow.ρ t p.1 * flow.u t p.1))) := by
              funext ⟨x, y⟩; by_cases h : (x, y) ∈ Bbox
              · rw [indicator_of_mem h]
              · rw [indicator_of_notMem h]; dsimp only [Bbox] at h; simp only [mem_prod, mem_Icc, not_and_or, not_le] at h
                rcases h with (h1 | h1) | (h2 | h2)
                · rw [flow.hρ_supp t x (lt_abs.mpr (Or.inr (by linarith))), zero_mul, mul_zero, mul_zero]
                · rw [flow.hρ_supp t x (lt_abs.mpr (Or.inl h1)), zero_mul, mul_zero, mul_zero]
                · rw [flow.hρ_supp t y (lt_abs.mpr (Or.inr (by linarith))), zero_mul]
                · rw [flow.hρ_supp t y (lt_abs.mpr (Or.inl h2)), zero_mul]
            rw [hEq]
            have hKC : Continuous (fun p : ℝ × ℝ => regHilbertKernel ε (p.1 - p.2)) :=
              continuous_regHilbert_comp hε (continuous_fst.sub continuous_snd)
            exact (((((hρSl t).continuous.comp continuous_snd).mul (hKC.mul
              (((hρSl t).continuous.comp continuous_fst).mul ((huSl t).continuous.comp continuous_fst)))).continuousOn.integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc))).integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
          have hPull2 : (∫ y : ℝ, flow.ρ t y * (2 * ∫ x : ℝ, regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x))) =
              2 * ∫ y : ℝ, ∫ x : ℝ, flow.ρ t y * (regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x)) := by
            rw [← integral_const_mul]; congr 1; funext y
            calc flow.ρ t y * (2 * ∫ x : ℝ, regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x))
                = 2 * (flow.ρ t y * ∫ x : ℝ, regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x)) := by ring
              _ = 2 * ∫ x : ℝ, flow.ρ t y * (regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x)) := by
                  rw [← integral_const_mul]
          rw [hPull2, integral_integral_swap
            (f := fun y x => flow.ρ t y * (regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x))) hIntXY.swap]
          have hFinal : (∫ x : ℝ, ∫ y : ℝ, flow.ρ t y * (regHilbertKernel ε (x - y) * (flow.ρ t x * flow.u t x))) =
              ∫ x : ℝ, flow.u t x * (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x := by
            congr 1; funext x
            rw [← integral_const_mul, ← integral_mul_const]; congr 1; funext y; ring
          rw [hFinal]; ring
        have hEqFn : Eε = fun s => -(1 / 4 : ℝ) * ∫ p : ℝ × ℝ, F s p ∂volume.prod volume := funext hEqE
        rw [hEqFn, ← hSymmF']
        exact hDerivI.const_mul (-(1 / 4 : ℝ))
      -- Integrate `HasDerivAt Eε` from `0` to `1`!
      have hContRHS : Continuous (fun t : ℝ => -(∫ x : ℝ, flow.u t x *
          (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x)) := by
        have hKC : Continuous (fun p : ℝ × ℝ => regHilbertKernel ε (p.1 - p.2)) :=
          continuous_regHilbert_comp hε (continuous_fst.sub continuous_snd)
        have hHjoint : Continuous (fun p : ℝ × ℝ => ∫ y : ℝ, flow.ρ p.1 y * regHilbertKernel ε (p.2 - y)) := by
          rw [continuous_iff_continuousAt]; intro ⟨t₀, x₀⟩
          obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
            flow.hρ_smooth.continuous.continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-R₀) R₀)
          refine continuousAt_of_dominated (F := fun (p : ℝ × ℝ) y => flow.ρ p.1 y * regHilbertKernel ε (p.2 - y))
            (bound := (Icc (-R₀) R₀).indicator fun _ => max B 0 * (1 / (2 * ε)))
            (Eventually.of_forall fun p => ((hρSl p.1).continuous.mul (continuous_regHilbert_comp hε (continuous_const.sub continuous_id))).aestronglyMeasurable)
            ?_ ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
            (ae_of_all _ fun y => ((flow.hρ_smooth.continuous.comp (continuous_fst.prodMk continuous_const)).mul
              (continuous_regHilbert_comp hε (continuous_snd.sub (continuous_const (y := y))))).continuousAt)
          filter_upwards [Metric.ball_mem_nhds (t₀, x₀) zero_lt_one] with ⟨t, x⟩ htx
          have hDt : |t - t₀| < 1 := (le_max_left _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using htx)
          refine ae_of_all _ fun y => ?_
          rw [Real.norm_eq_abs, abs_mul]
          by_cases hy : y ∈ Icc (-R₀) R₀
          · rw [indicator_of_mem hy]
            have h1 : |flow.ρ t y| ≤ max B 0 := by
              have hTmp := (hB (t, y) ⟨⟨by linarith [(abs_lt.mp hDt).1], by linarith [(abs_lt.mp hDt).2]⟩, hy⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
            have hKB : |regHilbertKernel ε (x - y)| ≤ 1 / (2 * ε) := by
              unfold regHilbertKernel
              rw [abs_div, abs_of_pos (by positivity : 0 < (x - y) ^ 2 + ε ^ 2),
                div_le_div_iff₀ (by positivity) (by positivity)]
              have hSq := sq_nonneg (|x - y| - ε); rw [sub_sq, sq_abs] at hSq; linarith only [hSq]
            exact mul_le_mul h1 hKB (abs_nonneg _) (le_max_right _ _)
          · rw [indicator_of_notMem hy]
            have hOut : R₀ < |y| := by rw [mem_Icc, not_and_or, not_le, not_le] at hy; rw [lt_abs]; rcases hy with h | h; exact Or.inr (by linarith); exact Or.inl h
            rw [flow.hρ_supp t y hOut, abs_zero, zero_mul]
        refine Continuous.neg ?_
        rw [continuous_iff_continuousAt]; intro t₀
        obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
          ((flow.hu_smooth.continuous.mul hHjoint).mul flow.hρ_smooth.continuous).continuousOn
          (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-R₀) R₀)
        refine continuousAt_of_dominated
          (F := fun t x => flow.u t x * (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x)
          (bound := (Icc (-R₀) R₀).indicator fun _ => max B 0)
          (Eventually.of_forall fun t => (((huSl t).continuous.mul (hHjoint.comp (continuous_const.prodMk continuous_id))).mul (hρSl t).continuous).aestronglyMeasurable)
          ?_ ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
          (ae_of_all _ fun x => (((flow.hu_smooth.continuous.comp (continuous_id.prodMk continuous_const)).mul
            (hHjoint.comp (continuous_id.prodMk continuous_const))).mul
            (flow.hρ_smooth.continuous.comp (continuous_id.prodMk continuous_const))).continuousAt)
        filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
        have hDt : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        refine ae_of_all _ fun x => ?_
        by_cases hx : x ∈ Icc (-R₀) R₀
        · rw [indicator_of_mem hx]
          exact (hB (t, x) ⟨⟨by linarith [(abs_lt.mp hDt).1], by linarith [(abs_lt.mp hDt).2]⟩, hx⟩).trans (le_max_left _ 0)
        · rw [indicator_of_notMem hx]
          have hOut : R₀ < |x| := by rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
          rw [flow.hρ_supp t x hOut, mul_zero, norm_zero]
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
        (fun t ht => by rw [uIcc_of_le zero_le_one] at ht; exact hDerivE t ht) (hContRHS.intervalIntegrable 0 1)
      rw [intervalIntegral.integral_neg] at hFTC
      exact hFTC.symm
    -- Send `ε → 0⁺` in `hCrossEps`!
    have hLimL : Tendsto (fun ε : ℝ => regLogEnergy ε (flow.ρ 1) - regLogEnergy ε (flow.ρ 0))
        (𝓝[>] 0) (𝓝 (logEnergy (flow.ρ 1) - logEnergy (flow.ρ 0))) :=
      (tendsto_regLogEnergy hR₀0 (le_max_right Bρ 0) (hρSl 1).continuous.measurable (flow.hρ_supp 1) (hMρB 1 ⟨zero_le_one, le_rfl⟩)).sub
        (tendsto_regLogEnergy hR₀0 (le_max_right Bρ 0) (hρSl 0).continuous.measurable (flow.hρ_supp 0) (hMρB 0 ⟨le_rfl, zero_le_one⟩))
    -- Uniform bound on `|H_ε (flow.ρ t) x|` over `(t, x) ∈ [0, 1] × ℝ` and `ε > 0`!
    have hρ_x_CD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t => deriv (flow.ρ t)) := by
      have hEq : Function.uncurry (fun t => deriv (flow.ρ t)) =
          fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry flow.ρ) p (0, 1) := by
        funext ⟨t, x⟩
        have hIn : HasDerivAt (fun y : ℝ => (t, y)) (0, 1) x := (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
        exact ((flow.hρ_smooth.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x hIn).deriv
      rw [hEq]; exact (flow.hρ_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    obtain ⟨Bρx, hBρx⟩ := hK.exists_bound_of_continuousOn hρ_x_CD.continuous.continuousOn
    let Mρx := max Bρx 0
    have hMρxB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : |deriv (flow.ρ t) x| ≤ Mρx := by
      by_cases hx : |x| ≤ R₀
      · have hTmp := (hBρx (t, x) ⟨ht, abs_le.mp hx⟩).trans (le_max_left _ 0); rwa [Real.norm_eq_abs] at hTmp
      · rw [deriv_eq_zero_of_supp (flow.hρ_supp t) (lt_of_not_ge hx), abs_zero]; exact le_max_right _ _
    let C_Hu : ℝ := 2 * Mρx + 4 * R₀ * Mρ
    have hHεUnif (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
        |∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)| ≤ C_Hu := by
      -- Proof identical to `hUnifG` via `foldRep`!
      have hIntFull : Integrable (fun u : ℝ => flow.ρ t (x - u) * regHilbertKernel ε u) volume := by
        refine integrable_of_continuous_supp (by positivity : 0 ≤ |x| + R₀)
          (((hρSl t).continuous.comp (continuous_const.sub continuous_id)).mul
            (continuous_regHilbert_comp hε (continuous_id : Continuous (id : ℝ → ℝ))))
          fun u hu => by rw [flow.hρ_supp t (x - u) (by have := abs_sub_abs_le_abs_sub u x; rw [abs_sub_comm] at this; linarith), zero_mul]
      have hFold : (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) =
          ∫ u in Ioi (0 : ℝ), (flow.ρ t (x - u) - flow.ρ t (x + u)) * regHilbertKernel ε u := by
        have hCh : (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) = ∫ u : ℝ, flow.ρ t (x - u) * regHilbertKernel ε u := by
          have h1 := integral_sub_left_eq_self (fun y => flow.ρ t y * regHilbertKernel ε (x - y)) volume x
          simp only [sub_sub_cancel] at h1; exact h1.symm
        rw [hCh, ← integral_add_compl measurableSet_Ioi hIntFull]
        have hComp : (∫ u in (Ioi (0 : ℝ))ᶜ, flow.ρ t (x - u) * regHilbertKernel ε u) =
            ∫ u in Ioi (0 : ℝ), (-flow.ρ t (x + u) * regHilbertKernel ε u) := by
          rw [compl_Ioi, setIntegral_congr_set Iio_ae_eq_Iic.symm,
            setIntegral_Iio_zero_eq_Ioi_neg (fun u => flow.ρ t (x - u) * regHilbertKernel ε u)]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp only [regHilbertKernel, sub_neg_eq_add, neg_sq]; ring
        rw [hComp, ← integral_add hIntFull.integrableOn
          (hIntFull.comp_neg.integrableOn.congr_fun (fun u _ => by
            simp only [regHilbertKernel, sub_neg_eq_add, neg_sq]; ring) measurableSet_Ioi)]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
      rw [hFold]
      have hIntIoi : IntegrableOn (fun u : ℝ => (flow.ρ t (x - u) - flow.ρ t (x + u)) * regHilbertKernel ε u) (Ioi 0) volume := by
        have h1 := integrableOn_hilbert_integrand hR₀0 (le_max_right Bρ 0) (le_max_right Bρx 0)
          ((hρSl t).differentiable (by simp)) (hρ_x_CD.continuous.comp (continuous_const.prodMk continuous_id))
          (flow.hρ_supp t) (hMρB t ht) (hMρxB t ht) x
        refine h1.abs.mono' ((((hρSl t).continuous.comp (continuous_const.sub continuous_id)).sub
          ((hρSl t).continuous.comp (continuous_const.add continuous_id))).mul
          (continuous_regHilbert_comp hε (continuous_id : Continuous (id : ℝ → ℝ)))).aestronglyMeasurable.restrict ?_
        refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
        have hu0 : 0 < u := hu
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hu0]
        unfold regHilbertKernel; rw [abs_div, abs_of_pos hu0, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2), div_eq_mul_inv, div_eq_mul_inv]
        have hLe : u * (u ^ 2 + ε ^ 2)⁻¹ ≤ u⁻¹ := by
          rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hu0]; nlinarith [sq_nonneg ε]
        exact mul_le_mul_of_nonneg_left hLe (abs_nonneg _)
      have hSp : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hSp, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hIntIoi.mono_set Ioc_subset_Ioi_self) (hIntIoi.mono_set (Ioi_subset_Ioi zero_le_one))]
      have hP1 : |∫ u in Ioc (0 : ℝ) 1, (flow.ρ t (x - u) - flow.ρ t (x + u)) * regHilbertKernel ε u| ≤ 2 * Mρx := by
        calc _ ≤ ∫ u in Ioc (0 : ℝ) 1, |(flow.ρ t (x - u) - flow.ρ t (x + u)) * regHilbertKernel ε u| := by
              exact abs_integral_le_integral_abs' _
          _ ≤ ∫ _ in Ioc (0 : ℝ) 1, (2 * Mρx) := by
              refine setIntegral_mono_on (hIntIoi.mono_set Ioc_subset_Ioi_self).abs
                (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu => ?_
              have hu0 : 0 < u := hu.1
              rw [abs_mul]; unfold regHilbertKernel
              rw [abs_div, abs_of_pos hu0, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2)]
              have hMV := abs_sub_le_of_deriv_le ((hρSl t).differentiable (by simp)) (hMρxB t ht) (x - u) (x + u)
              rw [show (x - u) - (x + u) = -(2 * u) by ring, abs_neg, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu0] at hMV
              have hLe : u / (u ^ 2 + ε ^ 2) ≤ 1 / u := by rw [div_le_div_iff₀ (by positivity) hu0]; linarith [sq_nonneg ε]
              calc |flow.ρ t (x - u) - flow.ρ t (x + u)| * (u / (u ^ 2 + ε ^ 2))
                  ≤ (Mρx * (2 * u)) * (1 / u) := mul_le_mul hMV hLe (by positivity) (by positivity)
                _ = 2 * Mρx := by field_simp [hu0.ne']
          _ = 2 * Mρx := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]; ring
      have hP2 : |∫ u in Ioi (1 : ℝ), (flow.ρ t (x - u) - flow.ρ t (x + u)) * regHilbertKernel ε u| ≤ 4 * R₀ * Mρ := by
        have hIntA : Integrable (fun y => |flow.ρ t y|) volume := (integrable_of_continuous_supp hR₀0 (hρSl t).continuous (flow.hρ_supp t)).abs
        have hB1' := integral_abs_le_of_supp hR₀0 (le_max_right Bρ 0) (hρSl t).continuous (flow.hρ_supp t) (hMρB t ht)
        calc _ ≤ ∫ u in Ioi (1 : ℝ), |(flow.ρ t (x - u) - flow.ρ t (x + u)) * regHilbertKernel ε u| := by
              exact abs_integral_le_integral_abs' _
          _ ≤ ∫ u in Ioi (1 : ℝ), (|flow.ρ t (x - u)| + |flow.ρ t (x + u)|) := by
              refine setIntegral_mono_on (hIntIoi.mono_set (Ioi_subset_Ioi zero_le_one)).abs
                ((hIntA.comp_sub_left x).add (hIntA.comp_add_left x)).integrableOn measurableSet_Ioi fun u hu => ?_
              have hu0 : 0 < u := by linarith [hu.out]
              rw [abs_mul]; unfold regHilbertKernel
              rw [abs_div, abs_of_pos hu0, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2)]
              have hF1 : u / (u ^ 2 + ε ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith [hu.out, sq_nonneg ε]
              exact (mul_le_mul (abs_sub _ _) hF1 (by positivity) (by positivity)).trans_eq (mul_one _)
          _ ≤ ∫ u : ℝ, (|flow.ρ t (x - u)| + |flow.ρ t (x + u)|) :=
              setIntegral_le_integral ((hIntA.comp_sub_left x).add (hIntA.comp_add_left x)) (ae_of_all _ fun _ => by positivity)
          _ = 2 * ∫ y : ℝ, |flow.ρ t y| := by
              rw [integral_add (hIntA.comp_sub_left x) (hIntA.comp_add_left x),
                integral_sub_left_eq_self (fun y => |flow.ρ t y|) volume x,
                integral_add_left_eq_self (μ := volume) (fun y => |flow.ρ t y|) x]; ring
          _ ≤ 4 * R₀ * Mρ := by linarith only [hB1']
      exact (abs_add_le _ _).trans (add_le_add hP1 hP2)
    have hLimR : Tendsto (fun ε : ℝ => -(∫ t in (0 : ℝ)..1, ∫ x : ℝ, flow.u t x *
          (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x))
        (𝓝[>] 0) (𝓝 (-(∫ t in (0 : ℝ)..1, ∫ x : ℝ, flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x))) := by
      refine Tendsto.neg ?_
      have hEqL : (fun ε : ℝ => ∫ t in (0 : ℝ)..1, ∫ x : ℝ, flow.u t x *
            (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x) =
          fun ε => ∫ t in Ioc (0 : ℝ) 1, ∫ x : ℝ, flow.u t x *
            (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x :=
        funext fun ε => intervalIntegral.integral_of_le zero_le_one
      rw [hEqL, intervalIntegral.integral_of_le zero_le_one]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * R₀) * Mu * C_Hu * Mρ) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have hM2 : Measurable (fun p : (ℝ × ℝ) × ℝ => flow.ρ p.1.1 p.2 * regHilbertKernel ε (p.1.2 - p.2)) :=
          (flow.hρ_smooth.continuous.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
            (((measurable_snd.comp measurable_fst).sub measurable_snd).div
              ((((measurable_snd.comp measurable_fst).sub measurable_snd).pow_const 2).add measurable_const))
        have hM1 : Measurable (fun p : ℝ × ℝ => flow.u p.1 p.2 *
            (∫ y : ℝ, flow.ρ p.1 y * regHilbertKernel ε (p.2 - y)) * flow.ρ p.1 p.2) :=
          ((flow.hu_smooth.continuous.measurable.mul hM2.stronglyMeasurable.integral_prod_right.measurable).mul
            flow.hρ_smooth.continuous.measurable)
        exact hM1.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        have ht01 : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
        have hIntX : Integrable (fun x : ℝ => flow.u t x * (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x) volume := by
          have hDom : Integrable ((Icc (-R₀) R₀).indicator fun _ => Mu * C_Hu * Mρ) volume :=
            (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
          have hM : Measurable (fun x : ℝ => flow.u t x * (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x) := by
            have hM2 : Measurable (fun p : ℝ × ℝ => flow.ρ t p.2 * regHilbertKernel ε (p.1 - p.2)) :=
              ((hρSl t).continuous.measurable.comp measurable_snd).mul
                ((measurable_fst.sub measurable_snd).div (((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const))
            exact (((huSl t).continuous.measurable.mul hM2.stronglyMeasurable.integral_prod_right.measurable).mul
              (hρSl t).continuous.measurable)
          refine hDom.mono' hM.aestronglyMeasurable (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          by_cases hx : x ∈ Icc (-R₀) R₀
          · rw [indicator_of_mem hx]
            exact mul_le_mul (mul_le_mul (hMuB t ht01 x) (hHεUnif t ht01 hε x) (abs_nonneg _) (le_max_right _ _))
              (hMρB t ht01 x) (abs_nonneg _) (by positivity)
          · rw [indicator_of_notMem hx]
            have hOut : R₀ < |x| := by rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
            rw [flow.hρ_supp t x hOut, abs_zero, mul_zero]
        calc ‖∫ x : ℝ, flow.u t x * (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x‖
            ≤ ∫ x : ℝ, ‖flow.u t x * (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x : ℝ, (Icc (-R₀) R₀).indicator (fun _ => Mu * C_Hu * Mρ) x := by
              refine integral_mono hIntX.norm ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc) fun x => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              by_cases hx : x ∈ Icc (-R₀) R₀
              · rw [indicator_of_mem hx]
                exact mul_le_mul (mul_le_mul (hMuB t ht01 x) (hHεUnif t ht01 hε x) (abs_nonneg _) (le_max_right _ _))
                  (hMρB t ht01 x) (abs_nonneg _) (by positivity)
              · rw [indicator_of_notMem hx]
                have hOut : R₀ < |x| := by rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
                rw [flow.hρ_supp t x hOut, abs_zero, mul_zero]
          _ = (2 * R₀) * Mu * C_Hu * Mρ := by
              rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
                Real.volume_real_Icc_of_le (by linarith : -R₀ ≤ R₀)]; ring
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
        have ht01 : t ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self ht
        obtain ⟨_, _, hLimHt, _⟩ := regHilbert_smooth_props hR₀0 (hρSl t) (flow.hρ_supp t)
        refine tendsto_integral_filter_of_dominated_convergence
          (fun x => (Icc (-R₀) R₀).indicator (fun _ => Mu * C_Hu * Mρ) x) ?_ ?_
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
          (ae_of_all _ fun x => ((hLimHt x).const_mul (flow.u t x)).mul_const (flow.ρ t x))
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          have hM2 : Measurable (fun p : ℝ × ℝ => flow.ρ t p.2 * regHilbertKernel ε (p.1 - p.2)) :=
            ((hρSl t).continuous.measurable.comp measurable_snd).mul
              ((measurable_fst.sub measurable_snd).div (((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const))
          exact (((huSl t).continuous.measurable.mul hM2.stronglyMeasurable.integral_prod_right.measurable).mul
            (hρSl t).continuous.measurable).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          refine ae_of_all _ fun x => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          by_cases hx : x ∈ Icc (-R₀) R₀
          · rw [indicator_of_mem hx]
            exact mul_le_mul (mul_le_mul (hMuB t ht01 x) (hHεUnif t ht01 hε x) (abs_nonneg _) (le_max_right _ _))
              (hMρB t ht01 x) (abs_nonneg _) (by positivity)
          · rw [indicator_of_notMem hx]
            have hOut : R₀ < |x| := by rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
            rw [flow.hρ_supp t x hOut, abs_zero, mul_zero]
    have hLimL' : Tendsto (fun ε : ℝ => -(∫ t in (0 : ℝ)..1, ∫ x : ℝ, flow.u t x *
          (∫ y : ℝ, flow.ρ t y * regHilbertKernel ε (x - y)) * flow.ρ t x))
        (𝓝[>] 0) (𝓝 (logEnergy (flow.ρ 1) - logEnergy (flow.ρ 0))) :=
      hLimL.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hCrossEps hε)
    exact tendsto_nhds_unique hLimL' hLimR
  -- Step 2: Expand `(u - H ρ)² ρ = u² ρ - 2 u (H ρ) ρ + (H ρ)² ρ` and apply `tricomi_identity_smooth`!
  obtain ⟨L₀, L₁, _, C_flow, _, _, _, _, _, hCflow, hvBnd, hvDiff, hvTimeLip, _⟩ := smoothHydroFlow_pastur_oneStep flow
  have hContH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (hilbertTransform (flow.ρ t)) := by
    have hEq : hilbertTransform (flow.ρ t) = fun x => flow.u t x - dysonFlowDrift flow t x :=
      funext fun x => by unfold dysonFlowDrift; ring
    rw [hEq]; exact (huSl t).continuous.sub (hvDiff t ht).continuous
  have hSlice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 / 2 : ℝ) * (∫ x : ℝ, (dysonFlowDrift flow t x) ^ 2 * flow.ρ t x) =
        (1 / 2 : ℝ) * (∫ x : ℝ, (flow.u t x) ^ 2 * flow.ρ t x) -
        (∫ x : ℝ, flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x) +
        (Real.pi ^ 2 / 6) * (∫ x : ℝ, (flow.ρ t x) ^ 3) := by
    have hPt : ∀ x : ℝ, (dysonFlowDrift flow t x) ^ 2 * flow.ρ t x =
        ((flow.u t x) ^ 2 * flow.ρ t x - 2 * (flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x)) +
        (hilbertTransform (flow.ρ t) x) ^ 2 * flow.ρ t x := fun x => by unfold dysonFlowDrift; ring
    simp_rw [hPt]
    have hI1 : Integrable (fun x => (flow.u t x) ^ 2 * flow.ρ t x) volume :=
      integrable_of_continuous_supp hR₀0 (((huSl t).continuous.pow 2).mul (hρSl t).continuous)
        fun x hx => by rw [flow.hρ_supp t x hx, mul_zero]
    have hI2 : Integrable (fun x => flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x) volume :=
      integrable_of_continuous_supp hR₀0 (((huSl t).continuous.mul (hContH t ht)).mul (hρSl t).continuous)
        fun x hx => by rw [flow.hρ_supp t x hx, mul_zero]
    have hI3 : Integrable (fun x => (hilbertTransform (flow.ρ t) x) ^ 2 * flow.ρ t x) volume :=
      integrable_of_continuous_supp hR₀0 (((hContH t ht).pow 2).mul (hρSl t).continuous)
        fun x hx => by rw [flow.hρ_supp t x hx, mul_zero]
    have hI12 : Integrable (fun x => (flow.u t x) ^ 2 * flow.ρ t x - 2 * (flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x)) volume :=
      hI1.sub (hI2.const_mul 2)
    rw [integral_add hI12 hI3, integral_sub hI1 (hI2.const_mul 2), integral_const_mul]
    have hTri := tricomi_identity_smooth hR₀0 (hρSl t) (flow.hρ_supp t)
    linarith only [hTri]
  -- Continuity in `t` of the 3 integrated terms on `[0, 1]`
  have hInt1 : IntervalIntegrable (fun t => (1 / 2 : ℝ) * ∫ x : ℝ, (flow.u t x) ^ 2 * flow.ρ t x) volume 0 1 := by
    have hC : Continuous (fun t => (1 / 2 : ℝ) * ∫ x : ℝ, (flow.u t x) ^ 2 * flow.ρ t x) := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t₀ => ?_)
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        ((flow.hu_smooth.continuous.pow 2).mul flow.hρ_smooth.continuous).continuousOn
        (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-R₀) R₀)
      refine continuousAt_of_dominated (F := fun t x => (flow.u t x) ^ 2 * flow.ρ t x)
        (bound := (Icc (-R₀) R₀).indicator fun _ => max B 0)
        (Eventually.of_forall fun t => (((huSl t).continuous.pow 2).mul (hρSl t).continuous).aestronglyMeasurable)
        ?_ ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
        (ae_of_all _ fun x => (((flow.hu_smooth.continuous.comp (continuous_id.prodMk continuous_const)).pow 2).mul
          (flow.hρ_smooth.continuous.comp (continuous_id.prodMk continuous_const))).continuousAt)
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      have hDt : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ Icc (-R₀) R₀
      · rw [indicator_of_mem hx]
        exact (hB (t, x) ⟨⟨by linarith [(abs_lt.mp hDt).1], by linarith [(abs_lt.mp hDt).2]⟩, hx⟩).trans (le_max_left _ 0)
      · rw [indicator_of_notMem hx]
        have hOut : R₀ < |x| := by rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
        rw [flow.hρ_supp t x hOut, mul_zero, norm_zero]
    exact hC.intervalIntegrable 0 1
  have hInt3 : IntervalIntegrable (fun t => (Real.pi ^ 2 / 6) * ∫ x : ℝ, (flow.ρ t x) ^ 3) volume 0 1 := by
    have hC : Continuous (fun t => (Real.pi ^ 2 / 6) * ∫ x : ℝ, (flow.ρ t x) ^ 3) := by
      refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t₀ => ?_)
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (flow.hρ_smooth.continuous.pow 3).continuousOn (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (-R₀) R₀)
      refine continuousAt_of_dominated (F := fun t x => (flow.ρ t x) ^ 3)
        (bound := (Icc (-R₀) R₀).indicator fun _ => max B 0)
        (Eventually.of_forall fun t => ((hρSl t).continuous.pow 3).aestronglyMeasurable)
        ?_ ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
        (ae_of_all _ fun x => ((flow.hρ_smooth.continuous.comp (continuous_id.prodMk continuous_const)).pow 3).continuousAt)
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      have hDt : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ Icc (-R₀) R₀
      · rw [indicator_of_mem hx]
        exact (hB (t, x) ⟨⟨by linarith [(abs_lt.mp hDt).1], by linarith [(abs_lt.mp hDt).2]⟩, hx⟩).trans (le_max_left _ 0)
      · rw [indicator_of_notMem hx]
        have hOut : R₀ < |x| := by rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
        rw [flow.hρ_supp t x hOut, zero_pow (by norm_num), norm_zero]
    exact hC.intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun t => ∫ x : ℝ, flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x) volume 0 1 := by
    have hCOn : ContinuousOn (fun t => ∫ x : ℝ, flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x) (Icc 0 1) := by
      -- Express `H ρ t x = u t x - v t x`, which is Lipschitz in `t` on `[0, 1]` via `hvTimeLip`!
      rw [Metric.continuousOn_iff]
      intro t₀ ht₀ ε hε
      have hu_t_CD : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun t x => deriv (fun s => flow.u s x) t) := by
        have hEq : Function.uncurry (fun t x => deriv (fun s => flow.u s x) t) =
            fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry flow.u) p (1, 0) := by
          funext ⟨t, x⟩
          exact ((flow.hu_smooth.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
        rw [hEq]; exact (flow.hu_smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
      obtain ⟨Bu_t, hBu_t⟩ := hK.exists_bound_of_continuousOn hu_t_CD.continuous.continuousOn
      let Cu : ℝ := max Bu_t 0
      have hHuLip (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (t₂ : ℝ) (ht₂ : t₂ ∈ Icc (0 : ℝ) 1) (x : ℝ) :
          |flow.u t₁ x - flow.u t₂ x| ≤ Cu * |t₁ - t₂| := by
        have hMV := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => flow.u s x) (s := Icc (0 : ℝ) 1)
          (fun r _ => (flow.hu_smooth.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) r)
          (fun r hr => by
            by_cases hx : |x| ≤ R₀
            · exact (hBu_t (r, x) ⟨hr, abs_le.mp hx⟩).trans (le_max_left _ 0)
            · have h0 : (fun s => flow.u s x) = fun _ => (0 : ℝ) := funext fun s => flow.hu_supp s x (lt_of_not_ge hx)
              rw [h0, deriv_const, norm_zero]; exact le_max_right _ _)
          (convex_Icc 0 1) ht₂ ht₁
        simpa only [Real.norm_eq_abs] using hMV
      let B_H : ℝ := Mu + L₀
      let C_Hlip : ℝ := Cu + C_flow
      let C_all : ℝ := (2 * R₀) * (Cu * B_H * Mρ + Mu * C_Hlip * Mρ + Mu * B_H * C_flow) + 1
      have hCallPos : 0 < C_all := by dsimp only [C_all, B_H, C_Hlip]; positivity
      refine ⟨ε / C_all, div_pos hε hCallPos, fun t ht hDist => ?_⟩
      have hI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          Integrable (fun x => flow.u s x * hilbertTransform (flow.ρ s) x * flow.ρ s x) volume :=
        integrable_of_continuous_supp hR₀0 (((huSl s).continuous.mul (hContH s hs)).mul (hρSl s).continuous)
          fun x hx => by rw [flow.hρ_supp s x hx, mul_zero]
      rw [Real.dist_eq, ← integral_sub (hI t ht) (hI t₀ ht₀)]
      have hPtDiff (x : ℝ) :
          |flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x -
           flow.u t₀ x * hilbertTransform (flow.ρ t₀) x * flow.ρ t₀ x| ≤
          (Cu * B_H * Mρ + Mu * C_Hlip * Mρ + Mu * B_H * C_flow) * |t - t₀| := by
        have hH1 : |hilbertTransform (flow.ρ t) x| ≤ B_H := by
          rw [show hilbertTransform (flow.ρ t) x = flow.u t x - dysonFlowDrift flow t x by unfold dysonFlowDrift; ring]
          exact (abs_sub _ _).trans (add_le_add (hMuB t ht x) (hvBnd t ht x).1)
        have hH0 : |hilbertTransform (flow.ρ t₀) x| ≤ B_H := by
          rw [show hilbertTransform (flow.ρ t₀) x = flow.u t₀ x - dysonFlowDrift flow t₀ x by unfold dysonFlowDrift; ring]
          exact (abs_sub _ _).trans (add_le_add (hMuB t₀ ht₀ x) (hvBnd t₀ ht₀ x).1)
        have hHDiff : |hilbertTransform (flow.ρ t) x - hilbertTransform (flow.ρ t₀) x| ≤ C_Hlip * |t - t₀| := by
          rw [show hilbertTransform (flow.ρ t) x - hilbertTransform (flow.ρ t₀) x =
            (flow.u t x - flow.u t₀ x) - (dysonFlowDrift flow t x - dysonFlowDrift flow t₀ x) by unfold dysonFlowDrift; ring]
          exact (abs_sub _ _).trans (by
            have h1 := hHuLip t ht t₀ ht₀ x
            have h2 := (hvTimeLip t ht t₀ ht₀ x).1
            dsimp only [C_Hlip]; linarith)
        have hEq : flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x -
            flow.u t₀ x * hilbertTransform (flow.ρ t₀) x * flow.ρ t₀ x =
            (flow.u t x - flow.u t₀ x) * hilbertTransform (flow.ρ t) x * flow.ρ t x +
            flow.u t₀ x * (hilbertTransform (flow.ρ t) x - hilbertTransform (flow.ρ t₀) x) * flow.ρ t x +
            flow.u t₀ x * hilbertTransform (flow.ρ t₀) x * (flow.ρ t x - flow.ρ t₀ x) := by ring
        rw [hEq]
        have h1 : |(flow.u t x - flow.u t₀ x) * hilbertTransform (flow.ρ t) x * flow.ρ t x| ≤ Cu * B_H * Mρ * |t - t₀| := by
          rw [abs_mul, abs_mul]
          have hA := mul_le_mul (hHuLip t ht t₀ ht₀ x) hH1 (abs_nonneg _) (by positivity)
          have hB := mul_le_mul hA (hMρB t ht x) (abs_nonneg _) (by positivity)
          linarith only [hB, show Cu * |t - t₀| * B_H * Mρ = Cu * B_H * Mρ * |t - t₀| by ring]
        have h2 : |flow.u t₀ x * (hilbertTransform (flow.ρ t) x - hilbertTransform (flow.ρ t₀) x) * flow.ρ t x| ≤ Mu * C_Hlip * Mρ * |t - t₀| := by
          rw [abs_mul, abs_mul]
          have hA := mul_le_mul (hMuB t₀ ht₀ x) hHDiff (abs_nonneg _) (le_max_right _ _)
          have hB := mul_le_mul hA (hMρB t ht x) (abs_nonneg _) (by positivity)
          linarith only [hB, show Mu * (C_Hlip * |t - t₀|) * Mρ = Mu * C_Hlip * Mρ * |t - t₀| by ring]
        have h3 : |flow.u t₀ x * hilbertTransform (flow.ρ t₀) x * (flow.ρ t x - flow.ρ t₀ x)| ≤ Mu * B_H * C_flow * |t - t₀| := by
          rw [abs_mul, abs_mul]
          have hA := mul_le_mul (hMuB t₀ ht₀ x) hH0 (abs_nonneg _) (le_max_right _ _)
          have hB := mul_le_mul hA (hvTimeLip t ht t₀ ht₀ x).2 (abs_nonneg _) (by positivity)
          linarith only [hB, show Mu * B_H * (C_flow * |t - t₀|) = Mu * B_H * C_flow * |t - t₀| by ring]
        have hT1 := abs_add_le ((flow.u t x - flow.u t₀ x) * hilbertTransform (flow.ρ t) x * flow.ρ t x +
          flow.u t₀ x * (hilbertTransform (flow.ρ t) x - hilbertTransform (flow.ρ t₀) x) * flow.ρ t x)
          (flow.u t₀ x * hilbertTransform (flow.ρ t₀) x * (flow.ρ t x - flow.ρ t₀ x))
        have hT2 := abs_add_le ((flow.u t x - flow.u t₀ x) * hilbertTransform (flow.ρ t) x * flow.ρ t x)
          (flow.u t₀ x * (hilbertTransform (flow.ρ t) x - hilbertTransform (flow.ρ t₀) x) * flow.ρ t x)
        linarith only [hT1, hT2, h1, h2, h3]
      calc |∫ x : ℝ, (flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x -
              flow.u t₀ x * hilbertTransform (flow.ρ t₀) x * flow.ρ t₀ x)|
          ≤ ∫ x : ℝ, |flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x -
              flow.u t₀ x * hilbertTransform (flow.ρ t₀) x * flow.ρ t₀ x| := by
            exact abs_integral_le_integral_abs' _
        _ ≤ ∫ x : ℝ, (Icc (-R₀) R₀).indicator (fun _ => (Cu * B_H * Mρ + Mu * C_Hlip * Mρ + Mu * B_H * C_flow) * |t - t₀|) x := by
            refine integral_mono ((hI t ht).sub (hI t₀ ht₀)).abs
              ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc) fun x => ?_
            by_cases hx : x ∈ Icc (-R₀) R₀
            · rw [indicator_of_mem hx]; exact hPtDiff x
            · rw [indicator_of_notMem hx]
              have hOut : R₀ < |x| := by rw [mem_Icc, not_and_or, not_le, not_le] at hx; rw [lt_abs]; rcases hx with h | h; exact Or.inr (by linarith); exact Or.inl h
              rw [flow.hρ_supp t x hOut, flow.hρ_supp t₀ x hOut, mul_zero, mul_zero, sub_self, abs_zero]
        _ = (2 * R₀) * (Cu * B_H * Mρ + Mu * C_Hlip * Mρ + Mu * B_H * C_flow) * |t - t₀| := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith : -R₀ ≤ R₀)]; ring
        _ < C_all * (ε / C_all) := by
            rw [Real.dist_eq] at hDist
            calc _ ≤ (C_all - 1) * |t - t₀| := by dsimp only [C_all]; nlinarith [abs_nonneg (t - t₀)]
              _ ≤ C_all * |t - t₀| := by nlinarith [abs_nonneg (t - t₀)]
              _ < C_all * (ε / C_all) := mul_lt_mul_of_pos_left hDist hCallPos
        _ = ε := mul_div_cancel₀ ε hCallPos.ne'
    exact hCOn.intervalIntegrable_of_Icc zero_le_one
  unfold dysonFlowAction
  rw [← intervalIntegral.integral_const_mul]
  have hEqAll : (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * ∫ x : ℝ, (dysonFlowDrift flow t x) ^ 2 * flow.ρ t x) =
      ∫ t in (0 : ℝ)..1, (((1 / 2 : ℝ) * ∫ x : ℝ, (flow.u t x) ^ 2 * flow.ρ t x) -
        (∫ x : ℝ, flow.u t x * hilbertTransform (flow.ρ t) x * flow.ρ t x) +
        (Real.pi ^ 2 / 6) * ∫ x : ℝ, (flow.ρ t x) ^ 3) :=
    intervalIntegral.integral_congr fun t ht => by rw [uIcc_of_le zero_le_one] at ht; exact hSlice t ht
  rw [hEqAll, intervalIntegral.integral_add (hInt1.sub hInt2) hInt3, intervalIntegral.integral_sub hInt1 hInt2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith only [hCrossId]

end

end AggarwalHuang
