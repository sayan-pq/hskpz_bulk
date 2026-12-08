import SixVertexJams.RowWalk
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral shifts of the six-vertex weights

The three real functions in Section 2.4 obey common addition formulas.
The spectral interval and its tilt coordinate encode the change of variables
in (2.20), (2.22), and (2.23).
-/

namespace SixVertexJams.Spectral

open Filter Set
open scoped Topology

noncomputable section

inductive Regime where
  | antiferroelectric
  | critical
  | disordered
  deriving DecidableEq

def sine : Regime → ℝ → ℝ
  | .antiferroelectric => Real.sinh
  | .critical => id
  | .disordered => Real.sin

def cosine : Regime → ℝ → ℝ
  | .antiferroelectric => Real.cosh
  | .critical => fun _ => 1
  | .disordered => Real.cos

private def sign : Regime → ℝ
  | .antiferroelectric => -1
  | .critical => 0
  | .disordered => 1

@[simp] theorem sine_zero (r : Regime) : sine r 0 = 0 := by
  cases r <;> simp [sine]

@[simp] theorem sine_neg (r : Regime) (x : ℝ) : sine r (-x) = -sine r x := by
  cases r <;> simp [sine]

theorem sine_add (r : Regime) (x y : ℝ) :
    sine r (x + y) = sine r x * cosine r y + cosine r x * sine r y := by
  cases r <;> simp [sine, cosine, Real.sin_add, Real.sinh_add]

theorem sine_sub (r : Regime) (x y : ℝ) :
    sine r (x - y) = sine r x * cosine r y - cosine r x * sine r y := by
  cases r <;> simp [sine, cosine, Real.sin_sub, Real.sinh_sub]

private theorem cosine_add (r : Regime) (x y : ℝ) :
    cosine r (x + y) = cosine r x * cosine r y - sign r * sine r x * sine r y := by
  cases r <;> simp [sine, cosine, sign, Real.cos_add, Real.cosh_add]

private theorem cosine_sq_add (r : Regime) (x : ℝ) :
    cosine r x ^ 2 + sign r * sine r x ^ 2 = 1 := by
  cases r with
  | antiferroelectric => simpa [sine, cosine, sign, sub_eq_add_neg] using Real.cosh_sq_sub_sinh_sq x
  | critical => simp [sine, cosine, sign]
  | disordered => simp [sine, cosine, sign]

private theorem cosine_sub (r : Regime) (x y : ℝ) :
    cosine r (x - y) = cosine r x * cosine r y + sign r * sine r x * sine r y := by
  cases r with
  | antiferroelectric => simp [sine, cosine, sign, Real.cosh_sub]; ring
  | critical => simp [sine, cosine, sign]
  | disordered => simp [sine, cosine, sign, Real.cos_sub]

/-- Product identity for the two opposite shifts in the crossing relation. -/
theorem sine_product_shift (r : Regime) (x y d : ℝ) :
    sine r x * sine r y - sine r (x + d) * sine r (y - d) =
      sine r d * sine r (x - y + d) := by
  rw [sine_add r x d, sine_sub r y d, sine_add r (x-y) d,
    sine_sub r x y, cosine_sub r x y]
  linear_combination -sine r x * sine r y * cosine_sq_add r d

theorem sine_wedge (r : Regime) (x y d : ℝ) :
    sine r x * sine r (y + d) - sine r (x - d) * sine r y =
      sine r d * sine r (x + y) := by
  rw [sine_add r y d, sine_sub r x d, sine_add r x y]
  ring

private theorem sine_anisotropy (r : Regime) (p q : ℝ) :
    sine r p ^ 2 + sine r q ^ 2 - sine r (p + q) ^ 2 =
      -cosine r (p + q) * (2 * sine r p * sine r q) := by
  rw [sine_add, cosine_add]
  linear_combination
    -sine r p ^ 2 * cosine_sq_add r q - sine r q ^ 2 * cosine_sq_add r p

theorem hasDerivAt_sine (r : Regime) (x : ℝ) :
    HasDerivAt (sine r) (cosine r x) x := by
  cases r
  · exact Real.hasDerivAt_sinh x
  · exact hasDerivAt_id x
  · exact Real.hasDerivAt_sin x

private theorem sine_pos {r : Regime} {x : ℝ} (hx : 0 < x)
    (hπ : r = .disordered → x < Real.pi) : 0 < sine r x := by
  cases r with
  | antiferroelectric => exact Real.sinh_pos_iff.mpr hx
  | critical => exact hx
  | disordered => exact Real.sin_pos_of_pos_of_lt_pi hx (hπ rfl)

/-- The positive spectral parameters γ₋ and γ₊. The condition on their sum and
maximum is equivalent to (3γ + |α| ≤ π) in the disordered phase. -/
structure Parameters where
  regime : Regime
  gammaMinus : ℝ
  gammaPlus : ℝ
  gammaMinus_pos : 0 < gammaMinus
  gammaPlus_pos : 0 < gammaPlus
  disordered_range : regime = .disordered → gammaMinus + gammaPlus + max gammaMinus gammaPlus ≤ Real.pi

namespace Parameters

def aAt (P : Parameters) (ξ : ℝ) : ℝ := sine P.regime (P.gammaMinus - ξ)
def bAt (P : Parameters) (ξ : ℝ) : ℝ := sine P.regime (P.gammaPlus + ξ)
def c (P : Parameters) : ℝ := sine P.regime (P.gammaMinus + P.gammaPlus)
def a (P : Parameters) : ℝ := P.aAt 0
def b (P : Parameters) : ℝ := P.bAt 0

theorem gammaSum_lt_pi (P : Parameters) (h : P.regime = .disordered) :
    P.gammaMinus + P.gammaPlus < Real.pi :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (P.gammaMinus_pos.trans_le (le_max_left _ _)))
    (P.disordered_range h)

theorem aAt_pos (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    0 < P.aAt ξ :=
  sine_pos (sub_pos.mpr hξ.2) fun hr => by linarith [hξ.1, P.gammaSum_lt_pi hr]

theorem bAt_pos (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    0 < P.bAt ξ :=
  sine_pos (by linarith [hξ.1]) fun hr => by linarith [hξ.2, P.gammaSum_lt_pi hr]

theorem a_pos (P : Parameters) : 0 < P.a :=
  P.aAt_pos ⟨neg_lt_zero.mpr P.gammaPlus_pos, P.gammaMinus_pos⟩

theorem b_pos (P : Parameters) : 0 < P.b :=
  P.bAt_pos ⟨neg_lt_zero.mpr P.gammaPlus_pos, P.gammaMinus_pos⟩

theorem c_pos (P : Parameters) : 0 < P.c :=
  sine_pos (add_pos P.gammaMinus_pos P.gammaPlus_pos) P.gammaSum_lt_pi

def weights (P : Parameters) : Weights :=
  ⟨P.a, P.b, P.c, P.a_pos, P.b_pos, P.c_pos⟩

theorem weights_admissible (P : Parameters) : P.weights.admissible := by
  have hle (x : ℝ) (hx : 0 < x) (hxs : x < P.gammaMinus + P.gammaPlus)
      (hxm : x ≤ max P.gammaMinus P.gammaPlus) :
      sine P.regime x ≤ sine P.regime (P.gammaMinus + P.gammaPlus) := by
    cases hr : P.regime with
    | antiferroelectric => exact (Real.sinh_lt_sinh.mpr hxs).le
    | critical => exact hxs.le
    | disordered =>
      change Real.sin x ≤ Real.sin (P.gammaMinus + P.gammaPlus)
      have hBound : P.gammaMinus + P.gammaPlus + x ≤ Real.pi :=
        (add_le_add_right hxm _).trans (P.disordered_range hr)
      have hPi := Real.pi_pos
      have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
        (x := (P.gammaMinus + P.gammaPlus - x) / 2) (by linarith) (by linarith)
      have hcos := Real.cos_nonneg_of_mem_Icc
        (x := (P.gammaMinus + P.gammaPlus + x) / 2) ⟨by linarith, by linarith⟩
      apply sub_nonneg.mp
      rw [Real.sin_sub_sin]
      exact mul_nonneg (mul_nonneg (by norm_num) hsin) hcos
  change P.a ≤ P.c ∧ P.b ≤ P.c
  simp only [a, aAt, b, bAt, c, sub_zero, add_zero]
  exact ⟨hle P.gammaMinus P.gammaMinus_pos (lt_add_of_pos_right _ P.gammaPlus_pos)
      (le_max_left _ _),
    hle P.gammaPlus P.gammaPlus_pos (lt_add_of_pos_left _ P.gammaMinus_pos)
      (le_max_right _ _)⟩

/-- The three anisotropy formulas in (2.15), with γ₋ + γ₊ = 2γ. -/
theorem weights_anisotropy (P : Parameters) :
    P.weights.anisotropy = -cosine P.regime (P.gammaMinus + P.gammaPlus) := by
  change (P.a ^ 2 + P.b ^ 2 - P.c ^ 2) / (2 * P.a * P.b) = _
  apply (div_eq_iff (mul_pos (mul_pos (by norm_num) P.a_pos) P.b_pos).ne').2
  simp only [a, aAt, b, bAt, c, sub_zero, add_zero]
  exact sine_anisotropy P.regime P.gammaMinus P.gammaPlus

theorem disordered_range_original (P : Parameters) (hr : P.regime = .disordered) :
    3 * ((P.gammaMinus + P.gammaPlus) / 2) + |(P.gammaPlus - P.gammaMinus) / 2| ≤ Real.pi := by
  have h := P.disordered_range hr
  rcases le_total P.gammaMinus P.gammaPlus with hle | hle
  · rw [max_eq_right hle] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ (P.gammaPlus - P.gammaMinus) / 2)]
    linarith
  · rw [max_eq_left hle] at h
    rw [abs_of_nonpos (by linarith : (P.gammaPlus - P.gammaMinus) / 2 ≤ 0)]
    linarith

/-- Equation (2.16). -/
theorem ab_sub_ba (P : Parameters) (ξ : ℝ) :
    P.a * P.bAt ξ - P.b * P.aAt ξ = P.c * sine P.regime ξ := by
  simp only [a, aAt, b, bAt, c, sub_zero, add_zero]
  rw [sine_add P.regime P.gammaPlus ξ, sine_sub P.regime P.gammaMinus ξ, sine_add]
  ring

/-- Equation (2.17). -/
theorem sine_mul_sub_aa (P : Parameters) (ξ ζ : ℝ) :
    sine P.regime ξ * sine P.regime ζ - P.aAt ξ * P.aAt ζ =
      -P.a * P.aAt (ξ + ζ) := by
  simp only [a, aAt, sub_zero]
  rw [sine_sub P.regime P.gammaMinus (ξ + ζ), sine_sub P.regime P.gammaMinus ξ,
    sine_sub P.regime P.gammaMinus ζ, cosine_add, sine_add P.regime ξ ζ]
  linear_combination
    -sine P.regime ξ * sine P.regime ζ * cosine_sq_add P.regime P.gammaMinus

/-- Equation (2.18). -/
theorem bs_add_ca (P : Parameters) (ξ : ℝ) :
    P.b * sine P.regime ξ + P.c * P.aAt ξ =
      P.a * sine P.regime (P.gammaMinus + P.gammaPlus - ξ) := by
  have h := P.sine_mul_sub_aa ξ (-P.gammaPlus)
  simp only [aAt, sine_neg, sub_neg_eq_add] at h
  rw [show P.gammaMinus - (ξ + -P.gammaPlus) = P.gammaMinus + P.gammaPlus - ξ by ring] at h
  simp only [b, bAt, add_zero, c, aAt]
  linear_combination -h

def cotangent (r : Regime) (x : ℝ) : ℝ := cosine r x / sine r x

/-- Equation (2.19) on the domain of both logarithmic derivatives. -/
theorem cotangent_add (r : Regime) {x y : ℝ} (hx : sine r x ≠ 0) (hy : sine r y ≠ 0) :
    cotangent r x + cotangent r y = sine r (x + y) / (sine r x * sine r y) := by
  unfold cotangent
  rw [sine_add]
  field_simp [hx, hy]
  ring

def tiltArg (P : Parameters) (ξ : ℝ) : ℝ :=
  P.a * P.bAt ξ / (P.b * P.aAt ξ)

/-- The exponential tilt parameter λ(ξ) in (2.20). -/
def tilt (P : Parameters) (ξ : ℝ) : ℝ := Real.log (P.tiltArg ξ)

def kernel (P : Parameters) (ξ : ℝ) : ℝ := P.c / (P.aAt ξ * P.bAt ξ)

theorem kernel_pos (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    0 < P.kernel ξ :=
  div_pos P.c_pos (mul_pos (P.aAt_pos hξ) (P.bAt_pos hξ))

theorem tiltArg_pos (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    0 < P.tiltArg ξ :=
  div_pos (mul_pos P.a_pos (P.bAt_pos hξ)) (mul_pos P.b_pos (P.aAt_pos hξ))

@[simp] theorem tilt_zero (P : Parameters) : P.tilt 0 = 0 := by
  unfold tilt tiltArg
  change Real.log (P.a * P.b / (P.b * P.a)) = 0
  rw [mul_comm P.a P.b, div_self (ne_of_gt (mul_pos P.b_pos P.a_pos)), Real.log_one]

private theorem hasDerivAt_aAt (P : Parameters) (ξ : ℝ) :
    HasDerivAt P.aAt (-cosine P.regime (P.gammaMinus - ξ)) ξ := by
  unfold aAt
  simpa only [Function.comp_def, mul_neg, mul_one, id_eq] using
    (hasDerivAt_sine P.regime (P.gammaMinus - ξ)).comp ξ
      ((hasDerivAt_id' ξ).const_sub P.gammaMinus)

private theorem hasDerivAt_bAt (P : Parameters) (ξ : ℝ) :
    HasDerivAt P.bAt (cosine P.regime (P.gammaPlus + ξ)) ξ := by
  unfold bAt
  simpa only [Function.comp_def, mul_one, id_eq] using
    (hasDerivAt_sine P.regime (P.gammaPlus + ξ)).comp ξ
      ((hasDerivAt_id' ξ).const_add P.gammaPlus)

/-- Equation (2.22), valid on the full interval where both shifted weights are positive. -/
theorem hasDerivAt_tilt (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    HasDerivAt P.tilt (P.kernel ξ) ξ := by
  have hLogA := (P.hasDerivAt_aAt ξ).log (P.aAt_pos hξ).ne'
  have hLogB := (P.hasDerivAt_bAt ξ).log (P.bAt_pos hξ).ne'
  have hLog := (hLogB.const_add (Real.log P.a - Real.log P.b)).fun_sub hLogA
  have heq : P.tilt =ᶠ[𝓝 ξ] fun z => (Real.log P.a - Real.log P.b) +
      Real.log (P.bAt z) - Real.log (P.aAt z) := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with z hz
    unfold tilt tiltArg
    rw [Real.log_div (mul_pos P.a_pos (P.bAt_pos hz)).ne' (mul_pos P.b_pos (P.aAt_pos hz)).ne',
      Real.log_mul P.a_pos.ne' (P.bAt_pos hz).ne', Real.log_mul P.b_pos.ne' (P.aAt_pos hz).ne']
    ring
  have h := hLog.congr_of_eventuallyEq heq
  have hcot := cotangent_add P.regime
    (show sine P.regime (P.gammaMinus - ξ) ≠ 0 from (P.aAt_pos hξ).ne')
    (show sine P.regime (P.gammaPlus + ξ) ≠ 0 from (P.bAt_pos hξ).ne')
  rw [show P.gammaMinus - ξ + (P.gammaPlus + ξ) = P.gammaMinus + P.gammaPlus by ring] at hcot
  convert h using 1
  change _ = cosine P.regime (P.gammaPlus + ξ) / P.bAt ξ -
    -cosine P.regime (P.gammaMinus - ξ) / P.aAt ξ
  simpa only [cotangent, kernel, aAt, bAt, c, neg_div, sub_neg_eq_add, add_comm] using hcot.symm

theorem tilt_strictMonoOn (P : Parameters) : StrictMonoOn P.tilt (Ico 0 P.gammaMinus) := by
  have hsub : Ico 0 P.gammaMinus ⊆ Ioo (-P.gammaPlus) P.gammaMinus :=
    fun _ h => ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans_le h.1, h.2⟩
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · exact fun _ h => (P.hasDerivAt_tilt (hsub h)).continuousAt.continuousWithinAt
  · intro ξ hξ
    have h := hsub (interior_subset hξ)
    rw [(P.hasDerivAt_tilt h).deriv]
    exact P.kernel_pos h

theorem tilt_pos (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 P.gammaMinus) : 0 < P.tilt ξ := by
  have h := P.tilt_strictMonoOn ⟨le_rfl, P.gammaMinus_pos⟩ ⟨hξ.1.le, hξ.2⟩ hξ.1
  simpa only [P.tilt_zero] using h

theorem tendsto_tilt_at_right (P : Parameters) : Tendsto P.tilt (𝓝[<] P.gammaMinus) atTop := by
  have ha : P.aAt P.gammaMinus = 0 := by simp [aAt]
  have hb : P.bAt P.gammaMinus = P.c := by simp [bAt, c, add_comm]
  have hcA := (P.hasDerivAt_aAt P.gammaMinus).continuousAt.continuousWithinAt
    (s := Iio P.gammaMinus)
  have hcB := (P.hasDerivAt_bAt P.gammaMinus).continuousAt.continuousWithinAt
    (s := Iio P.gammaMinus)
  have hDen : Tendsto (fun z => P.b * P.aAt z) (𝓝[<] P.gammaMinus) (𝓝 0) := by
    simpa only [ha, mul_zero] using tendsto_const_nhds.mul hcA.tendsto
  have hNum : Tendsto (fun z => P.a * P.bAt z) (𝓝[<] P.gammaMinus) (𝓝 (P.a * P.c)) := by
    simpa only [hb] using tendsto_const_nhds.mul hcB.tendsto
  have hleft : Ioi (-P.gammaPlus) ∈ 𝓝[<] P.gammaMinus :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith [P.gammaMinus_pos, P.gammaPlus_pos]))
  have hDen_pos : ∀ᶠ z in 𝓝[<] P.gammaMinus, P.b * P.aAt z ∈ Ioi 0 := by
    filter_upwards [hleft, self_mem_nhdsWithin] with z hz₁ hz₂
    exact mul_pos P.b_pos (P.aAt_pos ⟨hz₁, hz₂⟩)
  have hDen' := (tendsto_nhdsWithin_iff.mpr ⟨hDen, hDen_pos⟩ :
    Tendsto (fun z => P.b * P.aAt z) (𝓝[<] P.gammaMinus) (𝓝[>] 0))
  exact Real.tendsto_log_atTop.comp
    (hNum.pos_mul_atTop (mul_pos P.a_pos P.c_pos) hDen'.inv_tendsto_nhdsGT_zero)

/-- The tilt is a bijection from the half-open spectral interval to the nonnegative line. -/
theorem tilt_bijOn (P : Parameters) : BijOn P.tilt (Ico 0 P.gammaMinus) (Ici 0) := by
  refine ⟨?_, P.tilt_strictMonoOn.injOn, ?_⟩
  · intro ξ hξ
    rcases eq_or_lt_of_le hξ.1 with h | h
    · simp [← h]
    · exact (P.tilt_pos ⟨h, hξ.2⟩).le
  · intro t ht
    have hleft : Ioi (0 : ℝ) ∈ 𝓝[<] P.gammaMinus :=
      nhdsWithin_le_nhds (Ioi_mem_nhds P.gammaMinus_pos)
    have hevent : ∀ᶠ z in 𝓝[<] P.gammaMinus, z ∈ Ioo 0 P.gammaMinus ∧ t ≤ P.tilt z := by
      filter_upwards [hleft, self_mem_nhdsWithin, P.tendsto_tilt_at_right.eventually_ge_atTop t]
        with z hz₁ hz₂ hz₃
      exact ⟨⟨hz₁, hz₂⟩, hz₃⟩
    obtain ⟨ξ, hξ, hξt⟩ := hevent.exists
    have hcont : ContinuousOn P.tilt (Icc 0 ξ) := by
      intro z hz
      have h := P.hasDerivAt_tilt
        ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans_le hz.1, hz.2.trans_lt hξ.2⟩
      exact h.continuousAt.continuousWithinAt
    have htRange : t ∈ Icc (P.tilt 0) (P.tilt ξ) := ⟨by simpa using ht, hξt⟩
    obtain ⟨z, hz, heq⟩ := intermediate_value_Icc hξ.1.le hcont htRange
    exact ⟨z, ⟨hz.1, hz.2.trans_lt hξ.2⟩, heq⟩

/-- The inverse spectral coordinate ρ of (2.22). -/
def inverse (P : Parameters) (u : ℝ) : ℝ :=
  if hu : 0 ≤ u then (P.tilt_bijOn.surjOn hu).choose else 0

theorem inverse_mem (P : Parameters) {u : ℝ} (hu : 0 ≤ u) :
    P.inverse u ∈ Ico 0 P.gammaMinus := by
  rw [inverse, dif_pos hu]
  exact (P.tilt_bijOn.surjOn hu).choose_spec.1

theorem tilt_inverse (P : Parameters) {u : ℝ} (hu : 0 ≤ u) :
    P.tilt (P.inverse u) = u := by
  rw [inverse, dif_pos hu]
  exact (P.tilt_bijOn.surjOn hu).choose_spec.2

theorem inverse_tilt (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ico 0 P.gammaMinus) :
    P.inverse (P.tilt ξ) = ξ := by
  have ht := P.tilt_bijOn.mapsTo hξ
  exact P.tilt_bijOn.injOn (P.inverse_mem ht) hξ (P.tilt_inverse ht)

theorem inverse_mem_open (P : Parameters) {u : ℝ} (hu : 0 < u) :
    P.inverse u ∈ Ioo 0 P.gammaMinus := by
  have h := P.inverse_mem hu.le
  refine ⟨lt_of_le_of_ne h.1 ?_, h.2⟩
  intro heq
  have ht := P.tilt_inverse hu.le
  rw [← heq, P.tilt_zero] at ht
  exact hu.ne' ht.symm

theorem inverse_strictMonoOn (P : Parameters) : StrictMonoOn P.inverse (Ici 0) := by
  intro u hu v hv huv
  apply (P.tilt_strictMonoOn.lt_iff_lt (P.inverse_mem hu) (P.inverse_mem hv)).mp
  simpa only [P.tilt_inverse hu, P.tilt_inverse hv] using huv

theorem continuousAt_inverse (P : Parameters) {u : ℝ} (hu : 0 < u) :
    ContinuousAt P.inverse u := by
  have hρ := P.inverse_mem_open hu
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    let x := (max 0 a + P.inverse u) / 2
    have hmax : max 0 a < P.inverse u := max_lt hρ.1 ha
    have hxlow : max 0 a < x := by dsimp [x]; linarith
    have hxhigh : x < P.inverse u := by dsimp [x]; linarith
    have hx : x ∈ Ico 0 P.gammaMinus :=
      ⟨(le_max_left 0 a).trans hxlow.le, hxhigh.trans hρ.2⟩
    have ht : P.tilt x < u := by
      rw [← P.tilt_inverse hu.le]
      exact P.tilt_strictMonoOn hx (P.inverse_mem hu.le) hxhigh
    filter_upwards [Ioi_mem_nhds ht] with v hv
    have htx := P.tilt_bijOn.mapsTo hx
    have hv' : 0 ≤ v := htx.trans (show P.tilt x < v from hv).le
    calc
      a < x := (le_max_right 0 a).trans_lt hxlow
      _ = P.inverse (P.tilt x) := (P.inverse_tilt hx).symm
      _ < P.inverse v := P.inverse_strictMonoOn htx hv' hv
  · intro b hb
    let x := (min b P.gammaMinus + P.inverse u) / 2
    have hmin : P.inverse u < min b P.gammaMinus := lt_min hb hρ.2
    have hxlow : P.inverse u < x := by dsimp [x]; linarith
    have hxhigh : x < min b P.gammaMinus := by dsimp [x]; linarith
    have hx : x ∈ Ico 0 P.gammaMinus :=
      ⟨(hρ.1.trans hxlow).le, hxhigh.trans_le (min_le_right _ _)⟩
    have ht : u < P.tilt x := by
      rw [← P.tilt_inverse hu.le]
      exact P.tilt_strictMonoOn (P.inverse_mem hu.le) hx hxlow
    filter_upwards [Ioo_mem_nhds hu ht] with v hv
    calc
      P.inverse v < P.inverse (P.tilt x) :=
        P.inverse_strictMonoOn hv.1.le (P.tilt_bijOn.mapsTo hx) hv.2
      _ = x := P.inverse_tilt hx
      _ < b := hxhigh.trans_le (min_le_left _ _)

theorem hasDerivAt_inverse (P : Parameters) {u : ℝ} (hu : 0 < u) :
    HasDerivAt P.inverse (P.kernel (P.inverse u))⁻¹ u := by
  have hρ := P.inverse_mem_open hu
  have hξ : P.inverse u ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hρ.1, hρ.2⟩
  apply (P.hasDerivAt_tilt hξ).of_local_left_inverse (P.continuousAt_inverse hu)
    (P.kernel_pos hξ).ne'
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact P.tilt_inverse (show 0 < v from hv).le

theorem exp_tilt_sub_one (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    Real.exp (P.tilt ξ) - 1 = P.c * sine P.regime ξ / (P.b * P.aAt ξ) := by
  unfold tilt
  rw [Real.exp_log (P.tiltArg_pos hξ)]
  unfold tiltArg
  field_simp [P.b_pos.ne', (P.aAt_pos hξ).ne']
  linear_combination P.ab_sub_ba ξ

/-- The multiplier of a bottom-row configuration that turns at column (j). -/
theorem row_shift_factor (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    (P.bAt ξ / P.b) ^ (j - 1) * (P.aAt ξ / P.a) ^ (N - j) =
      (P.b / P.bAt ξ) * (P.aAt ξ / P.a) ^ N * Real.exp (P.tilt ξ * j) := by
  let A := P.aAt ξ / P.a
  let B := P.bAt ξ / P.b
  have ha : A ≠ 0 := (div_pos (P.aAt_pos hξ) P.a_pos).ne'
  have hb : B ≠ 0 := (div_pos (P.bAt_pos hξ) P.b_pos).ne'
  have hExp : Real.exp (P.tilt ξ) = B / A := by
    unfold tilt
    rw [Real.exp_log (P.tiltArg_pos hξ)]
    unfold tiltArg A B
    field_simp [P.a_pos.ne', P.b_pos.ne', (P.aAt_pos hξ).ne']
  have hBinv : P.b / P.bAt ξ = B⁻¹ := by simp [B, inv_div]
  rw [hBinv, mul_comm (P.tilt ξ), Real.exp_nat_mul, hExp]
  change B ^ (j - 1) * A ^ (N - j) = B⁻¹ * A ^ N * (B / A) ^ j
  have hA : A ^ N = A ^ (N - j) * A ^ j := by rw [← pow_add, Nat.sub_add_cancel hjN]
  have hB : B ^ j = B ^ (j - 1) * B := by rw [← pow_succ, Nat.sub_add_cancel hj]
  rw [hA, div_pow B A j, hB]
  field_simp [ha, hb]

theorem complement_mem (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 P.gammaMinus) :
    P.gammaMinus - ξ ∈ Ioo 0 P.gammaMinus :=
  ⟨sub_pos.mpr hξ.2, sub_lt_self _ hξ.1⟩

/-- Complementing the spectral shift composes the tilt with the involution Λ. -/
theorem tilt_complement (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 P.gammaMinus) :
    P.tilt (P.gammaMinus - ξ) = rowFreeEnergy P.weights (P.tilt ξ) := by
  have hJ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  have hcom := P.complement_mem hξ
  have hK : P.gammaMinus - ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hcom.1, hcom.2⟩
  have hs : 0 < sine P.regime ξ :=
    sine_pos hξ.1 fun hr => by linarith [P.gammaSum_lt_pi hr, P.gammaPlus_pos, hξ.2]
  have ha : P.aAt (P.gammaMinus - ξ) = sine P.regime ξ := by simp [aAt]
  have hb : P.bAt (P.gammaMinus - ξ) =
      sine P.regime (P.gammaMinus + P.gammaPlus - ξ) := by
    unfold bAt
    congr 1
    ring
  apply Real.exp_injective
  rw [tilt, Real.exp_log (P.tiltArg_pos hK), rowFreeEnergy_eq_rowEnergy]
  change _ = Real.exp (rowEnergy ((P.c / P.b) ^ 2) (P.tilt ξ))
  rw [exp_rowEnergy (pow_pos (div_pos P.c_pos P.b_pos) 2) (P.tilt_pos hξ), P.exp_tilt_sub_one hJ]
  unfold tiltArg
  rw [ha, hb]
  change P.a * sine P.regime (P.gammaMinus + P.gammaPlus - ξ) / (P.b * sine P.regime ξ) =
    1 + (P.c / P.b) ^ 2 / (P.c * sine P.regime ξ / (P.b * P.aAt ξ))
  field_simp [P.b_pos.ne', P.c_pos.ne', hs.ne', (P.aAt_pos hJ).ne']
  linear_combination (P.bs_add_ca ξ).symm

/-- Equation (2.23), with the real-valued inverse coordinate. -/
theorem inverse_rowFreeEnergy (P : Parameters) {u : ℝ} (hu : 0 < u) :
    P.inverse (rowFreeEnergy P.weights u) = P.gammaMinus - P.inverse u := by
  have hξ := P.inverse_mem_open hu
  have ht := P.tilt_complement hξ
  rw [P.tilt_inverse hu.le] at ht
  rw [← ht]
  have hc := P.complement_mem hξ
  exact P.inverse_tilt ⟨hc.1.le, hc.2⟩

/-- Both spectral arguments in the kernel ratio in Lemma 3.11. -/
theorem kernel_complement (P : Parameters) (ξ : ℝ) :
    P.kernel (P.gammaMinus - ξ) = P.kernel (ξ - P.gammaPlus) := by
  unfold kernel aAt bAt
  rw [sub_sub_cancel,
    show P.gammaMinus - (ξ - P.gammaPlus) = P.gammaPlus + (P.gammaMinus - ξ) by ring,
    show P.gammaPlus + (ξ - P.gammaPlus) = ξ by ring]
  rw [mul_comm]

/-- The free-walk mean expressed in the spectral coordinates of Lemma 3.11. -/
theorem stepMean_tilt (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo 0 P.gammaMinus) :
    stepMean P.weights (P.tilt ξ) = P.kernel (P.gammaMinus - ξ) / P.kernel ξ := by
  have hc := P.complement_mem hξ
  have hξ' : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  have hc' : P.gammaMinus - ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hc.1, hc.2⟩
  have hEq : (fun z => P.tilt (P.gammaMinus - z)) =ᶠ[𝓝 ξ]
      (fun z => rowFreeEnergy P.weights (P.tilt z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hξ] with z hz
    exact P.tilt_complement hz
  have hLeft := (P.hasDerivAt_tilt hc').comp ξ ((hasDerivAt_id' ξ).const_sub P.gammaMinus)
  have hRight := (hasDerivAt_rowFreeEnergy P.weights (P.tilt_pos hξ)).comp ξ
    (P.hasDerivAt_tilt hξ')
  have h := hLeft.unique (hRight.congr_of_eventuallyEq hEq)
  apply (eq_div_iff (P.kernel_pos hξ').ne').2
  linarith

/-- The ratio used for the spectral weight factors in (2.25). -/
theorem aAt_div_bAt (P : Parameters) {ξ : ℝ} (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    P.aAt ξ / P.bAt ξ = (P.a / P.b) * Real.exp (-P.tilt ξ) := by
  rw [Real.exp_neg, tilt, Real.exp_log (P.tiltArg_pos hξ)]
  unfold tiltArg
  field_simp [P.a_pos.ne', P.b_pos.ne', (P.aAt_pos hξ).ne', (P.bAt_pos hξ).ne']

private theorem one_sub_straightRatio_mul (P : Parameters) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    1 - (P.b / P.a) * (P.aAt ξ / P.bAt ξ) =
      P.c * sine P.regime ξ / (P.a * P.bAt ξ) := by
  field_simp [P.a_pos.ne', (P.bAt_pos hξ).ne']
  linear_combination P.ab_sub_ba ξ

/-- The corner weight factor in the deletion argument, before specifying the two shifts. -/
theorem corner_prefactor (P : Parameters) {ξ ζ : ℝ}
    (hξ : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus)
    (hζ : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus) :
    P.c * P.aAt (ξ + ζ) / (P.bAt ξ * P.bAt ζ) =
      -((1 - (P.b / P.a) * (P.aAt ξ / P.bAt ξ)) *
          (1 - (P.b / P.a) * (P.aAt ζ / P.bAt ζ)) -
        (P.c / P.a) ^ 2 * (P.aAt ξ / P.bAt ξ) * (P.aAt ζ / P.bAt ζ)) / (P.c / P.a) := by
  have ha := P.a_pos.ne'
  have hbξ := (P.bAt_pos hξ).ne'
  have hbζ := (P.bAt_pos hζ).ne'
  rw [P.one_sub_straightRatio_mul hξ, P.one_sub_straightRatio_mul hζ]
  calc
    P.c * P.aAt (ξ + ζ) / (P.bAt ξ * P.bAt ζ) =
      -((P.c / P.a) ^ 2 * (sine P.regime ξ * sine P.regime ζ - P.aAt ξ * P.aAt ζ) /
        (P.bAt ξ * P.bAt ζ)) / (P.c / P.a) := by
      rw [P.sine_mul_sub_aa]
      field_simp [ha, hbξ, hbζ, P.c_pos.ne']
    _ = _ := by
      field_simp [ha, hbξ, hbζ, P.c_pos.ne']

private theorem exp_negative_relation (P : Parameters) {u : ℝ} (hu : 0 < u) :
    (P.c / P.b) ^ 2 * Real.exp (-u) * Real.exp (-rowFreeEnergy P.weights u) =
      (1 - Real.exp (-u)) * (1 - Real.exp (-rowFreeEnergy P.weights u)) := by
  have h := rowFreeEnergy_relation P.weights hu
  change _ = (P.c / P.b) ^ 2 at h
  rw [Real.exp_neg, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  linear_combination -h

/-- The scalar factor in (2.27), for the two spectral shifts specified in (2.24). -/
theorem probe_corner_prefactor (P : Parameters) {u k : ℝ}
    (hu : 0 < u) (huk : 0 < u + k) :
    let ξ := P.inverse (u + k)
    let ζ := P.gammaMinus - P.inverse u
    P.c * P.aAt (ξ + ζ) / (P.bAt ξ * P.bAt ζ) =
      -(1 - Real.exp (-rowFreeEnergy P.weights u)) * (1 - Real.exp (-k)) / (P.c / P.a) := by
  dsimp only
  let ξ := P.inverse (u + k)
  let ζ := P.gammaMinus - P.inverse u
  change P.c * P.aAt (ξ + ζ) / (P.bAt ξ * P.bAt ζ) = _
  have hξ := P.inverse_mem_open huk
  have hζ := P.complement_mem (P.inverse_mem_open hu)
  have hξ' : ξ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hξ.1, hξ.2⟩
  have hζ' : ζ ∈ Ioo (-P.gammaPlus) P.gammaMinus :=
    ⟨(neg_lt_zero.mpr P.gammaPlus_pos).trans hζ.1, hζ.2⟩
  have hξt : P.tilt ξ = u + k := P.tilt_inverse huk.le
  have hζt : P.tilt ζ = rowFreeEnergy P.weights u := by
    unfold ζ
    rw [P.tilt_complement (P.inverse_mem_open hu), P.tilt_inverse hu.le]
  rw [P.corner_prefactor hξ' hζ', P.aAt_div_bAt hξ', P.aAt_div_bAt hζ', hξt, hζt]
  have hscale (x : ℝ) : (P.b / P.a) * (P.a / P.b * x) = x := by
    field_simp [P.a_pos.ne', P.b_pos.ne']
  have hSquare (x y : ℝ) :
      (P.c / P.a) ^ 2 * (P.a / P.b * x) * (P.a / P.b * y) =
        (P.c / P.b) ^ 2 * x * y := by
    field_simp [P.a_pos.ne', P.b_pos.ne']
  rw [hscale, hscale, hSquare, neg_add_rev u k, Real.exp_add]
  have hRel := P.exp_negative_relation hu
  have hShiftRel :
      (P.c / P.b) ^ 2 * (Real.exp (-k) * Real.exp (-u)) * Real.exp (-rowFreeEnergy P.weights u) =
        (1 - Real.exp (-u)) * (1 - Real.exp (-rowFreeEnergy P.weights u)) * Real.exp (-k) := by
    linear_combination Real.exp (-k) * hRel
  rw [hShiftRel]
  ring

end Parameters

private theorem exists_ratio_split (W : Weights) (r : Regime) {g : ℝ}
    (hg : 0 < g) (hgπ : r = .disordered → g < Real.pi) :
    ∃ p ∈ Ioo 0 g, W.b * sine r p = W.a * sine r (g - p) := by
  let f := fun p => W.b * sine r p - W.a * sine r (g - p)
  have hS := sine_pos hg hgπ
  have h0 : f 0 < 0 := by
    simp only [f, sine_zero, mul_zero, sub_zero, zero_sub]
    exact neg_lt_zero.mpr (mul_pos W.a_pos hS)
  have hG : 0 < f g := by
    simpa only [f, sub_self, sine_zero, mul_zero, sub_zero] using mul_pos W.b_pos hS
  have hcont : ContinuousOn f (Icc 0 g) := by
    intro p _
    have h1 := (hasDerivAt_sine r p).const_mul W.b
    have h2 := ((hasDerivAt_sine r (g - p)).comp p ((hasDerivAt_id' p).const_sub g)).const_mul W.a
    exact (h1.fun_sub h2).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hz⟩ := intermediate_value_Icc hg.le hcont
    (show 0 ∈ Icc (f 0) (f g) from ⟨h0.le, hG.le⟩)
  have hp0 : 0 < p := lt_of_le_of_ne hp.1 (fun heq => h0.ne (heq ▸ hz))
  have hpG : p < g := lt_of_le_of_ne hp.2 (fun heq => hG.ne' (heq ▸ hz))
  exact ⟨p, ⟨hp0, hpG⟩, sub_eq_zero.mp hz⟩

private theorem sum_le_pi_of_sin_le {x g : ℝ}
    (hx : 0 < x) (hxg : x < g) (hgπ : g < Real.pi) (hs : Real.sin x ≤ Real.sin g) :
    g + x ≤ Real.pi := by
  have hDiff : 0 ≤ Real.sin g - Real.sin x := sub_nonneg.mpr hs
  rw [Real.sin_sub_sin] at hDiff
  have hsin : 0 < Real.sin ((g - x) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos ((g + x) / 2) := (mul_nonneg_iff_of_pos_left (by positivity)).1 hDiff
  by_contra! h
  have hn := Real.cos_lt_cos_of_nonneg_of_le_pi
    (x := Real.pi / 2) (y := (g + x) / 2) (by positivity) (by linarith) (by linarith)
  rw [Real.cos_pi_div_two] at hn
  exact (not_lt_of_ge hcos) hn

private theorem parameters_of_total (W : Weights) (hW : W.admissible)
    (r : Regime) {g : ℝ} (hg : 0 < g) (hgπ : r = .disordered → g < Real.pi)
    (hd : W.anisotropy = -cosine r g) :
    ∃ P : Parameters, P.regime = r ∧ P.gammaMinus + P.gammaPlus = g ∧
      ∃ t > 0, W.a = t * P.a ∧ W.b = t * P.b ∧ W.c = t * P.c := by
  obtain ⟨p, hp, hratio⟩ := exists_ratio_split W r hg hgπ
  have hq : 0 < g - p := sub_pos.mpr hp.2
  have hsP : 0 < sine r p := sine_pos hp.1 (fun hr => hp.2.trans (hgπ hr))
  have hsQ : 0 < sine r (g - p) :=
    sine_pos hq (fun hr => (sub_lt_self g hp.1).trans (hgπ hr))
  have hsG : 0 < sine r g := sine_pos hg hgπ
  let t := W.a / sine r p
  have ht : 0 < t := div_pos W.a_pos hsP
  have ha : W.a = t * sine r p := (div_mul_cancel₀ _ hsP.ne').symm
  have hb : W.b = t * sine r (g - p) := by
    unfold t
    field_simp [hsP.ne']
    exact hratio
  have hDelta := (div_eq_iff (mul_pos (mul_pos (by norm_num) W.a_pos) W.b_pos).ne').1 hd
  have hs := sine_anisotropy r p (g - p)
  rw [show p + (g - p) = g by ring] at hs
  rw [ha, hb] at hDelta
  have hSq : W.c ^ 2 = (t * sine r g) ^ 2 := by
    linear_combination t ^ 2 * hs - hDelta
  have hProduct : (W.c - t * sine r g) * (W.c + t * sine r g) = 0 := by
    linear_combination hSq
  have hc : W.c = t * sine r g :=
    sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_right
      (add_pos W.c_pos (mul_pos ht hsG)).ne')
  have hRange : r = .disordered → p + (g - p) + max p (g - p) ≤ Real.pi := by
    intro hr
    have hpLe : sine r p ≤ sine r g := by
      apply (mul_le_mul_iff_right₀ ht).1
      rw [← ha, ← hc]
      exact hW.1
    have hqLe : sine r (g - p) ≤ sine r g := by
      apply (mul_le_mul_iff_right₀ ht).1
      rw [← hb, ← hc]
      exact hW.2
    rw [hr] at hpLe hqLe
    have hpBound := sum_le_pi_of_sin_le hp.1 hp.2 (hgπ hr) hpLe
    have hqBound := sum_le_pi_of_sin_le hq (sub_lt_self g hp.1) (hgπ hr) hqLe
    rw [show p + (g - p) = g by ring]
    rcases le_total p (g - p) with h | h
    · simpa only [max_eq_right h] using hqBound
    · simpa only [max_eq_left h] using hpBound
  let P : Parameters := ⟨r, p, g - p, hp.1, hq, hRange⟩
  have hsum : P.gammaMinus + P.gammaPlus = g := by dsimp [P]; ring
  refine ⟨P, rfl, hsum, t, ht, ?_, ?_, ?_⟩
  · simpa only [Parameters.a, Parameters.aAt, P, sub_zero] using ha
  · simpa only [Parameters.b, Parameters.bAt, P, add_zero] using hb
  · simpa only [Parameters.c, hsum] using hc

private theorem exists_antiferroelectric_total {d : ℝ} (hd : d < -1) :
    ∃ g > 0, Real.cosh g = -d := by
  have hTarget : 1 < -d := by linarith
  have hUpper : -d ≤ Real.cosh (-2 * d) := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp (-2 * d), Real.exp_pos (-(-2 * d))]
  have hBound : 0 ≤ -2 * d := by linarith
  obtain ⟨g, hg, hcosh⟩ := intermediate_value_Icc hBound Real.continuous_cosh.continuousOn
    (show -d ∈ Icc (Real.cosh 0) (Real.cosh (-2 * d)) from
      ⟨by simpa using hTarget.le, hUpper⟩)
  refine ⟨g, lt_of_le_of_ne hg.1 ?_, hcosh⟩
  intro hzero
  rw [← hzero, Real.cosh_zero] at hcosh
  linarith

/-- Every admissible positive weight triple admits one of the three spectral forms of (2.15),
up to a positive common factor. -/
theorem exists_parameters (W : Weights) (hW : W.admissible) :
    ∃ P : Parameters, ∃ t > 0, W.a = t * P.a ∧ W.b = t * P.b ∧ W.c = t * P.c := by
  have hd : ∃ (r : Regime) (g : ℝ), 0 < g ∧
      (r = .disordered → g < Real.pi) ∧ W.anisotropy = -cosine r g := by
    rcases lt_trichotomy W.anisotropy (-1) with hAF | hC | hD
    · obtain ⟨g, hg, heq⟩ := exists_antiferroelectric_total hAF
      refine ⟨.antiferroelectric, g, hg, ?_, ?_⟩
      · intro hr
        cases hr
      · change _ = -Real.cosh g
        rw [heq, neg_neg]
    · refine ⟨.critical, 1, zero_lt_one, ?_, hC⟩
      intro hr
      cases hr
    · let g := Real.arccos (-W.anisotropy)
      have hLo : -1 < -W.anisotropy := by linarith [W.anisotropy_le_half hW]
      have hHi : -W.anisotropy < 1 := by linarith
      have hg : 0 < g := Real.arccos_pos.mpr hHi
      have hgπ : g < Real.pi := by
        have hlt := Real.arccos_lt_arccos (x := -1) le_rfl hLo hHi.le
        simpa only [Real.arccos_neg_one] using hlt
      refine ⟨.disordered, g, hg, fun _ => hgπ, ?_⟩
      change _ = -Real.cos (Real.arccos (-W.anisotropy))
      rw [Real.cos_arccos hLo.le hHi.le, neg_neg]
  obtain ⟨r, g, hg, hgπ, heq⟩ := hd
  obtain ⟨P, _, _, ht⟩ := parameters_of_total W hW r hg hgπ heq
  exact ⟨P, ht⟩

end

end SixVertexJams.Spectral
