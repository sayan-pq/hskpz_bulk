import SixVertexJams.ArcticGraph
import SixVertexJams.BoundaryAnalyticExtension
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Uniform remainders for the arctic phase

The expansions in (3.22) use a common Taylor bound on a compact neighborhood
of the allowed tilts. The fourth-order term cancels in the symmetric phase.
-/

namespace SixVertexJams

open Set Filter
open scoped Topology

noncomputable section

theorem analyticAt_rowEnergy {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    AnalyticAt ℝ (rowEnergy q) u := by
  have hExp : AnalyticAt ℝ Real.exp u := analyticAt_rexp
  have hd : 0 < Real.exp u - 1 := by
    simpa only [Real.exp_zero, sub_pos] using Real.exp_lt_exp.mpr hu
  have harg : AnalyticAt ℝ (fun z => 1 + q / (Real.exp z - 1)) u :=
    analyticAt_const.add (analyticAt_const.div (hExp.sub analyticAt_const) hd.ne')
  exact harg.log (by linarith [div_pos hq hd])

theorem continuousOn_iteratedDeriv_on_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (n : ℕ) (hf : ∀ z ∈ Icc a b, ContDiffAt ℝ n f z) :
    ContinuousOn (iteratedDeriv n f) (Icc a b) := by
  have hS : ContDiffOn ℝ n f (Icc a b) := fun z hz => (hf z hz).contDiffWithinAt
  exact (hS.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).congr
    fun z hz => (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (hf z hz) hz).symm

/-- A Taylor remainder bound on a closed interval, with an arbitrary center
and a signed displacement contained in the interval. -/
theorem abs_taylor_remainder_Icc {f : ℝ → ℝ} {a b u w M : ℝ} {n : ℕ}
    (hab : a < b) (hu : u ∈ Icc a b) (hw : w ∈ Icc a b)
    (hf : ∀ z ∈ Icc a b, ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f z)
    (hM : ∀ z ∈ Icc a b, |iteratedDeriv (n + 1) f z| ≤ M) :
    |f w - ∑ i ∈ Finset.range (n + 1),
        ((Nat.factorial i : ℝ)⁻¹ * (w - u) ^ i) * iteratedDeriv i f u| ≤ M * |w - u| ^ (n + 1) := by
  let s := Icc a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hS : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f s :=
    fun z hz => (hf z hz).contDiffWithinAt
  have hsubset : uIcc w u ⊆ s := uIcc_subset_Icc hw hu
  have hfun (z : ℝ) (hz : z ∈ uIcc w u) :
      HasDerivWithinAt (fun t => taylorWithinEval f n s t w)
        (((Nat.factorial n : ℝ)⁻¹ * (w - z) ^ n) • iteratedDerivWithin (n + 1) f s z) (uIcc w u) z :=
    (hasDerivWithinAt_taylorWithinEval_at_Icc w hab (hsubset hz) hS.of_succ
      (hS.differentiableOn_iteratedDerivWithin (mod_cast n.lt_succ_self) hs)).mono hsubset
  have hnorm (z : ℝ) (hz : z ∈ uIcc w u) :
      ‖(((Nat.factorial n : ℝ)⁻¹ * (w - z) ^ n) • iteratedDerivWithin (n + 1) f s z : ℝ)‖ ≤
        M * |w - u| ^ n := by
    have hHF : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f z := by
      simpa only [Nat.cast_add, Nat.cast_one] using hf z (hsubset hz)
    have hfac : 1 ≤ (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hinv : (Nat.factorial n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfac
    have hdist : |w - z| ≤ |w - u| := by
      simpa only [abs_sub_comm w] using abs_sub_left_of_mem_uIcc hz
    rw [iteratedDerivWithin_eq_iteratedDeriv hs hHF (hsubset hz),
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_nonneg (by positivity : 0 ≤ (Nat.factorial n : ℝ)),
      abs_pow]
    calc
      (Nat.factorial n : ℝ)⁻¹ * |w - z| ^ n * |iteratedDeriv (n + 1) f z|
          ≤ 1 * |w - u| ^ n * M := by gcongr; exact hM z (hsubset hz)
      _ = M * |w - u| ^ n := by ring
  have hlin := (convex_uIcc (𝕜 := ℝ) w u).norm_image_sub_le_of_norm_hasDerivWithin_le
    hfun hnorm (left_mem_uIcc : w ∈ uIcc w u) (right_mem_uIcc : u ∈ uIcc w u)
  rw [taylorWithinEval_self, norm_sub_rev, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm u,
    mul_assoc, ← pow_succ] at hlin
  rw [taylor_within_apply] at hlin
  convert hlin using 2
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_eq_mul, iteratedDerivWithin_eq_iteratedDeriv hs _ hu]
  exact (hf u hu).of_le (by exact_mod_cast Nat.le_of_lt (Finset.mem_range.mp hi))

private theorem phase_contDiffAt {q x y u : ℝ} {F : ℝ → ℝ} {n : WithTop ℕ∞}
    (hq : 0 < q) (hu : 0 < u) (hF : ContDiffAt ℝ n F u) :
    ContDiffAt ℝ n (phase q F x y) u :=
  (hF.sub (contDiffAt_const.mul contDiffAt_id)).sub
    (contDiffAt_const.mul (analyticAt_rowEnergy hq hu).contDiffAt)

private theorem iteratedDeriv_phase_of_two_le {q x y u : ℝ} {F : ℝ → ℝ} {n : ℕ}
    (hq : 0 < q) (hu : 0 < u) (hF : ContDiffAt ℝ n F u) (hn : 2 ≤ n) :
    iteratedDeriv n (phase q F x y) u =
      iteratedDeriv n F u - y * iteratedDeriv n (rowEnergy q) u := by
  have hL : ContDiffAt ℝ n (fun z : ℝ => x * z) u := contDiffAt_const.mul contDiffAt_id
  have hE : ContDiffAt ℝ n (rowEnergy q) u := (analyticAt_rowEnergy hq hu).contDiffAt
  change iteratedDeriv n ((F - (fun z : ℝ => x * z)) - (fun z => y * rowEnergy q z)) u = _
  have hFL : ContDiffAt ℝ n (F - (fun z : ℝ => x * z)) u := hF.sub hL
  rw [iteratedDeriv_sub hFL (contDiffAt_const.mul hE), iteratedDeriv_sub hF hL,
    iteratedDeriv_const_mul y hE]
  have hlin : iteratedDeriv n (fun z : ℝ => x * z) u =
      x * iteratedDeriv n (id : ℝ → ℝ) u :=
    iteratedDeriv_const_mul x contDiffAt_id
  rw [hlin]
  have hId : iteratedDeriv n (id : ℝ → ℝ) u = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 2 + m = (m + 1) + 1 by omega, iteratedDeriv_succ']
    have hd : deriv (id : ℝ → ℝ) = fun _ => 1 := funext fun z => (hasDerivAt_id z).deriv
    have hzero (i : ℕ) : iteratedDeriv i (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
      induction i with
      | zero => simp
      | succ i ih => rw [iteratedDeriv_succ, ih]; simp
    rw [hd, iteratedDeriv_succ']
    simpa using congrFun (hzero m) u
  change iteratedDeriv n F u - x * iteratedDeriv n id u - _ = _
  simp [hId]

/-- The fixed-envelope phase has zero first and second derivatives, and its
third derivative is the product of row variance and height derivative. -/
theorem iteratedDeriv_phase_at_arcticPoint {q u dy : ℝ} {F F₁ F₂ : ℝ → ℝ}
    (hq : 0 < q) (hu : 0 < u)
    (hF : ∀ w > 0, HasDerivAt F (F₁ w) w)
    (hF₁ : ∀ w > 0, HasDerivAt F₁ (F₂ w) w)
    (hy : HasDerivAt (arcticHeight q F₂) dy u) :
    let P := phase q F (arcticAbscissa q F₁ F₂ u) (arcticHeight q F₂ u)
    iteratedDeriv 1 P u = 0 ∧ iteratedDeriv 2 P u = 0 ∧
      iteratedDeriv 3 P u = rowVariance q u * dy := by
  let x := arcticAbscissa q F₁ F₂ u
  let y := arcticHeight q F₂ u
  let P := phase q F x y
  let d := fun w => tangentLine q F₁ y w - x
  let d₂ := fun w => rowVariance q w * (arcticHeight q F₂ w - y)
  have h₀ (w : ℝ) (hw : 0 < w) : HasDerivAt P (d w) w :=
    hasDerivAt_phase hq hw (hF w hw)
  have h₁ (w : ℝ) (hw : 0 < w) : HasDerivAt d (d₂ w) w :=
    phase_second_at_arctic_point hq hw (hF₁ w hw)
  have hd : EqOn (deriv P) d (Ioi 0) := fun w hw => (h₀ w hw).deriv
  have hdd : EqOn (iteratedDeriv 2 P) d₂ (Ioi 0) := by
    intro w hw
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv P =ᶠ[𝓝 w] d := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hw) hd
    exact ((h₁ w hw).congr_of_eventuallyEq heq).deriv
  have hdd₀ : iteratedDeriv 2 P u = d₂ u := hdd hu
  have hdd₁ : iteratedDeriv 2 P =ᶠ[𝓝 u] d₂ := Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) hdd
  change iteratedDeriv 1 P u = 0 ∧ iteratedDeriv 2 P u = 0 ∧
    iteratedDeriv 3 P u = rowVariance q u * dy
  refine ⟨?_, by simpa [d₂, y] using hdd₀, ?_⟩
  · rw [iteratedDeriv_one, hd hu]
    simp [d, x, y, arcticAbscissa]
  · rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ]
    exact ((phase_third_at_arctic_point hq hu hy).congr_of_eventuallyEq hdd₁).deriv

private theorem exists_phase_derivative_bound {q a b : ℝ} {F F₂ : ℝ → ℝ} {n : ℕ}
    (hq : 0 < q) (ha : 0 < a) (hab : a < b) (hn : 2 ≤ n)
    (hF : ∀ w > 0, AnalyticAt ℝ F w)
    (hy : ContinuousOn (arcticHeight q F₂) (Ioi 0)) :
    ∃ M > 0, ∀ (u w : ℝ), u ∈ Icc a b → w ∈ Icc a b →
      ∀ x : ℝ, |iteratedDeriv n (phase q F x (arcticHeight q F₂ u)) w| ≤ M := by
  have hp (w : ℝ) (hw : w ∈ Icc a b) : 0 < w := ha.trans_le hw.1
  have hFₙ (w : ℝ) (hw : w ∈ Icc a b) : ContDiffAt ℝ n F w := (hF w (hp w hw)).contDiffAt
  have hEₙ (w : ℝ) (hw : w ∈ Icc a b) : ContDiffAt ℝ n (rowEnergy q) w :=
    (analyticAt_rowEnergy hq (hp w hw)).contDiffAt
  obtain ⟨MF, hMF⟩ := isCompact_Icc.bddAbove_image
    (continuousOn_iteratedDeriv_on_Icc hab n hFₙ).abs
  obtain ⟨ME, hME⟩ := isCompact_Icc.bddAbove_image
    (continuousOn_iteratedDeriv_on_Icc hab n hEₙ).abs
  obtain ⟨MY, hMY⟩ := isCompact_Icc.bddAbove_image (hy.mono hp).abs
  have hbound : 0 ≤ MF ∧ 0 ≤ ME ∧ 0 ≤ MY := by
    have haa : a ∈ Icc a b := left_mem_Icc.mpr hab.le
    exact ⟨(abs_nonneg _).trans (hMF (mem_image_of_mem _ haa)),
      (abs_nonneg _).trans (hME (mem_image_of_mem _ haa)),
      (abs_nonneg _).trans (hMY (mem_image_of_mem _ haa))⟩
  obtain ⟨hMF₀, hME₀, hMY₀⟩ := hbound
  refine ⟨MF + MY * ME + 1, by positivity, fun u w hu hw x => ?_⟩
  rw [iteratedDeriv_phase_of_two_le hq (hp w hw) (hFₙ w hw) hn]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hprod : |arcticHeight q F₂ u| * |iteratedDeriv n (rowEnergy q) w| ≤ MY * ME :=
    mul_le_mul (hMY (mem_image_of_mem _ hu)) (hME (mem_image_of_mem _ hw))
      (abs_nonneg _) hMY₀
  linarith [hMF (mem_image_of_mem (fun t => |iteratedDeriv n F t|) hw)]

/-- The cubic scale of (1.11), given the local derivative of arctic height. -/
def arcticCubicScale (q u dy : ℝ) : ℝ :=
  (rowVariance q u * dy / 2) ^ ((3 : ℝ)⁻¹)

theorem arcticCubicScale_cube {q u dy : ℝ}
    (hq : 0 < q) (hu : 0 < u) (hdy : 0 ≤ dy) :
    arcticCubicScale q u dy ^ 3 = rowVariance q u * dy / 2 := by
  have hbase : 0 ≤ rowVariance q u * dy / 2 :=
    div_nonneg (mul_nonneg (rowVariance_pos hq hu).le hdy) (by norm_num)
  exact Real.rpow_inv_natCast_pow hbase (n := 3) (by decide)

/-- The cubic and symmetric fifth-order remainder bounds of (3.22), uniformly
over a closed interval of positive row tilts. -/
theorem centeredPhase_uniform_expansion {q a b : ℝ} {F F₁ F₂ dy : ℝ → ℝ}
    (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b)
    (hA : ∀ w > 0, AnalyticAt ℝ F w)
    (hF : ∀ w > 0, HasDerivAt F (F₁ w) w)
    (hF₁ : ∀ w > 0, HasDerivAt F₁ (F₂ w) w)
    (hY : ∀ w > 0, HasDerivAt (arcticHeight q F₂) (dy w) w)
    (hdy : ∀ w > 0, 0 ≤ dy w) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ u ∈ Icc a b, ∀ k : ℝ, |k| ≤ δ →
        let P := phase q F (arcticAbscissa q F₁ F₂ u) (arcticHeight q F₂ u)
        let χ := arcticCubicScale q u (dy u)
        |centeredPhase q F F₁ F₂ u k - χ ^ 3 * k ^ 3 / 3| ≤ C * |k| ^ 4 ∧
          |P (u + k) - P (u - k) - 2 * χ ^ 3 * k ^ 3 / 3| ≤ C * |k| ^ 5 := by
  let δ : ℝ := min (a / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have ha' : 0 < a / 2 := by positivity
  have hab' : a / 2 < b + 1 := by linarith
  have hYc : ContinuousOn (arcticHeight q F₂) (Ioi 0) :=
    fun w hw => (hY w hw).continuousAt.continuousWithinAt
  obtain ⟨M₄, hM₄, hb₄⟩ := exists_phase_derivative_bound hq ha' hab' (n := 4) (by decide) hA hYc
  obtain ⟨M₅, hM₅, hb₅⟩ := exists_phase_derivative_bound hq ha' hab' (n := 5) (by decide) hA hYc
  refine ⟨max M₄ (2 * M₅), δ, hM₄.trans_le (le_max_left _ _), hδ, ?_⟩
  intro u hu k hk
  let P := phase q F (arcticAbscissa q F₁ F₂ u) (arcticHeight q F₂ u)
  let χ := arcticCubicScale q u (dy u)
  have hup : 0 < u := ha.trans_le hu.1
  have hu' : u ∈ Icc (a / 2) (b + 1) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hk' : |k| ≤ a / 2 ∧ |k| ≤ 1 := le_min_iff.mp hk
  have hplus : u + k ∈ Icc (a / 2) (b + 1) := by
    have hlo := (abs_le.mp hk'.1).1
    have hhi := (abs_le.mp hk'.2).2
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hminus : u - k ∈ Icc (a / 2) (b + 1) := by
    have hhi := (abs_le.mp hk'.1).2
    have hlo := (abs_le.mp hk'.2).1
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hc (n : WithTop ℕ∞) (w : ℝ) (hw : w ∈ Icc (a / 2) (b + 1)) :
      ContDiffAt ℝ n P w :=
    phase_contDiffAt hq (ha'.trans_le hw.1) (hA w (ha'.trans_le hw.1)).contDiffAt
  obtain ⟨h₁, h₂, h₃⟩ := iteratedDeriv_phase_at_arcticPoint hq hup hF hF₁ (hY u hup)
  change iteratedDeriv 1 P u = 0 at h₁
  change iteratedDeriv 2 P u = 0 at h₂
  change iteratedDeriv 3 P u = rowVariance q u * dy u at h₃
  have hχ : rowVariance q u * dy u = 2 * χ ^ 3 := by
    rw [show χ ^ 3 = rowVariance q u * dy u / 2 from arcticCubicScale_cube hq hup (hdy u hup)]
    ring
  rw [hχ] at h₃
  change |P (u + k) - P u - χ ^ 3 * k ^ 3 / 3| ≤ max M₄ (2 * M₅) * |k| ^ 4 ∧
    |P (u + k) - P (u - k) - 2 * χ ^ 3 * k ^ 3 / 3| ≤ max M₄ (2 * M₅) * |k| ^ 5
  constructor
  · have h := abs_taylor_remainder_Icc (n := 3) hab' hu' hplus (hc _) (fun w hw => hb₄ u w hu' hw _)
    rw [show u + k - u = k by ring] at h
    norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_zero, h₁, h₂, h₃] at h
    refine (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left M₄ (2 * M₅)) (by positivity)))
    convert h using 2
    ring
  · let T := fun z : ℝ => P u + χ ^ 3 * z ^ 3 / 3 + iteratedDeriv 4 P u * z ^ 4 / 24
    have herr (z : ℝ) (hz : u + z ∈ Icc (a / 2) (b + 1)) :
        |P (u + z) - T z| ≤ M₅ * |z| ^ 5 := by
      have h := abs_taylor_remainder_Icc (n := 4) hab' hu' hz (hc _) (fun w hw => hb₅ u w hu' hw _)
      rw [show u + z - u = z by ring] at h
      norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_zero, h₁, h₂, h₃] at h
      convert h using 2
      dsimp [T]
      ring
    have hpos := herr k hplus
    have hneg := herr (-k) (by rwa [← sub_eq_add_neg])
    rw [← sub_eq_add_neg, abs_neg] at hneg
    calc
      _ = |(P (u + k) - T k) - (P (u - k) - T (-k))| := by congr 1; dsimp [T]; ring
      _ ≤ |P (u + k) - T k| + |P (u - k) - T (-k)| := abs_sub _ _
      _ ≤ M₅ * |k| ^ 5 + M₅ * |k| ^ 5 := add_le_add hpos hneg
      _ = (2 * M₅) * |k| ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end

end SixVertexJams

namespace SixVertexJams.Spectral

open Set Filter BoundaryTransform
open scoped Topology Interval

noncomputable section

/-- The boundary free energy on the positive half-line in the three regimes. -/
def arcticBoundaryFreeEnergy (P : Parameters) : ℝ → ℝ :=
  if P.regime = .antiferroelectric then boundaryFreeEnergyCandidate P (afHReal P)
  else boundaryFreeEnergyCandidate P (continuousHReal P)

theorem analyticAt_arcticBoundaryFreeEnergy (P : Parameters) {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (arcticBoundaryFreeEnergy P) u := by
  by_cases hr : P.regime = .antiferroelectric
  · obtain ⟨F, _, hF, hA⟩ := af_boundaryFreeEnergy_analytic_extension P
    refine (hA u hu.le).congr ?_
    filter_upwards [Ioi_mem_nhds hu] with w hw
    simpa only [arcticBoundaryFreeEnergy, if_pos hr] using hF hw
  · obtain ⟨F, _, hF, hA⟩ := continuous_boundaryFreeEnergy_analytic_extension P
    refine (hA u hu.le).congr ?_
    filter_upwards [Ioi_mem_nhds hu] with w hw
    simpa only [arcticBoundaryFreeEnergy, if_neg hr] using hF hw

theorem hasDerivAt_arcticBoundaryFreeEnergy (P : Parameters) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (arcticBoundaryFreeEnergy P) (secantMeanAtTilt P u) u := by
  by_cases hr : P.regime = .antiferroelectric
  · simpa only [arcticBoundaryFreeEnergy, if_pos hr] using hasDerivAt_af_boundaryFreeEnergy P hr hu
  · simpa only [arcticBoundaryFreeEnergy, if_neg hr] using hasDerivAt_continuous_boundaryFreeEnergy P hr hu

/-- The phase with its envelope point fixed by the tilt `u`. -/
def arcticPhase (P : Parameters) (u : ℝ) : ℝ → ℝ :=
  phase ((P.weights.c / P.weights.b) ^ 2) (arcticBoundaryFreeEnergy P)
    (curveAbscissaAtTilt P u) (curveHeightAtTilt P u)

/-- The increment of the phase with its value at the envelope subtracted. -/
def arcticPhaseIncrement (P : Parameters) (u k : ℝ) : ℝ :=
  arcticPhase P u (u + k) - arcticPhase P u u

/-- The vertical fluctuation scale at the specified point of the arctic curve. -/
def arcticPhaseScale (P : Parameters) (u : ℝ) : ℝ :=
  arcticCubicScale ((P.weights.c / P.weights.b) ^ 2) u (deriv (curveHeightAtTilt P) u)

theorem arcticPhaseIncrement_eq_centeredPhase (P : Parameters) {u : ℝ} (hu : 0 < u) (k : ℝ) :
    arcticPhaseIncrement P u k =
      centeredPhase ((P.weights.c / P.weights.b) ^ 2) (arcticBoundaryFreeEnergy P)
        (secantMeanAtTilt P) (secantMeanDerivativeAtTilt P) u k := by
  rw [arcticPhaseIncrement, arcticPhase, curveAbscissaAtTilt_eq_arcticAbscissa P hu,
    curveHeightAtTilt_eq_arcticHeight P hu]
  rfl

private theorem hasDerivAt_envelope_height (P : Parameters) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (arcticHeight ((P.weights.c / P.weights.b) ^ 2) (secantMeanDerivativeAtTilt P))
      (deriv (curveHeightAtTilt P) u) u := by
  obtain ⟨d, _, hY, _⟩ := curveAtTilt_derivatives P hu
  rw [hY.deriv]
  apply hY.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with t ht
  exact (curveHeightAtTilt_eq_arcticHeight P ht).symm

/-- The integral formula and sign assertion of Proposition 3.13 for the model. -/
theorem arcticPhaseIncrement_integral_and_sign (P : Parameters) {u k : ℝ}
    (hu : 0 < u) (huk : 0 < u + k) :
    arcticPhaseIncrement P u k =
      (∫ z in (0 : ℝ)..k, (k - z) * rowVariance ((P.weights.c / P.weights.b) ^ 2) (u + z) *
        (curveHeightAtTilt P (u + z) - curveHeightAtTilt P u)) ∧
      (0 < k → 0 < arcticPhaseIncrement P u k) ∧
      (k < 0 → arcticPhaseIncrement P u k < 0) := by
  let q := (P.weights.c / P.weights.b) ^ (2 : ℕ)
  have hq : 0 < q := pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  let Y := arcticHeight q (secantMeanDerivativeAtTilt P)
  have hY (t : ℝ) (ht : 0 < t) : Y t = curveHeightAtTilt P t :=
    (curveHeightAtTilt_eq_arcticHeight P ht).symm
  have hYc : ContinuousOn Y (Ioi 0) :=
    fun t ht => (hasDerivAt_envelope_height P ht).continuousAt.continuousWithinAt
  have hYm : StrictMonoOn Y (Ioi 0) := by
    intro s hs t ht hst
    rw [hY s hs, hY t ht]
    exact curveHeightAtTilt_strictMonoOn P hs ht hst
  rw [arcticPhaseIncrement_eq_centeredPhase P hu]
  refine ⟨?_, centeredPhase_sign hq hu huk
    (fun _ h => hasDerivAt_arcticBoundaryFreeEnergy P h)
    (fun _ h => hasDerivAt_secantMeanAtTilt P h) hYm⟩
  rw [centeredPhase_integral hq hu huk (fun _ h => hasDerivAt_arcticBoundaryFreeEnergy P h)
    (fun _ h => hasDerivAt_secantMeanAtTilt P h) hYc]
  apply intervalIntegral.integral_congr
  intro z hz
  have hz' : 0 < u + z := by
    rcases mem_uIcc.mp hz with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  change (k - z) * rowVariance q (u + z) * (Y (u + z) - Y u) =
    (k - z) * rowVariance q (u + z) * (curveHeightAtTilt P (u + z) - curveHeightAtTilt P u)
  rw [hY (u + z) hz', hY u hu]

/-- The two uniform expansions (3.22) of Proposition 3.13 in all regimes. -/
theorem arcticPhase_uniform_expansion (P : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ u ∈ Icc a b, ∀ k : ℝ, |k| ≤ δ →
        |arcticPhaseIncrement P u k - arcticPhaseScale P u ^ 3 * k ^ 3 / 3| ≤ C * |k| ^ 4 ∧
          |arcticPhase P u (u + k) - arcticPhase P u (u - k) -
            2 * arcticPhaseScale P u ^ 3 * k ^ 3 / 3| ≤ C * |k| ^ 5 := by
  have hq : 0 < (P.weights.c / P.weights.b) ^ (2 : ℕ) :=
    pow_pos (div_pos P.weights.c_pos P.weights.b_pos) _
  obtain ⟨C, δ, hC, hδ, h⟩ := centeredPhase_uniform_expansion hq ha hab
    (fun _ ht => analyticAt_arcticBoundaryFreeEnergy P ht)
    (fun _ ht => hasDerivAt_arcticBoundaryFreeEnergy P ht)
    (fun _ ht => hasDerivAt_secantMeanAtTilt P ht)
    (fun _ ht => hasDerivAt_envelope_height P ht)
    (fun _ ht => (deriv_curveHeightAtTilt_pos P ht).le)
  refine ⟨C, δ, hC, hδ, fun u hu k hk => ?_⟩
  have hup := ha.trans_le hu.1
  rw [arcticPhaseIncrement_eq_centeredPhase P hup, arcticPhase,
    curveAbscissaAtTilt_eq_arcticAbscissa P hup, curveHeightAtTilt_eq_arcticHeight P hup]
  exact h u hu k hk

end

end SixVertexJams.Spectral
