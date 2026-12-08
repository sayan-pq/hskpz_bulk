import SixVertexJams.DisorderedMeasure
import SixVertexJams.ProjectionComparison

/-!
# Exact reference densities

Equations (3.1)–(3.2) and the pointwise estimates of Lemma 3.1 in all three
regimes. The disordered hyperbolic quotients are filled at the removable
point zero.
-/

open MeasureTheory

namespace SixVertexJams.Spectral.Reference

noncomputable section

def gamma (P : Parameters) : ℝ :=
  (P.gammaMinus + P.gammaPlus) / 2

def alpha (P : Parameters) : ℝ :=
  (P.gammaPlus - P.gammaMinus) / 2

/-- The density in (3.1), with respect to the paper's common base measure. -/
def referenceDensity (P : Parameters) (x : ℝ) : ℝ :=
  Real.exp (alpha P * x) / (2 * Real.cosh (gamma P * x))

/-- The density in (2.29), with its positive removable value at zero. -/
def density (P : Parameters) (x : ℝ) : ℝ :=
  if P.regime = .disordered then
    if x = 0 then (Real.pi / 2 - gamma P) / (Real.pi / 2)
    else disorderedTiltedDensity P 0 x
  else tiltedDensity P 0 x

/-- The correction in (3.2), with its removable value at zero. -/
def correction (P : Parameters) (x : ℝ) : ℝ :=
  if P.regime = .disordered then
    if x = 0 then (Real.pi / 2 - 2 * gamma P) / (Real.pi / 2)
    else Real.sinh ((Real.pi / 2 - 2 * gamma P) * x) / Real.sinh ((Real.pi / 2) * x)
  else Real.exp (-2 * gamma P * |x|)

/-- Exponent controlling the relative discrepancy between the densities. -/
def decayRate (P : Parameters) : ℝ :=
  if P.regime = .disordered then min (2 * gamma P) (Real.pi - 2 * gamma P)
  else 2 * gamma P

theorem gamma_pos (P : Parameters) : 0 < gamma P := by
  dsimp [gamma]
  linarith [P.gammaMinus_pos, P.gammaPlus_pos]

theorem abs_alpha_lt_gamma (P : Parameters) : |alpha P| < gamma P := by
  rw [abs_lt]
  dsimp [gamma, alpha]
  constructor <;> linarith [P.gammaMinus_pos, P.gammaPlus_pos]

theorem disordered_range (P : Parameters) (h : P.regime = .disordered) :
    3 * gamma P + |alpha P| ≤ Real.pi := by
  rcases le_total P.gammaMinus P.gammaPlus with hle | hle
  · rw [abs_of_nonneg (show 0 ≤ alpha P by dsimp [alpha]; linarith)]
    have hr := P.disordered_range h
    rw [max_eq_right hle] at hr
    dsimp [alpha, gamma]
    linarith
  · rw [abs_of_nonpos (show alpha P ≤ 0 by dsimp [alpha]; linarith)]
    have hr := P.disordered_range h
    rw [max_eq_left hle] at hr
    dsimp [alpha, gamma]
    linarith

theorem gamma_add_abs_alpha_le_decayRate (P : Parameters) :
    gamma P + |alpha P| ≤ decayRate P := by
  have hα := abs_alpha_lt_gamma P
  by_cases h : P.regime = .disordered
  · rw [decayRate, if_pos h, le_min_iff]
    constructor <;> linarith [disordered_range P h]
  · rw [decayRate, if_neg h]
    linarith

theorem referenceDensity_pos (P : Parameters) (x : ℝ) : 0 < referenceDensity P x :=
  div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.cosh_pos _))

theorem density_eq_disorderedTiltedDensity_ae (P : Parameters) (h : P.regime = .disordered) :
    density P =ᵐ[(volume : Measure ℝ)] disorderedTiltedDensity P 0 := by
  have hZero : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hZero] with x hx
  simp [density, h, hx]

theorem density_eq_tiltedDensity (P : Parameters) (h : P.regime ≠ .disordered) :
    density P = tiltedDensity P 0 := by
  funext x
  simp [density, h]

theorem measurable_referenceDensity (P : Parameters) : Measurable (referenceDensity P) := by
  unfold referenceDensity
  fun_prop

theorem measurable_density (P : Parameters) : Measurable (density P) := by
  unfold density
  split_ifs with h
  · change Measurable (({0} : Set ℝ).piecewise
      (fun _ => (Real.pi / 2 - gamma P) / (Real.pi / 2)) (disorderedTiltedDensity P 0))
    refine Measurable.piecewise (measurableSet_singleton _) measurable_const ?_
    unfold disorderedTiltedDensity
    fun_prop
  · unfold tiltedDensity
    fun_prop

private theorem density_eq_correction_mul (P : Parameters) (x : ℝ) :
    density P x = (1 + correction P x) * referenceDensity P x := by
  by_cases h : P.regime = .disordered
  · by_cases hx : x = 0
    · subst x
      simp only [density, correction, referenceDensity, h, if_true, mul_zero, Real.exp_zero,
        Real.cosh_zero, mul_one]
      field_simp [Real.pi_ne_zero]
      ring
    · have hDen : Real.sinh ((Real.pi / 2) * x) ≠ 0 :=
        Real.sinh_ne_zero.mpr (mul_ne_zero (by positivity) hx)
      have hcosh : Real.cosh (gamma P * x) ≠ 0 := (Real.cosh_pos _).ne'
      have hadd : 2 * Real.cosh (gamma P * x) * Real.sinh ((Real.pi / 2 - gamma P) * x) =
          Real.sinh ((Real.pi / 2) * x) + Real.sinh ((Real.pi / 2 - 2 * gamma P) * x) := by
        rw [show (Real.pi / 2) * x = (Real.pi / 2 - gamma P) * x + gamma P * x by ring,
          show (Real.pi / 2 - 2 * gamma P) * x =
            (Real.pi / 2 - gamma P) * x - gamma P * x by ring, Real.sinh_add, Real.sinh_sub]
        ring
      simp only [density, correction, h, hx, if_true, if_false, disorderedTiltedDensity,
        add_zero, referenceDensity]
      change Real.exp (alpha P * x) * _ = _
      rw [show (Real.pi - P.gammaMinus - P.gammaPlus) / 2 = Real.pi / 2 - gamma P by
        unfold gamma; ring]
      have hquotient : Real.sinh ((Real.pi / 2 - gamma P) * x) / Real.sinh ((Real.pi / 2) * x) =
          (1 + Real.sinh ((Real.pi / 2 - 2 * gamma P) * x) / Real.sinh ((Real.pi / 2) * x)) /
            (2 * Real.cosh (gamma P * x)) := by
        generalize Real.sinh ((Real.pi / 2 - gamma P) * x) = u at hadd ⊢
        generalize Real.sinh ((Real.pi / 2) * x) = v at hDen hadd ⊢
        generalize Real.sinh ((Real.pi / 2 - 2 * gamma P) * x) = z at hadd ⊢
        generalize Real.cosh (gamma P * x) = c at hcosh hadd ⊢
        field_simp [hDen, hcosh]
        linear_combination hadd
      rw [hquotient]
      ring
  · simp only [density, correction, h, if_false, tiltedDensity, zero_mul, Real.exp_zero,
      one_mul, referenceDensity]
    change Real.exp (alpha P * x - gamma P * |x|) = _
    have hcosh : Real.cosh (gamma P * x) = Real.cosh (gamma P * |x|) := by
      rw [← Real.cosh_abs (gamma P * x), abs_mul, abs_of_pos (gamma_pos P)]
    rw [hcosh, ← mul_div_assoc, eq_div_iff (by positivity : (2 : ℝ) * Real.cosh (gamma P * |x|) ≠ 0)]
    rw [Real.cosh_eq]
    have hleft : Real.exp (alpha P * x - gamma P * |x|) * Real.exp (gamma P * |x|) =
        Real.exp (alpha P * x) := by rw [← Real.exp_add]; congr 1; ring
    have hright : Real.exp (alpha P * x - gamma P * |x|) * Real.exp (-(gamma P * |x|)) =
        Real.exp (-2 * gamma P * |x|) * Real.exp (alpha P * x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      _ = Real.exp (alpha P * x - gamma P * |x|) * Real.exp (gamma P * |x|) +
          Real.exp (alpha P * x - gamma P * |x|) * Real.exp (-(gamma P * |x|)) := by ring
      _ = _ := by rw [hleft, hright]; ring

/-- The exact correction formula (3.2). -/
theorem density_div_reference_sub_one (P : Parameters) (x : ℝ) :
    density P x / referenceDensity P x - 1 = correction P x := by
  rw [density_eq_correction_mul, mul_div_cancel_right₀ _ (referenceDensity_pos P x).ne']
  ring

private theorem sinh_quotient_le_div {k B t : ℝ} (hk : 0 ≤ k) (hkB : k ≤ B)
    (hB : 0 < B) (ht : 0 < t) :
    Real.sinh (k * t) / Real.sinh (B * t) ≤ k / B := by
  let f (s : ℝ) := k * Real.sinh (B * s) - B * Real.sinh (k * s)
  have hf (s : ℝ) : HasDerivAt f
      (k * (Real.cosh (B * s) * B) - B * (Real.cosh (k * s) * k)) s := by
    have hMul (r : ℝ) : HasDerivAt (fun x : ℝ => r * x) r s := by
      simpa using (hasDerivAt_id s).const_mul r
    exact (((Real.hasDerivAt_sinh (B * s)).comp s (hMul B)).const_mul k).sub
      (((Real.hasDerivAt_sinh (k * s)).comp s (hMul k)).const_mul B)
  have hmon : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt) (fun s hs => ?_)
    have hs' : 0 ≤ s := interior_subset hs
    have hcosh : Real.cosh (k * s) ≤ Real.cosh (B * s) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hk hs'),
        abs_of_nonneg (mul_nonneg hB.le hs')]
      exact mul_le_mul_of_nonneg_right hkB hs'
    rw [(hf s).deriv]
    have hm := mul_nonneg (mul_nonneg hk hB.le) (sub_nonneg.mpr hcosh)
    convert hm using 1
    ring
  have hzero : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
  have hdiff : 0 ≤ f t := by simpa [f] using hmon hzero (Set.mem_Ici.mpr ht.le) ht.le
  apply (div_le_div_iff₀ (Real.sinh_pos_iff.mpr (mul_pos hB ht)) hB).2
  simpa only [mul_comm (Real.sinh (k * t)) B] using sub_nonneg.mp hdiff

private theorem sinh_quotient_le_exp {k B t : ℝ} (hkB : k ≤ B)
    (hB : 0 < B) (ht : 0 < t) :
    Real.sinh (k * t) / Real.sinh (B * t) ≤ Real.exp (-(B - k) * t) := by
  have hsinh (s : ℝ) : Real.sinh (s * t) =
      Real.exp (s * t) * (1 - Real.exp (-2 * s * t)) / 2 := by
    have hexp : Real.exp (s * t) * Real.exp (-2 * s * t) = Real.exp (-(s * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [Real.sinh_eq, mul_sub, mul_one, hexp]
  have hscale : Real.exp (-(B - k) * t) * Real.exp (B * t) = Real.exp (k * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfac : 1 - Real.exp (-2 * k * t) ≤ 1 - Real.exp (-2 * B * t) := by
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hkB ht.le]
  apply (div_le_iff₀ (Real.sinh_pos_iff.mpr (mul_pos hB ht))).mpr
  rw [hsinh k, hsinh B]
  calc
    _ ≤ Real.exp (k * t) * (1 - Real.exp (-2 * B * t)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le) (by norm_num)
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hscale]

private theorem disordered_abs_lt (P : Parameters) (h : P.regime = .disordered) :
    |Real.pi / 2 - 2 * gamma P| < Real.pi / 2 := by
  rw [abs_lt]
  have hs := P.gammaSum_lt_pi h
  dsimp [gamma]
  constructor <;> linarith [P.gammaMinus_pos, P.gammaPlus_pos]

private theorem disordered_decay_eq (P : Parameters) (h : P.regime = .disordered) :
    decayRate P = Real.pi / 2 - |Real.pi / 2 - 2 * gamma P| := by
  rw [decayRate, if_pos h]
  rcases le_total (2 * gamma P) (Real.pi / 2) with hle | hle
  · rw [min_eq_left (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [min_eq_right (by linarith), abs_of_nonpos (by linarith)]
    ring

private theorem abs_disordered_correction_le (P : Parameters) (h : P.regime = .disordered)
    (x : ℝ) :
    |correction P x| ≤ |Real.pi / 2 - 2 * gamma P| / (Real.pi / 2) := by
  have hB : 0 < Real.pi / 2 := by positivity
  by_cases hx : x = 0
  · simp [correction, h, hx, abs_div, abs_of_pos hB]
  · rw [correction, if_pos h, if_neg hx, abs_div, Real.abs_sinh, Real.abs_sinh, abs_mul, abs_mul,
      abs_of_pos hB]
    exact sinh_quotient_le_div (abs_nonneg _) (disordered_abs_lt P h).le hB (abs_pos.mpr hx)

theorem abs_correction_le_exp (P : Parameters) (x : ℝ) :
    |correction P x| ≤ Real.exp (-decayRate P * |x|) := by
  by_cases h : P.regime = .disordered
  · have hB : 0 < Real.pi / 2 := by positivity
    have hkB := disordered_abs_lt P h
    rw [disordered_decay_eq P h]
    by_cases hx : x = 0
    · rw [hx, abs_zero, mul_zero, Real.exp_zero]
      exact (abs_disordered_correction_le P h 0).trans ((div_le_one hB).2 hkB.le)
    · rw [correction, if_pos h, if_neg hx, abs_div, Real.abs_sinh, Real.abs_sinh, abs_mul, abs_mul,
        abs_of_pos hB]
      exact sinh_quotient_le_exp hkB.le hB (abs_pos.mpr hx)
  · simp [correction, decayRate, h, abs_of_pos (Real.exp_pos _), neg_mul]

theorem abs_correction_le_one (P : Parameters) (x : ℝ) : |correction P x| ≤ 1 := by
  have hβ : 0 ≤ decayRate P :=
    (add_nonneg (gamma_pos P).le (abs_nonneg _)).trans (gamma_add_abs_alpha_le_decayRate P)
  exact (abs_correction_le_exp P x).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _)))

private theorem exists_correction_lower_bound (P : Parameters) :
    ∃ L > 0, ∀ x, L ≤ 1 + correction P x := by
  by_cases h : P.regime = .disordered
  · refine ⟨1 - |Real.pi / 2 - 2 * gamma P| / (Real.pi / 2), ?_, fun x => ?_⟩
    · exact sub_pos.mpr ((div_lt_one (by positivity)).2 (disordered_abs_lt P h))
    · linarith [abs_disordered_correction_le P h x, neg_abs_le (correction P x)]
  · refine ⟨1, by norm_num, fun x => ?_⟩
    rw [correction, if_neg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le

theorem referenceDensity_lower (P : Parameters) (x : ℝ) :
    Real.exp (-(gamma P + |alpha P|) * |x|) / 2 ≤ referenceDensity P x := by
  have hx : 0 ≤ gamma P * |x| := mul_nonneg (gamma_pos P).le (abs_nonneg _)
  have hcosh : Real.cosh (gamma P * x) ≤ Real.exp (gamma P * |x|) := by
    rw [← Real.cosh_abs (gamma P * x), abs_mul, abs_of_pos (gamma_pos P), Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (show -(gamma P * |x|) ≤ gamma P * |x| by linarith)]
  have hα : -(|alpha P| * |x|) ≤ alpha P * x := by
    rw [← abs_mul]
    exact neg_abs_le _
  apply (le_div_iff₀ (mul_pos (by norm_num) (Real.cosh_pos _))).2
  calc
    _ = Real.exp (-(gamma P + |alpha P|) * |x|) * Real.cosh (gamma P * x) := by ring
    _ ≤ Real.exp (-(gamma P + |alpha P|) * |x|) * Real.exp (gamma P * |x|) :=
      mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
    _ = Real.exp (-(|alpha P| * |x|)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr hα

theorem density_pos (P : Parameters) (x : ℝ) : 0 < density P x := by
  obtain ⟨L, hL, hb⟩ := exists_correction_lower_bound P
  rw [density_eq_correction_mul]
  exact mul_pos (hL.trans_le (hb x)) (referenceDensity_pos P x)

theorem abs_density_sub_reference_le_sq (P : Parameters) (x : ℝ) :
    |density P x - referenceDensity P x| ≤ 2 * referenceDensity P x ^ 2 := by
  have hβ : -decayRate P * |x| ≤ -(gamma P + |alpha P|) * |x| :=
    mul_le_mul_of_nonneg_right (neg_le_neg (gamma_add_abs_alpha_le_decayRate P)) (abs_nonneg _)
  have hbound : |correction P x| ≤ 2 * referenceDensity P x := by
    have h := (abs_correction_le_exp P x).trans (Real.exp_le_exp.mpr hβ)
    linarith [referenceDensity_lower P x]
  rw [density_eq_correction_mul, show
    (1 + correction P x) * referenceDensity P x - referenceDensity P x =
    correction P x * referenceDensity P x by ring,
    abs_mul, abs_of_pos (referenceDensity_pos P x), pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbound (referenceDensity_pos P x).le

/-- The paper's four pointwise bounds in Lemma 3.1, with one common constant. -/
theorem exists_density_comparison (P : Parameters) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x,
      C⁻¹ * referenceDensity P x ≤ density P x ∧
      density P x ≤ C * referenceDensity P x ∧
      |density P x - referenceDensity P x| ≤ C * referenceDensity P x ^ 2 ∧
      |density P x - referenceDensity P x| ≤ C * density P x := by
  obtain ⟨L, hL, hLower⟩ := exists_correction_lower_bound P
  let C := max 2 L⁻¹
  have hC : 2 ≤ C := le_max_left _ _
  have hC' : 0 < C := by linarith
  refine ⟨C, by linarith, fun x => ?_⟩
  have href := (referenceDensity_pos P x).le
  have hInv : C⁻¹ ≤ L := by
    have hCL : L⁻¹ ≤ C := le_max_right _ _
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hL) hCL
  have hLow : C⁻¹ * referenceDensity P x ≤ density P x := by
    rw [density_eq_correction_mul]
    exact mul_le_mul_of_nonneg_right (hInv.trans (hLower x)) href
  have hHigh : density P x ≤ C * referenceDensity P x := by
    rw [density_eq_correction_mul]
    refine mul_le_mul_of_nonneg_right ?_ href
    linarith [(le_abs_self (correction P x)).trans (abs_correction_le_one P x)]
  have hSquared := (abs_density_sub_reference_le_sq P x).trans
    (mul_le_mul_of_nonneg_right hC (sq_nonneg (referenceDensity P x)))
  have hSimple : |density P x - referenceDensity P x| ≤ referenceDensity P x := by
    rw [density_eq_correction_mul, show
      (1 + correction P x) * referenceDensity P x - referenceDensity P x =
      correction P x * referenceDensity P x by ring,
      abs_mul, abs_of_nonneg href]
    simpa using mul_le_mul_of_nonneg_right (abs_correction_le_one P x) href
  have hRatio : referenceDensity P x ≤ C * density P x := by
    rw [← div_eq_inv_mul] at hLow
    rw [mul_comm]
    exact (div_le_iff₀ hC').1 hLow
  exact ⟨hLow, hHigh, hSquared, hSimple.trans hRatio⟩

/-- Lemma 3.1 supplies the hypotheses used in the projection comparison, Lemma 3.6. -/
theorem densityComparison (P : Parameters) :
    ∃ C, ProjectionComparison.DensityComparison (density P) (referenceDensity P) C := by
  obtain ⟨C, hC, hb⟩ := exists_density_comparison P
  exact ⟨C, measurable_density P, measurable_referenceDensity P,
    fun x => (density_pos P x).le, hC, fun x => (hb x).2.2.2⟩

end

end SixVertexJams.Spectral.Reference
