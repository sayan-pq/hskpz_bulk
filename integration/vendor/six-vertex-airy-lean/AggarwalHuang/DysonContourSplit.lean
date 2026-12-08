import AggarwalHuang.DysonScaledKernelContour
import AggarwalHuang.DysonFarArcBound

/-!
# Separating the local rays from the far arcs of the exact kernel
-/

namespace AggarwalHuang

open Complex MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

def dysonContourIntegrand (b h : ℝ) (Φ : ℂ → ℂ) (W q : ℂ) : ℂ :=
  Complex.exp (-Φ ((q - (b : ℂ)) / (h : ℂ))) / ((b : ℂ) + (h : ℂ) * W - q)

def dysonFarArcIntegral {a b : ℝ} (γ : DysonContourArc a b) (r h : ℝ)
    (Φ : ℂ → ℂ) (W : ℂ) : ℂ :=
  ∫ s in a..b-r, γ.velocity s * dysonContourIntegrand b h Φ W (γ.path s)

def dysonContourRemainder {a b : ℝ} (Γ : DysonEnclosingContour a b) (r h : ℝ)
    (Φ : ℂ → ℂ) (W : ℂ) : ℂ :=
  dysonFarArcIntegral Γ.lower r h Φ W - dysonFarArcIntegral Γ.upper r h Φ W

theorem continuousOn_dysonContourIntegrand {n : ℕ} (x : Fin n → ℝ)
    {b h : ℝ} (hh : 0 < h) (T y : ℝ) {W : ℂ} (hW : W.re = 1)
    {K : Set ℂ} (hK : ∀ q ∈ K, q.re ≤ b ∧ ∀ i, q ≠ (x i : ℂ)) :
    ContinuousOn (dysonContourIntegrand b h (dysonCenteredPhase x T y b h) W) K := by
  let g (q : ℂ) := Complex.exp ((q - (y : ℂ)) ^ 2 / ((2 * T : ℝ) : ℂ)) *
    (dysonStartingPolynomial x).eval q
  let w := (b : ℂ) + (h : ℂ) * W
  have hRe : w.re = b + h := by simp [w,Complex.add_re,Complex.mul_re,hW]
  have hg : Continuous g := by
    unfold g
    exact (by fun_prop : Continuous (fun q : ℂ =>
      Complex.exp ((q - (y : ℂ)) ^ 2 / ((2 * T : ℝ) : ℂ)))).mul
      (dysonStartingPolynomial x).continuous
  have hEq : EqOn (dysonContourIntegrand b h (dysonCenteredPhase x T y b h) W)
      (fun q => Complex.exp (finiteDysonPhase T y x b) * (g q)⁻¹ / (w - q)) K := by
    intro q hq
    dsimp only [dysonContourIntegrand,w,g]
    rw [dysonCenteredPhase_recover x T y b hh,neg_sub,Complex.exp_sub,div_eq_mul_inv,
      exp_finiteDysonPhase_eq x T y q (hK q hq).2]
    simp only [div_eq_mul_inv]
  apply ContinuousOn.congr _ hEq
  apply (continuousOn_const.mul (hg.continuousOn.inv₀ ?_)).div
    (continuousOn_const.sub continuousOn_id)
  · intro q hq hDiff
    have he := congrArg Complex.re (sub_eq_zero.mp hDiff)
    rw [hRe] at he
    change b + h = q.re at he
    linarith [(hK q hq).1]
  · intro q hq
    rw [show g q = Complex.exp (finiteDysonPhase T y x q) from
      (exp_finiteDysonPhase_eq x T y q (hK q hq).2).symm]
    exact Complex.exp_ne_zero _

theorem measurable_dysonFarArcIntegral {a b r h : ℝ} (hSplit : a ≤ b - r) (hr : 0 ≤ r)
    (γ : DysonContourArc a b) {Φ : ℂ → ℂ} (hΦ : Measurable Φ) :
    Measurable (dysonFarArcIntegral γ r h Φ) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a (b - r))
  have hVelocity : AEStronglyMeasurable γ.velocity μ :=
    (γ.intervalIntegrable_velocity.mono_set
      (by rw [uIcc_of_le hSplit,uIcc_of_le (hSplit.trans (sub_le_self b hr))]
          exact Icc_subset_Icc_right (sub_le_self b hr))).1.aestronglyMeasurable
  let g := hVelocity.mk γ.velocity
  let P := (Icc a b).piecewise γ.path (fun _ => (0:ℂ))
  have hP : Measurable P :=
    γ.continuousOn_path.measurable_piecewise continuousOn_const measurableSet_Icc
  let F (p : ℂ × ℝ) := g p.2 * dysonContourIntegrand b h Φ p.1 (P p.2)
  have hF : Measurable F := by
    have h1 : Measurable (fun p : ℂ × ℝ => g p.2) :=
      hVelocity.stronglyMeasurable_mk.measurable.comp measurable_snd
    have h2 : Measurable (fun p : ℂ × ℝ => P p.2) := hP.comp measurable_snd
    have h3 : Measurable (fun p : ℂ × ℝ => Φ ((P p.2 - (b : ℂ)) / (h : ℂ))) :=
      hΦ.comp (by fun_prop)
    unfold F dysonContourIntegrand
    fun_prop
  have HM : Measurable (fun W : ℂ => ∫ s, F (W,s) ∂μ) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hEq : dysonFarArcIntegral γ r h Φ = (fun W : ℂ => ∫ s, F (W,s) ∂μ) := by
    funext W
    unfold dysonFarArcIntegral
    rw [intervalIntegral.integral_of_le hSplit]
    apply integral_congr_ae
    filter_upwards [hVelocity.ae_eq_mk,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc a (b - r)) measurableSet_Ioc] with s hs hx
    have hs' : s ∈ Icc a b := ⟨hx.1.le,hx.2.trans (sub_le_self b hr)⟩
    simp only [F, P, piecewise_eq_of_mem _ _ _ hs']
    exact congrArg (fun z => z * dysonContourIntegrand b h Φ W (γ.path s)) hs
  rw [hEq]
  exact HM

theorem dysonSteepContour_eq_rays_add_remainder {n : ℕ} {x : Fin n → ℝ}
    {a b r h : ℝ} (hr : 0 < r) (hh : 0 < h) (ha : a ≤ b - r)
    (Γ : DysonEnclosingContour a b)
    (hx : ∀ i, x i ∈ Ioo a b) (v d : ℝ → ℝ)
    (hLab : Γ.lower.path = fun s : ℝ => (s : ℂ) - I * (dysonSteepHeight b r v s : ℂ))
    (hUab : Γ.upper.path = fun s : ℝ => (s : ℂ) + I * (dysonSteepHeight b r v s : ℂ))
    (hLv : Γ.lower.velocity = fun s : ℝ => 1 - I * (dysonSteepHeightVelocity b r v d s : ℂ))
    (hUv : Γ.upper.velocity = fun s : ℝ => 1 + I * (dysonSteepHeightVelocity b r v d s : ℂ))
    (T y : ℝ) (W : ℂ) (hW : W.re = 1) :
    let Φ := dysonCenteredPhase x T y b h
    Γ.integral (dysonContourIntegrand b h Φ W) =
      dysonLocalRayIntegral r h Φ airyUpperRaySlope W -
      dysonLocalRayIntegral r h Φ (conj airyUpperRaySlope) W +
      dysonContourRemainder Γ r h Φ W := by
  intro Φ
  have hb : b - r ≤ b := sub_le_self _ hr.le
  have hSplit (γ : DysonContourArc a b)
      (hRe : ∀ s ∈ Icc a b, (γ.path s).re ≤ b)
      (hA : γ.path a = (a : ℂ)) (hB : γ.path b = (b : ℂ))
      (hIm : ∀ s ∈ Ioo a b, (γ.path s).im ≠ 0) :
      γ.integral (dysonContourIntegrand b h Φ W) =
        dysonFarArcIntegral γ r h Φ W +
        ∫ s in b-r..b, γ.velocity s * dysonContourIntegrand b h Φ W (γ.path s) := by
    have hCont := continuousOn_dysonContourIntegrand x hh T y hW (K := γ.path '' Icc a b)
      (by
        rintro q ⟨s,hs,rfl⟩
        exact ⟨hRe s hs,fun i he => realNode_not_mem_arc (hx i) hA hB hIm
          ⟨s,hs,he⟩⟩)
    have hInt := γ.intervalIntegrable_integrand (ha.trans hb) hCont
    exact (intervalIntegral.integral_add_adjacent_intervals (hInt.mono_set
      (by rw [uIcc_of_le ha,uIcc_of_le (ha.trans hb)]; exact Icc_subset_Icc_right hb))
      (hInt.mono_set (by rw [uIcc_of_le hb,uIcc_of_le (ha.trans hb)];
                         exact Icc_subset_Icc_left ha))).symm
  have hL : (∫ s in b-r..b, Γ.lower.velocity s * dysonContourIntegrand b h Φ W (Γ.lower.path s)) =
      dysonLocalRayIntegral r h Φ airyUpperRaySlope W := by
    simpa only [dysonContourIntegrand,mul_div_assoc,neg_one_mul,ofReal_neg,mul_neg,← sub_eq_add_neg,
      sub_neg_eq_add,airyUpperRaySlope] using
      dysonSteepArc_nearRay_eq_localIntegral (σ := -1) hr hh Γ.lower v d
        (by simpa only [neg_one_mul,ofReal_neg,mul_neg,← sub_eq_add_neg] using hLab)
        (by simpa only [neg_one_mul,ofReal_neg,mul_neg,← sub_eq_add_neg] using hLv)
        Φ W
  have hU : (∫ s in b-r..b, Γ.upper.velocity s * dysonContourIntegrand b h Φ W (Γ.upper.path s)) =
      dysonLocalRayIntegral r h Φ (conj airyUpperRaySlope) W := by
    simpa only [dysonContourIntegrand,mul_div_assoc,one_mul,airyUpperRaySlope,map_add,map_one,
      map_mul,conj_I,conj_ofReal,neg_mul,← sub_eq_add_neg] using
      dysonSteepArc_nearRay_eq_localIntegral (σ := 1) hr hh Γ.upper v d
        (by simpa only [one_mul] using hUab) (by simpa only [one_mul] using hUv) Φ W
  unfold DysonEnclosingContour.integral dysonTwoArcIntegral dysonContourRemainder
  rw [hSplit Γ.lower Γ.lower_re_le Γ.lower_start Γ.lower_end
    (fun s hs => (Γ.lower_im_neg s hs).ne),
    hSplit Γ.upper Γ.upper_re_le Γ.upper_start Γ.upper_end
    (fun s hs => (Γ.upper_im_pos s hs).ne'),hL,hU]
  abel

end

end AggarwalHuang
