import SixVertexJams.SpectralCovariance
import Mathlib.Analysis.Convex.Deriv

/-!
# The power secant in the arctic-curve argument

The function in (3.15) is analytic across its removable value at one.
Its strict convexity is the property used in Proposition 3.12.
-/

namespace SixVertexJams.Spectral

open Set Filter
open scoped Topology

noncomputable section

/-- The function (f_\beta) from (3.15), with its removable value at one. -/
def powerSecant (β u : ℝ) : ℝ :=
  if u = 1 then β⁻¹ else (u - 1) / (u ^ β - 1)

private theorem rpow_sub_one_ne_zero {β u : ℝ} (hβ : 1 < β) (hu : 0 < u)
    (hOne : u ≠ 1) : u ^ β - 1 ≠ 0 := by
  rcases lt_or_gt_of_ne hOne with h | h
  · exact (sub_neg.mpr ((Real.rpow_lt_self_of_lt_one hu h hβ).trans h)).ne
  · have hUp : u < u ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt h hβ
    exact (sub_pos.mpr (h.trans hUp)).ne'

theorem powerSecant_pos_lt_one {β u : ℝ} (hβ : 1 < β) (hu : 0 < u) :
    0 < powerSecant β u ∧ powerSecant β u < 1 := by
  rcases lt_trichotomy u 1 with h | rfl | h
  · have hPow := Real.rpow_lt_self_of_lt_one hu h hβ
    have hDen : 0 < 1 - u ^ β := by linarith
    have hNum : 0 < 1 - u := by linarith
    rw [powerSecant, if_neg h.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact ⟨div_pos hNum hDen, (div_lt_one hDen).2 (by linarith)⟩
  · simp only [powerSecant]
    have hβ' : 0 < β := zero_lt_one.trans hβ
    exact ⟨inv_pos.mpr hβ', (inv_lt_one₀ hβ').2 hβ⟩
  · have hPow : u < u ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt h hβ
    have hDen : 0 < u ^ β - 1 := by linarith
    have hNum : 0 < u - 1 := by linarith
    rw [powerSecant, if_neg h.ne']
    exact ⟨div_pos hNum hDen, (div_lt_one hDen).2 (by linarith)⟩

private theorem analyticAt_rpow_const_of_pos (β : ℝ) {u : ℝ} (hu : 0 < u) :
    AnalyticAt ℝ (fun x : ℝ => x ^ β) u := by
  have hAnalytic : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log x * β)) u :=
    analyticAt_rexp.comp ((analyticAt_log hu).mul analyticAt_const)
  apply hAnalytic.congr
  filter_upwards [Ioi_mem_nhds hu] with x hx
  exact (Real.rpow_def_of_pos hx _).symm

private theorem analyticAt_powerSecant_at_one {β : ℝ} (hβ : 1 < β) :
    AnalyticAt ℝ (powerSecant β) 1 := by
  let F (x : ℝ) := x ^ β - 1
  have hA : AnalyticAt ℝ F 1 :=
    (analyticAt_rpow_const_of_pos β zero_lt_one).sub analyticAt_const
  have hDeriv : HasDerivAt F β 1 := by
    simpa [F] using (Real.hasDerivAt_rpow_const (p := β) (x := 1)
      (.inl one_ne_zero)).sub_const 1
  have hNe : ¬∀ᶠ x in 𝓝 1, F x = 0 := by
    intro he
    have hZero : HasDerivAt F 0 1 :=
      (hasDerivAt_const 1 (0 : ℝ)).congr_of_eventuallyEq he
    linarith [hDeriv.unique hZero]
  obtain ⟨k, g, hg, hgNe, hgEq⟩ := hA.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hNe
  have hOne : k = 1 := by
    cases k with
    | zero =>
      apply False.elim
      apply hgNe
      have hEq := (show F =ᶠ[𝓝 1] g from hgEq.mono fun x hx => by simpa using hx).eq_of_nhds
      simpa [F] using hEq.symm
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        apply False.elim
        have hP : HasDerivAt (fun x : ℝ => (x - 1) ^ (k + 2)) 0 1 := by
          simpa using! ((hasDerivAt_id' (1 : ℝ)).sub_const 1).pow (k + 2)
        have hg' : HasDerivAt g (deriv g 1) 1 := hg.differentiableAt.hasDerivAt
        have hZero : HasDerivAt F 0 1 := by
          have hProd := (hP.mul hg').congr_of_eventuallyEq hgEq
          simpa using hProd
        linarith [hDeriv.unique hZero]
  subst k
  have hgβ : g 1 = β := by
    have hP := (hasDerivAt_id' (1 : ℝ)).sub_const 1
    have hg' : HasDerivAt g (deriv g 1) 1 := hg.differentiableAt.hasDerivAt
    have hG : HasDerivAt F (g 1) 1 := by
      have he : F =ᶠ[𝓝 1] fun x => (x - 1) * g x :=
        hgEq.mono (by simp)
      simpa using (hP.mul hg').congr_of_eventuallyEq he
    exact hG.unique hDeriv
  apply (hg.inv hgNe).congr
  filter_upwards [hgEq, Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hEq hpos
  by_cases hx : x = 1
  · simp [hx, powerSecant, hgβ]
  · rw [powerSecant, if_neg hx]
    have hF : x ^ β - 1 = (x - 1) * g x := by simpa [F, smul_eq_mul] using hEq
    have hX : x - 1 ≠ 0 := sub_ne_zero.mpr hx
    rw [hF, div_mul_eq_div_div, div_self hX, one_div]
    rfl

theorem analyticAt_powerSecant {β u : ℝ} (hβ : 1 < β) (hu : 0 < u) :
    AnalyticAt ℝ (powerSecant β) u := by
  by_cases h : u = 1
  · subst u
    exact analyticAt_powerSecant_at_one hβ
  · have hDen := (analyticAt_rpow_const_of_pos β hu).sub
      (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1 : ℝ)) u)
    apply ((analyticAt_id.sub analyticAt_const).div hDen (rpow_sub_one_ne_zero hβ hu h)).congr
    filter_upwards [(isOpen_ne.mem_nhds h)] with x hx
    exact (if_neg hx).symm

/-- The numerator that controls the second derivative of the secant. -/
private def curvatureNumerator (β u : ℝ) : ℝ :=
  (β - 1) * u ^ (β + 1) - (β + 1) * u ^ β + (β + 1) * u - (β - 1)

private def curvatureFirst (β u : ℝ) : ℝ :=
  (β + 1) * ((β - 1) * u ^ β - β * u ^ (β - 1) + 1)

private theorem rpow_add_one {u : ℝ} (hu : 0 < u) (β : ℝ) :
    u ^ (β + 1) = u ^ β * u := by
  rw [Real.rpow_add hu, Real.rpow_one]

private theorem rpow_sub_one_mul {u : ℝ} (hu : 0 < u) (β : ℝ) :
    u ^ (β - 1) * u = u ^ β := by
  rw [← rpow_add_one hu, sub_add_cancel]

private theorem curvatureNumerator_hasDerivAt (β : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (curvatureNumerator β) (curvatureFirst β u) u := by
  let h (a : ℝ) := Real.hasDerivAt_rpow_const (p := a) (Or.inl hu.ne')
  have hDer := (((((h (β + 1)).const_mul (β - 1)).sub ((h β).const_mul (β + 1))).add
    ((hasDerivAt_id' u).const_mul (β + 1))).sub_const (β - 1))
  convert hDer using 1
  · rfl
  unfold curvatureFirst
  rw [add_sub_cancel_right]
  ring

private theorem curvatureFirst_hasDerivAt (β : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (curvatureFirst β) (β * (β ^ 2 - 1) * u ^ (β - 2) * (u - 1)) u := by
  let h (a : ℝ) := Real.hasDerivAt_rpow_const (p := a) (Or.inl hu.ne')
  have hn := (((h β).const_mul (β - 1)).sub ((h (β - 1)).const_mul β)).add_const 1
  have hDer := hn.const_mul (β + 1)
  convert hDer using 1
  · rfl
  have hShift : u ^ (β - 1) = u ^ (β - 2) * u := by
    rw [← rpow_add_one hu]
    congr 1
    ring
  rw [hShift, show β - 1 - 1 = β - 2 by ring]
  ring

private theorem curvatureNumerator_sign {β u : ℝ} (hβ : 1 < β) (hu : 0 < u) (hne : u ≠ 1) :
    0 < curvatureNumerator β u / (u - 1) := by
  have hFactor : 0 < β * (β ^ 2 - 1) := by nlinarith
  have hF1 : curvatureFirst β 1 = 0 := by simp [curvatureFirst]
  have hE1 : curvatureNumerator β 1 = 0 := by simp [curvatureNumerator]
  have hLt : StrictAntiOn (curvatureFirst β) (Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact fun x hx => (curvatureFirst_hasDerivAt β hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(curvatureFirst_hasDerivAt β hx.1).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos hFactor (Real.rpow_pos_of_pos hx.1 _)) (sub_neg.mpr hx.2)
  have hGt : StrictMonoOn (curvatureFirst β) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx => (curvatureFirst_hasDerivAt β (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro x hx
      have hp : 0 < x := zero_lt_one.trans hx
      rw [(curvatureFirst_hasDerivAt β hp).deriv]
      exact mul_pos (mul_pos hFactor (Real.rpow_pos_of_pos hp _)) (sub_pos.mpr hx)
  have hDerPos (x : ℝ) (hx : 0 < x) (h1 : x ≠ 1) : 0 < deriv (curvatureNumerator β) x := by
    rw [(curvatureNumerator_hasDerivAt β hx).deriv, ← hF1]
    rcases lt_or_gt_of_ne h1 with h | h
    · exact hLt ⟨hx, h.le⟩ ⟨zero_lt_one, le_rfl⟩ h
    · exact hGt (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
  rcases lt_or_gt_of_ne hne with h | h
  · have hE : StrictMonoOn (curvatureNumerator β) (Ioc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      · exact fun x hx => (curvatureNumerator_hasDerivAt β hx.1).continuousAt.continuousWithinAt
      · rw [interior_Ioc]
        exact fun x hx => hDerPos x hx.1 hx.2.ne
    have hn := hE ⟨hu, h.le⟩ ⟨zero_lt_one, le_rfl⟩ h
    rw [hE1] at hn
    exact div_pos_of_neg_of_neg hn (sub_neg.mpr h)
  · have hE : StrictMonoOn (curvatureNumerator β) (Ici 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _)
      · exact fun x hx => (curvatureNumerator_hasDerivAt β (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
      · rw [interior_Ici]
        exact fun x hx => hDerPos x (zero_lt_one.trans hx) hx.ne'
    have hp := hE (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
    rw [hE1] at hp
    exact div_pos hp (sub_pos.mpr h)

private def powerDenominator (β u : ℝ) : ℝ := u ^ β - 1

private def powerDenominatorDeriv (β u : ℝ) : ℝ := β * u ^ (β - 1)

private def secantDeriv (β u : ℝ) : ℝ :=
  (powerDenominator β u - (u - 1) * powerDenominatorDeriv β u) /
    powerDenominator β u ^ (2 : ℕ)

private theorem powerDenominator_hasDerivAt (β : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (powerDenominator β) (powerDenominatorDeriv β u) u :=
  (Real.hasDerivAt_rpow_const (.inl hu.ne')).sub_const _

private theorem powerDenominatorDeriv_hasDerivAt (β : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (powerDenominatorDeriv β) (β * ((β - 1) * u ^ (β - 2))) u := by
  rw [show β - 2 = β - 1 - 1 by ring]
  exact (Real.hasDerivAt_rpow_const (.inl hu.ne')).const_mul _

private theorem powerSecant_hasDerivAt_off_one {β u : ℝ} (hβ : 1 < β) (hu : 0 < u)
    (hOne : u ≠ 1) : HasDerivAt (powerSecant β) (secantDeriv β u) u := by
  have hNum := (hasDerivAt_id' u).sub_const (1 : ℝ)
  have hQuot := hNum.div (powerDenominator_hasDerivAt β hu) (rpow_sub_one_ne_zero hβ hu hOne)
  have hEq : powerSecant β =ᶠ[𝓝 u] fun x => (x - 1) / powerDenominator β x := by
    filter_upwards [isOpen_ne.mem_nhds hOne] with x hx
    exact if_neg hx
  simpa only [secantDeriv, one_mul] using hQuot.congr_of_eventuallyEq hEq

private theorem secantDeriv_hasDerivAt {β u : ℝ} (hβ : 1 < β) (hu : 0 < u) (hOne : u ≠ 1) :
    HasDerivAt (secantDeriv β)
      ((β * u ^ (β - 2)) * curvatureNumerator β u / powerDenominator β u ^ (3 : ℕ)) u := by
  have hD := powerDenominator_hasDerivAt β hu
  have hD' := powerDenominatorDeriv_hasDerivAt β hu
  have hNum := hD.sub (((hasDerivAt_id' u).sub_const (1 : ℝ)).mul hD')
  have hQuot := hNum.div (hD.pow 2) (pow_ne_zero _ (rpow_sub_one_ne_zero hβ hu hOne))
  convert hQuot using 1
  · rfl
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat, pow_one,
    show 2 - 1 = 1 by decide, one_mul]
  unfold powerDenominator powerDenominatorDeriv curvatureNumerator
  field_simp [rpow_sub_one_ne_zero hβ hu hOne]
  have h₁ : u ^ (β - 1) = u ^ (β - 2) * u := by
    rw [← rpow_add_one hu]
    congr 1
    ring
  have h₂ := (rpow_sub_one_mul hu β).symm
  rw [rpow_add_one hu, h₂, h₁]
  ring

private theorem powerSecant_second_deriv_pos {β u : ℝ} (hβ : 1 < β) (hu : 0 < u)
    (hOne : u ≠ 1) : 0 < deriv (deriv (powerSecant β)) u := by
  have hEq : deriv (powerSecant β) =ᶠ[𝓝 u] secantDeriv β := by
    filter_upwards [Ioi_mem_nhds hu, isOpen_ne.mem_nhds hOne] with x hx hx1
    exact (powerSecant_hasDerivAt_off_one hβ hx hx1).deriv
  rw [hEq.deriv_eq, (secantDeriv_hasDerivAt hβ hu hOne).deriv]
  have hFactor : 0 < β * u ^ (β - 2) :=
    mul_pos (zero_lt_one.trans hβ) (Real.rpow_pos_of_pos hu _)
  have hSign := curvatureNumerator_sign hβ hu hOne
  rcases lt_or_gt_of_ne hOne with h | h
  · have hDen : powerDenominator β u < 0 :=
      sub_neg.mpr ((Real.rpow_lt_self_of_lt_one hu h hβ).trans h)
    have hNum : curvatureNumerator β u < 0 :=
      lt_of_not_ge fun hh => (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hh
        (sub_nonpos.mpr h.le))) hSign
    apply div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hFactor hNum)
    rw [pow_succ]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hDen.ne) hDen
  · have hPow : u < u ^ β := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt h hβ
    have hDen : 0 < powerDenominator β u := sub_pos.mpr (h.trans hPow)
    have hNum : 0 < curvatureNumerator β u :=
      lt_of_not_ge fun hh => (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hh
        (sub_nonneg.mpr h.le))) hSign
    exact div_pos (mul_pos hFactor hNum) (pow_pos hDen _)

/-- The strict convexity required by the sign changes in Proposition 3.12. -/
theorem strictConvexOn_powerSecant {β : ℝ} (hβ : 1 < β) :
    StrictConvexOn ℝ (Ioi 0) (powerSecant β) := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi _)
  · exact fun x hx => (analyticAt_powerSecant hβ hx).continuousAt.continuousWithinAt
  rw [isOpen_Ioi.interior_eq]
  have hLow : StrictMonoOn (deriv (powerSecant β)) (Ioc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · exact fun x hx => (analyticAt_powerSecant hβ hx.1).deriv.continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun x hx => powerSecant_second_deriv_pos hβ hx.1 hx.2.ne
  have hHigh : StrictMonoOn (deriv (powerSecant β)) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro x hx
      have hD := (analyticAt_powerSecant hβ (zero_lt_one.trans_le hx)).deriv
      exact hD.continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => powerSecant_second_deriv_pos hβ (zero_lt_one.trans hx) hx.ne'
  intro x hx y hy hxy
  by_cases hy1 : y ≤ 1
  · exact hLow ⟨hx, hxy.le.trans hy1⟩ ⟨hy, hy1⟩ hxy
  · by_cases hx1 : 1 ≤ x
    · exact hHigh (mem_Ici.mpr hx1) (mem_Ici.mpr (hx1.trans hxy.le)) hxy
    · exact (hLow ⟨hx, le_of_not_ge hx1⟩ ⟨zero_lt_one, le_rfl⟩ (lt_of_not_ge hx1)).trans
        (hHigh (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_not_ge hy1)) (lt_of_not_ge hy1))

private def secantDerivativeNumerator (β u : ℝ) : ℝ :=
  powerDenominator β u - (u - 1) * powerDenominatorDeriv β u

private theorem secantDerivativeNumerator_hasDerivAt (β : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (secantDerivativeNumerator β)
      (-(u - 1) * (β * ((β - 1) * u ^ (β - 2)))) u := by
  have h := (powerDenominator_hasDerivAt β hu).sub
    (((hasDerivAt_id' u).sub_const (1 : ℝ)).mul (powerDenominatorDeriv_hasDerivAt β hu))
  convert h using 1
  · rfl
  · ring

private theorem secantDerivativeNumerator_neg {β u : ℝ} (hβ : 1 < β)
    (hu : 0 < u) (hOne : u ≠ 1) : secantDerivativeNumerator β u < 0 := by
  have hpos (x : ℝ) (hx : 0 < x) : 0 < β * ((β - 1) * x ^ (β - 2)) :=
    mul_pos (zero_lt_one.trans hβ) (mul_pos (sub_pos.mpr hβ) (Real.rpow_pos_of_pos hx _))
  have h0 : secantDerivativeNumerator β 1 = 0 := by
    simp [secantDerivativeNumerator, powerDenominator]
  rcases lt_or_gt_of_ne hOne with h | h
  · have hMono : StrictMonoOn (secantDerivativeNumerator β) (Ioc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
        (fun _ hx => (secantDerivativeNumerator_hasDerivAt β hx.1).continuousAt.continuousWithinAt)
        ?_
      rw [interior_Ioc]
      intro x hx
      rw [(secantDerivativeNumerator_hasDerivAt β hx.1).deriv]
      exact mul_pos (neg_pos.mpr (sub_neg.mpr hx.2)) (hpos x hx.1)
    have hLt := hMono ⟨hu, h.le⟩ ⟨zero_lt_one, le_rfl⟩ h
    rwa [h0] at hLt
  · have hAnti : StrictAntiOn (secantDerivativeNumerator β) (Ici 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici _)
        (fun _ hx => (secantDerivativeNumerator_hasDerivAt β
          (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt) ?_
      rw [interior_Ici]
      intro x hx
      rw [(secantDerivativeNumerator_hasDerivAt β (zero_lt_one.trans hx)).deriv]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hx)) (hpos x (zero_lt_one.trans hx))
    have hLt := hAnti (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
    rwa [h0] at hLt

/-- The convex secant is also strictly decreasing on the positive half-line. -/
theorem strictAntiOn_powerSecant {β : ℝ} (hβ : 1 < β) :
    StrictAntiOn (powerSecant β) (Ioi 0) := by
  have hNeg (u : ℝ) (hu : 0 < u) (hOne : u ≠ 1) : deriv (powerSecant β) u < 0 := by
    rw [(powerSecant_hasDerivAt_off_one hβ hu hOne).deriv]
    exact div_neg_of_neg_of_pos (secantDerivativeNumerator_neg hβ hu hOne)
      (sq_pos_of_ne_zero (rpow_sub_one_ne_zero hβ hu hOne))
  have hLow : StrictAntiOn (powerSecant β) (Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact fun _ hx => (analyticAt_powerSecant hβ hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun x hx => hNeg x hx.1 hx.2.ne
  have hHigh : StrictAntiOn (powerSecant β) (Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun _ hx => (analyticAt_powerSecant hβ (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun x hx => hNeg x (zero_lt_one.trans hx) hx.ne'
  intro x hx y hy hxy
  by_cases hy1 : y ≤ 1
  · exact hLow ⟨hx, hxy.le.trans hy1⟩ ⟨hy, hy1⟩ hxy
  · by_cases hx1 : 1 ≤ x
    · exact hHigh (mem_Ici.mpr hx1) (mem_Ici.mpr (hx1.trans hxy.le)) hxy
    · exact (hHigh (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_not_ge hy1)) (lt_of_not_ge hy1)).trans
        (hLow ⟨hx, le_of_not_ge hx1⟩ ⟨zero_lt_one, le_rfl⟩ (lt_of_not_ge hx1))

end

end SixVertexJams.Spectral
