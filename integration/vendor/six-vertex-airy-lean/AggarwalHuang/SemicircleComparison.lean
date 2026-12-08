import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Curvature and endpoint padding in Section 19

The semicircle wall supplies the lower comparison curvature in (19.4).
The upper comparison adds an arithmetic progression to the terminal
endpoints and incurs the local interpolation error in (19.10).
-/

namespace AggarwalHuang

open Filter Set
open scoped Topology

/-- The wall in (19.1), with `c = σ * γsc`. -/
noncomputable def semicircleWall (T c s : ℝ) : ℝ :=
  c * T / Real.sqrt 2 * Real.sqrt (T ^ 2 - s ^ 2)

private theorem semicircle_radical_pos {T s : ℝ} (hs : s ∈ Ioo (-T) T) :
    0 < T ^ 2 - s ^ 2 := by
  have hL : 0 < T + s := by linarith [hs.1]
  have hR : 0 < T - s := sub_pos.mpr hs.2
  nlinarith [mul_pos hL hR]

private theorem hasDerivAt_semicircle_radical {T s : ℝ} (hs : s ∈ Ioo (-T) T) :
    HasDerivAt (fun z => Real.sqrt (T ^ 2 - z ^ 2))
      (-s / Real.sqrt (T ^ 2 - s ^ 2)) s := by
  have hR := semicircle_radical_pos hs
  have h := ((hasDerivAt_const s (T ^ 2)).sub ((hasDerivAt_id s).pow 2)).sqrt hR.ne'
  refine h.congr_deriv ?_
  simp
  field_simp [ne_of_gt (Real.sqrt_pos.2 hR)]

theorem hasDerivAt_semicircleWall {T s : ℝ} (c : ℝ) (hs : s ∈ Ioo (-T) T) :
    HasDerivAt (semicircleWall T c)
      (-(c * T / Real.sqrt 2) * (s / Real.sqrt (T ^ 2 - s ^ 2))) s := by
  convert (hasDerivAt_semicircle_radical hs).const_mul (c * T / Real.sqrt 2) using 1
  · rfl
  · ring

/-- The exact curvature, at times strictly between the wall endpoints. -/
theorem hasDerivAt_deriv_semicircleWall {T s : ℝ} (c : ℝ) (hs : s ∈ Ioo (-T) T) :
    HasDerivAt (deriv (semicircleWall T c))
      (-(c / Real.sqrt 2) * (T / Real.sqrt (T ^ 2 - s ^ 2)) ^ 3) s := by
  let Q := Real.sqrt (T ^ 2 - s ^ 2)
  have hQ : 0 < Q := Real.sqrt_pos.2 (semicircle_radical_pos hs)
  have hQsq : Q ^ 2 = T ^ 2 - s ^ 2 := Real.sq_sqrt (semicircle_radical_pos hs).le
  have hquot : HasDerivAt (fun z => z / Real.sqrt (T ^ 2 - z ^ 2)) (T ^ 2 / Q ^ 3) s := by
    refine ((hasDerivAt_id s).div (hasDerivAt_semicircle_radical hs) hQ.ne').congr_deriv ?_
    change (1 * Q - s * (-s / Q)) / Q ^ 2 = T ^ 2 / Q ^ 3
    field_simp [hQ.ne']
    nlinarith [hQsq]
  have h := hquot.const_mul (-(c * T / Real.sqrt 2))
  have hval : -(c * T / Real.sqrt 2) * (T ^ 2 / Q ^ 3) =
      -(c / Real.sqrt 2) * (T / Q) ^ 3 := by ring
  refine (h.congr_deriv hval).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with z hz
  exact (hasDerivAt_semicircleWall c hz).deriv

/-- The bound used in (19.4). The right-hand side also bounds the curvature
at the wall midpoint, where its magnitude is smallest. -/
theorem deriv2_semicircleWall_le {T c δ s : ℝ} (hδ : 0 ≤ δ)
    (hc : 2 + Real.sqrt 2 * δ ≤ c) (hs : s ∈ Ioo (-T) T) :
    deriv (deriv (semicircleWall T c)) s ≤ -Real.sqrt 2 - δ := by
  rw [(hasDerivAt_deriv_semicircleWall c hs).deriv]
  have h₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hT : 0 < T := by linarith [hs.1, hs.2]
  have hRoot : 0 < Real.sqrt (T ^ 2 - s ^ 2) :=
    Real.sqrt_pos.2 (semicircle_radical_pos hs)
  have hRoot_le : Real.sqrt (T ^ 2 - s ^ 2) ≤ T := calc
    _ ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
    _ = T := by rw [Real.sqrt_sq hT.le]
  have hRatio : 1 ≤ T / Real.sqrt (T ^ 2 - s ^ 2) := (one_le_div hRoot).mpr hRoot_le
  have hCurv : Real.sqrt 2 + δ ≤ c / Real.sqrt 2 := by
    apply (le_div_iff₀ h₂).mpr
    have heq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
      Real.mul_self_sqrt (by norm_num)
    nlinarith [hc]
  have hCNonneg : 0 ≤ c / Real.sqrt 2 := by linarith
  have hpow := one_le_pow₀ hRatio (n := 3)
  have hprod := mul_le_mul_of_nonneg_left hpow hCNonneg
  linarith

/-- Ordered second derivatives on the open interval imply that the
difference of the two walls is concave on the entire closed interval. -/
theorem concaveOn_semicircleWall_sub {T c δ : ℝ} {h : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hc : 2 + Real.sqrt 2 * δ ≤ c)
    (hcont : ContinuousOn h (Icc (-T) T))
    (hd1 : ∀ s ∈ Ioo (-T) T, DifferentiableAt ℝ h s)
    (hd2 : ∀ s ∈ Ioo (-T) T, DifferentiableAt ℝ (deriv h) s)
    (hbound : ∀ s ∈ Ioo (-T) T, -Real.sqrt 2 - δ ≤ deriv (deriv h) s) :
    ConcaveOn ℝ (Icc (-T) T) (fun s => semicircleWall T c s - h s) := by
  have hWall : Continuous (semicircleWall T c) := by unfold semicircleWall; fun_prop
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := fun s => deriv (semicircleWall T c) s - deriv h s)
    (f'' := fun s => deriv (deriv (semicircleWall T c)) s - deriv (deriv h) s)
    (hWall.continuousOn.sub hcont) ?_ ?_ ?_
  · intro s hs
    rw [interior_Icc] at hs
    have hw := hasDerivAt_semicircleWall c hs
    exact ((hw.congr_deriv hw.deriv.symm).sub (hd1 s hs).hasDerivAt).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hw := hasDerivAt_deriv_semicircleWall c hs
    exact ((hw.congr_deriv hw.deriv.symm).sub (hd2 s hs).hasDerivAt).hasDerivWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    exact sub_nonpos.mpr ((deriv2_semicircleWall_le hδ hc hs).trans (hbound s hs))

/-- For decreasing rank order, the padding adds `d` to every right endpoint gap. -/
def paddedRightEndpoint {m : ℕ} (v : Fin (m + 1) → ℝ) (d : ℝ) (j : Fin (m + 1)) : ℝ :=
  v j + ((m : ℝ) - (j.val : ℝ)) * d

theorem paddedRightEndpoint_gap {m : ℕ} (v : Fin (m + 1) → ℝ) (d : ℝ) (j : Fin m) :
    paddedRightEndpoint v d j.castSucc - paddedRightEndpoint v d j.succ =
      v j.castSucc - v j.succ + d := by
  simp only [paddedRightEndpoint, Fin.coe_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem paddedRightEndpoint_displacement {m : ℕ} (v : Fin (m + 1) → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (j : Fin (m + 1)) :
    0 ≤ paddedRightEndpoint v d j - v j ∧ paddedRightEndpoint v d j - v j ≤ (m : ℝ) * d := by
  have hj : (j.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hj₀ : 0 ≤ (j.val : ℝ) := Nat.cast_nonneg _
  unfold paddedRightEndpoint
  rw [add_sub_cancel_left]
  exact ⟨mul_nonneg (sub_nonneg.mpr hj) hd,
    mul_le_mul_of_nonneg_right (sub_le_self _ hj₀) hd⟩

/-- The padded terminal data dominate every gap bounded by `d`. -/
theorem endpoint_gap_le_paddedRightEndpoint {m : ℕ} {v w : Fin (m + 1) → ℝ}
    (d : ℝ) (hv : Antitone v) (hw : ∀ j : Fin m, w j.castSucc - w j.succ ≤ d)
    (j : Fin m) :
    w j.castSucc - w j.succ ≤
      paddedRightEndpoint v d j.castSucc - paddedRightEndpoint v d j.succ := by
  rw [paddedRightEndpoint_gap]
  have hj := hv (show j.castSucc ≤ j.succ from Nat.le_succ _)
  linarith [hw j]

/-- The endpoint interpolation bound (19.10), for the choice `R = n^20`. -/
theorem rightEndpoint_interpolation_bound {n ε : ℝ} (hn : 1 ≤ n) (hε : ε ≤ 1) :
    (1 + ε) * n ^ (1 / 3 : ℝ) / n ^ (20 : ℕ) * n ^ (2 : ℕ) ≤
      2 / n ^ (2 : ℕ) := by
  have hn₀ : 0 < n := by linarith
  have hpow : n ^ (1 / 3 : ℝ) ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hn₂ : 0 < n ^ (2 : ℕ) := pow_pos hn₀ _
  have hn₂₀ : 0 < n ^ (20 : ℕ) := pow_pos hn₀ _
  calc
    _ ≤ (2 * n) / n ^ (20 : ℕ) * n ^ (2 : ℕ) := by
      apply mul_le_mul_of_nonneg_right ?_ hn₂.le
      apply (div_le_div_iff_of_pos_right hn₂₀).mpr
      calc
        _ ≤ 2 * n ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right (by linarith)
          (Real.rpow_nonneg hn₀.le _)
        _ ≤ 2 * n := by gcongr
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ hn₂₀ hn₂).mpr
      convert mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (show (5 : ℕ) ≤ 20 by decide))
        (show (0 : ℝ) ≤ 2 by norm_num) using 1
      ring

/-- A second derivative bounded below by `-α-δ` imposes a minimum
uniform error when approximating the parabola `-α*s²-C`. -/
theorem curvature_mismatch_uniform_error {α δ T E C : ℝ} {h : ℝ → ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn h (Icc (-T) T))
    (hderiv : ∀ s ∈ Ioo (-T) T, DifferentiableAt ℝ h s ∧
      DifferentiableAt ℝ (deriv h) s ∧ -α - δ ≤ deriv (deriv h) s)
    (hApprox : ∀ s ∈ Icc (-T) T, |h s + α * s ^ 2 + C| ≤ E) :
    (α - δ) * T ^ 2 ≤ 4 * E := by
  let q (s : ℝ) := (α + δ) / 2 * s ^ 2
  have hq : Continuous q := by unfold q; fun_prop
  have hq' (s : ℝ) : HasDerivAt q ((α + δ) * s) s := by
    have hd : HasDerivAt (fun x : ℝ => (α + δ) / 2 * x ^ 2)
        (((α + δ) / 2) * (2 * s)) s := by
      simpa only [Nat.cast_ofNat, show 2 - 1 = 1 by decide, pow_one] using
        (hasDerivAt_pow 2 s).const_mul ((α + δ) / 2)
    convert hd using 1
    ring
  have hq'' (s : ℝ) : HasDerivAt (fun x : ℝ => (α + δ) * x) (α + δ) s := by
    simpa using (hasDerivAt_id s).const_mul (α + δ)
  have hConv : ConvexOn ℝ (Icc (-T) T) (fun s => h s + q s) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (f' := fun s => deriv h s + (α + δ) * s)
      (f'' := fun s => deriv (deriv h) s + (α + δ))
      (hcont.add hq.continuousOn) ?_ ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (((hderiv s hs).1.hasDerivAt).add (hq' s)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (((hderiv s hs).2.1.hasDerivAt).add (hq'' s)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      linarith only [(hderiv s hs).2.2]
  have hleft : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  have hright : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hconv := hConv.2
  have hmid := hconv hleft hright (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * -T + 1 / 2 * T = 0 by ring] at hmid
  dsimp [q] at hmid
  nlinarith only [hmid, (abs_le.mp (hApprox (-T) hleft)).2,
    (abs_le.mp (hApprox T hright)).2, (abs_le.mp (hApprox 0 hzero)).1]

/-- The two printed inequalities in (3.18) conflict for `0 < δ ≤ 1/4`
on the prescribed window `T ≥ S/δ`. Here `S = n^(1/3)`. The corrected
curvature in the proof of Theorem 3.16 is `-√2`. -/
theorem false_of_printed_critical_curvature {δ T S C : ℝ} {h : ℝ → ℝ}
    (hδ : δ ≤ 1 / 4) (hS : 0 < S) (hT : 0 < T) (hWindow : S ≤ δ * T)
    (hcont : ContinuousOn h (Icc (-T) T))
    (hderiv : ∀ s ∈ Ioo (-T) T, DifferentiableAt ℝ h s ∧
      DifferentiableAt ℝ (deriv h) s ∧ |deriv (deriv h) s + 1 / Real.sqrt 2| ≤ δ)
    (hApprox : ∀ s ∈ Icc (-T) T, |h s + (1 / Real.sqrt 2) * s ^ 2 + C| ≤
      δ * S ^ 2 / 2) : False := by
  have hMismatch := curvature_mismatch_uniform_error (δ := δ) hT.le hcont
    (fun s hs => ⟨(hderiv s hs).1, (hderiv s hs).2.1,
      by linarith only [(abs_le.mp (hderiv s hs).2.2).1]⟩)
    hApprox
  have hα : 1 / 2 ≤ 1 / Real.sqrt 2 := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mpr
    have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h
    linarith
  have hSmall : S ≤ T / 4 := by
    calc
      S ≤ δ * T := hWindow
      _ ≤ (1 / 4) * T := mul_le_mul_of_nonneg_right hδ hT.le
      _ = T / 4 := by ring
  have hSq : S ^ 2 ≤ (T / 4) ^ 2 := pow_le_pow_left₀ hS.le hSmall _
  have hLower := mul_le_mul_of_nonneg_right (by linarith only [hα, hδ] :
    1 / 4 ≤ 1 / Real.sqrt 2 - δ) (sq_nonneg T)
  have hUpper := mul_le_mul_of_nonneg_right hδ (sq_nonneg S)
  nlinarith only [hMismatch, hSq, hLower, hUpper, sq_pos_of_pos hT]

end AggarwalHuang
