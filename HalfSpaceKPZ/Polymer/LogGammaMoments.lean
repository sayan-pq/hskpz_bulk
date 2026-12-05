module

public import HalfSpaceKPZ.Polymer.InverseGamma
public import HalfSpaceKPZ.Polymer.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moments of the rescaled log-gamma weights in (2.11) -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HalfSpaceKPZ.Polymer

/-- The bulk fluctuation with mean-one weight `m * w`, for inverse-gamma shape `m + 1`. -/
@[expose] noncomputable def standardizedBulkWeight (m w : ℝ) : ℝ := Real.sqrt m * (m * w - 1)

/-- The value `θ_N` used in the intermediate-disorder limit. -/
@[expose] noncomputable def latticeTheta (N : ℝ) : ℝ := Real.sqrt N + 1 / 2

/-- The diffusive coordinate map on the even lattice in (2.9). -/
noncomputable def latticeScaling (N : ℝ) (p : EvenSite) : ℝ × ℝ :=
  ((position p : ℝ) / Real.sqrt N, (time p : ℝ) / N)

/-- The bulk variable `ω` in (2.11), with `m = 2√N`. -/
@[expose] noncomputable def latticeBulkWeight (N w : ℝ) : ℝ := standardizedBulkWeight (2 * Real.sqrt N) w

theorem measurable_latticeBulkWeight (N : ℝ) : Measurable (latticeBulkWeight N) := by
  unfold latticeBulkWeight standardizedBulkWeight
  fun_prop

/-- The diagonal variable `X` in (2.11). -/
noncomputable def latticeBoundaryWeight (N w : ℝ) : ℝ := Real.sqrt N * w

theorem latticeBulkWeight_eq (N w : ℝ) (hN : 0 ≤ N) :
    latticeBulkWeight N w = Real.sqrt 2 * N ^ (1 / 4 : ℝ) * (2 * Real.sqrt N * w - 1) := by
  have hroot : Real.sqrt (Real.sqrt N) = N ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow (Real.sqrt N), Real.sqrt_eq_rpow N, ← Real.rpow_mul hN]
    norm_num
  rw [latticeBulkWeight, standardizedBulkWeight, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hroot]

theorem integral_standardizedBulkWeight {m : ℝ} (hm : 0 < m) :
    ∫ w, standardizedBulkWeight m w ∂inverseGammaMeasure (m + 1) = 0 := by
  have ha : 0 < m + 1 := by linarith
  let _ := isProbabilityMeasure_inverseGammaMeasure ha
  have hw : Integrable (fun w : ℝ ↦ w) (inverseGammaMeasure (m + 1)) := by
    simpa only [pow_one, Nat.cast_one] using
      integrable_inverseGamma_natPow (n := 1) ha (by norm_num; linarith)
  have hmean : ∫ w, w ∂inverseGammaMeasure (m + 1) = 1 / m := by
    simpa only [add_sub_cancel_right] using integral_inverseGamma_id (a := m + 1) (by linarith)
  change (∫ w : ℝ, Real.sqrt m * (m * w - 1) ∂inverseGammaMeasure (m + 1)) = 0
  rw [integral_const_mul, integral_sub (hw.const_mul m) (integrable_const _),
    integral_const_mul m (fun w : ℝ ↦ w), hmean, integral_const]
  simp [hm.ne']

theorem variance_standardizedBulkWeight {m : ℝ} (hm : 1 < m) :
    variance (standardizedBulkWeight m) (inverseGammaMeasure (m + 1)) = m / (m - 1) := by
  have hm0 : 0 ≤ m := by linarith
  let _ := isProbabilityMeasure_inverseGammaMeasure (shape := m + 1) (by linarith)
  have hv := variance_inverseGamma_id (a := m + 1) (by linarith)
  have hone : m + 1 - 1 = m := by ring
  have htwo : m + 1 - 2 = m - 1 := by ring
  unfold standardizedBulkWeight
  rw [variance_const_mul, variance_sub_const (X := fun w : ℝ ↦ m * w) (by fun_prop),
    variance_const_mul m (fun w : ℝ ↦ w), show (fun w : ℝ ↦ w) = id by rfl,
    hv, Real.sq_sqrt hm0, hone, htwo]
  field_simp [(by linarith : 0 < m).ne', (sub_pos.mpr hm).ne']

/-- The unscaled inverse-gamma shape in the bulk is `2 θ_N`. -/
theorem integral_latticeBulkWeight {N : ℝ} (hN : 0 < N) :
    ∫ w, latticeBulkWeight N w ∂inverseGammaMeasure (2 * latticeTheta N) = 0 := by
  have ha : 2 * latticeTheta N = 2 * Real.sqrt N + 1 := by unfold latticeTheta; ring
  change (∫ w : ℝ, standardizedBulkWeight (2 * Real.sqrt N) w
    ∂inverseGammaMeasure (2 * latticeTheta N)) = 0
  rw [ha]
  exact integral_standardizedBulkWeight (mul_pos two_pos (Real.sqrt_pos.2 hN))

theorem variance_latticeBulkWeight {N : ℝ} (hN : 1 < 2 * Real.sqrt N) :
    variance (latticeBulkWeight N) (inverseGammaMeasure (2 * latticeTheta N)) =
      2 * Real.sqrt N / (2 * Real.sqrt N - 1) := by
  have ha : 2 * latticeTheta N = 2 * Real.sqrt N + 1 := by unfold latticeTheta; ring
  change variance (standardizedBulkWeight (2 * Real.sqrt N)) (inverseGammaMeasure (2 * latticeTheta N)) = _
  rw [ha]
  exact variance_standardizedBulkWeight hN

theorem integral_latticeBoundaryWeight {N α : ℝ} (h : 1 < latticeTheta N + α) :
    ∫ w, latticeBoundaryWeight N w ∂inverseGammaMeasure (latticeTheta N + α) =
      Real.sqrt N / (Real.sqrt N + (α - 1 / 2)) := by
  change (∫ w : ℝ, Real.sqrt N * w ∂inverseGammaMeasure (latticeTheta N + α)) = _
  rw [integral_const_mul (Real.sqrt N) (fun w : ℝ ↦ w), integral_inverseGamma_id h,
    mul_one_div]
  congr 1
  unfold latticeTheta
  ring

theorem variance_latticeBoundaryWeight {N α : ℝ} (hN : 0 ≤ N) (h : 2 < latticeTheta N + α) :
    variance (latticeBoundaryWeight N) (inverseGammaMeasure (latticeTheta N + α)) =
      N / ((Real.sqrt N + (α - 1 / 2)) ^ 2 * (Real.sqrt N + (α - 1 / 2) - 1)) := by
  have hshape₁ : latticeTheta N + α - 1 = Real.sqrt N + (α - 1 / 2) := by
    unfold latticeTheta
    ring
  have hshape₂ : latticeTheta N + α - 2 = Real.sqrt N + (α - 1 / 2) - 1 := by
    unfold latticeTheta
    ring
  unfold latticeBoundaryWeight
  rw [variance_const_mul (Real.sqrt N) (fun w : ℝ ↦ w), show (fun w : ℝ ↦ w) = id by rfl,
    variance_inverseGamma_id h, Real.sq_sqrt hN, hshape₁, hshape₂, mul_one_div]

theorem integrable_latticeBulkWeight_fourth {N : ℝ} (hN : 3 < 2 * Real.sqrt N) :
    Integrable (fun w ↦ latticeBulkWeight N w ^ 4) (inverseGammaMeasure (2 * latticeTheta N)) := by
  let μ := inverseGammaMeasure (2 * latticeTheta N)
  have ha : 4 < 2 * latticeTheta N := by unfold latticeTheta; linarith
  let : IsProbabilityMeasure μ := isProbabilityMeasure_inverseGammaMeasure (by linarith)
  have hpow (w : ℝ) : |w| ^ (4 : ℕ) = w ^ (4 : ℕ) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  have hw : Integrable (fun w : ℝ ↦ w ^ 4) μ :=
    integrable_inverseGamma_natPow (by linarith) (by simpa using ha)
  have hmem : MemLp (fun w : ℝ ↦ w) 4 μ := by
    apply (integrable_norm_rpow_iff (measurable_id'.aestronglyMeasurable)
      (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by simp)).1
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, hpow] using hw
  have hbulk : MemLp (latticeBulkWeight N) 4 μ := by
    unfold latticeBulkWeight standardizedBulkWeight
    exact ((hmem.const_mul _).sub (memLp_const 1)).const_mul _
  simpa only [Real.norm_eq_abs, hpow] using hbulk.integrable_norm_pow' (p := 4)

theorem integral_standardizedBulkWeight_fourth {m : ℝ} (hm : 3 < m) :
    ∫ w, (standardizedBulkWeight m w) ^ 4 ∂inverseGammaMeasure (m + 1) =
      m ^ 2 * (3 * m + 18) / ((m - 1) * (m - 2) * (m - 3)) := by
  have ha : 0 < m + 1 := by linarith
  let _ := isProbabilityMeasure_inverseGammaMeasure ha
  have h₁ := integral_inverseGamma_id (a := m + 1) (by linarith)
  have h₂ := integral_inverseGamma_sq (a := m + 1) (by linarith)
  have h₃ := integral_inverseGamma_natPow_succ (a := m + 1) (n := 2) (by norm_num; linarith)
  have h₄ := integral_inverseGamma_natPow_succ (a := m + 1) (n := 3) (by norm_num; linarith)
  have he₁ : m + 1 - 1 = m := by ring
  have he₂ : m + 1 - 2 = m - 1 := by ring
  have he₃ : m + 1 - 3 = m - 2 := by ring
  have he₄ : m + 1 - 4 = m - 3 := by ring
  norm_num at h₃ h₄
  rw [he₁] at h₁
  rw [he₁, he₂] at h₂
  rw [he₃, h₂] at h₃
  rw [he₄, h₃] at h₄
  have hw (n : ℕ) (hn : n ≤ 4) : Integrable (fun w : ℝ ↦ w ^ n) (inverseGammaMeasure (m + 1)) := by
    have hn' : (n : ℝ) ≤ 4 := by exact_mod_cast hn
    exact integrable_inverseGamma_natPow ha (hn'.trans_lt (by linarith))
  have hw₁ : Integrable (fun w : ℝ ↦ w) (inverseGammaMeasure (m + 1)) := by
    simpa using hw 1 (by decide)
  have i₄ := (hw 4 le_rfl).const_mul (m ^ 4)
  have i₃ := (hw 3 (by decide)).const_mul (4 * m ^ 3)
  have i₂ := (hw 2 (by decide)).const_mul (6 * m ^ 2)
  have i₁ := hw₁.const_mul (4 * m)
  have hpoly (w : ℝ) : (m * w - 1) ^ 4 =
      m ^ 4 * w ^ 4 - (4 * m ^ 3) * w ^ 3 + (6 * m ^ 2) * w ^ 2 - (4 * m) * w + 1 := by ring
  have hroot : Real.sqrt m ^ 4 = m ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by linarith)]
  have j₄₃ : Integrable (fun w : ℝ ↦ m ^ 4 * w ^ 4 - (4 * m ^ 3) * w ^ 3)
      (inverseGammaMeasure (m + 1)) := i₄.sub i₃
  have j₄₃₂ : Integrable (fun w : ℝ ↦ m ^ 4 * w ^ 4 - (4 * m ^ 3) * w ^ 3 + (6 * m ^ 2) * w ^ 2)
      (inverseGammaMeasure (m + 1)) := j₄₃.add i₂
  have j₄₃₂₁ : Integrable
      (fun w : ℝ ↦ m ^ 4 * w ^ 4 - (4 * m ^ 3) * w ^ 3 + (6 * m ^ 2) * w ^ 2 - (4 * m) * w)
      (inverseGammaMeasure (m + 1)) := j₄₃₂.sub i₁
  simp_rw [standardizedBulkWeight, mul_pow, hroot, hpoly]
  rw [integral_const_mul, integral_add j₄₃₂₁ (integrable_const _),
    integral_sub j₄₃₂ i₁, integral_add j₄₃ i₂, integral_sub i₄ i₃]
  rw [integral_const_mul (4 * m) (fun w : ℝ ↦ w), h₁]
  simp only [integral_const_mul, h₂, h₃, h₄, integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp [(by linarith : 0 < m).ne', (by linarith : 0 < m - 1).ne',
    (by linarith : 0 < m - 2).ne', (by linarith : 0 < m - 3).ne']
  ring

/-- A uniform fourth-moment bound in the range needed by the bulk triangular array. -/
theorem integral_latticeBulkWeight_fourth_le {N : ℝ} (hN : 6 ≤ 2 * Real.sqrt N) :
    (∫ w, (latticeBulkWeight N w) ^ 4 ∂inverseGammaMeasure (2 * latticeTheta N)) ≤ 48 := by
  let m := 2 * Real.sqrt N
  have hm : 6 ≤ m := hN
  have ha : 2 * latticeTheta N = m + 1 := by unfold latticeTheta m; ring
  change (∫ w : ℝ, (standardizedBulkWeight m w) ^ 4 ∂inverseGammaMeasure (2 * latticeTheta N)) ≤ 48
  rw [ha, integral_standardizedBulkWeight_fourth (m := m) (by linarith)]
  have hden : 0 < (m - 1) * (m - 2) * (m - 3) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  apply (div_le_iff₀ hden).2
  have hm₁ : 0 ≤ m - 1 := by linarith
  have hm₂ : 0 ≤ m - 2 := by linarith
  have hm₁₂ : 0 ≤ (m - 1) * (m - 2) := mul_nonneg hm₁ hm₂
  have hlower : (m / 2) * (m / 2) * (m / 2) ≤ (m - 1) * (m - 2) * (m - 3) := by
    gcongr <;> linarith
  have hupper : m ^ 2 * (3 * m + 18) ≤ m ^ 2 * (6 * m) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  have hscaled := mul_le_mul_of_nonneg_left hlower (by norm_num : (0 : ℝ) ≤ 48)
  nlinarith only [hupper, hscaled]

end HalfSpaceKPZ.Polymer
