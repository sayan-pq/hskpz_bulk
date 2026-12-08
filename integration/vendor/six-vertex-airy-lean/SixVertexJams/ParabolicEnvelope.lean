import SixVertexJams.MaximumDeviation
import SixVertexJams.TangentEnvelopeGeometry

/-!
# The top-path parabolic envelope

Compare with tangents on a height mesh of spacing `N^(-1/3)`, truncated
to a compact interval around the tangent point. The mesh produces a
summable bound in the integer distance from the central rows.
-/

namespace SixVertexJams.Probe

open Set Spectral
open scoped BigOperators

noncomputable section

def configurationEventMass {n : ℕ} (W : Weights) (A : Set (Configuration (n + 1))) : ℝ := by
  classical
  exact ∑ σ : Configuration (n + 1), if σ ∈ A then σ.probability W else 0

theorem configurationEventMass_le_one {n : ℕ} (W : Weights) (A : Set (Configuration (n + 1))) :
    configurationEventMass W A ≤ 1 := by
  classical
  rw [configurationEventMass, ← Configuration.sum_probability (N := n + 1) W]
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs
  · exact le_rfl
  · exact (σ.probability_pos W).le

theorem configurationEventMass_le_sum {n : ℕ} (W : Weights) {ι : Type*}
    (J : Finset ι) (A : Set (Configuration (n + 1))) (F : ι → Set (Configuration (n + 1)))
    (hA : ∀ σ ∈ A, ∃ i ∈ J, σ ∈ F i) :
    configurationEventMass W A ≤ ∑ i ∈ J, configurationEventMass W (F i) := by
  classical
  unfold configurationEventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro σ _
  let a (i : ι) := if σ ∈ F i then σ.probability W else 0
  have ha (i : ι) : 0 ≤ a i := by
    dsimp [a]
    split_ifs
    · exact (σ.probability_pos W).le
    · exact le_rfl
  by_cases h : σ ∈ A
  · obtain ⟨i, hi, hσ⟩ := hA σ h
    rw [if_pos h]
    have hz : σ.probability W = a i := by simp [a, hσ]
    exact hz.le.trans (Finset.single_le_sum (f := a) (fun i _ => ha i) hi)
  · rw [if_neg h]
    exact Finset.sum_nonneg fun i _ => ha i

theorem pathTailProbability_mono_threshold {n : ℕ} (W : Weights) {f g : Fin (n + 1) → ℝ}
    (h : ∀ j, f j ≤ g j) : pathTailProbability W g ≤ pathTailProbability W f := by
  classical
  unfold pathTailProbability
  apply Finset.sum_le_sum
  intro σ _
  by_cases hg : ∃ j, g j ≤ (exitPosition σ j : ℝ)
  · rw [if_pos hg]
    obtain ⟨j, hj⟩ := hg
    rw [if_pos (show ∃ j, f j ≤ (exitPosition σ j : ℝ) from ⟨j, (h j).trans hj⟩)]
  · rw [if_neg hg]
    split_ifs
    · exact (σ.probability_pos W).le
    · exact le_rfl

/-- The smallest nonnegative intercept of the parabolic upper envelope,
in units of `N^(1/3)`. -/
def arcticEnvelopeHeight (P : Parameters) {n : ℕ} (u κ : ℝ) (σ : Configuration (n + 1)) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) =>
    ((exitPosition σ j : ℝ) - discreteArcticTangent P n u j.val +
      κ * ((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) ^ 2 / (n + 1 : ℝ)) /
      (n + 1 : ℝ) ^ (1 / 3 : ℝ))

theorem arcticEnvelopeHeight_nonneg (P : Parameters) {n : ℕ} (u κ : ℝ)
    (σ : Configuration (n + 1)) : 0 ≤ arcticEnvelopeHeight P u κ σ := by
  exact le_max_left _ _

theorem arcticEnvelopeHeight_bounds (P : Parameters) {n : ℕ} (u κ : ℝ)
    (σ : Configuration (n + 1)) (j : Fin (n + 1)) :
    (exitPosition σ j : ℝ) ≤ discreteArcticTangent P n u j.val +
      (n + 1 : ℝ) ^ (1 / 3 : ℝ) * arcticEnvelopeHeight P u κ σ -
      κ * ((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) ^ 2 / (n + 1 : ℝ) := by
  let N : ℝ := n + 1
  let B := N ^ (1 / 3 : ℝ)
  have hB : 0 < B := by dsimp [B, N]; positivity
  have h := Finset.le_sup' (s := Finset.univ)
    (fun j : Fin (n + 1) => ((exitPosition σ j : ℝ) - discreteArcticTangent P n u j.val +
      κ * ((j.val : ℝ) - N * curveHeightAtTilt P u) ^ 2 / N) / B) (Finset.mem_univ j)
  have h' := (div_le_iff₀ hB).mp (h.trans (le_max_right (0 : ℝ) _))
  change (exitPosition σ j : ℝ) - discreteArcticTangent P n u j.val +
    κ * ((j.val : ℝ) - N * curveHeightAtTilt P u) ^ 2 / N ≤ arcticEnvelopeHeight P u κ σ * B at h'
  change (exitPosition σ j : ℝ) ≤ discreteArcticTangent P n u j.val + B *
    arcticEnvelopeHeight P u κ σ - κ * ((j.val : ℝ) - N * curveHeightAtTilt P u) ^ 2 / N
  linarith only [h', mul_comm B (arcticEnvelopeHeight P u κ σ)]

theorem lt_arcticEnvelopeHeight_iff (P : Parameters) {n : ℕ} (u κ h : ℝ) (hh : 0 ≤ h)
    (σ : Configuration (n + 1)) : h < arcticEnvelopeHeight P u κ σ ↔
      ∃ j : Fin (n + 1), discreteArcticTangent P n u j.val +
        (n + 1 : ℝ) ^ (1 / 3 : ℝ) * h -
        κ * ((j.val : ℝ) - (n + 1 : ℝ) * curveHeightAtTilt P u) ^ 2 / (n + 1 : ℝ) <
        (exitPosition σ j : ℝ) := by
  let N : ℝ := n + 1
  let B := N ^ (1 / 3 : ℝ)
  have hB : 0 < B := by dsimp [B, N]; positivity
  simp only [arcticEnvelopeHeight, lt_max_iff, not_lt.mpr hh, false_or,
    Finset.lt_sup'_iff, Finset.mem_univ, true_and]
  refine exists_congr fun j => ?_
  rw [lt_div_iff₀ hB]
  constructor <;> intro h <;> linarith

/-- The comparison heights, with the mesh cut off at distance `δ`.
The Boolean distinguishes the two directions along the row axis. -/
def envelopeMesh (y δ B : ℝ) (sign : Bool) (i : ℕ) : ℝ :=
  if sign then y + min ((i : ℝ) / B) δ else y - min ((i : ℝ) / B) δ

theorem envelopeMesh_mem {A D y δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 < B)
    (hlo : A ≤ y - δ) (hhi : y + δ ≤ D) (sign : Bool) (i : ℕ) :
    envelopeMesh y δ B sign i ∈ Icc A D := by
  have hn : 0 ≤ min ((i : ℝ) / B) δ := le_min (by positivity) hδ
  have hle := min_le_right ((i : ℝ) / B) δ
  cases sign <;> simp only [envelopeMesh, Bool.false_eq_true, if_false, if_true] <;>
    exact ⟨by linarith, by linarith⟩

theorem envelopeMesh_compares (P : Parameters) {A D y r δ B b : ℝ}
    (hI : Icc A D ⊆ arcticHeightRange P)
    (hCurv : ∀ t ∈ Icc A D, deriv (deriv (arcticGraph P)) t ≤ -2 * b)
    (hb : 0 < b) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : 0 < B)
    (hlo : A ≤ y - δ) (hhi : y + δ ≤ D) (hDist : |r - y| ≤ 1)
    {i : ℕ} (hi : 0 < i) (hleft : (i : ℝ) ≤ B * |r - y|)
    (hright : B * |r - y| < (i : ℝ) + 1) :
    ∃ sign, graphTangentAt P (envelopeMesh y δ B sign i) r ≤
      graphTangentAt P y r - (b * δ ^ 2 / 5) * ((r - y) ^ 2 + ((i : ℝ) / B) ^ 2) := by
  let s := (i : ℝ) / B
  let p := min s δ
  let e := |r - y|
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hp : 0 ≤ p := le_min hs hδ.le
  have hse : s ≤ e := (div_le_iff₀ hB).mpr (by linarith only [hleft, mul_comm B e])
  have hpe : p ≤ e := (min_le_left _ _).trans hse
  have hds : δ * s ≤ p := by
    have hs' : s ≤ 1 := hse.trans hDist
    exact le_min (mul_le_of_le_one_left hs hδ₁) (mul_le_of_le_one_right hδ.le hs')
  have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have he2 : e ≤ 2 * s := by
    have h : e * B ≤ 2 * (i : ℝ) := by
      have : B * e < (i : ℝ) + 1 := hright
      linarith only [this, hi₁, mul_comm B e]
    change e ≤ 2 * ((i : ℝ) / B)
    rw [← mul_div_assoc, le_div_iff₀ hB]
    exact h
  have hSquare : e ^ 2 + s ^ 2 ≤ 5 * s ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * s)).mpr he2
    nlinarith only [h]
  have hShrink : (b * δ ^ 2 / 5) * ((r - y) ^ 2 + s ^ 2) ≤ b * p ^ 2 := by
    have hE : e ^ 2 = (r - y) ^ 2 := sq_abs _
    have hP := (sq_le_sq₀ (mul_nonneg hδ.le hs) hp).mpr hds
    calc
      _ ≤ (b * δ ^ 2 / 5) * (5 * s ^ 2) :=
        mul_le_mul_of_nonneg_left (hE ▸ hSquare) (by positivity)
      _ = b * (δ * s) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP hb.le
  let sign := decide (y ≤ r)
  let w := envelopeMesh y δ B sign i
  have hwy : w ∈ uIcc y r ∧ (w - y) ^ 2 = p ^ 2 := by
    by_cases h : y ≤ r
    · have hw : w = y + p := by simp [w, envelopeMesh, sign, h, p, s]
      rw [hw, uIcc_of_le h]
      have ht : p ≤ r - y := by
        simpa only [e, abs_of_nonneg (sub_nonneg.mpr h)] using hpe
      exact ⟨⟨by linarith, by linarith⟩, by ring⟩
    · have hyr : r ≤ y := le_of_not_ge h
      have hw : w = y - p := by simp [w, envelopeMesh, sign, h, p, s]
      rw [hw, uIcc_comm y r, uIcc_of_le hyr]
      have ht : p ≤ -(r - y) := by
        simpa only [e, abs_of_nonpos (sub_nonpos.mpr hyr)] using hpe
      exact ⟨⟨by linarith, by linarith⟩, by ring⟩
  have hy : y ∈ Icc A D := ⟨by linarith, by linarith⟩
  have hw := envelopeMesh_mem hδ.le hB hlo hhi sign i
  have hh := graphTangentAt_between_le P hI hCurv hb.le hy hw hwy.1
  rw [hwy.2] at hh
  exact ⟨sign, hh.trans (sub_le_sub_left hShrink _)⟩

theorem envelopeHeight_covered (P : Parameters) {A D b δ u : ℝ}
    (hI : Icc A D ⊆ arcticHeightRange P)
    (hCurv : ∀ t ∈ Icc A D, deriv (deriv (arcticGraph P)) t ≤ -2 * b)
    (hb : 0 < b) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hu : 0 < u)
    (hlo : A ≤ curveHeightAtTilt P u - δ) (hhi : curveHeightAtTilt P u + δ ≤ D)
    {n : ℕ} (σ : Configuration (n + 1)) {h : ℝ} (hh : b * δ ^ 2 / 5 ≤ h / 2)
    (hσ : h < arcticEnvelopeHeight P u (b * δ ^ 2 / 5) σ) :
    let B := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
    ∃ (sign : Bool) (i : ℕ), i ≤ ⌊B⌋₊ ∧ ∃ j : Fin (n + 1),
      discreteArcticTangent P n (curveTiltAtHeight P (envelopeMesh (curveHeightAtTilt P u) δ B sign i)) j.val +
          B * (h / 2 + (b * δ ^ 2 / 5) * (i : ℝ) ^ 2) ≤ (exitPosition σ j : ℝ) := by
  let N : ℝ := n + 1
  let B := N ^ (1 / 3 : ℝ)
  let y := curveHeightAtTilt P u
  let κ := b * δ ^ 2 / 5
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hh' : κ ≤ h / 2 := hh
  have hh₀ : 0 ≤ h := by linarith only [hκ, hh']
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := Real.rpow_pos_of_pos hN _
  have hB3 : B ^ 3 = N := by
    rw [show B ^ 3 = N ^ (3 / 3 : ℝ) from pow_one_third_mul hN.le 3, div_self (by norm_num), Real.rpow_one]
  obtain ⟨j, hj⟩ := (lt_arcticEnvelopeHeight_iff P u κ h hh₀ σ).mp hσ
  let r := (j.val : ℝ) / N
  have hr : 0 ≤ r ∧ r ≤ 1 := ⟨by dsimp [r]; positivity,
    (div_le_one hN).mpr (by dsimp [N]; exact_mod_cast j.isLt.le)⟩
  have hy : 0 ≤ y ∧ y ≤ 1 := by
    obtain ⟨h₁, h₂, h₃⟩ := curveAtTilt_ranges P hu
    exact ⟨h₁.le, (h₂.trans h₃).le⟩
  have hDist : |r - y| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1, hy.2], by linarith [hr.2, hy.1]⟩
  let i := ⌊B * |r - y|⌋₊
  have hiBound : i ≤ ⌊B⌋₊ := Nat.floor_le_floor (mul_le_of_le_one_right hB.le hDist)
  have hiLeft : (i : ℝ) ≤ B * |r - y| := Nat.floor_le (by positivity)
  have hiRight : B * |r - y| < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hScale : ((j.val : ℝ) - N * y) ^ 2 / N = N * (r - y) ^ 2 := by
    dsimp only [r]
    field_simp
  change discreteArcticTangent P n u j.val + B * h - κ * ((j.val : ℝ) - N * y) ^ 2 / N <
    (exitPosition σ j : ℝ) at hj
  rw [mul_div_assoc, hScale] at hj
  by_cases hi : i = 0
  · have hSmall : N * (r - y) ^ 2 ≤ B := by
      have h := (sq_le_sq₀ (show 0 ≤ B * |r - y| by positivity) zero_le_one).mpr
        (by simpa only [hi, Nat.cast_zero, zero_add] using hiRight.le)
      rw [mul_pow, sq_abs, one_pow] at h
      rw [← hB3]
      nlinarith only [mul_le_mul_of_nonneg_left h hB.le]
    have hz : envelopeMesh y δ B false i = y := by
      simp [envelopeMesh, hi, min_eq_left hδ.le]
    refine ⟨false, i, hiBound, j, ?_⟩
    change discreteArcticTangent P n (curveTiltAtHeight P (envelopeMesh y δ B false i)) j.val +
        B * (h / 2 + κ * (i : ℝ) ^ 2) ≤ (exitPosition σ j : ℝ)
    rw [hz, curveTiltAtHeight_curveHeightAtTilt P hu, hi]
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    have h' : κ ≤ h / 2 := hh
    have hShrink := mul_le_mul_of_nonneg_left hSmall hκ.le
    have hθ := mul_le_mul_of_nonneg_left h' hB.le
    nlinarith only [hj, hShrink, hθ]
  · obtain ⟨sign, hs⟩ := envelopeMesh_compares P hI hCurv hb hδ hδ₁ hB hlo hhi hDist
      (Nat.pos_of_ne_zero hi) hiLeft hiRight
    let w := envelopeMesh y δ B sign i
    let θ := curveTiltAtHeight P w
    have hw := hI (envelopeMesh_mem hδ.le hB hlo hhi sign i)
    have hθ := curveTiltAtHeight_pos P hw
    have hs' := mul_le_mul_of_nonneg_left hs hN.le
    have hIeq : N * ((i : ℝ) / B) ^ 2 = B * (i : ℝ) ^ 2 := by
      rw [← hB3, div_pow, ← mul_div_assoc]
      field_simp
    have hd : discreteArcticTangent P n θ j.val ≤ discreteArcticTangent P n u j.val -
        κ * (N * (r - y) ^ 2 + B * (i : ℝ) ^ 2) := by
      rw [discreteArcticTangent_eq_graph P n hθ, discreteArcticTangent_eq_graph P n hu,
        curveHeightAtTilt_curveTiltAtHeight P hw]
      change N * graphTangentAt P w r ≤ N * graphTangentAt P y r -
        κ * (N * (r - y) ^ 2 + B * (i : ℝ) ^ 2)
      change N * graphTangentAt P w r ≤ N * (graphTangentAt P y r -
          κ * ((r - y) ^ 2 + ((i : ℝ) / B) ^ 2)) at hs'
      rw [mul_sub, ← mul_assoc, mul_comm N κ, mul_assoc, mul_add, hIeq] at hs'
      linarith only [hs']
    refine ⟨sign, i, hiBound, j, ?_⟩
    change discreteArcticTangent P n θ j.val + B * (h / 2 + κ * (i : ℝ) ^ 2) ≤ (exitPosition σ j : ℝ)
    nlinarith only [hj, hd, mul_nonneg hB.le hh₀]

private theorem envelopeMesh_sum_bound {c κ h : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hh : 0 ≤ h) (m : ℕ) :
    (∑ i ∈ Finset.range m, Real.exp (-c * (h / 2 + κ * (i : ℝ) ^ 2) ^ (3 / 2 : ℝ))) ≤
      (1 - Real.exp (-(c * κ ^ (3 / 2 : ℝ) / 2)))⁻¹ *
        Real.exp (-(c * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) / 2) * h ^ (3 / 2 : ℝ)) := by
  let d := c * κ ^ (3 / 2 : ℝ) / 2
  let a := c * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) / 2
  let r := Real.exp (-d)
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 ≤ r := Real.exp_nonneg _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hA : (h / 2) ^ (3 / 2 : ℝ) = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) * h ^ (3 / 2 : ℝ) := by
    rw [show h / 2 = (1 / 2 : ℝ) * h by ring, Real.mul_rpow (by norm_num) hh]
  have hPoint (i : ℕ) : Real.exp (-c * (h / 2 + κ * (i : ℝ) ^ 2) ^ (3 / 2 : ℝ)) ≤
      Real.exp (-a * h ^ (3 / 2 : ℝ)) * r ^ i := by
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h₁ : (h / 2) ^ (3 / 2 : ℝ) ≤ (h / 2 + κ * (i : ℝ) ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (by positivity)) (by norm_num)
    have h₂ : κ ^ (3 / 2 : ℝ) * (i : ℝ) ≤ (h / 2 + κ * (i : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
      have hPow : ((i : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (i : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast (i : ℝ) 2, ← Real.rpow_mul hi,
          show ((2 : ℕ) : ℝ) * (3 / 2) = 3 by norm_num]
        exact Real.rpow_natCast (i : ℝ) 3
      have hCube : (i : ℝ) ≤ (i : ℝ) ^ 3 := by exact_mod_cast (Nat.le_self_pow (by decide : 3 ≠ 0) i)
      refine (mul_le_mul_of_nonneg_left hCube (by positivity)).trans ?_
      rw [← hPow, ← Real.mul_rpow hκ.le (sq_nonneg _)]
      exact Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left (by positivity)) (by norm_num)
    rw [hA] at h₁
    unfold r
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [a, d]
    have h₁' := mul_le_mul_of_nonneg_left h₁ hc.le
    have h₂' := mul_le_mul_of_nonneg_left h₂ hc.le
    nlinarith only [h₁', h₂']
  calc
    _ ≤ ∑ i ∈ Finset.range m, Real.exp (-a * h ^ (3 / 2 : ℝ)) * r ^ i :=
      Finset.sum_le_sum fun i _ => hPoint i
    _ = Real.exp (-a * h ^ (3 / 2 : ℝ)) * ∑ i ∈ Finset.range m, r ^ i := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-a * h ^ (3 / 2 : ℝ)) * (∑' i : ℕ, r ^ i) :=
      mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr hr₁).sum_le_tsum
        (Finset.range m) (fun i _ => pow_nonneg hr i)) (Real.exp_nonneg _)
    _ = _ := by rw [tsum_geometric_of_lt_one hr hr₁, mul_comm]

set_option maxHeartbeats 600000 in
/-- Lemma 5.2 for the actual domain-wall exit path at all entry cuts. -/
theorem arcticEnvelopeHeight_tail (P : Parameters) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ κ C c : ℝ, 0 < κ ∧ 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (u h : ℝ), u ∈ Icc a b → 0 ≤ h →
        configurationEventMass P.weights {σ : Configuration (n + 1) | h < arcticEnvelopeHeight P u κ σ} ≤
          C * Real.exp (-c * h ^ (3 / 2 : ℝ)) := by
  let Y := curveHeightAtTilt P
  let H := 1 - lowerEndpointAbscissa P
  let A := Y a / 2
  let D := (Y b + H) / 2
  have hb := ha.trans_le hab
  have haY : Y a ∈ arcticHeightRange P := curveHeightAtTilt_mem_range P ha
  have hbY : Y b ∈ arcticHeightRange P := curveHeightAtTilt_mem_range P hb
  have hAB : Y a ≤ Y b := (curveHeightAtTilt_strictMonoOn P).monotoneOn ha hb hab
  have hA : 0 < A := half_pos haY.1
  have hD : D < H := by have h : Y b < H := hbY.2; dsimp only [D]; linarith
  have haA : A < Y a := by have h : 0 < Y a := haY.1; dsimp only [A]; linarith
  have hbD : Y b < D := by have h : Y b < H := hbY.2; dsimp only [D]; linarith
  have hAD : A ≤ D := haA.le.trans (hAB.trans hbD.le)
  have hI : Icc A D ⊆ arcticHeightRange P := fun _ h => ⟨hA.trans_le h.1, h.2.trans_lt hD⟩
  obtain ⟨B₀, hB₀, hCurv⟩ := exists_uniform_arcticGraph_second_derivative P hAD hI
  let δ := min 1 (min (Y a - A) (D - Y b))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min (sub_pos.mpr haA) (sub_pos.mpr hbD))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδa : δ ≤ Y a - A := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ ≤ D - Y b := (min_le_right _ _).trans (min_le_right _ _)
  let κ := B₀ * δ ^ 2 / 5
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  let U := curveTiltAtHeight P A
  let V := curveTiltAtHeight P D
  have hU : 0 < U := curveTiltAtHeight_pos P (hI (left_mem_Icc.mpr hAD))
  have hV : 0 < V := curveTiltAtHeight_pos P (hI (right_mem_Icc.mpr hAD))
  have hMem (r : ℝ) (hr : r ∈ Icc A D) : curveTiltAtHeight P r ∈ Icc U V := by
    have h := (curveTiltAtHeight_strictMonoOn P).monotoneOn
    exact ⟨h (hI (left_mem_Icc.mpr hAD)) (hI hr) hr.1,
      h (hI hr) (hI (right_mem_Icc.mpr hAD)) hr.2⟩
  have hUV : U ≤ V := (hMem D (right_mem_Icc.mpr hAD)).1
  obtain ⟨C₀, c₀, hC₀, hc₀, hTail⟩ := pathTailProbability_maximumDeviation P hU hUV
  have hχc : ContinuousOn (arcticPhaseScale P) (Icc U V) :=
    fun t ht => (continuousAt_arcticPhaseScale P (hU.trans_le ht.1)).continuousWithinAt
  obtain ⟨u₀, hu₀, hχmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hUV) hχc
  let S := arcticPhaseScale P u₀
  have hS : 0 < S := arcticPhaseScale_pos P (hU.trans_le hu₀.1)
  let q := c₀ / S ^ (3 / 2 : ℝ)
  have hq : 0 < q := by dsimp only [q]; positivity
  let c := q * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  let C₁ := 2 * C₀ * (1 - Real.exp (-(q * κ ^ (3 / 2 : ℝ) / 2)))⁻¹
  let C₂ := Real.exp (c * (2 * κ) ^ (3 / 2 : ℝ))
  let C := max C₁ C₂
  have hC : 0 < C := (Real.exp_pos _).trans_le (le_max_right _ _)
  refine ⟨κ, C, c, hκ, hC, hc, ?_⟩
  intro n u h hu hh
  let E := {σ : Configuration (n + 1) | h < arcticEnvelopeHeight P u κ σ}
  change configurationEventMass P.weights E ≤ C * Real.exp (-c * h ^ (3 / 2 : ℝ))
  by_cases hSmall : h < 2 * κ
  · refine (configurationEventMass_le_one P.weights E).trans ?_
    have hP := Real.rpow_le_rpow hh hSmall.le (by norm_num : 0 ≤ (3 / 2 : ℝ))
    have he : 1 ≤ C₂ * Real.exp (-c * h ^ (3 / 2 : ℝ)) := by
      unfold C₂
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left hP hc.le])
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  let B := (n + 1 : ℝ) ^ (1 / 3 : ℝ)
  let m := ⌊B⌋₊ + 1
  let θ (j : Bool × ℕ) := curveTiltAtHeight P (envelopeMesh (Y u) δ B j.1 j.2)
  let p (i : ℕ) := h / 2 + κ * (i : ℝ) ^ 2
  let g (j : Bool × ℕ) (i : Fin (n + 1)) := discreteArcticTangent P n (θ j) i.val + B * p j.2
  let F (j : Bool × ℕ) := {σ : Configuration (n + 1) | ∃ i, g j i ≤ (exitPosition σ i : ℝ)}
  have hB : 0 < B := by dsimp only [B]; positivity
  have hYlow : Y a ≤ Y u := (curveHeightAtTilt_strictMonoOn P).monotoneOn ha (ha.trans_le hu.1) hu.1
  have hYhigh : Y u ≤ Y b := (curveHeightAtTilt_strictMonoOn P).monotoneOn (ha.trans_le hu.1) hb hu.2
  have hlo : A ≤ Y u - δ := by linarith
  have hhi : Y u + δ ≤ D := by linarith
  have hCov : ∀ σ ∈ E, ∃ j ∈ (Finset.univ : Finset Bool).product (Finset.range m), σ ∈ F j := by
    intro σ hσ
    have hH : κ ≤ h / 2 := by linarith
    obtain ⟨sign, i, hi, k, hk⟩ := envelopeHeight_covered P hI hCurv hB₀ hδ hδ₁
      (ha.trans_le hu.1) hlo hhi σ hH hσ
    refine ⟨(sign, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩,
      k, hk⟩
  have hEach (j : Bool × ℕ) : configurationEventMass P.weights (F j) ≤
      C₀ * Real.exp (-q * (p j.2) ^ (3 / 2 : ℝ)) := by
    have hθ := hMem _ (envelopeMesh_mem hδ.le hB hlo hhi j.1 j.2)
    have hχS : arcticPhaseScale P (θ j) ≤ S := hχmax hθ
    have hP : 0 ≤ p j.2 := by dsimp only [p]; positivity
    have hTh := hTail n (θ j) (p j.2 / S) hθ (div_nonneg hP hS.le)
    have hT : arcticPhaseScale P (θ j) * (p j.2 / S) ≤ p j.2 := by
      have h := mul_le_mul_of_nonneg_right hχS (div_nonneg hP hS.le)
      rwa [← mul_div_assoc S, mul_div_cancel_left₀ _ hS.ne'] at h
    have hMono := pathTailProbability_mono_threshold P.weights (g := g j)
      (f := fun i => discreteArcticTangent P n (θ j) i.val + arcticPhaseScale P (θ j) * (p j.2 / S) * B)
      (fun i => by dsimp only [g]; linarith only [mul_le_mul_of_nonneg_right hT hB.le, mul_comm B (p j.2)])
    have hF : configurationEventMass P.weights (F j) = pathTailProbability P.weights (g j) := by
      classical
      unfold configurationEventMass pathTailProbability
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hE : ∃ i, g j i ≤ (exitPosition σ i : ℝ)
      · simp only [F, mem_setOf_eq, if_pos hE]
      · simp only [F, mem_setOf_eq, if_neg hE]
    rw [hF]
    refine hMono.trans ?_
    rw [Real.div_rpow hP hS.le] at hTh
    convert hTh using 3
    dsimp only [q]
    ring
  have hSum := configurationEventMass_le_sum P.weights _ E F hCov
  apply hSum.trans
  apply (Finset.sum_le_sum fun j _ => hEach j).trans
  change (∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range m,
      C₀ * Real.exp (-q * (p j.2) ^ (3 / 2 : ℝ))) ≤ _
  rw [Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have hSeries := envelopeMesh_sum_bound hq hκ hh m
  have h' := mul_le_mul_of_nonneg_left hSeries (show 0 ≤ 2 * C₀ by positivity)
  rw [← mul_assoc]
  apply h'.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)

end

end SixVertexJams.Probe
