import SixVertexJams.ParabolicScaling
import SixVertexJams.TangentProbeBounds

/-!
# Comparison with nearby arctic tangents

If the second point of tangency lies between the first and the row being
observed, the comparison gains a quadratic amount uniformly on compact
height intervals.
-/

namespace SixVertexJams.Probe

open Set Spectral

noncomputable section

/-- The horizontal position of the tangent at height `y`, evaluated at `r`. -/
def graphTangentAt (P : Parameters) (y r : ℝ) : ℝ :=
  arcticGraph P y + deriv (arcticGraph P) y * (r - y)

theorem graphTangentAt_curveHeight (P : Parameters) {u : ℝ} (hu : 0 < u) (r : ℝ) :
    graphTangentAt P (curveHeightAtTilt P u) r =
      curveAbscissaAtTilt P u + stepMean P.weights u * (r - curveHeightAtTilt P u) := by
  rw [graphTangentAt, arcticGraph_curveHeightAtTilt P hu,
    (hasDerivAt_arcticGraph P (curveHeightAtTilt_mem_range P hu)).deriv,
    curveTiltAtHeight_curveHeightAtTilt P hu]

theorem discreteArcticTangent_eq_graph (P : Parameters) (n : ℕ) {u : ℝ} (hu : 0 < u) (r : ℝ) :
    discreteArcticTangent P n u r = (n + 1 : ℝ) *
      graphTangentAt P (curveHeightAtTilt P u) (r / (n + 1 : ℝ)) := by
  rw [graphTangentAt_curveHeight P hu, discreteArcticTangent]
  field_simp

theorem exists_uniform_arcticGraph_second_derivative (P : Parameters) {A B : ℝ}
    (hAB : A ≤ B) (hI : Icc A B ⊆ arcticHeightRange P) :
    ∃ b : ℝ, 0 < b ∧ ∀ y ∈ Icc A B, deriv (deriv (arcticGraph P)) y ≤ -2 * b := by
  have hC : ContinuousOn (deriv (deriv (arcticGraph P))) (Icc A B) :=
    fun y hy => (analyticAt_arcticGraph P (hI hy)).deriv.deriv.continuousAt.continuousWithinAt
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hAB) hC
  let d := deriv (deriv (arcticGraph P)) y
  have hd : d < 0 := deriv_deriv_arcticGraph_neg P (hI hy)
  exact ⟨-d / 2, by linarith, fun u hu => (hmax hu).trans (by change d ≤ -2 * (-d / 2); ring_nf; rfl)⟩

theorem graphTangentAt_between_le (P : Parameters) {A B b y w r : ℝ}
    (hI : Icc A B ⊆ arcticHeightRange P)
    (hB : ∀ t ∈ Icc A B, deriv (deriv (arcticGraph P)) t ≤ -2 * b)
    (hb : 0 ≤ b) (hy : y ∈ Icc A B) (hw : w ∈ Icc A B) (hbetween : w ∈ uIcc y r) :
    graphTangentAt P w r ≤ graphTangentAt P y r - b * (w - y) ^ 2 := by
  let g := arcticGraph P
  let f (t : ℝ) := g t + b * t ^ 2
  let f' (t : ℝ) := deriv g t + 2 * b * t
  have hD (t : ℝ) (ht : t ∈ Icc A B) : HasDerivAt f (f' t) t := by
    have hg : HasDerivAt g (deriv g t) t :=
      (hasDerivAt_arcticGraph P (hI ht)).differentiableAt.hasDerivAt
    have hq := ((hasDerivAt_id' t).pow 2).const_mul b
    convert hg.add hq using 1
    simp only [Nat.cast_ofNat, mul_one]
    ring
  have hD' (t : ℝ) (ht : t ∈ Icc A B) : HasDerivAt f' (deriv (deriv g) t + 2 * b) t := by
    have hg : HasDerivAt (deriv g) (deriv (deriv g) t) t :=
      (hasDerivAt_deriv_arcticGraph P (hI ht)).differentiableAt.hasDerivAt
    simpa only [f', mul_one, id_eq] using hg.add ((hasDerivAt_id' t).const_mul (2 * b))
  have hAnti : AntitoneOn f' (Icc A B) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hD' t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (hD' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hD' t ht').deriv]
      linarith [hB t ht']
  have hSupport : f w ≤ f y + f' y * (w - y) := by
    rcases lt_trichotomy y w with h | rfl | h
    · have hS : Icc y w ⊆ Icc A B := fun _ ht => ⟨hy.1.trans ht.1, ht.2.trans hw.2⟩
      obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope f f' h
        (fun t ht => (hD t (hS ht)).continuousAt.continuousWithinAt)
        (fun t ht => hD t (hS (Ioo_subset_Icc_self ht)))
      have heq := (eq_div_iff (sub_pos.mpr h).ne').mp ht'
      linarith only [heq, mul_le_mul_of_nonneg_right
        (hAnti hy (hS (Ioo_subset_Icc_self ht)) ht.1.le) (sub_pos.mpr h).le]
    · simp
    · have hS : Icc w y ⊆ Icc A B := fun _ ht => ⟨hw.1.trans ht.1, ht.2.trans hy.2⟩
      obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope f f' h
        (fun t ht => (hD t (hS ht)).continuousAt.continuousWithinAt)
        (fun t ht => hD t (hS (Ioo_subset_Icc_self ht)))
      have heq := (eq_div_iff (sub_pos.mpr h).ne').mp ht'
      have hmul := mul_le_mul_of_nonneg_right
        (hAnti (hS (Ioo_subset_Icc_self ht)) hy ht.2.le) (sub_pos.mpr h).le
      linarith only [heq, show f' y * (w - y) = -(f' y * (y - w)) by ring, hmul]
  have hQuad : g w ≤ g y + deriv g y * (w - y) - b * (w - y) ^ 2 := by
    dsimp only [f, f'] at hSupport
    nlinarith only [hSupport]
  have hG : AntitoneOn (deriv g) (Icc A B) := by
    intro t ht v hv htv
    have h := hAnti ht hv htv
    have h' := mul_le_mul_of_nonneg_left htv (show 0 ≤ 2 * b by positivity)
    dsimp only [f'] at h
    linarith only [h, h']
  have hSign : (deriv g w - deriv g y) * (r - w) ≤ 0 := by
    rcases mem_uIcc.mp hbetween with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hG hy hw h.1)) (sub_nonneg.mpr h.2)
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hG hw hy h.2)) (sub_nonpos.mpr h.1)
  change g w + deriv g w * (r - w) ≤ g y + deriv g y * (r - y) - b * (w - y) ^ 2
  nlinarith only [hQuad, hSign]

end

end SixVertexJams.Probe
